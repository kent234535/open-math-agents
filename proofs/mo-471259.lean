import OMAStatements.S_mo_471259

/-!
# Proof of `mo-471259`: Vector bundles on the pro-étale topology over a field

Constructs the explicit quasi-inverse functors
`Φ : ContSemilinRep A r ⇄ ProEtVecBundle hG hC A r : Ψ`
for arbitrary topological group `G`, topological field `C` with continuous `G`-action `A`,
and arbitrary rank `r : Nat`, proves the natural isomorphisms `Ψ ∘ Φ ≅ Id` and
`Id ≅ Φ ∘ Ψ`, verifies the structure sheaf identifications on `*`, `X̃`, `X̃ ×_X X̃`,
and establishes the classification of rank-`r` bundles by `H^1_cont(G, GL_r(C))`.
-/

open OMA.S_mo_471259

universe u

/-! ### 1. Finite Sums, Matrix Algebra, and Galois Action on Matrices -/

private theorem sumFin_congr {M : Type u} [AddCommGroup M] (n : Nat) {f g : Fin n → M}
    (h : ∀ i, f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n (fun i => f i.castSucc) + f (Fin.last n) =
      sumFin n (fun i => g i.castSucc) + g (Fin.last n)
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem sumFin_zero {M : Type u} [AddCommGroup M] (n : Nat) :
    sumFin n (fun _ : Fin n => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumFin n (fun _ => (0 : M)) + 0 = 0
    rw [ih, add_zero]

private theorem sumFin_add {M : Type u} [AddCommGroup M] (n : Nat) (f g : Fin n → M) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => exact (add_zero (0 : M)).symm
  | succ n ih =>
    show sumFin n (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n)) =
      (sumFin n (fun i => f i.castSucc) + f (Fin.last n)) +
      (sumFin n (fun i => g i.castSucc) + g (Fin.last n))
    rw [ih, add_assoc, ← add_assoc (sumFin n (fun i => g i.castSucc)),
      add_comm (sumFin n (fun i => g i.castSucc)) (f (Fin.last n)), add_assoc, ← add_assoc]

private theorem sumFin_mul_left {C : Type u} [Field C] (c : C) (n : Nat) (f : Fin n → C) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih =>
    show c * (sumFin n (fun i => f i.castSucc) + f (Fin.last n)) =
      sumFin n (fun i => c * f i.castSucc) + c * f (Fin.last n)
    rw [left_distrib, ih]

private theorem sumFin_mul_right {C : Type u} [Field C] (c : C) (n : Nat) (f : Fin n → C) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  induction n with
  | zero => exact zero_mul c
  | succ n ih =>
    show (sumFin n (fun i => f i.castSucc) + f (Fin.last n)) * c =
      sumFin n (fun i => f i.castSucc * c) + f (Fin.last n) * c
    rw [right_distrib, ih]

private theorem sumFin_swap {M : Type u} [AddCommGroup M] (m n : Nat) (f : Fin m → Fin n → M) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumFin_zero n).symm
  | succ m ih =>
    show sumFin m (fun i => sumFin n (fun j => f i.castSucc j)) +
        sumFin n (fun j => f (Fin.last m) j) =
      sumFin n (fun j => sumFin m (fun i => f i.castSucc j) + f (Fin.last m) j)
    rw [ih, ← sumFin_add]

private theorem sumFin_ite_eq {M : Type u} [AddCommGroup M] :
    ∀ (n : Nat) (k : Fin n) (f : Fin n → M),
      sumFin n (fun i => if i = k then f i else 0) = f k
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, f => by
    show sumFin n (fun i => if i.castSucc = k then f i.castSucc else 0) +
        (if Fin.last n = k then f (Fin.last n) else 0) = f k
    by_cases hk : Fin.last n = k
    · subst hk
      have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := by
        intro i h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        have := i.isLt; omega
      have h0 : sumFin n (fun i => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr n (g := fun _ => 0) (fun i => by simp only [hne i, ↓reduceIte]), sumFin_zero]
      rw [h0, zero_add]
      simp only [↓reduceIte]
    · have hlt : k.val < n := by
        have hklt := k.isLt
        have hne : k.val ≠ n := fun h => hk (Fin.ext h.symm)
        omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hcongr : ∀ i : Fin n,
          (if i.castSucc = k then f i.castSucc else 0) =
          (if i = k' then f i.castSucc else 0) := by
        intro i
        by_cases hi : i = k'
        · subst hi; simp only [hk', ↓reduceIte]
        · have hne2 : i.castSucc ≠ k := fun h => hi (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_castSucc] at hv; exact hv))
          simp only [hi, hne2, ↓reduceIte]
      rw [sumFin_congr n hcongr, sumFin_ite_eq n k' (fun i => f i.castSucc)]
      simp only [hk, ↓reduceIte, add_zero, hk']

private theorem sumFin_ite_eq_symm {M : Type u} [AddCommGroup M] (n : Nat) (k : Fin n) (f : Fin n → M) :
    sumFin n (fun i => if k = i then f i else 0) = f k := by
  rw [sumFin_congr n (g := fun i => if i = k then f i else 0)
    (fun i => by by_cases h : k = i <;> simp [h, eq_comm])]
  exact sumFin_ite_eq n k f

private theorem sumFin_galAct {G C : Type u} [Group G] [tG : TopologicalSpace G]
    [Field C] [tC : TopologicalSpace C] (A : GalField G C) (g : G) (n : Nat) (f : Fin n → C) :
    A.smul g (sumFin n f) = sumFin n (fun i => A.smul g (f i)) := by
  induction n with
  | zero => exact A.map_zero g
  | succ n ih =>
    show A.smul g (sumFin n (fun i => f i.castSucc) + f (Fin.last n)) =
      sumFin n (fun i => A.smul g (f i.castSucc)) + A.smul g (f (Fin.last n))
    rw [A.map_add, ih]

private theorem matMul_assoc {C : Type u} [Field C] {r : Nat} (A B D : Mat C r) :
    matMul (matMul A B) D = matMul A (matMul B D) := by
  funext i l
  unfold matMul
  rw [sumFin_congr r (fun k => sumFin_mul_right (D k l) r (fun j => A i j * B j k))]
  rw [sumFin_swap]
  apply sumFin_congr r
  intro j
  rw [sumFin_mul_left (A i j) r (fun k => B j k * D k l)]
  exact sumFin_congr r (fun k => mul_assoc (A i j) (B j k) (D k l))

private theorem matMul_one {C : Type u} [Field C] {r : Nat} (A : Mat C r) :
    matMul A (matOne r) = A := by
  funext i k
  unfold matMul matOne
  rw [sumFin_congr r (g := fun j => if j = k then A i j else 0)
    (fun j => by by_cases h : j = k <;> simp [h])]
  exact sumFin_ite_eq r k (fun j => A i j)

private theorem one_matMul {C : Type u} [Field C] {r : Nat} (A : Mat C r) :
    matMul (matOne r) A = A := by
  funext i k
  unfold matMul matOne
  rw [sumFin_congr r (g := fun j => if i = j then A j k else 0)
    (fun j => by by_cases h : i = j <;> simp [h])]
  exact sumFin_ite_eq_symm r i (fun j => A j k)

private theorem matGalAct_one {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) {r : Nat} (M : Mat C r) :
    matGalAct A 1 M = M := by
  funext i j; exact A.one_smul (M i j)

private theorem matGalAct_mul {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) {r : Nat} (g h : G) (M : Mat C r) :
    matGalAct A (g * h) M = matGalAct A g (matGalAct A h M) := by
  funext i j; exact A.mul_smul g h (M i j)

private theorem matGalAct_matOne {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) (g : G) (r : Nat) :
    matGalAct A g (matOne r) = matOne r := by
  funext i j
  unfold matGalAct matOne
  by_cases h : i = j
  · simp only [h, ↓reduceIte, A.map_one]
  · simp only [h, ↓reduceIte, A.map_zero]

private theorem matGalAct_matMul {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) {r : Nat} (g : G) (M N : Mat C r) :
    matGalAct A g (matMul M N) = matMul (matGalAct A g M) (matGalAct A g N) := by
  funext i k
  unfold matGalAct matMul
  rw [sumFin_galAct]
  exact sumFin_congr r (fun j => A.map_mul g (M i j) (N j k))

/-! ### 2. General `modLinComb` Lemmas (Shared by `ContSemilinRep` and `ProEtVecBundle`) -/

private theorem modLinComb_congr {C V : Type u} (add : V → V → V) (zero : V) (smul : C → V → V)
    (r : Nat) {c₁ c₂ : Fin r → C} {v₁ v₂ : Fin r → V}
    (hc : ∀ i, c₁ i = c₂ i) (hv : ∀ i, v₁ i = v₂ i) :
    modLinComb add zero smul r c₁ v₁ = modLinComb add zero smul r c₂ v₂ := by
  unfold modLinComb
  have hgen : ∀ n : Nat,
      (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (c₁ ⟨k, hk⟩) (v₁ ⟨k, hk⟩)) else acc) n : V) =
      (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (c₂ ⟨k, hk⟩) (v₂ ⟨k, hk⟩)) else acc) n : V) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show (if hk : k < r then add _ (smul (c₁ ⟨k, hk⟩) (v₁ ⟨k, hk⟩)) else _) =
        (if hk : k < r then add _ (smul (c₂ ⟨k, hk⟩) (v₂ ⟨k, hk⟩)) else _)
      by_cases hk : k < r
      · simp only [hk, ↓reduceDIte, ih, hc ⟨k, hk⟩, hv ⟨k, hk⟩]
      · simp only [hk, ↓reduceDIte, ih]
  exact hgen r

private theorem modLinComb_map {C₁ C₂ V₁ V₂ : Type u}
    (add₁ : V₁ → V₁ → V₁) (zero₁ : V₁) (smul₁ : C₁ → V₁ → V₁)
    (add₂ : V₂ → V₂ → V₂) (zero₂ : V₂) (smul₂ : C₂ → V₂ → V₂)
    (r : Nat) (F : V₁ → V₂) (σ : C₁ → C₂)
    (hzero : F zero₁ = zero₂)
    (hadd : ∀ x y, F (add₁ x y) = add₂ (F x) (F y))
    (hsmul : ∀ c x, F (smul₁ c x) = smul₂ (σ c) (F x))
    (c : Fin r → C₁) (v : Fin r → V₁) :
    F (modLinComb add₁ zero₁ smul₁ r c v) =
    modLinComb add₂ zero₂ smul₂ r (fun i => σ (c i)) (fun i => F (v i)) := by
  unfold modLinComb
  have hgen : ∀ n : Nat,
      F (Nat.rec zero₁ (fun k acc => if hk : k < r then add₁ acc (smul₁ (c ⟨k, hk⟩) (v ⟨k, hk⟩)) else acc) n) =
      Nat.rec zero₂ (fun k acc => if hk : k < r then add₂ acc (smul₂ (σ (c ⟨k, hk⟩)) (F (v ⟨k, hk⟩))) else acc) n := by
    intro n
    induction n with
    | zero => exact hzero
    | succ k ih =>
      show F (if hk : k < r then add₁ _ (smul₁ (c ⟨k, hk⟩) (v ⟨k, hk⟩)) else _) =
        (if hk : k < r then add₂ _ (smul₂ (σ (c ⟨k, hk⟩)) (F (v ⟨k, hk⟩))) else _)
      by_cases hk : k < r
      · simp only [hk, ↓reduceDIte, hadd, hsmul, ih]
      · simp only [hk, ↓reduceDIte, ih]
  exact hgen r

private theorem modLinComb_eq_sumFin {C : Type u} [Field C] (r : Nat)
    (c v : Fin r → C) :
    modLinComb (· + ·) (0 : C) (· * ·) r c v = sumFin r (fun i => c i * v i) := by
  unfold modLinComb
  have hgen : ∀ (n : Nat) (hn : n ≤ r),
      (Nat.rec (0 : C) (fun k acc => if hk : k < r then acc + c ⟨k, hk⟩ * v ⟨k, hk⟩ else acc) n) =
      sumFin n (fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩ * v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < r := hk
      show (if h : k < r then _ + c ⟨k, h⟩ * v ⟨k, h⟩ else _) =
        sumFin k _ + c ⟨k, hlt⟩ * v ⟨k, hlt⟩
      rw [dif_pos hlt, ih (Nat.le_of_succ_le hk)]
      exact congrArg (· + c ⟨k, hlt⟩ * v ⟨k, hlt⟩) (sumFin_congr k (fun _ => rfl))
  simpa using hgen r (Nat.le_refl r)

private theorem modLinComb_add {C V : Type u} (add : V → V → V) (zero : V) (smul : C → V → V)
    (addC : C → C → C)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hadd_comm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add zero x = x)
    (hadd_smul : ∀ a b x, smul (addC a b) x = add (smul a x) (smul b x))
    (r : Nat) (c₁ c₂ : Fin r → C) (v : Fin r → V) :
    modLinComb add zero smul r (fun i => addC (c₁ i) (c₂ i)) v =
    add (modLinComb add zero smul r c₁ v) (modLinComb add zero smul r c₂ v) := by
  unfold modLinComb
  have hgen : ∀ n : Nat,
      (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (addC (c₁ ⟨k, hk⟩) (c₂ ⟨k, hk⟩)) (v ⟨k, hk⟩)) else acc) n : V) =
      add (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (c₁ ⟨k, hk⟩) (v ⟨k, hk⟩)) else acc) n)
          (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (c₂ ⟨k, hk⟩) (v ⟨k, hk⟩)) else acc) n) := by
    intro n
    induction n with
    | zero => exact (hzero_add zero).symm
    | succ k ih =>
      show (if hk : k < r then add _ (smul (addC (c₁ ⟨k, hk⟩) (c₂ ⟨k, hk⟩)) (v ⟨k, hk⟩)) else _) =
        add (if hk : k < r then add _ (smul (c₁ ⟨k, hk⟩) (v ⟨k, hk⟩)) else _)
            (if hk : k < r then add _ (smul (c₂ ⟨k, hk⟩) (v ⟨k, hk⟩)) else _)
      by_cases hk : k < r
      · rw [dif_pos hk, dif_pos hk, dif_pos hk, ih, hadd_smul]
        rw [hadd_assoc, ← hadd_assoc _ (smul (c₁ ⟨k, hk⟩) _), hadd_comm _ (smul (c₁ ⟨k, hk⟩) _),
          hadd_assoc, ← hadd_assoc]
      · rw [dif_neg hk, dif_neg hk, dif_neg hk, ih]
  exact hgen r

private theorem modLinComb_smul_zero_of_add_zero {V : Type u} (add : V → V → V) (zero : V) (neg : V → V)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hzero_add : ∀ x, add zero x = x)
    (hneg_add : ∀ x, add (neg x) x = zero)
    {x : V} (hx : add x x = x) : x = zero := by
  have h1 := congrArg (add (neg x)) hx
  rw [← hadd_assoc, hneg_add, hzero_add] at h1
  exact h1

private theorem modLinComb_add_zero {V : Type u} (add : V → V → V) (zero : V)
    (hadd_comm : ∀ x y, add x y = add y x) (hzero_add : ∀ x, add zero x = x) (x : V) :
    add x zero = x := by
  rw [hadd_comm, hzero_add]

private theorem modLinComb_smul_left {C V : Type u} (add : V → V → V) (zero : V) (smul : C → V → V)
    (mulC : C → C → C)
    (hsmul_zero : ∀ a, smul a zero = zero)
    (hsmul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y))
    (hmul_smul : ∀ a b x, smul (mulC a b) x = smul a (smul b x))
    (r : Nat) (a : C) (c : Fin r → C) (v : Fin r → V) :
    smul a (modLinComb add zero smul r c v) =
    modLinComb add zero smul r (fun i => mulC a (c i)) v := by
  unfold modLinComb
  have hgen : ∀ n : Nat,
      smul a (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (c ⟨k, hk⟩) (v ⟨k, hk⟩)) else acc) n) =
      Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (mulC a (c ⟨k, hk⟩)) (v ⟨k, hk⟩)) else acc) n := by
    intro n; induction n with
    | zero => exact hsmul_zero a
    | succ k ih =>
      show smul a (if hk : k < r then add _ (smul (c ⟨k, hk⟩) (v ⟨k, hk⟩)) else _) =
        (if hk : k < r then add _ (smul (mulC a (c ⟨k, hk⟩)) (v ⟨k, hk⟩)) else _)
      by_cases hk : k < r
      · rw [dif_pos hk, dif_pos hk, hsmul_add, ih, hmul_smul]
      · rw [dif_neg hk, dif_neg hk, ih]
  exact hgen r

private theorem modLinComb_ite_one {C V : Type u} (add : V → V → V) (zero : V) (smul : C → V → V)
    (zeroC oneC : C)
    (hadd_comm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add zero x = x)
    (hone_smul : ∀ x, smul oneC x = x)
    (hzero_smul : ∀ x, smul zeroC x = zero)
    (r : Nat) (j : Fin r) (v : Fin r → V) :
    modLinComb add zero smul r (fun i => if i = j then oneC else zeroC) v = v j := by
  unfold modLinComb
  have hgen : ∀ (n : Nat) (hn : n ≤ r),
      (Nat.rec zero (fun k acc => if hk : k < r then
        add acc (smul (if (⟨k, hk⟩ : Fin r) = j then oneC else zeroC) (v ⟨k, hk⟩)) else acc) n : V) =
      if j.val < n then v j else zero := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : k < r := hk
      show (if h : k < r then add _ (smul (if (⟨k, h⟩ : Fin r) = j then oneC else zeroC) (v ⟨k, h⟩)) else _) =
        if j.val < k + 1 then v j else zero
      simp only [hlt, ↓reduceDIte, ih (Nat.le_of_succ_le hk)]
      by_cases hjk : (⟨k, hlt⟩ : Fin r) = j
      · subst hjk
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, hone_smul, hzero_add]
      · have hne : j.val ≠ k := fun h => hjk (Fin.ext h.symm)
        by_cases hlt' : j.val < k
        · have hlt'' : j.val < k + 1 := by omega
          simp only [hjk, hlt', hlt'', ↓reduceIte, hzero_smul, modLinComb_add_zero add zero hadd_comm hzero_add]
        · have hnlt : ¬ j.val < k + 1 := by omega
          simp only [hjk, hlt', hnlt, ↓reduceIte, hzero_smul, hzero_add]
  have hfull := hgen r (Nat.le_refl r)
  simp only [j.isLt, ↓reduceIte] at hfull
  exact hfull

private theorem modLinComb_basis_matMul {C V : Type u} [Field C]
    (add : V → V → V) (zero : V) (neg : V → V) (smul : C → V → V)
    (hadd_assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (hadd_comm : ∀ x y, add x y = add y x)
    (hzero_add : ∀ x, add zero x = x)
    (hneg_add : ∀ x, add (neg x) x = zero)
    (hmul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x))
    (hsmul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y))
    (hadd_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x))
    (r : Nat) (c : Fin r → C) (M : Mat C r) (b : Fin r → V) :
    modLinComb add zero smul r c (fun j => modLinComb add zero smul r (fun i => M i j) b) =
    modLinComb add zero smul r (fun i => sumFin r (fun j => M i j * c j)) b := by
  have hzero_smul : ∀ x : V, smul 0 x = zero := fun x =>
    modLinComb_smul_zero_of_add_zero add zero neg hadd_assoc hzero_add hneg_add
      (by rw [← hadd_smul, zero_add])
  have hsmul_zero : ∀ a : C, smul a zero = zero := fun a =>
    modLinComb_smul_zero_of_add_zero add zero neg hadd_assoc hzero_add hneg_add
      (by rw [← hsmul_add, hzero_add])
  have hcomb_zero : modLinComb add zero smul r (fun _ => (0 : C)) b = zero := by
    unfold modLinComb
    have hgen : ∀ n : Nat,
        (Nat.rec zero (fun k acc => if hk : k < r then add acc (smul (0 : C) (b ⟨k, hk⟩)) else acc) n : V) = zero := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        show (if hk : k < r then add _ (smul (0 : C) (b ⟨k, hk⟩)) else _) = zero
        by_cases hk : k < r
        · rw [dif_pos hk, ih, hzero_smul, hzero_add]
        · rw [dif_neg hk, ih]
    exact hgen r
  have hgen : ∀ (n : Nat) (hn : n ≤ r),
      (Nat.rec zero (fun k acc => if hk : k < r then
        add acc (smul (c ⟨k, hk⟩) (modLinComb add zero smul r (fun i => M i ⟨k, hk⟩) b)) else acc) n : V) =
      modLinComb add zero smul r
        (fun i => sumFin n (fun j => M i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩ *
          c ⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩)) b := by
    intro n
    induction n with
    | zero =>
      intro _
      exact hcomb_zero.symm
    | succ k ih =>
      intro hk
      have hlt : k < r := hk
      show (if h : k < r then add _ (smul (c ⟨k, h⟩) (modLinComb add zero smul r (fun i => M i ⟨k, h⟩) b)) else _) =
        modLinComb add zero smul r
          (fun i => sumFin k (fun j => M i ⟨j.val, _⟩ * c ⟨j.val, _⟩) + M i ⟨k, hlt⟩ * c ⟨k, hlt⟩) b
      simp only [hlt, ↓reduceDIte, ih (Nat.le_of_succ_le hk)]
      rw [modLinComb_add add zero smul (· + ·) hadd_assoc hadd_comm hzero_add hadd_smul]
      congr 1
      rw [modLinComb_smul_left add zero smul (· * ·) hsmul_zero hsmul_add hmul_smul]
      exact modLinComb_congr add zero smul r (fun i => mul_comm _ _) (fun _ => rfl)
  simpa [modLinComb] using hgen r (Nat.le_refl r)

/-! ### 3. Elementary Continuity Combinators for `prodTop` -/

private theorem cont_comp {X Y Z : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    [tZ : TopologicalSpace Z] {f : X → Y} {g : Y → Z} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun x => g (f x)) :=
  ⟨fun U hU => hf.1 _ (hg.1 U hU)⟩

private theorem cont_const {X Y : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    (y : Y) : Continuous (fun _ : X => y) :=
  ⟨fun U _ => by
    by_cases hy : y ∈ U
    · have : (fun _ : X => y) ⁻¹' U = Set.univ :=
        Set.ext (fun _ => ⟨fun _ => trivial, fun _ => hy⟩)
      rw [this]; exact tX.isOpen_univ
    · have : (fun _ : X => y) ⁻¹' U = ∅ :=
        Set.ext (fun _ => ⟨fun h => hy h, False.elim⟩)
      rw [this]
      have hempty : (∅ : Set X) = Set.sUnion (∅ : Set (Set X)) :=
        Set.ext (fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => False.elim h⟩)
      rw [hempty]
      exact tX.isOpen_sUnion ∅ (fun _ h => False.elim h)⟩

private theorem cont_id {X : Type u} [TopologicalSpace X] : Continuous (fun x : X => x) :=
  ⟨fun _ h => h⟩

private theorem cont_fst {X Y : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y] :
    Continuous (fun p : X × Y => p.1) :=
  ⟨fun U hU _ hp => ⟨U, Set.univ, hU, tY.isOpen_univ, hp, trivial, fun _ _ ha _ => ha⟩⟩

private theorem cont_snd {X Y : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y] :
    Continuous (fun p : X × Y => p.2) :=
  ⟨fun U hU _ hp => ⟨Set.univ, U, tX.isOpen_univ, hU, trivial, hp, fun _ _ _ hb => hb⟩⟩

private theorem cont_prodMk {X Y Z : Type u} [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    [tZ : TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (f x, g x)) :=
  ⟨fun U hU => by
    have hfam : (fun x : X => (f x, g x)) ⁻¹' U =
        Set.sUnion {W : Set X | tX.IsOpen W ∧ ∀ x, x ∈ W → (f x, g x) ∈ U} := by
      apply Set.ext
      intro x
      constructor
      · intro hx
        rcases hU (f x, g x) hx with ⟨V₁, V₂, hV₁, hV₂, h1, h2, hsub⟩
        exact ⟨f ⁻¹' V₁ ∩ g ⁻¹' V₂,
          ⟨tX.isOpen_inter _ _ (hf.1 V₁ hV₁) (hg.1 V₂ hV₂),
            fun a ⟨ha1, ha2⟩ => hsub _ _ ha1 ha2⟩,
          ⟨h1, h2⟩⟩
      · rintro ⟨W, ⟨_, hsub⟩, hxW⟩
        exact hsub x hxW
    rw [hfam]
    exact tX.isOpen_sUnion _ (fun _ h => h.1)⟩

private theorem cont_add {X C : Type u} [TopologicalSpace X] [Field C] [TopologicalSpace C]
    (hC : IsTopRing C) {f g : X → C} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) :=
  cont_comp hC.continuous_add (cont_prodMk hf hg)

private theorem cont_neg {X C : Type u} [TopologicalSpace X] [Field C] [TopologicalSpace C]
    (hC : IsTopRing C) {f : X → C} (hf : Continuous f) :
    Continuous (fun x => -f x) :=
  cont_comp hC.continuous_neg hf

private theorem cont_mul {X C : Type u} [TopologicalSpace X] [Field C] [TopologicalSpace C]
    (hC : IsTopRing C) {f g : X → C} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) :=
  cont_comp hC.continuous_mul (cont_prodMk hf hg)

private theorem cont_galSmul {X G C : Type u} [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [Field C] [TopologicalSpace C]
    (A : GalField G C) {f : X → G} {g : X → C}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => A.smul (f x) (g x)) :=
  cont_comp A.continuous_smul (cont_prodMk hf hg)

private theorem cont_sumFin {X C : Type u} [TopologicalSpace X] [Field C] [TopologicalSpace C]
    (hC : IsTopRing C) (n : Nat) (f : Fin n → X → C) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x => sumFin n (fun i => f i x)) := by
  induction n with
  | zero => exact cont_const (0 : C)
  | succ n ih =>
    exact cont_add hC (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

/-! ### 4. Helper Morphisms in `GSp G` and `OhatSec` Algebra -/

private theorem gHom_ext {G : Type u} [Group G] [TopologicalSpace G] {S T : GSp G}
    {f g : GHom S T} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

private theorem ohat_ext {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {S : GSp G}
    {φ ψ : OhatSec A S} (h : ∀ s, φ.toFun s = ψ.toFun s) : φ = ψ := by
  cases φ; cases ψ; congr; funext s; exact h s

private def ohatOfTrivCont {G C : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    [Field C] [TopologicalSpace C] (A : GalField G C) (S : GSp G)
    (f : S.carrier → C) (hf : @Continuous S.carrier C S.top _ f) :
    OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S)) where
  toFun p := A.smul p.1 (f p.2)
  continuous_toFun := cont_galSmul A cont_fst (cont_comp hf cont_snd)
  map_act g p := A.mul_smul g p.1 (f p.2)

private def orbMap {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) (s : S.carrier) : GHom (coverGSp G hG) S where
  toFun (x : G) := S.act x s
  continuous_toFun := cont_comp S.continuous_act (cont_prodMk cont_id (cont_const s))
  map_act g x := S.mul_act g x s

private def sliceMap {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) (s : S.carrier) :
    GHom (coverGSp G hG) (prodGSp (coverGSp G hG) (trivGSp G S)) where
  toFun (x : G) := (x, s)
  continuous_toFun := cont_prodMk cont_id (cont_const s)
  map_act _ _ := rfl

private def mulGMap {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G) :
    GHom (prodGSp (coverGSp G hG) (trivGSp G (coverGSp G hG))) (coverGSp G hG) where
  toFun (p : G × G) := p.1 * p.2
  continuous_toFun := hG.continuous_mul
  map_act g p := mul_assoc g p.1 p.2

private def shearIso {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (coverGSp G hG) (trivGSp G S)) (prodGSp (coverGSp G hG) S) where
  toFun (p : G × S.carrier) := (p.1, S.act p.1 p.2)
  continuous_toFun := cont_prodMk cont_fst S.continuous_act
  map_act g p := Prod.ext rfl (S.mul_act g p.1 p.2)

private def shearIsoInv {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (coverGSp G hG) S) (prodGSp (coverGSp G hG) (trivGSp G S)) where
  toFun (p : G × S.carrier) := (p.1, S.act p.1⁻¹ p.2)
  continuous_toFun :=
    cont_prodMk cont_fst (cont_comp S.continuous_act (cont_prodMk (cont_comp hG.continuous_inv cont_fst) cont_snd))
  map_act g (p : G × S.carrier) := by
    apply Prod.ext
    · rfl
    · show S.act (g * p.1)⁻¹ (S.act g p.2) = S.act p.1⁻¹ p.2
      rw [mul_inv_rev, ← S.mul_act, mul_assoc, inv_mul_cancel, mul_one]

private def shearTriple {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (coverGSp G hG) (trivGSp G (prodGSp (coverGSp G hG) S)))
         (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S) where
  toFun (p : G × (G × S.carrier)) := ((p.1, p.1 * p.2.1), S.act p.1 p.2.2)
  continuous_toFun :=
    cont_prodMk
      (cont_prodMk cont_fst (cont_comp hG.continuous_mul (cont_prodMk cont_fst (cont_comp cont_fst cont_snd))))
      (cont_comp S.continuous_act (cont_prodMk cont_fst (cont_comp cont_snd cont_snd)))
  map_act g p := by
    apply Prod.ext
    · exact Prod.ext rfl (mul_assoc g p.1 p.2.1)
    · exact S.mul_act g p.1 p.2.2

private def shearTripleInv {G : Type u} [Group G] [TopologicalSpace G] (hG : IsTopGroup G)
    (S : GSp G) :
    GHom (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S)
         (prodGSp (coverGSp G hG) (trivGSp G (prodGSp (coverGSp G hG) S))) where
  toFun (p : (G × G) × S.carrier) := (p.1.1, (p.1.1⁻¹ * p.1.2, S.act p.1.1⁻¹ p.2))
  continuous_toFun :=
    cont_prodMk
      (cont_comp cont_fst cont_fst)
      (cont_prodMk
        (cont_comp hG.continuous_mul
          (cont_prodMk (cont_comp hG.continuous_inv (cont_comp cont_fst cont_fst)) (cont_comp cont_snd cont_fst)))
        (cont_comp S.continuous_act
          (cont_prodMk (cont_comp hG.continuous_inv (cont_comp cont_fst cont_fst)) cont_snd)))
  map_act g (p : (G × G) × S.carrier) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · show (g * p.1.1)⁻¹ * (g * p.1.2) = p.1.1⁻¹ * p.1.2
        rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]
      · show S.act (g * p.1.1)⁻¹ (S.act g p.2) = S.act p.1.1⁻¹ p.2
        rw [mul_inv_rev, ← S.mul_act, mul_assoc, inv_mul_cancel, mul_one]

/-! ### 5. Part 1: Structure Sheaf Identifications -/

private theorem part1_structure_sheaf {G C : Type u} [Group G] [tG : TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [tC : TopologicalSpace C] (A : GalField G C) :
    (∀ φ : OhatSec A (ptGSp G), ∀ g, A.smul g (φ.toFun PUnit.unit) = φ.toFun PUnit.unit) ∧
    (∀ c : C, (∀ g, A.smul g c = c) →
       ∃! φ : OhatSec A (ptGSp G), φ.toFun PUnit.unit = c) ∧
    (∀ c : C, ohatEvalOne hG (ohatOfScalar hG A c) = c) ∧
    (∀ φ : OhatSec A (coverGSp G hG), ohatOfScalar hG A (ohatEvalOne hG φ) = φ) ∧
    (∀ (g : G) (φ : OhatSec A (coverGSp G hG)),
       ohatEvalOne hG (ohatPull (deckR hG g) φ) = A.smul g (ohatEvalOne hG φ)) ∧
    (∀ f : G → C, @Continuous G C tG tC f →
       ∃! φ : OhatSec A (prodGSp (coverGSp G hG) (coverGSp G hG)),
         ∀ g : G, φ.toFun ((1 : G), g) = f g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ g
    exact (φ.map_act g PUnit.unit).symm
  · intro c hc
    refine ⟨⟨fun _ => c, cont_const c, fun g _ => (hc g).symm⟩, rfl, ?_⟩
    intro ψ hψ
    apply ohat_ext
    intro x; cases x; exact hψ
  · intro c
    exact A.one_smul c
  · intro φ
    apply ohat_ext
    intro (x : G)
    show A.smul x (φ.toFun (1 : G)) = φ.toFun x
    have h := φ.map_act x (1 : G)
    change φ.toFun (x * (1 : G)) = A.smul x (φ.toFun (1 : G)) at h
    rw [mul_one] at h
    exact h.symm
  · intro g φ
    show φ.toFun ((1 : G) * g) = A.smul g (φ.toFun (1 : G))
    have h := φ.map_act g (1 : G)
    change φ.toFun (g * (1 : G)) = A.smul g (φ.toFun (1 : G)) at h
    rw [one_mul, ← h, mul_one]
  · intro f hf
    let φ : OhatSec A (prodGSp (coverGSp G hG) (coverGSp G hG)) :=
      { toFun := fun (p : G × G) => A.smul p.1 (f (p.1⁻¹ * p.2))
        continuous_toFun :=
          cont_galSmul A cont_fst
            (cont_comp hf (cont_comp hG.continuous_mul
              (cont_prodMk (cont_comp hG.continuous_inv cont_fst) cont_snd)))
        map_act := fun g (p : G × G) => by
          show A.smul (g * p.1) (f ((g * p.1)⁻¹ * (g * p.2))) = A.smul g (A.smul p.1 (f (p.1⁻¹ * p.2)))
          rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul, A.mul_smul] }
    refine ⟨φ, fun g => by
      have h1inv : (1 : G)⁻¹ = 1 := by rw [← mul_one (1 : G)⁻¹, inv_mul_cancel]
      show A.smul (1 : G) (f ((1 : G)⁻¹ * g)) = f g
      rw [h1inv, one_mul, A.one_smul], ?_⟩
    intro ψ hψ
    apply ohat_ext
    intro ⟨(x : G), (y : G)⟩
    have h := ψ.map_act x ((1 : G), x⁻¹ * y)
    change ψ.toFun (x * (1 : G), x * (x⁻¹ * y)) = A.smul x (ψ.toFun ((1 : G), x⁻¹ * y)) at h
    rw [mul_one, ← mul_assoc, mul_inv_cancel, one_mul, hψ (x⁻¹ * y)] at h
    exact h

/-! ### 6. Functor `Ψ : ProEtVecBundle → ContSemilinRep` -/

private theorem pull_zero {G C : Type u} [Group G] [TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} (ℰ : ProEtVecBundle hG hC A r)
    {S T : GSp G} (f : GHom S T) : ℰ.pull f ℰ.zero = ℰ.zero :=
  modLinComb_smul_zero_of_add_zero ℰ.add ℰ.zero ℰ.neg ℰ.add_assoc ℰ.zero_add ℰ.neg_add_cancel
    (by rw [← ℰ.pull_add, ℰ.zero_add])

private theorem ohatPull_ohatOfTrivCont_slice {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (A : GalField G C)
    (S : GSp G) (φ : OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S))) (s : S.carrier) :
    ohatPull (sliceMap hG S s) φ = ohatOfScalar hG A (φ.toFun ((1 : G), s)) := by
  apply ohat_ext
  intro (x : G)
  have h := φ.map_act x ((1 : G), s)
  change φ.toFun (x * (1 : G), s) = A.smul x (φ.toFun ((1 : G), s)) at h
  rw [mul_one] at h
  exact h

private abbrev psiObj {G C : Type u} [Group G] [tG : TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [tC : TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} (ℰ : ProEtVecBundle hG hC A r) :
    ContSemilinRep A r where
  carrier := ℰ.sec (coverGSp G hG)
  add := ℰ.add
  zero := ℰ.zero
  neg := ℰ.neg
  smul c x := ℰ.smul (ohatOfScalar hG A c) x
  add_assoc := ℰ.add_assoc
  add_comm := ℰ.add_comm
  zero_add := ℰ.zero_add
  neg_add_cancel := ℰ.neg_add_cancel
  one_smul x := by
    have h1 : ohatOfScalar hG A (1 : C) = ohatOne A (coverGSp G hG) :=
      ohat_ext (fun g => A.map_one g)
    rw [h1, ℰ.one_smul]
  mul_smul a b x := by
    have hm : ohatOfScalar hG A (a * b) = ohatMul hC (ohatOfScalar hG A a) (ohatOfScalar hG A b) :=
      ohat_ext (fun g => A.map_mul g a b)
    rw [hm, ℰ.mul_smul]
  smul_add a x y := ℰ.smul_add (ohatOfScalar hG A a) x y
  add_smul a b x := by
    have ha : ohatOfScalar hG A (a + b) = ohatAdd hC (ohatOfScalar hG A a) (ohatOfScalar hG A b) :=
      ohat_ext (fun g => A.map_add g a b)
    rw [ha, ℰ.add_smul]
  act g x := ℰ.pull (deckR hG g) x
  one_act x := by
    have hid : deckR hG (1 : G) = gHomId (coverGSp G hG) := gHom_ext (fun (g : G) => mul_one g)
    rw [hid, ℰ.pull_id]
  mul_act g h x := by
    have hcomp : deckR hG (g * h) = gHomComp (deckR hG h) (deckR hG g) :=
      gHom_ext (fun (y : G) => (mul_assoc y g h).symm)
    rw [hcomp, ℰ.pull_comp]
  act_add g x y := ℰ.pull_add (deckR hG g) x y
  act_smul g c x := by
    rw [ℰ.pull_smul]
    congr 1
    apply ohat_ext
    intro y
    exact A.mul_smul y g c
  has_cont_basis := by
    rcases ℰ.locally_free with ⟨e, hfree⟩
    -- 1. Show `e` is a `C`-basis of `ℰ.sec (coverGSp G hG)` using `S = ptGSp G`
    let pPt : GHom (prodGSp (coverGSp G hG) (trivGSp G (ptGSp G))) (coverGSp G hG) :=
      fstGSp (coverGSp G hG) (trivGSp G (ptGSp G))
    let sPt : GHom (coverGSp G hG) (prodGSp (coverGSp G hG) (trivGSp G (ptGSp G))) :=
      sliceMap hG (ptGSp G) PUnit.unit
    have hps : gHomComp pPt sPt = gHomId (coverGSp G hG) := gHom_ext (fun _ => rfl)
    have hsp : gHomComp sPt pPt = gHomId (prodGSp (coverGSp G hG) (trivGSp G (ptGSp G))) :=
      gHom_ext (fun ⟨_, u⟩ => by cases u; rfl)
    have hbasis : ∀ v : ℰ.sec (coverGSp G hG),
        ∃! c : Fin r → C,
          v = modLinComb ℰ.add ℰ.zero (fun a x => ℰ.smul (ohatOfScalar hG A a) x) r c e := by
      intro v
      rcases hfree (ptGSp G) (ℰ.pull pPt v) with ⟨coords, hcoords, huniq⟩
      refine ⟨fun i => (coords i).toFun ((1 : G), PUnit.unit), ?_, ?_⟩
      · have hv : v = ℰ.pull sPt (ℰ.pull pPt v) := by rw [← ℰ.pull_comp, hps, ℰ.pull_id]
        rw [hv, hcoords]
        change ℰ.pull sPt (modLinComb ℰ.add ℰ.zero ℰ.smul r coords (fun i => ℰ.pull pPt (e i))) = _
        rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r (ℰ.pull sPt) (ohatPull sPt)
          (pull_zero ℰ sPt) (ℰ.pull_add sPt) (ℰ.pull_smul sPt)]
        exact modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
          (fun i => ohatPull_ohatOfTrivCont_slice hG A (ptGSp G) (coords i) PUnit.unit)
          (fun i => by rw [← ℰ.pull_comp, hps, ℰ.pull_id])
      · intro c' hc'
        let coords' : Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G (ptGSp G))) :=
          fun i => ohatPull pPt (ohatOfScalar hG A (c' i))
        have hEq : ℰ.pull pPt v =
            modLinComb ℰ.add ℰ.zero ℰ.smul r coords' (fun i => ℰ.pull pPt (e i)) := by
          rw [hc']
          exact modLinComb_map ℰ.add ℰ.zero (fun a x => ℰ.smul (ohatOfScalar hG A a) x)
            ℰ.add ℰ.zero ℰ.smul r (ℰ.pull pPt) (fun a => ohatPull pPt (ohatOfScalar hG A a))
            (pull_zero ℰ pPt) (ℰ.pull_add pPt) (fun a x => ℰ.pull_smul pPt (ohatOfScalar hG A a) x) c' e
        have hceq : coords' = coords := huniq coords' hEq
        funext i
        have hi := congrFun hceq i
        have h1 := congrArg (fun φ : OhatSec A _ => φ.toFun ((1 : G), PUnit.unit)) hi
        change A.smul (1 : G) (c' i) = (coords i).toFun ((1 : G), PUnit.unit) at h1
        rw [A.one_smul] at h1
        exact h1
    -- 2. Pull `e j` back along `mulGMap : G × G_triv → G` to extract continuous matrix `M g i j`
    let α : Fin r → Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G (coverGSp G hG))) :=
      fun j => Classical.choose (hfree (coverGSp G hG) (ℰ.pull (mulGMap hG) (e j)))
    have hα : ∀ j, ℰ.pull (mulGMap hG) (e j) =
        modLinComb ℰ.add ℰ.zero ℰ.smul r (α j)
          (fun i => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G (coverGSp G hG))) (e i)) :=
      fun j => (Classical.choose_spec (hfree (coverGSp G hG) (ℰ.pull (mulGMap hG) (e j)))).1
    let M : G → Mat C r := fun g i j => (α j i).toFun ((1 : G), g)
    refine ⟨e, M, hbasis, ?_, ?_⟩
    · intro g j
      let ιg := sliceMap hG (coverGSp G hG) g
      have hmul_comp : gHomComp (mulGMap hG) ιg = deckR hG g := gHom_ext (fun _ => rfl)
      have hfst_comp : gHomComp (fstGSp (coverGSp G hG) (trivGSp G (coverGSp G hG))) ιg =
          gHomId (coverGSp G hG) := gHom_ext (fun _ => rfl)
      have h1 : ℰ.pull (deckR hG g) (e j) = ℰ.pull ιg (ℰ.pull (mulGMap hG) (e j)) := by
        rw [← ℰ.pull_comp, hmul_comp]
      rw [h1, hα j]
      rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r (ℰ.pull ιg) (ohatPull ιg)
        (pull_zero ℰ ιg) (ℰ.pull_add ιg) (ℰ.pull_smul ιg)]
      exact modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
        (fun i => ohatPull_ohatOfTrivCont_slice hG A (coverGSp G hG) (α j i) g)
        (fun i => by rw [← ℰ.pull_comp, hfst_comp, ℰ.pull_id])
    · intro i j
      exact cont_comp (α j i).continuous_toFun (cont_prodMk (cont_const (1 : G)) cont_id)

private def psiMap {G C : Type u} [Group G] [TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} {ℰ ℱ : ProEtVecBundle hG hC A r}
    (f : BundleHom ℰ ℱ) : RepHom (psiObj ℰ) (psiObj ℱ) where
  toFun := f.app (coverGSp G hG)
  map_add := f.map_add (coverGSp G hG)
  map_smul c := f.map_smul (coverGSp G hG) (ohatOfScalar hG A c)
  map_act g := f.naturality (deckR hG g)

/-! ### 7. Functor `Φ : ContSemilinRep → ProEtVecBundle` -/

private noncomputable def repBasis {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) : Fin r → V.carrier :=
  Classical.choose V.has_cont_basis

private noncomputable def repMat {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) : G → Mat C r :=
  Classical.choose (Classical.choose_spec V.has_cont_basis)

private theorem repBasis_spec {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) :
    (∀ v : V.carrier, ∃! c : Fin r → C, v = modLinComb V.add V.zero V.smul r c (repBasis V)) ∧
    (∀ g j, V.act g (repBasis V j) =
      modLinComb V.add V.zero V.smul r (fun i => repMat V g i j) (repBasis V)) ∧
    (∀ i j, Continuous (fun g => repMat V g i j)) :=
  Classical.choose_spec (Classical.choose_spec V.has_cont_basis)

private noncomputable def repCoord {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (v : V.carrier) : Fin r → C :=
  Classical.choose ((repBasis_spec V).1 v)

private theorem repCoord_eq {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (v : V.carrier) :
    v = modLinComb V.add V.zero V.smul r (repCoord V v) (repBasis V) :=
  (Classical.choose_spec ((repBasis_spec V).1 v)).1

private theorem repCoord_uniq {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) {v : V.carrier} {c : Fin r → C}
    (hc : v = modLinComb V.add V.zero V.smul r c (repBasis V)) :
    c = repCoord V v :=
  (Classical.choose_spec ((repBasis_spec V).1 v)).2 c hc

private theorem rep_zero_smul {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (x : V.carrier) : V.smul 0 x = V.zero :=
  modLinComb_smul_zero_of_add_zero V.add V.zero V.neg V.add_assoc V.zero_add V.neg_add_cancel
    (by rw [← V.add_smul, zero_add])

private theorem rep_smul_zero {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (a : C) : V.smul a V.zero = V.zero :=
  modLinComb_smul_zero_of_add_zero V.add V.zero V.neg V.add_assoc V.zero_add V.neg_add_cancel
    (by rw [← V.smul_add, V.zero_add])

private theorem rep_act_zero {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (g : G) : V.act g V.zero = V.zero :=
  modLinComb_smul_zero_of_add_zero V.add V.zero V.neg V.add_assoc V.zero_add V.neg_add_cancel
    (by rw [← V.act_add, V.zero_add])

private theorem repCoord_zero {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (i : Fin r) : repCoord V V.zero i = 0 := by
  have h : (fun _ : Fin r => (0 : C)) = repCoord V V.zero := by
    apply repCoord_uniq V
    unfold modLinComb
    have hgen : ∀ n : Nat,
        (Nat.rec V.zero (fun k acc => if hk : k < r then V.add acc (V.smul (0 : C) (repBasis V ⟨k, hk⟩)) else acc) n : V.carrier) = V.zero := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        show (if hk : k < r then V.add _ (V.smul (0 : C) (repBasis V ⟨k, hk⟩)) else _) = V.zero
        by_cases hk : k < r
        · rw [dif_pos hk, ih, rep_zero_smul, V.zero_add]
        · rw [dif_neg hk, ih]
    exact (hgen r).symm
  exact (congrFun h i).symm

private theorem repCoord_add {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (x y : V.carrier) (i : Fin r) :
    repCoord V (V.add x y) i = repCoord V x i + repCoord V y i := by
  have h : (fun k => repCoord V x k + repCoord V y k) = repCoord V (V.add x y) := by
    apply repCoord_uniq V
    rw [modLinComb_add V.add V.zero V.smul (· + ·) V.add_assoc V.add_comm V.zero_add V.add_smul,
      ← repCoord_eq V x, ← repCoord_eq V y]
  exact (congrFun h i).symm

private theorem repCoord_smul {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (c : C) (x : V.carrier) (i : Fin r) :
    repCoord V (V.smul c x) i = c * repCoord V x i := by
  have h : (fun k => c * repCoord V x k) = repCoord V (V.smul c x) := by
    apply repCoord_uniq V
    rw [← modLinComb_smul_left V.add V.zero V.smul (· * ·)
      (rep_smul_zero V) V.smul_add V.mul_smul,
      ← repCoord_eq V x]
  exact (congrFun h i).symm

private theorem repCoord_neg {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (x : V.carrier) (i : Fin r) :
    repCoord V (V.neg x) i = -repCoord V x i := by
  have h1 : repCoord V x i + repCoord V (V.neg x) i = 0 := by
    rw [← repCoord_add, V.add_comm, V.neg_add_cancel, repCoord_zero]
  have h2 := congrArg (-repCoord V x i + ·) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

private theorem repCoord_basis {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (j i : Fin r) :
    repCoord V (repBasis V j) i = if i = j then 1 else 0 := by
  have h : (fun k => if k = j then (1 : C) else 0) = repCoord V (repBasis V j) := by
    apply repCoord_uniq V
    exact (modLinComb_ite_one V.add V.zero V.smul 0 1 V.add_comm V.zero_add V.one_smul
      (rep_zero_smul V) r j (repBasis V)).symm
  exact (congrFun h i).symm

private theorem repCoord_act {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (g : G) (x : V.carrier) (i : Fin r) :
    repCoord V (V.act g x) i = sumFin r (fun j => repMat V g i j * A.smul g (repCoord V x j)) := by
  have h : (fun k => sumFin r (fun j => repMat V g k j * A.smul g (repCoord V x j))) =
      repCoord V (V.act g x) := by
    apply repCoord_uniq V
    calc V.act g x
        = V.act g (modLinComb V.add V.zero V.smul r (repCoord V x) (repBasis V)) :=
            congrArg (V.act g) (repCoord_eq V x)
      _ = modLinComb V.add V.zero V.smul r (fun j => A.smul g (repCoord V x j)) (fun j => V.act g (repBasis V j)) :=
            modLinComb_map V.add V.zero V.smul V.add V.zero V.smul r (V.act g) (A.smul g)
              (rep_act_zero V g) (V.act_add g) (V.act_smul g) (repCoord V x) (repBasis V)
      _ = modLinComb V.add V.zero V.smul r (fun j => A.smul g (repCoord V x j))
            (fun j => modLinComb V.add V.zero V.smul r (fun i => repMat V g i j) (repBasis V)) :=
            modLinComb_congr V.add V.zero V.smul r (fun _ => rfl) (fun j => (repBasis_spec V).2.1 g j)
      _ = modLinComb V.add V.zero V.smul r (fun k => sumFin r (fun j => repMat V g k j * A.smul g (repCoord V x j))) (repBasis V) :=
            modLinComb_basis_matMul V.add V.zero V.neg V.smul
              V.add_assoc V.add_comm V.zero_add V.neg_add_cancel V.mul_smul V.smul_add V.add_smul
              r (fun j => A.smul g (repCoord V x j)) (repMat V g) (repBasis V)
  exact (congrFun h i).symm

/-- Sections of `Φ(V)` over a `G`-space `S`: continuous `G`-equivariant maps `S → V`. -/
private structure RepSec {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (S : GSp G) where
  toFun : S.carrier → V.carrier
  continuous_coords : ∀ i : Fin r, Continuous (fun s => repCoord V (toFun s) i)
  map_act : ∀ g s, toFun (S.act g s) = V.act g (toFun s)

private theorem repSec_ext {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    {V : ContSemilinRep A r} {S : GSp G} {σ τ : RepSec V S}
    (h : ∀ s, σ.toFun s = τ.toFun s) : σ = τ := by
  cases σ; cases τ; congr; funext s; exact h s

private noncomputable def repSecAdd {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (hC : IsTopRing C) {A : GalField G C} {r : Nat}
    {V : ContSemilinRep A r} {S : GSp G} (σ τ : RepSec V S) : RepSec V S where
  toFun s := V.add (σ.toFun s) (τ.toFun s)
  continuous_coords i := by
    have h : (fun s => repCoord V (V.add (σ.toFun s) (τ.toFun s)) i) =
        (fun s => repCoord V (σ.toFun s) i + repCoord V (τ.toFun s) i) :=
      funext (fun s => repCoord_add V _ _ i)
    rw [h]; exact cont_add hC (σ.continuous_coords i) (τ.continuous_coords i)
  map_act g s := by rw [σ.map_act, τ.map_act, V.act_add]

private noncomputable def repSecZero {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (V : ContSemilinRep A r) (S : GSp G) : RepSec V S where
  toFun _ := V.zero
  continuous_coords i := by
    have h : (fun _ : S.carrier => repCoord V V.zero i) = (fun _ : S.carrier => (0 : C)) :=
      funext (fun _ => repCoord_zero V i)
    rw [h]; exact cont_const (0 : C)
  map_act g _ := (rep_act_zero V g).symm

private noncomputable def repSecSmul {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (hC : IsTopRing C) {A : GalField G C} {r : Nat}
    {V : ContSemilinRep A r} {S : GSp G} (φ : OhatSec A S) (σ : RepSec V S) : RepSec V S where
  toFun s := V.smul (φ.toFun s) (σ.toFun s)
  continuous_coords i := by
    have h : (fun s => repCoord V (V.smul (φ.toFun s) (σ.toFun s)) i) =
        (fun s => φ.toFun s * repCoord V (σ.toFun s) i) :=
      funext (fun s => repCoord_smul V _ _ i)
    rw [h]; exact cont_mul hC φ.continuous_toFun (σ.continuous_coords i)
  map_act g s := by rw [φ.map_act, σ.map_act, V.act_smul]

private def repSecPull {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    {V : ContSemilinRep A r} {S T : GSp G} (f : GHom S T) (σ : RepSec V T) : RepSec V S where
  toFun s := σ.toFun (f.toFun s)
  continuous_coords i := cont_comp (σ.continuous_coords i) f.continuous_toFun
  map_act g s := by rw [f.map_act, σ.map_act]

private noncomputable abbrev phiObj {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (V : ContSemilinRep A r) :
    ProEtVecBundle hG hC A r where
  sec := RepSec V
  add := repSecAdd hC
  zero {S} := repSecZero V S
  neg σ :=
    { toFun := fun s => V.neg (σ.toFun s)
      continuous_coords := fun i => by
        have h : (fun s => repCoord V (V.neg (σ.toFun s)) i) =
            (fun s => -repCoord V (σ.toFun s) i) :=
          funext (fun s => repCoord_neg V _ i)
        rw [h]; exact cont_neg hC (σ.continuous_coords i)
      map_act := fun g s => by
        have h1 : V.add (V.act g (V.neg (σ.toFun s))) (V.act g (σ.toFun s)) = V.zero := by
          rw [← V.act_add, V.neg_add_cancel, rep_act_zero]
        have h2 := congrArg (V.add (V.neg (V.act g (σ.toFun s)))) h1
        rw [V.add_comm (V.act g (V.neg _)), ← V.add_assoc, V.neg_add_cancel, V.zero_add,
          modLinComb_add_zero V.add V.zero V.add_comm V.zero_add] at h2
        rw [σ.map_act]; exact h2.symm }
  smul := repSecSmul hC
  add_assoc _ _ _ := repSec_ext (fun _ => V.add_assoc _ _ _)
  add_comm _ _ := repSec_ext (fun _ => V.add_comm _ _)
  zero_add _ := repSec_ext (fun _ => V.zero_add _)
  neg_add_cancel _ := repSec_ext (fun _ => V.neg_add_cancel _)
  one_smul _ := repSec_ext (fun _ => V.one_smul _)
  mul_smul _ _ _ := repSec_ext (fun _ => V.mul_smul _ _ _)
  smul_add _ _ _ := repSec_ext (fun _ => V.smul_add _ _ _)
  add_smul _ _ _ := repSec_ext (fun _ => V.add_smul _ _ _)
  pull := repSecPull
  pull_id _ := repSec_ext (fun _ => rfl)
  pull_comp _ _ _ := repSec_ext (fun _ => rfl)
  pull_add _ _ _ := repSec_ext (fun _ => rfl)
  pull_smul _ _ _ := repSec_ext (fun _ => rfl)
  sheaf_inj S σ τ h := repSec_ext (fun s => congrArg (fun u : RepSec V (prodGSp (coverGSp G hG) S) => u.toFun ((1 : G), s)) h)
  sheaf_glue S τ hglue := by
    have hconst : ∀ (x y : G) (s : S.carrier), τ.toFun (x, s) = τ.toFun (y, s) :=
      fun x y s => congrArg (fun u : RepSec V (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S) => u.toFun ((x, y), s)) hglue
    let σ : RepSec V S :=
      { toFun := fun s => τ.toFun ((1 : G), s)
        continuous_coords := fun i =>
          cont_comp (τ.continuous_coords i) (cont_prodMk (cont_const (1 : G)) cont_id)
        map_act := fun g s => by
          have h1 := hconst (1 : G) g (S.act g s)
          have h2 := τ.map_act g ((1 : G), s)
          change τ.toFun (g * (1 : G), S.act g s) = V.act g (τ.toFun ((1 : G), s)) at h2
          rw [mul_one] at h2
          exact h1.trans h2 }
    exact ⟨σ, repSec_ext (fun ⟨x, s⟩ => hconst (1 : G) x s)⟩
  locally_free := by
    let eV : Fin r → RepSec V (coverGSp G hG) := fun j =>
      { toFun := fun (x : G) => V.act x (repBasis V j)
        continuous_coords := fun i => by
          have h : (fun x : G => repCoord V (V.act x (repBasis V j)) i) =
              (fun x : G => repMat V x i j) := by
            funext x
            rw [repCoord_act]
            rw [sumFin_congr r (g := fun k => if k = j then repMat V x i k else 0) (fun k => by
              rw [repCoord_basis]
              by_cases hk : k = j
              · simp only [hk, ↓reduceIte, A.map_one, mul_one]
              · simp only [hk, ↓reduceIte, A.map_zero, mul_zero])]
            exact sumFin_ite_eq r j (fun k => repMat V x i k)
          change Continuous (fun x : G => repCoord V (V.act x (repBasis V j)) i)
          rw [h]
          exact (repBasis_spec V).2.2 i j
        map_act := fun g (x : G) => V.mul_act g x (repBasis V j) }
    refine ⟨eV, fun S τ => ?_⟩
    let coords : Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S)) := fun i =>
      ohatOfTrivCont hG A S (fun s => repCoord V (τ.toFun ((1 : G), s)) i)
        (cont_comp (τ.continuous_coords i) (cont_prodMk (cont_const (1 : G)) cont_id))
    have heval : ∀ (cs : Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S)))
        (p : (prodGSp (coverGSp G hG) (trivGSp G S)).carrier),
        (modLinComb (repSecAdd hC) (repSecZero V _) (repSecSmul hC) r cs
          (fun i => repSecPull (fstGSp (coverGSp G hG) (trivGSp G S)) (eV i))).toFun p =
        modLinComb V.add V.zero V.smul r (fun i => (cs i).toFun p) (fun i => (eV i).toFun p.1) :=
      fun cs p =>
        modLinComb_map (repSecAdd hC) (repSecZero V _) (repSecSmul hC) V.add V.zero V.smul r
          (fun u => u.toFun p) (fun φ => φ.toFun p) rfl (fun _ _ => rfl) (fun _ _ => rfl)
          cs (fun i => repSecPull (fstGSp (coverGSp G hG) (trivGSp G S)) (eV i))
    refine ⟨coords, ?_, ?_⟩
    · apply repSec_ext
      intro ⟨(x : G), (s : S.carrier)⟩
      refine Eq.trans ?_ (heval coords (x, s)).symm
      have hτ : τ.toFun (x, s) = V.act x (τ.toFun ((1 : G), s)) := by
        have h := τ.map_act x ((1 : G), s)
        change τ.toFun (x * (1 : G), s) = V.act x (τ.toFun ((1 : G), s)) at h
        rw [mul_one] at h; exact h
      rw [hτ]
      calc V.act x (τ.toFun ((1 : G), s))
          = V.act x (modLinComb V.add V.zero V.smul r (repCoord V (τ.toFun ((1 : G), s))) (repBasis V)) :=
              congrArg (V.act x) (repCoord_eq V (τ.toFun ((1 : G), s)))
        _ = modLinComb V.add V.zero V.smul r (fun i => (coords i).toFun (x, s)) (fun i => (eV i).toFun x) :=
              modLinComb_map V.add V.zero V.smul V.add V.zero V.smul r (V.act x) (A.smul x)
                (rep_act_zero V x) (V.act_add x) (V.act_smul x)
                (repCoord V (τ.toFun ((1 : G), s))) (repBasis V)
    · intro coords' hcoords'
      funext i
      apply ohat_ext
      intro ⟨(x : G), s⟩
      have h1 : τ.toFun ((1 : G), s) =
          modLinComb V.add V.zero V.smul r (fun k => (coords' k).toFun ((1 : G), s)) (fun k => (eV k).toFun (1 : G)) :=
        (congrArg (fun u : RepSec V (prodGSp (coverGSp G hG) (trivGSp G S)) => u.toFun ((1 : G), s)) hcoords').trans
          (heval coords' ((1 : G), s))
      have h1' : τ.toFun ((1 : G), s) =
          modLinComb V.add V.zero V.smul r (fun k => (coords' k).toFun ((1 : G), s)) (repBasis V) := by
        rw [h1]
        exact modLinComb_congr V.add V.zero V.smul r (fun _ => rfl) (fun k => V.one_act (repBasis V k))
      have huniq := congrFun (repCoord_uniq V h1') i
      have hact := (coords' i).map_act x ((1 : G), s)
      change (coords' i).toFun (x * (1 : G), s) = A.smul x ((coords' i).toFun ((1 : G), s)) at hact
      rw [mul_one, huniq] at hact
      exact hact

private noncomputable def phiMap {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) {V W : ContSemilinRep A r}
    (f : RepHom V W) : BundleHom (phiObj hG hC A r V) (phiObj hG hC A r W) where
  app S σ :=
    { toFun := fun s => f.toFun (σ.toFun s)
      continuous_coords := fun i => by
        have hlin : ∀ s : S.carrier,
            repCoord W (f.toFun (σ.toFun s)) i =
            sumFin r (fun j => repCoord W (f.toFun (repBasis V j)) i * repCoord V (σ.toFun s) j) := by
          intro s
          have hf0 : f.toFun V.zero = W.zero :=
            modLinComb_smul_zero_of_add_zero W.add W.zero W.neg W.add_assoc W.zero_add W.neg_add_cancel
              (by rw [← f.map_add, V.zero_add])
          have hf_eq : f.toFun (σ.toFun s) =
              modLinComb W.add W.zero W.smul r (repCoord V (σ.toFun s)) (fun j => f.toFun (repBasis V j)) :=
            (congrArg f.toFun (repCoord_eq V (σ.toFun s))).trans
              (modLinComb_map V.add V.zero V.smul W.add W.zero W.smul r f.toFun id
                hf0 f.map_add f.map_smul (repCoord V (σ.toFun s)) (repBasis V))
          have hmat : f.toFun (σ.toFun s) =
              modLinComb W.add W.zero W.smul r
                (fun k => sumFin r (fun j => repCoord W (f.toFun (repBasis V j)) k * repCoord V (σ.toFun s) j))
                (repBasis W) := by
            rw [hf_eq]
            rw [modLinComb_congr W.add W.zero W.smul r (fun _ => rfl) (fun j => repCoord_eq W (f.toFun (repBasis V j)))]
            exact modLinComb_basis_matMul W.add W.zero W.neg W.smul
              W.add_assoc W.add_comm W.zero_add W.neg_add_cancel W.mul_smul W.smul_add W.add_smul
              r (repCoord V (σ.toFun s)) (fun k j => repCoord W (f.toFun (repBasis V j)) k) (repBasis W)
          exact (congrFun (repCoord_uniq W hmat) i).symm
        have hfun : (fun s => repCoord W (f.toFun (σ.toFun s)) i) =
            (fun s => sumFin r (fun j => repCoord W (f.toFun (repBasis V j)) i * repCoord V (σ.toFun s) j)) :=
          funext hlin
        rw [hfun]
        exact cont_sumFin hC r _ (fun j => cont_mul hC (cont_const _) (σ.continuous_coords j))
      map_act := fun g s => by rw [σ.map_act, f.map_act] }
  map_add _ _ _ := repSec_ext (fun _ => f.map_add _ _)
  map_smul _ _ _ := repSec_ext (fun _ => f.map_smul _ _)
  naturality _ _ := repSec_ext (fun _ => rfl)

/-! ### 8. Natural Isomorphisms `ε : Ψ ∘ Φ ≅ Id` and `η : Id ≅ Φ ∘ Ψ` -/

private noncomputable def counitEps {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (V : ContSemilinRep A r) :
    RepHom (psiObj (phiObj hG hC A r V)) V where
  toFun σ := σ.toFun (1 : G)
  map_add _ _ := rfl
  map_smul c σ := by
    show V.smul (A.smul (1 : G) c) (σ.toFun (1 : G)) = V.smul c (σ.toFun (1 : G))
    rw [A.one_smul]
  map_act g σ := by
    show σ.toFun ((1 : G) * g) = V.act g (σ.toFun (1 : G))
    have h := σ.map_act g (1 : G)
    change σ.toFun (g * (1 : G)) = V.act g (σ.toFun (1 : G)) at h
    rw [one_mul, ← h, mul_one]

private theorem counitEps_isIso {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (V : ContSemilinRep A r) :
    IsRepIso (counitEps hG hC A r V) := by
  let inv : RepHom V (psiObj (phiObj hG hC A r V)) :=
    { toFun := fun v =>
        { toFun := fun (x : G) => V.act x v
          continuous_coords := fun i => by
            have h : (fun x : G => repCoord V (V.act x v) i) =
                (fun x : G => sumFin r (fun j => repMat V x i j * A.smul x (repCoord V v j))) :=
              funext (fun x => repCoord_act V x v i)
            change Continuous (fun x : G => repCoord V (V.act x v) i)
            rw [h]
            exact cont_sumFin hC r _ (fun j =>
              cont_mul hC ((repBasis_spec V).2.2 i j) (cont_galSmul A cont_id (cont_const _)))
          map_act := fun g (x : G) => V.mul_act g x v }
      map_add := fun x y => repSec_ext (fun g => V.act_add g x y)
      map_smul := fun c x => repSec_ext (fun g => V.act_smul g c x)
      map_act := fun g x => repSec_ext (fun y => (V.mul_act y g x).symm) }
  refine ⟨inv, ?_, ?_⟩
  · intro σ
    apply repSec_ext
    intro (x : G)
    have h := σ.map_act x (1 : G)
    change σ.toFun (x * (1 : G)) = V.act x (σ.toFun (1 : G)) at h
    rw [mul_one] at h; exact h.symm
  · intro v
    exact V.one_act v

private noncomputable def unitEta {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (ℰ : ProEtVecBundle hG hC A r) :
    BundleHom ℰ (phiObj hG hC A r (psiObj ℰ)) where
  app S σ :=
    { toFun := fun s => ℰ.pull (orbMap hG S s) σ
      continuous_coords := fun i => by
        -- Pull `σ` back along `coverProj S ∘ shearIso S : G × S_triv → S` and expand in `e`
        rcases ℰ.locally_free with ⟨e, hfree⟩
        let actMap : GHom (prodGSp (coverGSp G hG) (trivGSp G S)) S :=
          gHomComp (coverProj hG S) (shearIso hG S)
        rcases hfree S (ℰ.pull actMap σ) with ⟨cs, hcs, _⟩
        -- For every `s`, `ℰ.pull (orbMap hG S s) σ = ∑_k (cs k)(1, s) • e k`
        have horb_eq : ∀ s : S.carrier,
            ℰ.pull (orbMap hG S s) σ =
            modLinComb (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r
              (fun k => (cs k).toFun ((1 : G), s)) e := by
          intro s
          have hcomp : gHomComp actMap (sliceMap hG S s) = orbMap hG S s :=
            gHom_ext (fun _ => rfl)
          have hfst : gHomComp (fstGSp (coverGSp G hG) (trivGSp G S)) (sliceMap hG S s) =
              gHomId (coverGSp G hG) := gHom_ext (fun _ => rfl)
          rw [← hcomp, ℰ.pull_comp, hcs]
          change ℰ.pull (sliceMap hG S s)
            (modLinComb ℰ.add ℰ.zero ℰ.smul r cs
              (fun k => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e k))) = _
          rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r
            (ℰ.pull (sliceMap hG S s)) (ohatPull (sliceMap hG S s))
            (pull_zero ℰ _) (ℰ.pull_add _) (ℰ.pull_smul _)]
          exact modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
            (fun k => ohatPull_ohatOfTrivCont_slice hG A S (cs k) s)
            (fun k => by rw [← ℰ.pull_comp, hfst, ℰ.pull_id])
        -- Express `e k` in `repBasis (psiObj ℰ)` to get `repCoord (psiObj ℰ) (ℰ.pull (orbMap s) σ) i`
        have hlin : ∀ s : S.carrier,
            repCoord (psiObj ℰ) (ℰ.pull (orbMap hG S s) σ) i =
            sumFin r (fun k => repCoord (psiObj ℰ) (e k) i * (cs k).toFun ((1 : G), s)) := by
          intro s
          have h1 : ℰ.pull (orbMap hG S s) σ =
              modLinComb (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r
                (fun j => sumFin r (fun k => repCoord (psiObj ℰ) (e k) j * (cs k).toFun ((1 : G), s)))
                (repBasis (psiObj ℰ)) := by
            rw [horb_eq s]
            rw [modLinComb_congr (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r
              (fun _ => rfl) (fun k => repCoord_eq (psiObj ℰ) (e k))]
            exact modLinComb_basis_matMul (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).neg (psiObj ℰ).smul
              (psiObj ℰ).add_assoc (psiObj ℰ).add_comm (psiObj ℰ).zero_add (psiObj ℰ).neg_add_cancel
              (psiObj ℰ).mul_smul (psiObj ℰ).smul_add (psiObj ℰ).add_smul
              r (fun k => (cs k).toFun ((1 : G), s)) (fun j k => repCoord (psiObj ℰ) (e k) j)
              (repBasis (psiObj ℰ))
          exact (congrFun (repCoord_uniq (psiObj ℰ) h1) i).symm
        have hfun : (fun s => repCoord (psiObj ℰ) (ℰ.pull (orbMap hG S s) σ) i) =
            (fun s => sumFin r (fun k => repCoord (psiObj ℰ) (e k) i * (cs k).toFun ((1 : G), s))) :=
          funext hlin
        rw [hfun]
        exact cont_sumFin hC r _ (fun k =>
          cont_mul hC (cont_const _)
            (cont_comp (cs k).continuous_toFun (cont_prodMk (cont_const (1 : G)) cont_id)))
      map_act := fun g s => by
        have hcomp : orbMap hG S (S.act g s) = gHomComp (orbMap hG S s) (deckR hG g) :=
          gHom_ext (fun (x : G) => (S.mul_act x g s).symm)
        rw [hcomp, ℰ.pull_comp] }
  map_add S x y := repSec_ext (fun s => ℰ.pull_add (orbMap hG S s) x y)
  map_smul S φ x := repSec_ext (fun s => by
    show ℰ.pull (orbMap hG S s) (ℰ.smul φ x) = ℰ.smul (ohatOfScalar hG A (φ.toFun s)) (ℰ.pull (orbMap hG S s) x)
    rw [ℰ.pull_smul]
    congr 1
    apply ohat_ext
    intro (g : G)
    exact φ.map_act g s)
  naturality f x := repSec_ext (fun s => by
    show ℰ.pull (orbMap hG _ s) (ℰ.pull f x) = ℰ.pull (orbMap hG _ (f.toFun s)) x
    have hcomp : gHomComp f (orbMap hG _ s) = orbMap hG _ (f.toFun s) :=
      gHom_ext (fun (g : G) => f.map_act g s)
    rw [← ℰ.pull_comp, hcomp])

/-- Equality criterion in `ℰ(G × S_triv)`: two sections agree iff their pullbacks along
    all slices `sliceMap hG S s : G → G × S_triv` agree in `ℰ(G)`. -/
private theorem sec_triv_eq_of_slices {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (ℰ : ProEtVecBundle hG hC A r)
    (S : GSp G) {τ₁ τ₂ : ℰ.sec (prodGSp (coverGSp G hG) (trivGSp G S))}
    (h : ∀ s : S.carrier, ℰ.pull (sliceMap hG S s) τ₁ = ℰ.pull (sliceMap hG S s) τ₂) :
    τ₁ = τ₂ := by
  rcases ℰ.locally_free with ⟨e, hfree⟩
  rcases hfree S τ₁ with ⟨c₁, hc₁, _⟩
  rcases hfree S τ₂ with ⟨c₂, hc₂, _⟩
  have hceq : c₁ = c₂ := by
    funext i
    apply ohat_ext
    intro ⟨(x : G), s⟩
    have hs := h s
    rw [hc₁, hc₂] at hs
    have hfst : gHomComp (fstGSp (coverGSp G hG) (trivGSp G S)) (sliceMap hG S s) =
        gHomId (coverGSp G hG) := gHom_ext (fun _ => rfl)
    have hL : ℰ.pull (sliceMap hG S s)
        (modLinComb ℰ.add ℰ.zero ℰ.smul r c₁ (fun k => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e k))) =
        modLinComb (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r
          (fun k => (c₁ k).toFun ((1 : G), s)) e := by
      rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r
        (ℰ.pull (sliceMap hG S s)) (ohatPull (sliceMap hG S s))
        (pull_zero ℰ _) (ℰ.pull_add _) (ℰ.pull_smul _)]
      exact modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
        (fun k => ohatPull_ohatOfTrivCont_slice hG A S (c₁ k) s)
        (fun k => by rw [← ℰ.pull_comp, hfst, ℰ.pull_id])
    have hR : ℰ.pull (sliceMap hG S s)
        (modLinComb ℰ.add ℰ.zero ℰ.smul r c₂ (fun k => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e k))) =
        modLinComb (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r
          (fun k => (c₂ k).toFun ((1 : G), s)) e := by
      rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r
        (ℰ.pull (sliceMap hG S s)) (ohatPull (sliceMap hG S s))
        (pull_zero ℰ _) (ℰ.pull_add _) (ℰ.pull_smul _)]
      exact modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
        (fun k => ohatPull_ohatOfTrivCont_slice hG A S (c₂ k) s)
        (fun k => by rw [← ℰ.pull_comp, hfst, ℰ.pull_id])
    change ℰ.pull (sliceMap hG S s)
      (modLinComb ℰ.add ℰ.zero ℰ.smul r c₁ (fun k => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e k))) =
      ℰ.pull (sliceMap hG S s)
      (modLinComb ℰ.add ℰ.zero ℰ.smul r c₂ (fun k => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (e k))) at hs
    rw [hL, hR] at hs
    -- Pull `hs` back to `G × pt_triv` where `e` is uniquely a basis
    let pPt := fstGSp (coverGSp G hG) (trivGSp G (ptGSp G))
    have hpt := congrArg (ℰ.pull pPt) hs
    have hmap : ∀ c : Fin r → C,
        ℰ.pull pPt (modLinComb (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul r c e) =
        modLinComb ℰ.add ℰ.zero ℰ.smul r (fun k => ohatPull pPt (ohatOfScalar hG A (c k)))
          (fun k => ℰ.pull pPt (e k)) := fun c =>
      modLinComb_map (psiObj ℰ).add (psiObj ℰ).zero (psiObj ℰ).smul ℰ.add ℰ.zero ℰ.smul r
        (ℰ.pull pPt) (fun a => ohatPull pPt (ohatOfScalar hG A a))
        (pull_zero ℰ pPt) (ℰ.pull_add pPt) (fun a u => ℰ.pull_smul pPt (ohatOfScalar hG A a) u) c e
    rw [hmap, hmap] at hpt
    rcases hfree (ptGSp G) (modLinComb ℰ.add ℰ.zero ℰ.smul r
      (fun k => ohatPull pPt (ohatOfScalar hG A ((c₂ k).toFun ((1 : G), s))))
      (fun k => ℰ.pull pPt (e k))) with ⟨d, _, hd_uniq⟩
    have hd1 := hd_uniq (fun k => ohatPull pPt (ohatOfScalar hG A ((c₁ k).toFun ((1 : G), s)))) hpt.symm
    have hd2 := hd_uniq (fun k => ohatPull pPt (ohatOfScalar hG A ((c₂ k).toFun ((1 : G), s)))) rfl
    have heq_ohat := congrFun (hd1.trans hd2.symm) i
    have h1 := congrArg (fun φ : OhatSec A _ => φ.toFun ((1 : G), PUnit.unit)) heq_ohat
    change A.smul (1 : G) ((c₁ i).toFun ((1 : G), s)) = A.smul (1 : G) ((c₂ i).toFun ((1 : G), s)) at h1
    rw [A.one_smul, A.one_smul] at h1
    have hm1 := (c₁ i).map_act x ((1 : G), s)
    have hm2 := (c₂ i).map_act x ((1 : G), s)
    change (c₁ i).toFun (x * (1 : G), s) = A.smul x ((c₁ i).toFun ((1 : G), s)) at hm1
    change (c₂ i).toFun (x * (1 : G), s) = A.smul x ((c₂ i).toFun ((1 : G), s)) at hm2
    rw [mul_one] at hm1 hm2
    rw [hm1, hm2, h1]
  rw [hc₁, hc₂, hceq]

private theorem unitEta_isIso {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) (ℰ : ProEtVecBundle hG hC A r) :
    IsBundleIso (unitEta hG hC A r ℰ) := by
  have hbij : ∀ (S : GSp G) (f : RepSec (psiObj ℰ) S),
      ∃! σ : ℰ.sec S, (unitEta hG hC A r ℰ).app S σ = f := by
    intro S f
    -- 1. Build `τ₀ ∈ ℰ(G × S_triv)` whose slice at `s` is `f.toFun s`
    let b := repBasis (psiObj ℰ)
    let cs : Fin r → OhatSec A (prodGSp (coverGSp G hG) (trivGSp G S)) := fun i =>
      ohatOfTrivCont hG A S (fun s => repCoord (psiObj ℰ) (f.toFun s) i) (f.continuous_coords i)
    let τ₀ : ℰ.sec (prodGSp (coverGSp G hG) (trivGSp G S)) :=
      modLinComb ℰ.add ℰ.zero ℰ.smul r cs
        (fun i => ℰ.pull (fstGSp (coverGSp G hG) (trivGSp G S)) (b i))
    have hτ₀_slice : ∀ s : S.carrier, ℰ.pull (sliceMap hG S s) τ₀ = f.toFun s := by
      intro s
      have hfst : gHomComp (fstGSp (coverGSp G hG) (trivGSp G S)) (sliceMap hG S s) =
          gHomId (coverGSp G hG) := gHom_ext (fun _ => rfl)
      dsimp only [τ₀]
      rw [modLinComb_map ℰ.add ℰ.zero ℰ.smul ℰ.add ℰ.zero ℰ.smul r
        (ℰ.pull (sliceMap hG S s)) (ohatPull (sliceMap hG S s))
        (pull_zero ℰ _) (ℰ.pull_add _) (ℰ.pull_smul _)]
      rw [modLinComb_congr ℰ.add ℰ.zero ℰ.smul r
        (c₂ := fun i => ohatOfScalar hG A (repCoord (psiObj ℰ) (f.toFun s) i))
        (v₂ := b)
        (fun i => (ohatPull_ohatOfTrivCont_slice hG A S (cs i) s).trans (by
          change ohatOfScalar hG A (A.smul (1 : G) (repCoord (psiObj ℰ) (f.toFun s) i)) = _
          rw [A.one_smul]))
        (fun i => by rw [← ℰ.pull_comp, hfst, ℰ.pull_id])]
      exact (repCoord_eq (psiObj ℰ) (f.toFun s)).symm
    -- 2. Transport `τ₀` along `shearIsoInv hG S : G × S → G × S_triv`
    let τ : ℰ.sec (prodGSp (coverGSp G hG) S) := ℰ.pull (shearIsoInv hG S) τ₀
    -- 3. Verify the descent gluing condition `pull (coverProj1 S) τ = pull (coverProj2 S) τ`
    have hglue : ℰ.pull (coverProj1 hG S) τ = ℰ.pull (coverProj2 hG S) τ := by
      have htri_inv : gHomComp (shearTriple hG S) (shearTripleInv hG S) =
          gHomId (prodGSp (prodGSp (coverGSp G hG) (coverGSp G hG)) S) :=
        gHom_ext (fun ⟨⟨(x : G), (y : G)⟩, s⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · show x * (x⁻¹ * y) = y; rw [← mul_assoc, mul_inv_cancel, one_mul]
          · show S.act x (S.act x⁻¹ s) = s; rw [← S.mul_act, mul_inv_cancel, S.one_act])
      have hpull_eq : ℰ.pull (shearTriple hG S) (ℰ.pull (coverProj1 hG S) τ) =
          ℰ.pull (shearTriple hG S) (ℰ.pull (coverProj2 hG S) τ) := by
        apply sec_triv_eq_of_slices hG hC A r ℰ (prodGSp (coverGSp G hG) S)
        intro ⟨(g : G), s⟩
        have hcomp1 : gHomComp (shearIsoInv hG S)
            (gHomComp (coverProj1 hG S) (gHomComp (shearTriple hG S)
              (sliceMap hG (prodGSp (coverGSp G hG) S) (g, s)))) = sliceMap hG S s :=
          gHom_ext (fun (x : G) => Prod.ext rfl (by
            show S.act x⁻¹ (S.act x s) = s; rw [← S.mul_act, inv_mul_cancel, S.one_act]))
        have hcomp2 : gHomComp (shearIsoInv hG S)
            (gHomComp (coverProj2 hG S) (gHomComp (shearTriple hG S)
              (sliceMap hG (prodGSp (coverGSp G hG) S) (g, s)))) =
            gHomComp (sliceMap hG S (S.act g⁻¹ s)) (deckR hG g) :=
          gHom_ext (fun (x : G) => Prod.ext rfl (by
            show S.act (x * g)⁻¹ (S.act x s) = S.act g⁻¹ s
            rw [mul_inv_rev, ← S.mul_act, mul_assoc, inv_mul_cancel, mul_one]))
        dsimp only [τ]
        rw [← ℰ.pull_comp, ← ℰ.pull_comp, ← ℰ.pull_comp, hcomp1,
            ← ℰ.pull_comp, ← ℰ.pull_comp, ← ℰ.pull_comp, hcomp2,
            ℰ.pull_comp, hτ₀_slice s, hτ₀_slice (S.act g⁻¹ s)]
        have hf_eq := f.map_act g (S.act g⁻¹ s)
        rw [← S.mul_act, mul_inv_cancel, S.one_act] at hf_eq
        exact hf_eq
      have hL : ℰ.pull (coverProj1 hG S) τ =
          ℰ.pull (shearTripleInv hG S) (ℰ.pull (shearTriple hG S) (ℰ.pull (coverProj1 hG S) τ)) := by
        rw [← ℰ.pull_comp (shearTriple hG S) (shearTripleInv hG S), htri_inv, ℰ.pull_id]
      have hR : ℰ.pull (coverProj2 hG S) τ =
          ℰ.pull (shearTripleInv hG S) (ℰ.pull (shearTriple hG S) (ℰ.pull (coverProj2 hG S) τ)) := by
        rw [← ℰ.pull_comp (shearTriple hG S) (shearTripleInv hG S), htri_inv, ℰ.pull_id]
      rw [hL, hR, hpull_eq]
    -- 4. Descend `τ` via `ℰ.sheaf_glue` to obtain `σ ∈ ℰ(S)`
    rcases ℰ.sheaf_glue S τ hglue with ⟨σ, hσ⟩
    have hshear_inv : gHomComp (shearIsoInv hG S) (shearIso hG S) =
        gHomId (prodGSp (coverGSp G hG) (trivGSp G S)) :=
      gHom_ext (fun ⟨(x : G), (s : S.carrier)⟩ => Prod.ext rfl (by
        show S.act x⁻¹ (S.act x s) = s; rw [← S.mul_act, inv_mul_cancel, S.one_act]))
    have hshear_inv2 : gHomComp (shearIso hG S) (shearIsoInv hG S) =
        gHomId (prodGSp (coverGSp G hG) S) :=
      gHom_ext (fun ⟨(x : G), s⟩ => Prod.ext rfl (by
        show S.act x (S.act x⁻¹ s) = s; rw [← S.mul_act, mul_inv_cancel, S.one_act]))
    refine ⟨σ, ?_, ?_⟩
    · apply repSec_ext
      intro s
      have horb : orbMap hG S s =
          gHomComp (coverProj hG S) (gHomComp (shearIso hG S) (sliceMap hG S s)) :=
        gHom_ext (fun _ => rfl)
      show ℰ.pull (orbMap hG S s) σ = f.toFun s
      rw [horb, ℰ.pull_comp, ℰ.pull_comp, hσ]
      dsimp only [τ]
      rw [← ℰ.pull_comp (shearIsoInv hG S) (shearIso hG S), hshear_inv, ℰ.pull_id, hτ₀_slice s]
    · intro σ' hσ'
      apply ℰ.sheaf_inj S
      have hpull_shear : ℰ.pull (shearIso hG S) (ℰ.pull (coverProj hG S) σ') =
          ℰ.pull (shearIso hG S) (ℰ.pull (coverProj hG S) σ) := by
        apply sec_triv_eq_of_slices hG hC A r ℰ S
        intro s
        have horb : gHomComp (coverProj hG S) (gHomComp (shearIso hG S) (sliceMap hG S s)) =
            orbMap hG S s := gHom_ext (fun _ => rfl)
        rw [← ℰ.pull_comp, ← ℰ.pull_comp, horb, ← ℰ.pull_comp, ← ℰ.pull_comp, horb]
        have h1 := congrArg (fun u : RepSec (psiObj ℰ) S => u.toFun s) hσ'
        have h2 : ℰ.pull (orbMap hG S s) σ = f.toFun s := by
          rw [← horb, ℰ.pull_comp, ℰ.pull_comp, hσ]
          dsimp only [τ]; rw [← ℰ.pull_comp (shearIsoInv hG S) (shearIso hG S), hshear_inv, ℰ.pull_id, hτ₀_slice s]
        exact h1.trans h2.symm
      have hL : ℰ.pull (coverProj hG S) σ' =
          ℰ.pull (shearIsoInv hG S) (ℰ.pull (shearIso hG S) (ℰ.pull (coverProj hG S) σ')) := by
        rw [← ℰ.pull_comp, hshear_inv2, ℰ.pull_id]
      have hR : ℰ.pull (coverProj hG S) σ =
          ℰ.pull (shearIsoInv hG S) (ℰ.pull (shearIso hG S) (ℰ.pull (coverProj hG S) σ)) := by
        rw [← ℰ.pull_comp, hshear_inv2, ℰ.pull_id]
      rw [hL, hR, hpull_shear]
  -- Assemble the inverse `BundleHom` from the pointwise bijection `hbij`
  let invApp : ∀ S, RepSec (psiObj ℰ) S → ℰ.sec S := fun S f => Classical.choose (hbij S f)
  have hright : ∀ S f, (unitEta hG hC A r ℰ).app S (invApp S f) = f :=
    fun S f => (Classical.choose_spec (hbij S f)).1
  have hleft : ∀ S σ, invApp S ((unitEta hG hC A r ℰ).app S σ) = σ :=
    fun S σ => ((Classical.choose_spec (hbij S ((unitEta hG hC A r ℰ).app S σ))).2 σ rfl).symm
  let invHom : BundleHom (phiObj hG hC A r (psiObj ℰ)) ℰ :=
    { app := invApp
      map_add := fun S x y => by
        rw [← hleft S (ℰ.add (invApp S x) (invApp S y)), (unitEta hG hC A r ℰ).map_add,
          hright S x, hright S y]
      map_smul := fun S φ x => by
        rw [← hleft S (ℰ.smul φ (invApp S x)), (unitEta hG hC A r ℰ).map_smul, hright S x]
      naturality := fun f x => by
        rw [← hleft _ (ℰ.pull f (invApp _ x)), (unitEta hG hC A r ℰ).naturality, hright _ x] }
  exact ⟨invHom, hleft, hright⟩

/-! ### 9. Part 3: Classification by `H^1_cont(G, GL_r(C))` -/

private theorem cocycle_one {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    (Z : ContCocycle A r) : (Z.toGL 1).val = matOne r := by
  have h1 := Z.cocycle_mul 1 1
  rw [one_mul, matGalAct_one] at h1
  have h2 := congrArg (fun X => matMul X (Z.toGL 1).inv) h1
  rw [matMul_assoc, (Z.toGL 1).mul_inv, matMul_one] at h2
  exact h2.symm

private abbrev repOfCocycle {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) (r : Nat)
    (Z : ContCocycle A r) : ContSemilinRep A r where
  carrier := Fin r → C
  add v w i := v i + w i
  zero _ := 0
  neg v i := -v i
  smul c v i := c * v i
  add_assoc _ _ _ := funext (fun _ => add_assoc _ _ _)
  add_comm _ _ := funext (fun _ => add_comm _ _)
  zero_add _ := funext (fun _ => zero_add _)
  neg_add_cancel _ := funext (fun _ => neg_add_cancel _)
  one_smul _ := funext (fun _ => one_mul _)
  mul_smul _ _ _ := funext (fun _ => mul_assoc _ _ _)
  smul_add _ _ _ := funext (fun _ => left_distrib _ _ _)
  add_smul _ _ _ := funext (fun _ => right_distrib _ _ _)
  act g v i := sumFin r (fun j => (Z.toGL g).val i j * A.smul g (v j))
  one_act v := funext (fun i => by
    rw [cocycle_one Z]
    unfold matOne
    rw [sumFin_congr r (g := fun j => if i = j then v j else 0) (fun j => by
      rw [A.one_smul]
      by_cases h : i = j <;> simp [h])]
    exact sumFin_ite_eq_symm r i v)
  mul_act g h v := funext (fun i => by
    rw [Z.cocycle_mul g h]
    unfold matMul
    rw [sumFin_congr r (fun k => by
      rw [A.mul_smul, sumFin_mul_right])]
    rw [sumFin_swap]
    apply sumFin_congr r
    intro j
    rw [sumFin_galAct, sumFin_mul_left]
    apply sumFin_congr r
    intro k
    rw [A.map_mul, mul_assoc]
    rfl)
  act_add g v w := funext (fun i => by
    rw [← sumFin_add]
    exact sumFin_congr r (fun j => by rw [A.map_add, left_distrib]))
  act_smul g c v := funext (fun i => by
    rw [sumFin_mul_left]
    exact sumFin_congr r (fun j => by
      rw [A.map_mul, ← mul_assoc, mul_comm ((Z.toGL g).val i j) (A.smul g c), mul_assoc]))
  has_cont_basis := by
    let e : Fin r → (Fin r → C) := fun j i => if i = j then 1 else 0
    have heval_std : ∀ (c : Fin r → C) (i : Fin r),
        modLinComb (fun v w k => v k + w k) (fun _ => (0 : C)) (fun a v k => a * v k) r c e i = c i := by
      intro c i
      rw [modLinComb_map (fun v w k => v k + w k) (fun _ => (0 : C)) (fun a v k => a * v k)
        (· + ·) (0 : C) (· * ·) r (fun v => v i) id rfl (fun _ _ => rfl) (fun _ _ => rfl)]
      rw [modLinComb_eq_sumFin]
      rw [sumFin_congr r (g := fun j => if i = j then c j else 0) (fun j => by
        dsimp only [e]
        by_cases h : i = j <;> simp [h])]
      exact sumFin_ite_eq_symm r i c
    refine ⟨e, fun g => (Z.toGL g).val, ?_, ?_, Z.continuous_entries⟩
    · intro v
      refine ⟨v, funext (fun i => (heval_std v i).symm), fun c hc => funext (fun i => ?_)⟩
      have hi := congrFun hc i
      rw [heval_std c i] at hi
      exact hi.symm
    · intro g j
      funext i
      rw [heval_std]
      rw [sumFin_congr r (g := fun k => if k = j then (Z.toGL g).val i k else 0) (fun k => by
        dsimp only [e]
        by_cases h : k = j
        · simp only [h, ↓reduceIte, A.map_one, mul_one]
        · simp only [h, ↓reduceIte, A.map_zero, mul_zero])]
      exact sumFin_ite_eq r j (fun k => (Z.toGL g).val i k)

private theorem rep_iso_cocycle {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) (r : Nat)
    (V : ContSemilinRep A r) :
    ∃ (Z : ContCocycle A r) (f : RepHom V (repOfCocycle A r Z)), IsRepIso f := by
  let b := repBasis V
  let M := repMat V
  have hM_mul : ∀ g h, M (g * h) = matMul (M g) (matGalAct A g (M h)) := by
    intro g h
    funext i j
    have hact := V.mul_act g h (b j)
    have hL : repCoord V (V.act (g * h) (b j)) i = M (g * h) i j :=
      (congrFun (repCoord_uniq V ((repBasis_spec V).2.1 (g * h) j)) i).symm
    have hR : repCoord V (V.act g (V.act h (b j))) i =
        sumFin r (fun k => M g i k * A.smul g (M h k j)) := by
      rw [repCoord_act]
      apply sumFin_congr r
      intro k
      have hk : repCoord V (V.act h (b j)) k = M h k j :=
        (congrFun (repCoord_uniq V ((repBasis_spec V).2.1 h j)) k).symm
      rw [hk]
    rw [← hL, hact, hR]; rfl
  have hM_one : M 1 = matOne r := by
    funext i j
    have hL : repCoord V (V.act 1 (b j)) i = M 1 i j :=
      (congrFun (repCoord_uniq V ((repBasis_spec V).2.1 1 j)) i).symm
    rw [V.one_act, repCoord_basis] at hL
    exact hL.symm
  let Z : ContCocycle A r :=
    { toGL := fun g =>
        { val := M g
          inv := matGalAct A g (M g⁻¹)
          mul_inv := by rw [← hM_mul g g⁻¹, mul_inv_cancel, hM_one]
          inv_mul := by
            have h1 := hM_mul g⁻¹ g
            rw [inv_mul_cancel, hM_one] at h1
            have h2 := congrArg (matGalAct A g) h1
            rw [matGalAct_matOne, matGalAct_matMul, ← matGalAct_mul, mul_inv_cancel, matGalAct_one] at h2
            exact h2.symm }
      continuous_entries := (repBasis_spec V).2.2
      cocycle_mul := hM_mul }
  let f : RepHom V (repOfCocycle A r Z) :=
    { toFun := repCoord V
      map_add := fun x y => funext (fun i => repCoord_add V x y i)
      map_smul := fun c x => funext (fun i => repCoord_smul V c x i)
      map_act := fun g x => funext (fun i => repCoord_act V g x i) }
  let gInv : RepHom (repOfCocycle A r Z) V :=
    { toFun := fun c => modLinComb V.add V.zero V.smul r c b
      map_add := fun c₁ c₂ =>
        modLinComb_add V.add V.zero V.smul (· + ·) V.add_assoc V.add_comm V.zero_add V.add_smul r c₁ c₂ b
      map_smul := fun a c =>
        (modLinComb_smul_left V.add V.zero V.smul (· * ·)
          (rep_smul_zero V) V.smul_add V.mul_smul r a c b).symm
      map_act := fun g c => by
        show modLinComb V.add V.zero V.smul r (fun i => sumFin r (fun j => M g i j * A.smul g (c j))) b =
          V.act g (modLinComb V.add V.zero V.smul r c b)
        rw [modLinComb_map V.add V.zero V.smul V.add V.zero V.smul r (V.act g) (A.smul g)
          (rep_act_zero V g) (V.act_add g) (V.act_smul g)]
        rw [modLinComb_congr V.add V.zero V.smul r (fun _ => rfl) (fun j => (repBasis_spec V).2.1 g j)]
        exact (modLinComb_basis_matMul V.add V.zero V.neg V.smul
          V.add_assoc V.add_comm V.zero_add V.neg_add_cancel V.mul_smul V.smul_add V.add_smul
          r (fun j => A.smul g (c j)) (M g) b).symm }
  refine ⟨Z, f, gInv, fun v => (repCoord_eq V v).symm, fun c => (repCoord_uniq V rfl).symm⟩

private theorem cocycle_repIso_iff_cohomologous {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] (A : GalField G C) (r : Nat)
    (Z₁ Z₂ : ContCocycle A r) :
    (∃ f : RepHom (repOfCocycle A r Z₁) (repOfCocycle A r Z₂), IsRepIso f) ↔
    IsCohomologous Z₁ Z₂ := by
  let e : Fin r → (Fin r → C) := fun j i => if i = j then 1 else 0
  have hvec_decomp : ∀ (v : Fin r → C),
      v = modLinComb (fun a b k => a k + b k) (fun _ => (0 : C)) (fun c a k => c * a k) r v e := by
    intro v; funext i
    rw [modLinComb_map (fun a b k => a k + b k) (fun _ => (0 : C)) (fun c a k => c * a k)
      (· + ·) (0 : C) (· * ·) r (fun u => u i) id rfl (fun _ _ => rfl) (fun _ _ => rfl)]
    rw [modLinComb_eq_sumFin]
    rw [sumFin_congr r (g := fun j => if i = j then v j else 0) (fun j => by
      dsimp only [e]; by_cases h : i = j <;> simp [h])]
    exact (sumFin_ite_eq_symm r i v).symm
  constructor
  · rintro ⟨f, g, hgf, hfg⟩
    let Q : Mat C r := fun i j => f.toFun (e j) i
    let P : Mat C r := fun i j => g.toFun (e j) i
    have hf_mat : ∀ (v : Fin r → C) (i : Fin r),
        f.toFun v i = sumFin r (fun j => Q i j * v j) := by
      intro v i
      have hf0 : f.toFun (fun _ => 0) = (fun _ => 0) :=
        modLinComb_smul_zero_of_add_zero (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero
          (repOfCocycle A r Z₂).neg (repOfCocycle A r Z₂).add_assoc
          (repOfCocycle A r Z₂).zero_add (repOfCocycle A r Z₂).neg_add_cancel
          (by rw [← f.map_add]; exact congrArg f.toFun (funext (fun _ => zero_add (0 : C))))
      calc f.toFun v i
          = f.toFun (modLinComb (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero (repOfCocycle A r Z₁).smul r v e) i :=
              congrArg (fun u => f.toFun u i) (hvec_decomp v)
        _ = (modLinComb (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero (repOfCocycle A r Z₂).smul r v (fun j => f.toFun (e j))) i :=
              congrFun (modLinComb_map (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero (repOfCocycle A r Z₁).smul
                (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero (repOfCocycle A r Z₂).smul
                r f.toFun id hf0 f.map_add f.map_smul v e) i
        _ = modLinComb (· + ·) (0 : C) (· * ·) r v (fun j => Q i j) :=
              modLinComb_map (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero (repOfCocycle A r Z₂).smul
                (· + ·) (0 : C) (· * ·) r (fun u => u i) id rfl (fun _ _ => rfl) (fun _ _ => rfl) v (fun j => f.toFun (e j))
        _ = sumFin r (fun j => v j * Q i j) := modLinComb_eq_sumFin r v (fun j => Q i j)
        _ = sumFin r (fun j => Q i j * v j) := sumFin_congr r (fun j => mul_comm _ _)
    have hg_mat : ∀ (v : Fin r → C) (i : Fin r),
        g.toFun v i = sumFin r (fun j => P i j * v j) := by
      intro v i
      have hg0 : g.toFun (fun _ => 0) = (fun _ => 0) :=
        modLinComb_smul_zero_of_add_zero (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero
          (repOfCocycle A r Z₁).neg (repOfCocycle A r Z₁).add_assoc
          (repOfCocycle A r Z₁).zero_add (repOfCocycle A r Z₁).neg_add_cancel
          (by rw [← g.map_add]; exact congrArg g.toFun (funext (fun _ => zero_add (0 : C))))
      calc g.toFun v i
          = g.toFun (modLinComb (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero (repOfCocycle A r Z₂).smul r v e) i :=
              congrArg (fun u => g.toFun u i) (hvec_decomp v)
        _ = (modLinComb (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero (repOfCocycle A r Z₁).smul r v (fun j => g.toFun (e j))) i :=
              congrFun (modLinComb_map (repOfCocycle A r Z₂).add (repOfCocycle A r Z₂).zero (repOfCocycle A r Z₂).smul
                (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero (repOfCocycle A r Z₁).smul
                r g.toFun id hg0 g.map_add g.map_smul v e) i
        _ = modLinComb (· + ·) (0 : C) (· * ·) r v (fun j => P i j) :=
              modLinComb_map (repOfCocycle A r Z₁).add (repOfCocycle A r Z₁).zero (repOfCocycle A r Z₁).smul
                (· + ·) (0 : C) (· * ·) r (fun u => u i) id rfl (fun _ _ => rfl) (fun _ _ => rfl) v (fun j => g.toFun (e j))
        _ = sumFin r (fun j => v j * P i j) := modLinComb_eq_sumFin r v (fun j => P i j)
        _ = sumFin r (fun j => P i j * v j) := sumFin_congr r (fun j => mul_comm _ _)
    have hPQ : matMul P Q = matOne r := by
      funext i j
      have h := congrFun (hgf (e j)) i
      rw [hg_mat] at h
      exact h
    have hQP : matMul Q P = matOne r := by
      funext i j
      have h := congrFun (hfg (e j)) i
      rw [hf_mat] at h
      exact h
    let PGL : GLMat C r := ⟨P, Q, hPQ, hQP⟩
    refine ⟨PGL, fun γ => ?_⟩
    -- From `f(γ ·₁ e_j) = γ ·₂ f(e_j)` we get `Q * Z₁(γ) = Z₂(γ) * γ(Q)`
    have hQeq : matMul Q (Z₁.toGL γ).val = matMul (Z₂.toGL γ).val (matGalAct A γ Q) := by
      funext i j
      have h := congrFun (f.map_act γ (e j)) i
      rw [hf_mat] at h
      have hL : sumFin r (fun k => Q i k * (repOfCocycle A r Z₁).act γ (e j) k) =
          sumFin r (fun k => Q i k * (Z₁.toGL γ).val k j) := by
        apply sumFin_congr r; intro k; congr 1
        show sumFin r (fun l => (Z₁.toGL γ).val k l * A.smul γ (e j l)) = (Z₁.toGL γ).val k j
        rw [sumFin_congr r (g := fun l => if l = j then (Z₁.toGL γ).val k l else 0) (fun l => by
          dsimp only [e]
          by_cases hl : l = j
          · simp only [hl, ↓reduceIte, A.map_one, mul_one]
          · simp only [hl, ↓reduceIte, A.map_zero, mul_zero])]
        exact sumFin_ite_eq r j (fun l => (Z₁.toGL γ).val k l)
      rw [hL] at h
      exact h
    -- Multiply on the right by `γ(P)`: `Q * Z₁(γ) * γ(P) = Z₂(γ) * γ(Q * P) = Z₂(γ)`
    have hfinal := congrArg (fun X => matMul X (matGalAct A γ P)) hQeq
    rw [matMul_assoc (Z₂.toGL γ).val, ← matGalAct_matMul, hQP, matGalAct_matOne, matMul_one] at hfinal
    exact hfinal.symm
  · rintro ⟨P, hP⟩
    let f : RepHom (repOfCocycle A r Z₁) (repOfCocycle A r Z₂) :=
      { toFun := fun v i => sumFin r (fun j => P.inv i j * v j)
        map_add := fun v w => funext (fun i => by
          show sumFin r (fun j => P.inv i j * (v j + w j)) =
            sumFin r (fun j => P.inv i j * v j) + sumFin r (fun j => P.inv i j * w j)
          rw [← sumFin_add]; exact sumFin_congr r (fun j => left_distrib _ _ _))
        map_smul := fun c v => funext (fun i => by
          show sumFin r (fun j => P.inv i j * (c * v j)) = c * sumFin r (fun j => P.inv i j * v j)
          rw [sumFin_mul_left]
          exact sumFin_congr r (fun j => by rw [← mul_assoc, mul_comm (P.inv i j) c, mul_assoc]))
        map_act := fun γ v => funext (fun i => by
          have hcomm : matMul P.inv (Z₁.toGL γ).val = matMul (Z₂.toGL γ).val (matGalAct A γ P.inv) := by
            have h1 := congrArg (fun X => matMul X (matGalAct A γ P.inv)) (hP γ)
            rw [matMul_assoc (matMul P.inv (Z₁.toGL γ).val), ← matGalAct_matMul, P.mul_inv,
              matGalAct_matOne, matMul_one] at h1
            exact h1.symm
          have hLHS : sumFin r (fun k => P.inv i k * sumFin r (fun j => (Z₁.toGL γ).val k j * A.smul γ (v j))) =
              sumFin r (fun j => matMul P.inv (Z₁.toGL γ).val i j * A.smul γ (v j)) := by
            rw [sumFin_congr r (fun k => sumFin_mul_left (P.inv i k) r _), sumFin_swap]
            apply sumFin_congr r; intro j
            unfold matMul; rw [sumFin_mul_right]
            exact sumFin_congr r (fun k => (mul_assoc _ _ _).symm)
          have hRHS : sumFin r (fun k => (Z₂.toGL γ).val i k * A.smul γ (sumFin r (fun j => P.inv k j * v j))) =
              sumFin r (fun j => matMul (Z₂.toGL γ).val (matGalAct A γ P.inv) i j * A.smul γ (v j)) := by
            rw [sumFin_congr r (fun k => by rw [sumFin_galAct, sumFin_mul_left]), sumFin_swap]
            apply sumFin_congr r; intro j
            unfold matMul matGalAct; rw [sumFin_mul_right]
            exact sumFin_congr r (fun k => by rw [A.map_mul, mul_assoc])
          show sumFin r (fun k => P.inv i k * sumFin r (fun j => (Z₁.toGL γ).val k j * A.smul γ (v j))) =
            sumFin r (fun k => (Z₂.toGL γ).val i k * A.smul γ (sumFin r (fun j => P.inv k j * v j)))
          rw [hLHS, hRHS]
          exact sumFin_congr r (fun j => by rw [congrFun (congrFun hcomm i) j])) }
    let g : RepHom (repOfCocycle A r Z₂) (repOfCocycle A r Z₁) :=
      { toFun := fun v i => sumFin r (fun j => P.val i j * v j)
        map_add := fun v w => funext (fun i => by
          show sumFin r (fun j => P.val i j * (v j + w j)) =
            sumFin r (fun j => P.val i j * v j) + sumFin r (fun j => P.val i j * w j)
          rw [← sumFin_add]; exact sumFin_congr r (fun j => left_distrib _ _ _))
        map_smul := fun c v => funext (fun i => by
          show sumFin r (fun j => P.val i j * (c * v j)) = c * sumFin r (fun j => P.val i j * v j)
          rw [sumFin_mul_left]
          exact sumFin_congr r (fun j => by rw [← mul_assoc, mul_comm (P.val i j) c, mul_assoc]))
        map_act := fun γ v => funext (fun i => by
          have hcomm : matMul P.val (Z₂.toGL γ).val = matMul (Z₁.toGL γ).val (matGalAct A γ P.val) := by
            have h1 := congrArg (fun X => matMul P.val X) (hP γ)
            rw [← matMul_assoc, ← matMul_assoc, P.mul_inv, one_matMul] at h1
            exact h1
          have hLHS : sumFin r (fun k => P.val i k * sumFin r (fun j => (Z₂.toGL γ).val k j * A.smul γ (v j))) =
              sumFin r (fun j => matMul P.val (Z₂.toGL γ).val i j * A.smul γ (v j)) := by
            rw [sumFin_congr r (fun k => sumFin_mul_left (P.val i k) r _), sumFin_swap]
            apply sumFin_congr r; intro j
            unfold matMul; rw [sumFin_mul_right]
            exact sumFin_congr r (fun k => (mul_assoc _ _ _).symm)
          have hRHS : sumFin r (fun k => (Z₁.toGL γ).val i k * A.smul γ (sumFin r (fun j => P.val k j * v j))) =
              sumFin r (fun j => matMul (Z₁.toGL γ).val (matGalAct A γ P.val) i j * A.smul γ (v j)) := by
            rw [sumFin_congr r (fun k => by rw [sumFin_galAct, sumFin_mul_left]), sumFin_swap]
            apply sumFin_congr r; intro j
            unfold matMul matGalAct; rw [sumFin_mul_right]
            exact sumFin_congr r (fun k => by rw [A.map_mul, mul_assoc])
          show sumFin r (fun k => P.val i k * sumFin r (fun j => (Z₂.toGL γ).val k j * A.smul γ (v j))) =
            sumFin r (fun k => (Z₁.toGL γ).val i k * A.smul γ (sumFin r (fun j => P.val k j * v j)))
          rw [hLHS, hRHS]
          exact sumFin_congr r (fun j => by rw [congrFun (congrFun hcomm i) j])) }
    refine ⟨f, g, ?_, ?_⟩
    · intro v; funext i
      show sumFin r (fun k => P.val i k * sumFin r (fun j => P.inv k j * v j)) = v i
      rw [sumFin_congr r (fun k => sumFin_mul_left (P.val i k) r _), sumFin_swap]
      rw [sumFin_congr r (g := fun j => if i = j then v j else 0) (fun j => by
        have h : sumFin r (fun k => P.val i k * (P.inv k j * v j)) =
            matMul P.val P.inv i j * v j := by
          unfold matMul; rw [sumFin_mul_right]
          exact sumFin_congr r (fun k => (mul_assoc _ _ _).symm)
        rw [h, P.mul_inv]
        unfold matOne; by_cases hij : i = j <;> simp [hij])]
      exact sumFin_ite_eq_symm r i v
    · intro v; funext i
      show sumFin r (fun k => P.inv i k * sumFin r (fun j => P.val k j * v j)) = v i
      rw [sumFin_congr r (fun k => sumFin_mul_left (P.inv i k) r _), sumFin_swap]
      rw [sumFin_congr r (g := fun j => if i = j then v j else 0) (fun j => by
        have h : sumFin r (fun k => P.inv i k * (P.val k j * v j)) =
            matMul P.inv P.val i j * v j := by
          unfold matMul; rw [sumFin_mul_right]
          exact sumFin_congr r (fun k => (mul_assoc _ _ _).symm)
        rw [h, P.inv_mul]
        unfold matOne; by_cases hij : i = j <;> simp [hij])]
      exact sumFin_ite_eq_symm r i v

private def bundleHomComp {G C : Type u} [Group G] [TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} {ℰ ℱ 𝒢 : ProEtVecBundle hG hC A r}
    (g : BundleHom ℱ 𝒢) (f : BundleHom ℰ ℱ) : BundleHom ℰ 𝒢 where
  app S x := g.app S (f.app S x)
  map_add S x y := by rw [f.map_add, g.map_add]
  map_smul S φ x := by rw [f.map_smul, g.map_smul]
  naturality h x := by rw [f.naturality, g.naturality]

private theorem isBundleIso_comp {G C : Type u} [Group G] [TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} {ℰ ℱ 𝒢 : ProEtVecBundle hG hC A r}
    {f : BundleHom ℰ ℱ} {g : BundleHom ℱ 𝒢} (hf : IsBundleIso f) (hg : IsBundleIso g) :
    IsBundleIso (bundleHomComp g f) := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hg with ⟨gi, hgi1, hgi2⟩
  exact ⟨bundleHomComp fi gi,
    fun S x => by show fi.app S (gi.app S (g.app S (f.app S x))) = x; rw [hgi1, hfi1],
    fun S y => by show g.app S (f.app S (fi.app S (gi.app S y))) = y; rw [hfi2, hgi2]⟩

private def repHomComp {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    {U V W : ContSemilinRep A r} (g : RepHom V W) (f : RepHom U V) : RepHom U W where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]
  map_act a x := by rw [f.map_act, g.map_act]

private theorem isRepIso_comp {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    {U V W : ContSemilinRep A r} {f : RepHom U V} {g : RepHom V W}
    (hf : IsRepIso f) (hg : IsRepIso g) : IsRepIso (repHomComp g f) := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hg with ⟨gi, hgi1, hgi2⟩
  exact ⟨repHomComp fi gi,
    fun x => by show fi.toFun (gi.toFun (g.toFun (f.toFun x))) = x; rw [hgi1, hfi1],
    fun y => by show g.toFun (f.toFun (fi.toFun (gi.toFun y))) = y; rw [hfi2, hgi2]⟩

private theorem isRepIso_symm {G C : Type u} [Group G] [TopologicalSpace G]
    [Field C] [TopologicalSpace C] {A : GalField G C} {r : Nat}
    {V W : ContSemilinRep A r} {f : RepHom V W} (hf : IsRepIso f) :
    ∃ g : RepHom W V, IsRepIso g := by
  rcases hf with ⟨g, h1, h2⟩
  exact ⟨g, f, h2, h1⟩

private theorem phiMap_isIso {G C : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTopGroup G) [Field C] [TopologicalSpace C] (hC : IsTopRing C)
    (A : GalField G C) (r : Nat) {V W : ContSemilinRep A r}
    {f : RepHom V W} (hf : IsRepIso f) : IsBundleIso (phiMap hG hC A r f) := by
  rcases hf with ⟨g, h1, h2⟩
  exact ⟨phiMap hG hC A r g,
    fun _ _ => repSec_ext (fun _ => h1 _),
    fun _ _ => repSec_ext (fun _ => h2 _)⟩

private theorem psiMap_isIso {G C : Type u} [Group G] [TopologicalSpace G]
    {hG : IsTopGroup G} [Field C] [TopologicalSpace C] {hC : IsTopRing C}
    {A : GalField G C} {r : Nat} {ℰ ℱ : ProEtVecBundle hG hC A r}
    {f : BundleHom ℰ ℱ} (hf : IsBundleIso f) : IsRepIso (psiMap f) := by
  rcases hf with ⟨g, h1, h2⟩
  exact ⟨psiMap g, h1 (coverGSp G hG), h2 (coverGSp G hG)⟩

/-! ### 10. Final Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_471259.main := by
  intro G C _ tG hG _ tC hC A r
  refine ⟨part1_structure_sheaf hG A, ?_, ?_⟩
  · -- Part 2: Full equivalence of categories `ContSemilinRep A r ≃ ProEtVecBundle hG hC A r`
    refine ⟨phiObj hG hC A r, fun f => phiMap hG hC A r f, psiObj, fun f => psiMap f,
      ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- `Φ(V)(*)` recovers Galois invariants `V^G`
      intro V
      refine ⟨fun σ => σ.toFun PUnit.unit, fun σ g => (σ.map_act g PUnit.unit).symm, ?_⟩
      intro v hv
      let σ : RepSec V (ptGSp G) :=
        { toFun := fun _ => v
          continuous_coords := fun i => cont_const (repCoord V v i)
          map_act := fun g _ => (hv g).symm }
      refine ⟨σ, rfl, fun τ hτ => repSec_ext (fun u => by cases u; exact hτ)⟩
    · intro _ _ _ _ _ _ _; rfl
    · intro _ _ _ _ _ _; rfl
    · refine ⟨counitEps hG hC A r, counitEps_isIso hG hC A r, fun _ _ => rfl⟩
    · refine ⟨unitEta hG hC A r, unitEta_isIso hG hC A r, ?_⟩
      intro ℰ ℱ f S x
      apply repSec_ext
      intro s
      exact f.naturality (orbMap hG S s) x
  · -- Part 3: Classification by `H^1_cont(G, GL_r(C))`
    let bundleOfCocycle : ContCocycle A r → ProEtVecBundle hG hC A r :=
      fun Z => phiObj hG hC A r (repOfCocycle A r Z)
    refine ⟨bundleOfCocycle, ?_, ?_⟩
    · intro ℰ
      rcases rep_iso_cocycle A r (psiObj ℰ) with ⟨Z, f, hf⟩
      exact ⟨Z, bundleHomComp (phiMap hG hC A r f) (unitEta hG hC A r ℰ),
        isBundleIso_comp (unitEta_isIso hG hC A r ℰ) (phiMap_isIso hG hC A r hf)⟩
    · intro Z₁ Z₂
      rw [← cocycle_repIso_iff_cohomologous A r Z₁ Z₂]
      constructor
      · rintro ⟨f, hf⟩
        rcases isRepIso_symm (counitEps_isIso hG hC A r (repOfCocycle A r Z₁)) with ⟨e1Inv, he1Inv⟩
        exact ⟨repHomComp (counitEps hG hC A r (repOfCocycle A r Z₂))
            (repHomComp (psiMap f) e1Inv),
          isRepIso_comp (isRepIso_comp he1Inv (psiMap_isIso hf))
            (counitEps_isIso hG hC A r (repOfCocycle A r Z₂))⟩
      · rintro ⟨f, hf⟩
        exact ⟨phiMap hG hC A r f, phiMap_isIso hG hC A r hf⟩
