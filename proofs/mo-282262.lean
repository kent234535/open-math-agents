import OMAStatements.S_mo_282262

namespace OMA.P_mo_282262

open OMA.S_mo_282262

/-! ### Part 1: Finite Sums and Integer Matrix Algebra -/

private theorem finSum_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i : Fin n, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ =
         finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩
    rw [finSum_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    show finSum (fun _ : Fin n => (0 : Int)) + 0 = 0
    rw [finSum_zero, Int.add_zero]

private theorem finSum_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ + g ⟨n, Nat.lt_succ_self n⟩) =
         (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) +
         (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [finSum_add (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         (f ⟨n, Nat.lt_succ_self n⟩ - g ⟨n, Nat.lt_succ_self n⟩) =
         (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩) -
         (finSum (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨n, Nat.lt_succ_self n⟩)
    rw [finSum_sub (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                   (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem finSum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by
    show 0 = c * 0
    rw [Int.mul_zero]
  | n + 1, c, f => by
    show finSum (fun i : Fin n => c * f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
         c * f ⟨n, Nat.lt_succ_self n⟩ =
         c * (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
              f ⟨n, Nat.lt_succ_self n⟩)
    rw [finSum_mul_left c (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem finSum_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSum (fun i => f i * c) = finSum f * c
  | 0, _, c => by
    show 0 = 0 * c
    rw [Int.zero_mul]
  | n + 1, f, c => by
    show finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ * c) +
         f ⟨n, Nat.lt_succ_self n⟩ * c =
         (finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          f ⟨n, Nat.lt_succ_self n⟩) * c
    rw [finSum_mul_right (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c, Int.add_mul]

private theorem finSum_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => f i j))
  | 0, _, _ => by
    show 0 = finSum (fun _ => (0 : Int))
    rw [finSum_zero]
  | m + 1, n, f => by
    show finSum (fun i : Fin m => finSum (fun j : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)) +
         finSum (fun j : Fin n => f ⟨m, Nat.lt_succ_self m⟩ j) =
         finSum (fun j : Fin n =>
           finSum (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j) +
           f ⟨m, Nat.lt_succ_self m⟩ j)
    rw [finSum_comm (fun (i : Fin m) (j : Fin n) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        finSum_add]

private theorem finSum_ite_eq_left : ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → Int),
    finSum (fun j : Fin n => if i₀.val = j.val then f j else 0) = f i₀
  | 0, i₀, _ => Fin.elim0 i₀
  | n + 1, i₀, f => by
    show finSum (fun j : Fin n => if i₀.val = j.val then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) +
         (if i₀.val = n then f ⟨n, Nat.lt_succ_self n⟩ else 0) = f i₀
    by_cases hlt : i₀.val < n
    · have hne : i₀.val ≠ n := by omega
      have hsub := finSum_ite_eq_left ⟨i₀.val, hlt⟩ (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      simp only [hne, ↓reduceIte, Int.add_zero]
      have hcast : (⟨i₀.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = i₀ := Fin.ext rfl
      rw [hsub, hcast]
    · have hisLt : i₀.val < n + 1 := i₀.isLt
      have heq_val : i₀.val = n := by omega
      have hpre : finSum (fun j : Fin n =>
          if i₀.val = j.val then f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else 0) = 0 := by
        rw [finSum_congr (g := fun _ : Fin n => (0 : Int)) (fun j => by
          have hj : j.val < n := j.isLt
          have hne : i₀.val ≠ j.val := by omega
          simp only [hne, ↓reduceIte])]
        exact finSum_zero
      rw [hpre, Int.zero_add]
      simp only [heq_val, ↓reduceIte]
      exact congrArg f (Fin.ext (show n = i₀.val from heq_val.symm))

private theorem finSum_ite_eq_right : ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → Int),
    finSum (fun j : Fin n => if j.val = i₀.val then f j else 0) = f i₀ := by
  intro n i₀ f
  rw [finSum_congr (g := fun j : Fin n => if i₀.val = j.val then f j else 0) (fun j => by
    by_cases h : j.val = i₀.val
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun heq => h heq.symm)])]
  exact finSum_ite_eq_left i₀ f

private theorem matVec_matMul {m n p : Nat} (A : Fin m → Fin n → Int)
    (B : Fin n → Fin p → Int) (v : Fin p → Int) (i : Fin m) :
    matVec (matMul A B) v i = matVec A (matVec B v) i := by
  show finSum (fun k => finSum (fun j => A i j * B j k) * v k) =
       finSum (fun j => A i j * finSum (fun k => B j k * v k))
  rw [finSum_congr (fun k => (finSum_mul_right (fun j => A i j * B j k) (v k)).symm)]
  rw [finSum_comm (fun k j => A i j * B j k * v k)]
  apply finSum_congr
  intro j
  rw [← finSum_mul_left (A i j) (fun k => B j k * v k)]
  apply finSum_congr
  intro k
  exact Int.mul_assoc (A i j) (B j k) (v k)

private theorem matVec_idMat {n : Nat} (v : Fin n → Int) (i : Fin n) :
    matVec (idMat n) v i = v i := by
  show finSum (fun j => (if i.val = j.val then (1 : Int) else 0) * v j) = v i
  rw [finSum_congr (g := fun j => if i.val = j.val then v j else 0) (fun j => by
    by_cases h : i.val = j.val
    · simp only [h, ↓reduceIte, Int.one_mul]
    · simp only [h, ↓reduceIte, Int.zero_mul])]
  exact finSum_ite_eq_left i v

private theorem matVec_sub {m n : Nat} (A : Fin m → Fin n → Int) (v w : Fin n → Int) (i : Fin m) :
    matVec A (fun j => v j - w j) i = matVec A v i - matVec A w i := by
  show finSum (fun j => A i j * (v j - w j)) =
       finSum (fun j => A i j * v j) - finSum (fun j => A i j * w j)
  rw [finSum_congr (fun j => Int.mul_sub (A i j) (v j) (w j))]
  exact finSum_sub (fun j => A i j * v j) (fun j => A i j * w j)

private theorem matVec_zero {m n : Nat} (A : Fin m → Fin n → Int) (i : Fin m) :
    matVec A (fun _ => 0) i = 0 := by
  show finSum (fun j => A i j * 0) = 0
  rw [finSum_congr (fun j => Int.mul_zero (A i j))]
  exact finSum_zero

private theorem matVec_congr_mat {m n : Nat} {A B : Fin m → Fin n → Int}
    (h : ∀ i j, A i j = B i j) (v : Fin n → Int) (i : Fin m) :
    matVec A v i = matVec B v i :=
  finSum_congr (fun j => by rw [h i j])

private theorem matVec_congr_vec {m n : Nat} (A : Fin m → Fin n → Int) {v w : Fin n → Int}
    (h : ∀ j, v j = w j) (i : Fin m) :
    matVec A v i = matVec A w i :=
  finSum_congr (fun j => by rw [h j])

private theorem matMul_assoc {m n p q : Nat} (A : Fin m → Fin n → Int)
    (B : Fin n → Fin p → Int) (C : Fin p → Fin q → Int) (i : Fin m) (l : Fin q) :
    matMul (matMul A B) C i l = matMul A (matMul B C) i l := by
  show finSum (fun k => finSum (fun j => A i j * B j k) * C k l) =
       finSum (fun j => A i j * finSum (fun k => B j k * C k l))
  rw [finSum_congr (fun k => (finSum_mul_right (fun j => A i j * B j k) (C k l)).symm)]
  rw [finSum_comm (fun k j => A i j * B j k * C k l)]
  apply finSum_congr
  intro j
  rw [← finSum_mul_left (A i j) (fun k => B j k * C k l)]
  apply finSum_congr
  intro k
  exact Int.mul_assoc (A i j) (B j k) (C k l)

private theorem matMul_idMat_left {m n : Nat} (A : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    matMul (idMat m) A i j = A i j := by
  show finSum (fun k => (if i.val = k.val then (1 : Int) else 0) * A k j) = A i j
  rw [finSum_congr (g := fun k => if i.val = k.val then A k j else 0) (fun k => by
    by_cases h : i.val = k.val
    · simp only [h, ↓reduceIte, Int.one_mul]
    · simp only [h, ↓reduceIte, Int.zero_mul])]
  exact finSum_ite_eq_left i (fun k => A k j)

private theorem matMul_idMat_right {m n : Nat} (A : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    matMul A (idMat n) i j = A i j := by
  show finSum (fun k => A i k * (if k.val = j.val then (1 : Int) else 0)) = A i j
  rw [finSum_congr (g := fun k => if k.val = j.val then A i k else 0) (fun k => by
    by_cases h : k.val = j.val
    · simp only [h, ↓reduceIte, Int.mul_one]
    · simp only [h, ↓reduceIte, Int.mul_zero])]
  exact finSum_ite_eq_right j (fun k => A i k)

private theorem matMul_congr {m n p : Nat} {A A' : Fin m → Fin n → Int}
    {B B' : Fin n → Fin p → Int}
    (hA : ∀ i j, A i j = A' i j) (hB : ∀ j k, B j k = B' j k)
    (i : Fin m) (k : Fin p) :
    matMul A B i k = matMul A' B' i k :=
  finSum_congr (fun j => by rw [hA i j, hB j k])

private theorem matMul_zero_left {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int)
    (hA : ∀ i j, A i j = 0) (i : Fin m) (k : Fin p) :
    matMul A B i k = 0 := by
  show finSum (fun j => A i j * B j k) = 0
  rw [finSum_congr (fun j => by rw [hA i j, Int.zero_mul])]
  exact finSum_zero

private theorem matMul_zero_right {m n p : Nat} (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int)
    (hB : ∀ j k, B j k = 0) (i : Fin m) (k : Fin p) :
    matMul A B i k = 0 := by
  show finSum (fun j => A i j * B j k) = 0
  rw [finSum_congr (fun j => by rw [hB j k, Int.mul_zero])]
  exact finSum_zero

/-! ### Part 2: Homology Invariance Under Chain Isomorphisms -/

private theorem chainIso_homology {c : CritProfile} {C₁ C₂ : MorseComplex c}
    (Φ : ChainMap C₁ C₂) (Ψ : ChainMap C₂ C₁) (hIso : IsChainIso Φ Ψ) :
    (∀ (k : Nat) (v : Fin (c k) → Int), IsCycle C₁ k v → IsCycle C₂ k (matVec (Φ.map k) v)) ∧
    (∀ (k : Nat) (v : Fin (c k) → Int), IsBoundary C₁ k v → IsBoundary C₂ k (matVec (Φ.map k) v)) ∧
    (∀ (k : Nat) (v w : Fin (c k) → Int),
      Homologous C₁ k v w → Homologous C₂ k (matVec (Φ.map k) v) (matVec (Φ.map k) w)) ∧
    (∀ (k : Nat) (v : Fin (c k) → Int) (i : Fin (c k)),
      matVec (Ψ.map k) (matVec (Φ.map k) v) i = v i) ∧
    (∀ (k : Nat) (w : Fin (c k) → Int) (i : Fin (c k)),
      matVec (Φ.map k) (matVec (Ψ.map k) w) i = w i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k v hv
    cases k with
    | zero => trivial
    | succ k' =>
      intro i
      rw [← matVec_matMul, matVec_congr_mat (fun r s => (Φ.comm k' r s).symm),
          matVec_matMul, matVec_congr_vec (Φ.map k') hv, matVec_zero]
  · intro k v ⟨w, hw⟩
    refine ⟨matVec (Φ.map (k + 1)) w, fun i => ?_⟩
    rw [← matVec_matMul, matVec_congr_mat (fun r s => (Φ.comm k r s).symm),
        matVec_matMul, matVec_congr_vec (Φ.map k) hw]
  · intro k v w ⟨u, hu⟩
    refine ⟨matVec (Φ.map (k + 1)) u, fun i => ?_⟩
    rw [← matVec_matMul, matVec_congr_mat (fun r s => (Φ.comm k r s).symm),
        matVec_matMul, matVec_congr_vec (Φ.map k) hu, matVec_sub]
  · intro k v i
    rw [← matVec_matMul, matVec_congr_mat (hIso.1 k), matVec_idMat]
  · intro k w i
    rw [← matVec_matMul, matVec_congr_mat (hIso.2 k), matVec_idMat]

/-! ### Part 3: Handle-Slide Conjugation Theorem -/

private theorem handleSlide_conj {c : CritProfile} (C : MorseComplex c) (F : InvertibleFamily c) :
    ∃ C' : MorseComplex c,
      (∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))), C'.d k i j = conjDiff C F k i j) ∧
      ∃ (Φ : ChainMap C C') (Ψ : ChainMap C' C), IsChainIso Φ Ψ := by
  have hd2 : ∀ (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 2))),
      matMul (conjDiff C F k) (conjDiff C F (k + 1)) i j = 0 := by
    intro k i j
    unfold conjDiff
    calc
      matMul (matMul (matMul (F.fwd k) (C.d k)) (F.inv (k + 1)))
             (matMul (matMul (F.fwd (k + 1)) (C.d (k + 1))) (F.inv (k + 2))) i j
          = matMul (matMul (F.fwd k) (C.d k))
              (matMul (F.inv (k + 1))
                (matMul (matMul (F.fwd (k + 1)) (C.d (k + 1))) (F.inv (k + 2)))) i j :=
        matMul_assoc _ _ _ i j
      _ = matMul (matMul (F.fwd k) (C.d k))
              (matMul (matMul (F.inv (k + 1)) (matMul (F.fwd (k + 1)) (C.d (k + 1))))
                (F.inv (k + 2))) i j :=
        matMul_congr (fun _ _ => rfl) (fun r s => (matMul_assoc _ _ _ r s).symm) i j
      _ = matMul (matMul (F.fwd k) (C.d k))
              (matMul (matMul (matMul (F.inv (k + 1)) (F.fwd (k + 1))) (C.d (k + 1)))
                (F.inv (k + 2))) i j :=
        matMul_congr (fun _ _ => rfl)
          (fun r s => matMul_congr (fun p q => (matMul_assoc _ _ _ p q).symm) (fun _ _ => rfl) r s) i j
      _ = matMul (matMul (F.fwd k) (C.d k))
              (matMul (matMul (idMat (c (k + 1))) (C.d (k + 1))) (F.inv (k + 2))) i j :=
        matMul_congr (fun _ _ => rfl)
          (fun r s => matMul_congr (fun p q => matMul_congr (F.left_inv (k + 1)) (fun _ _ => rfl) p q)
            (fun _ _ => rfl) r s) i j
      _ = matMul (matMul (F.fwd k) (C.d k)) (matMul (C.d (k + 1)) (F.inv (k + 2))) i j :=
        matMul_congr (fun _ _ => rfl)
          (fun r s => matMul_congr (matMul_idMat_left (C.d (k + 1))) (fun _ _ => rfl) r s) i j
      _ = matMul (matMul (matMul (F.fwd k) (C.d k)) (C.d (k + 1))) (F.inv (k + 2)) i j :=
        (matMul_assoc _ _ _ i j).symm
      _ = matMul (matMul (F.fwd k) (matMul (C.d k) (C.d (k + 1)))) (F.inv (k + 2)) i j :=
        matMul_congr (fun r s => matMul_assoc _ _ _ r s) (fun _ _ => rfl) i j
      _ = 0 :=
        matMul_zero_left _ _ (fun r s => matMul_zero_right _ _ (C.d_sq_zero k) r s) i j
  let C' : MorseComplex c := ⟨conjDiff C F, hd2⟩
  let Φ : ChainMap C C' := ⟨F.fwd, fun k i j => by
    show matMul (F.fwd k) (C.d k) i j =
         matMul (matMul (matMul (F.fwd k) (C.d k)) (F.inv (k + 1))) (F.fwd (k + 1)) i j
    rw [matMul_assoc, matMul_congr (fun _ _ => rfl) (F.left_inv (k + 1)), matMul_idMat_right]⟩
  let Ψ : ChainMap C' C := ⟨F.inv, fun k i j => by
    show matMul (F.inv k) (matMul (matMul (F.fwd k) (C.d k)) (F.inv (k + 1))) i j =
         matMul (C.d k) (F.inv (k + 1)) i j
    rw [← matMul_assoc,
        matMul_congr (fun r s => (matMul_assoc _ _ _ r s).symm) (fun _ _ => rfl),
        matMul_congr (fun r s => matMul_congr (F.left_inv k) (fun _ _ => rfl) r s) (fun _ _ => rfl),
        matMul_congr (matMul_idMat_left (C.d k)) (fun _ _ => rfl)]⟩
  exact ⟨C', fun _ _ _ => rfl, Φ, Ψ, ⟨F.left_inv, F.right_inv⟩⟩

/-! ### Part 5: Rigidity Criteria Forcing Identical Morse Complexes -/

private theorem lacunary_rigidity {c : CritProfile} (hlac : IsLacunary c)
    (C₁ C₂ : MorseComplex c) : SameDifferential C₁ C₂ := by
  intro k i j
  cases hlac k with
  | inl h0 =>
    have hi : i.val < 0 := h0 ▸ i.isLt
    exact False.elim (Nat.not_lt_zero i.val hi)
  | inr h1 =>
    have hj : j.val < 0 := h1 ▸ j.isLt
    exact False.elim (Nat.not_lt_zero j.val hj)

-- Arbitrary differential supported in just one degree, constant on its matrix.
private def oneStep (c : CritProfile) (k : Nat) (s : Int) : MorseComplex c where
  d n _ _ := if n = k then s else 0
  d_sq_zero n i j := by
    by_cases h : n = k
    · have h' : n + 1 ≠ k := by omega
      apply matMul_zero_right
      intro x y
      exact if_neg h'
    · apply matMul_zero_left
      intro x y
      exact if_neg h

private theorem profile_criterion (c : CritProfile) :
    IsLacunary c ↔ ∀ (C₁ C₂ : MorseComplex c), SameDifferential C₁ C₂ := by
  constructor
  · exact fun h => lacunary_rigidity h
  · intro h k
    by_cases h0 : c k = 0
    · exact Or.inl h0
    by_cases h1 : c (k + 1) = 0
    · exact Or.inr h1
    have he := h (oneStep c k 0) (oneStep c k 1) k ⟨0, by omega⟩ ⟨0, by omega⟩
    simp [oneStep] at he

private theorem id_continuation_rigidity {c : CritProfile} {C₁ C₂ : MorseComplex c}
    (Φ : ChainMap C₁ C₂) (hid : ∀ (k : Nat) (i j : Fin (c k)), Φ.map k i j = idMat (c k) i j) :
    SameDifferential C₁ C₂ := by
  intro k i j
  have hcomm := Φ.comm k i j
  rw [matMul_congr (hid k) (fun _ _ => rfl), matMul_idMat_left] at hcomm
  rw [matMul_congr (fun _ _ => rfl) (hid (k + 1)), matMul_idMat_right] at hcomm
  exact hcomm

private theorem perfect_conj_rigidity {c : CritProfile} (C : MorseComplex c)
    (F : InvertibleFamily c) (hperf : IsPerfect C)
    (k : Nat) (i : Fin (c k)) (j : Fin (c (k + 1))) :
    conjDiff C F k i j = C.d k i j := by
  unfold conjDiff
  rw [matMul_zero_left _ _ (fun r s => matMul_zero_right _ _ (hperf k) r s), hperf k i j]

end OMA.P_mo_282262

theorem OMA.solution : type_of% @OMA.S_mo_282262.main := by
  exact ⟨OMA.P_mo_282262.chainIso_homology,
         OMA.P_mo_282262.handleSlide_conj,
         OMA.P_mo_282262.profile_criterion,
         OMA.P_mo_282262.id_continuation_rigidity,
         OMA.P_mo_282262.perfect_conj_rigidity⟩
