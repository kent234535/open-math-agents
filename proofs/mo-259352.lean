import OMAStatements.S_mo_259352

namespace OMA.S_mo_259352

private theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    rw [ih]
    rfl

private theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [sumFin]
    rw [ih]
    omega

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero =>
    dsimp [sumFin]
    exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp [sumFin]
    rw [ih, Int.mul_add]

private theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero =>
    dsimp [sumFin]
    exact (Int.zero_mul c).symm
  | succ k ih =>
    dsimp [sumFin]
    rw [ih, Int.add_mul]

private theorem sumFin_swap (m n : Nat) (F : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => F i j)) =
      sumFin n (fun j => sumFin m (fun i => F i j)) := by
  induction m with
  | zero =>
    dsimp [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    dsimp [sumFin]
    rw [ih (fun i j => F i.castSucc j)]
    exact (sumFin_add n (fun j => sumFin k (fun i => F i.castSucc j))
      (fun j => F ⟨k, Nat.lt_succ_self k⟩ j)).symm

private theorem sumFin_ite_eq {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumFin n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp [sumFin]
    by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi
      have hzero : sumFin k (fun j : Fin k => if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then f j.castSucc else 0) = 0 := by
        trans (sumFin k (fun _ => 0))
        · apply sumFin_congr
          intro j
          have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [Fin.castSucc] at hv
            have := j.isLt
            omega
          simp only [hne, ↓reduceIte]
        · exact sumFin_zero k
      rw [hzero]
      simp only [↓reduceIte]
      omega
    · have hlt : i.val < k := by
        have := i.isLt
        omega
      let i' : Fin k := ⟨i.val, hlt⟩
      have hi : i = i'.castSucc := Fin.ext rfl
      have hlast : i ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro h
        exact hik (congrArg Fin.val h)
      simp only [hlast, ↓reduceIte]
      have hcongr :
          sumFin k (fun j : Fin k => if i = j.castSucc then f j.castSucc else 0) =
          sumFin k (fun j : Fin k => if i' = j then f j.castSucc else 0) := by
        apply sumFin_congr
        intro j
        have heq : (i = j.castSucc) ↔ (i' = j) := by
          constructor
          · intro h
            have hv : i.val = j.val := congrArg Fin.val h
            exact Fin.ext hv
          · intro h
            have hv : i.val = j.val := congrArg Fin.val h
            exact Fin.ext hv
        by_cases h : i' = j
        · rw [if_pos (heq.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (heq.mp h')), if_neg h]
      rw [hcongr, ih i' (fun j => f j.castSucc), ← hi]
      omega

private def transposeMat {n : Nat} (A : IntMat n) : IntMat n :=
  fun i j => A j i

private theorem transpose_idMat (n : Nat) : transposeMat (idMat n) = idMat n := by
  funext i j
  dsimp [transposeMat, idMat]
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

private theorem transpose_matMul {n : Nat} (A B : IntMat n) :
    transposeMat (matMul A B) = matMul (transposeMat B) (transposeMat A) := by
  funext i k
  dsimp [transposeMat, matMul]
  apply sumFin_congr
  intro j
  exact Int.mul_comm (A k j) (B j i)

private theorem matMul_id_left {n : Nat} (A : IntMat n) : matMul (idMat n) A = A := by
  funext i k
  dsimp [matMul, idMat]
  have h : sumFin n (fun j => (if i = j then (1 : Int) else 0) * A j k) =
      sumFin n (fun j => if i = j then A j k else 0) := by
    apply sumFin_congr
    intro j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Int.one_mul]
    · simp only [hij, ↓reduceIte, Int.zero_mul]
  rw [h]
  exact sumFin_ite_eq i (fun j => A j k)

private theorem matMul_assoc {n : Nat} (A B C : IntMat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  dsimp [matMul]
  have h1 :
      sumFin n (fun k => sumFin n (fun j => A i j * B j k) * C k l) =
      sumFin n (fun k => sumFin n (fun j => A i j * (B j k * C k l))) := by
    apply sumFin_congr
    intro k
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro j
    exact Int.mul_assoc (A i j) (B j k) (C k l)
  have h2 :
      sumFin n (fun j => A i j * sumFin n (fun k => B j k * C k l)) =
      sumFin n (fun j => sumFin n (fun k => A i j * (B j k * C k l))) := by
    apply sumFin_congr
    intro j
    exact (sumFin_mul_left n (A i j) (fun k => B j k * C k l)).symm
  rw [h1, h2]
  exact sumFin_swap n n (fun k j => A i j * (B j k * C k l))

private theorem matVec_id {n : Nat} (v : LatticeVec n) : matVec (idMat n) v = v := by
  funext i
  dsimp [matVec, idMat]
  have h : sumFin n (fun j => (if i = j then (1 : Int) else 0) * v j) =
      sumFin n (fun j => if i = j then v j else 0) := by
    apply sumFin_congr
    intro j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Int.one_mul]
    · simp only [hij, ↓reduceIte, Int.zero_mul]
  rw [h]
  exact sumFin_ite_eq i v

private theorem matVec_matMul {n : Nat} (A B : IntMat n) (v : LatticeVec n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  dsimp [matVec, matMul]
  have h1 :
      sumFin n (fun k => sumFin n (fun j => A i j * B j k) * v k) =
      sumFin n (fun k => sumFin n (fun j => A i j * (B j k * v k))) := by
    apply sumFin_congr
    intro k
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro j
    exact Int.mul_assoc (A i j) (B j k) (v k)
  have h2 :
      sumFin n (fun j => A i j * sumFin n (fun k => B j k * v k)) =
      sumFin n (fun j => sumFin n (fun k => A i j * (B j k * v k))) := by
    apply sumFin_congr
    intro j
    exact (sumFin_mul_left n (A i j) (fun k => B j k * v k)).symm
  rw [h1, h2]
  exact sumFin_swap n n (fun k j => A i j * (B j k * v k))

private def GLnZ.id (n : Nat) : GLnZ n where
  mat := idMat n
  inv := idMat n
  mul_inv := matMul_id_left (idMat n)
  inv_mul := matMul_id_left (idMat n)

private def GLnZ.symm {n : Nat} (A : GLnZ n) : GLnZ n where
  mat := A.inv
  inv := A.mat
  mul_inv := A.inv_mul
  inv_mul := A.mul_inv

private def GLnZ.comp {n : Nat} (A B : GLnZ n) : GLnZ n where
  mat := matMul A.mat B.mat
  inv := matMul B.inv A.inv
  mul_inv := by
    rw [matMul_assoc, ← matMul_assoc B.mat B.inv A.inv, B.mul_inv, matMul_id_left, A.mul_inv]
  inv_mul := by
    rw [matMul_assoc, ← matMul_assoc A.inv A.mat B.mat, A.inv_mul, matMul_id_left, B.inv_mul]

private def GLnZ.transpose {n : Nat} (A : GLnZ n) : GLnZ n where
  mat := transposeMat A.mat
  inv := transposeMat A.inv
  mul_inv := by
    rw [← transpose_matMul, A.inv_mul, transpose_idMat]
  inv_mul := by
    rw [← transpose_matMul, A.mul_inv, transpose_idMat]

private theorem pairing_matVec_adj {n : Nat} (A : IntMat n) (m v : LatticeVec n) :
    pairing n (matVec (transposeMat A) m) v = pairing n m (matVec A v) := by
  dsimp [pairing, matVec, transposeMat]
  have h1 :
      sumFin n (fun i => sumFin n (fun j => A j i * m j) * v i) =
      sumFin n (fun i => sumFin n (fun j => m j * (A j i * v i))) := by
    apply sumFin_congr
    intro i
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro j
    rw [Int.mul_comm (A j i) (m j), Int.mul_assoc]
  have h2 :
      sumFin n (fun j => m j * sumFin n (fun i => A j i * v i)) =
      sumFin n (fun j => sumFin n (fun i => m j * (A j i * v i))) := by
    apply sumFin_congr
    intro j
    exact (sumFin_mul_left n (m j) (fun i => A j i * v i)).symm
  rw [h1, h2]
  exact sumFin_swap n n (fun i j => m j * (A j i * v i))

private theorem dualMonoid_submonoid_and_saturated (n : Nat) (σ : RationalCone n) :
    IsSubmonoid n (InDualMonoid n σ) ∧ IsSaturated n (InDualMonoid n σ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v _
    dsimp [pairing]
    have h0 : sumFin n (fun i => (0 : Int) * v i) = 0 := by
      trans (sumFin n (fun _ => 0))
      · apply sumFin_congr
        intro i
        exact Int.zero_mul (v i)
      · exact sumFin_zero n
    rw [h0]
    omega
  · intro u w hu hw v hv
    have hu' := hu v hv
    have hw' := hw v hv
    dsimp [pairing] at hu' hw' ⊢
    have hadd : sumFin n (fun i => (u i + w i) * v i) =
        sumFin n (fun i => u i * v i) + sumFin n (fun i => w i * v i) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro i
      exact Int.add_mul (u i) (w i) (v i)
    rw [hadd]
    omega
  · intro d m hd hdm v hv
    have h1 := hdm v hv
    dsimp [pairing] at h1 ⊢
    have hsmul : sumFin n (fun i => (d : Int) * m i * v i) =
        (d : Int) * sumFin n (fun i => m i * v i) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      exact Int.mul_assoc (d : Int) (m i) (v i)
    rw [hsmul] at h1
    if hge : 0 ≤ sumFin n (fun i => m i * v i) then
      exact hge
    else
      have hneg : sumFin n (fun i => m i * v i) ≤ -1 := by omega
      have hmul : (d : Int) * sumFin n (fun i => m i * v i) ≤ (d : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left hneg (by omega)
      have hd1 : (d : Int) * (-1) ≤ -1 := by omega
      omega

private theorem cuspidal_obstruction :
    IsSubmonoid 1 cuspidalMonoid ∧
      (∃ u v : LatticeVec 1, cuspidalMonoid u ∧ cuspidalMonoid v ∧
        u ⟨0, by omega⟩ - v ⟨0, by omega⟩ = 1) ∧
      ¬ IsSaturated 1 cuspidalMonoid ∧
      ∀ σ : RationalCone 1, ¬ (∀ m : LatticeVec 1, cuspidalMonoid m ↔ InDualMonoid 1 σ m) := by
  have hnotSat : ¬ IsSaturated 1 cuspidalMonoid := by
    intro hsat
    have h1 : cuspidalMonoid (fun _ => 1) := by
      apply hsat 2 (fun _ => 1) (by omega)
      dsimp [cuspidalMonoid]
      omega
    dsimp [cuspidalMonoid] at h1
    omega
  refine ⟨⟨?_, ?_⟩, ?_, hnotSat, ?_⟩
  · exact Or.inl rfl
  · intro u v hu hv
    dsimp [cuspidalMonoid] at hu hv ⊢
    omega
  · refine ⟨fun _ => 3, fun _ => 2, Or.inr (by decide), Or.inr (by decide), rfl⟩
  · intro σ heq
    apply hnotSat
    intro d m hd hdm
    exact (heq m).mpr ((dualMonoid_submonoid_and_saturated 1 σ).2 d m hd ((heq _).mp hdm))

private theorem inDualMonoid_mapCone {n : Nat} (A : GLnZ n) (σ : RationalCone n) (m : LatticeVec n) :
    InDualMonoid n (mapCone A σ) m ↔ InDualMonoid n σ (matVec (transposeMat A.mat) m) := by
  constructor
  · intro h v hv
    rw [pairing_matVec_adj]
    exact h (matVec A.mat v) (List.mem_map_of_mem hv)
  · intro h w hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
    rw [← pairing_matVec_adj]
    exact h v hv

private theorem toricIsoData_iff_fanEquivGL (n : Nat) (F₁ F₂ : Fan n) :
    ToricIsoData n F₁ F₂ ↔ FanEquivGL n F₁ F₂ := by
  constructor
  · rintro ⟨B, h12, h21⟩
    refine ⟨B.transpose, ?_, ?_⟩
    · intro σ₁ hσ₁
      obtain ⟨σ₂, hσ₂, hiff⟩ := h12 σ₁ hσ₁
      refine ⟨σ₂, hσ₂, fun m => ?_⟩
      rw [inDualMonoid_mapCone]
      exact (hiff m).symm
    · intro σ₂ hσ₂
      obtain ⟨σ₁, hσ₁, hiff⟩ := h21 σ₂ hσ₂
      refine ⟨σ₁, hσ₁, fun m => ?_⟩
      rw [inDualMonoid_mapCone]
      exact (hiff m).symm
  · rintro ⟨A, h12, h21⟩
    refine ⟨A.transpose, ?_, ?_⟩
    · intro σ₁ hσ₁
      obtain ⟨σ₂, hσ₂, hsame⟩ := h12 σ₁ hσ₁
      refine ⟨σ₂, hσ₂, fun m => ?_⟩
      have hm := hsame m
      rw [inDualMonoid_mapCone] at hm
      exact hm.symm
    · intro σ₂ hσ₂
      obtain ⟨σ₁, hσ₁, hsame⟩ := h21 σ₂ hσ₂
      refine ⟨σ₁, hσ₁, fun m => ?_⟩
      have hm := hsame m
      rw [inDualMonoid_mapCone] at hm
      exact hm.symm

private theorem fanEquivGL_equiv (n : Nat) :
    (∀ F : Fan n, FanEquivGL n F F) ∧
      (∀ F₁ F₂ : Fan n, FanEquivGL n F₁ F₂ → FanEquivGL n F₂ F₁) ∧
      (∀ F₁ F₂ F₃ : Fan n, FanEquivGL n F₁ F₂ → FanEquivGL n F₂ F₃ → FanEquivGL n F₁ F₃) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F
    refine ⟨GLnZ.id n, ?_, ?_⟩
    · intro σ hσ
      refine ⟨σ, hσ, fun m => ?_⟩
      rw [inDualMonoid_mapCone]
      dsimp [GLnZ.id]
      rw [transpose_idMat, matVec_id]
    · intro σ hσ
      refine ⟨σ, hσ, fun m => ?_⟩
      rw [inDualMonoid_mapCone]
      dsimp [GLnZ.id]
      rw [transpose_idMat, matVec_id]
  · rintro F₁ F₂ ⟨A, h12, h21⟩
    have hsym : ∀ (σ₁ σ₂ : RationalCone n),
        SameCone n (mapCone A σ₁) σ₂ → SameCone n (mapCone A.symm σ₂) σ₁ := by
      intro σ₁ σ₂ hsame m
      rw [inDualMonoid_mapCone]
      have h1 := hsame (matVec (transposeMat A.inv) m)
      rw [inDualMonoid_mapCone] at h1
      rw [← matVec_matMul, ← transpose_matMul, A.inv_mul, transpose_idMat, matVec_id] at h1
      exact h1.symm
    refine ⟨A.symm, ?_, ?_⟩
    · intro σ₂ hσ₂
      obtain ⟨σ₁, hσ₁, hsame⟩ := h21 σ₂ hσ₂
      exact ⟨σ₁, hσ₁, hsym σ₁ σ₂ hsame⟩
    · intro σ₁ hσ₁
      obtain ⟨σ₂, hσ₂, hsame⟩ := h12 σ₁ hσ₁
      exact ⟨σ₂, hσ₂, hsym σ₁ σ₂ hsame⟩
  · rintro F₁ F₂ F₃ ⟨A, h12, h21⟩ ⟨B, h23, h32⟩
    have hcomp : ∀ (σ₁ σ₂ σ₃ : RationalCone n),
        SameCone n (mapCone A σ₁) σ₂ → SameCone n (mapCone B σ₂) σ₃ →
        SameCone n (mapCone (B.comp A) σ₁) σ₃ := by
      intro σ₁ σ₂ σ₃ h1 h2 m
      rw [inDualMonoid_mapCone]
      dsimp [GLnZ.comp]
      rw [transpose_matMul, matVec_matMul]
      have hm1 := h1 (matVec (transposeMat B.mat) m)
      rw [inDualMonoid_mapCone] at hm1
      have hm2 := h2 m
      rw [inDualMonoid_mapCone] at hm2
      exact hm1.trans hm2
    refine ⟨B.comp A, ?_, ?_⟩
    · intro σ₁ hσ₁
      obtain ⟨σ₂, hσ₂, h1⟩ := h12 σ₁ hσ₁
      obtain ⟨σ₃, hσ₃, h2⟩ := h23 σ₂ hσ₂
      exact ⟨σ₃, hσ₃, hcomp σ₁ σ₂ σ₃ h1 h2⟩
    · intro σ₃ hσ₃
      obtain ⟨σ₂, hσ₂, h2⟩ := h32 σ₃ hσ₃
      obtain ⟨σ₁, hσ₁, h1⟩ := h21 σ₂ hσ₂
      exact ⟨σ₁, hσ₁, hcomp σ₁ σ₂ σ₃ h1 h2⟩

private def shearInvMat2 : IntMat 2 :=
  fun i j => if i.val = 0 then (if j.val = 0 then 1 else -1) else if j.val = 1 then 1 else 0

private def shearGL2 : GLnZ 2 where
  mat := shearMat2
  inv := shearInvMat2
  mul_inv := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  inv_mul := by
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl

private theorem fanP2_equiv_sheared :
    FanEquivGL 2 fanP2 fanP2Sheared ∧ ToricIsoData 2 fanP2 fanP2Sheared := by
  have heq : FanEquivGL 2 fanP2 fanP2Sheared := by
    refine ⟨shearGL2, ?_, ?_⟩
    · intro σ hσ
      refine ⟨mapCone shearGL2 σ, ?_, fun _ => Iff.rfl⟩
      exact List.mem_map_of_mem hσ
    · intro τ hτ
      rcases List.mem_map.mp hτ with ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, fun _ => Iff.rfl⟩
  exact ⟨heq, (toricIsoData_iff_fanEquivGL 2 fanP2 fanP2Sheared).mpr heq⟩

private theorem pairing_vec2 (a b x y : Int) :
    pairing 2 (vec2 a b) (vec2 x y) = a * x + b * y := by
  dsimp [pairing, sumFin, vec2]
  omega

private theorem not_sameCone_quad (a b : Int) (q₁ q₂ : RationalCone 2)
    (h1 : InDualMonoid 2 q₁ (vec2 a b)) (h2 : ¬ InDualMonoid 2 q₂ (vec2 a b)) :
    ¬ SameCone 2 q₁ q₂ := by
  intro h
  exact h2 ((h (vec2 a b)).mp h1)

private theorem quad_distinct_01 :
    ¬ SameCone 2 ⟨[vec2 1 0, vec2 0 1]⟩ ⟨[vec2 (-1) 0, vec2 0 1]⟩ := by
  apply not_sameCone_quad 1 1
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 (-1) 0) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem quad_distinct_02 :
    ¬ SameCone 2 ⟨[vec2 1 0, vec2 0 1]⟩ ⟨[vec2 (-1) 0, vec2 0 (-1)]⟩ := by
  apply not_sameCone_quad 1 1
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 (-1) 0) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem quad_distinct_03 :
    ¬ SameCone 2 ⟨[vec2 1 0, vec2 0 1]⟩ ⟨[vec2 1 0, vec2 0 (-1)]⟩ := by
  apply not_sameCone_quad 1 1
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 0 (-1)) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem quad_distinct_12 :
    ¬ SameCone 2 ⟨[vec2 (-1) 0, vec2 0 1]⟩ ⟨[vec2 (-1) 0, vec2 0 (-1)]⟩ := by
  apply not_sameCone_quad (-1) 1
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 0 (-1)) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem quad_distinct_13 :
    ¬ SameCone 2 ⟨[vec2 (-1) 0, vec2 0 1]⟩ ⟨[vec2 1 0, vec2 0 (-1)]⟩ := by
  apply not_sameCone_quad (-1) 1
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 1 0) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem quad_distinct_23 :
    ¬ SameCone 2 ⟨[vec2 (-1) 0, vec2 0 (-1)]⟩ ⟨[vec2 1 0, vec2 0 (-1)]⟩ := by
  apply not_sameCone_quad (-1) (-1)
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [pairing_vec2] <;> omega
  · intro h
    have hv := h (vec2 1 0) (by simp)
    rw [pairing_vec2] at hv
    omega

private theorem sameCone_trans_symm {n : Nat} {a b c : RationalCone n}
    (h1 : SameCone n c a) (h2 : SameCone n c b) : SameCone n a b :=
  fun m => (h1 m).symm.trans (h2 m)

private theorem pigeonhole_4_3 {α : Type} {a b c x0 x1 x2 x3 : α}
    (h0 : x0 = a ∨ x0 = b ∨ x0 = c)
    (h1 : x1 = a ∨ x1 = b ∨ x1 = c)
    (h2 : x2 = a ∨ x2 = b ∨ x2 = c)
    (h3 : x3 = a ∨ x3 = b ∨ x3 = c) :
    x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x1 = x2 ∨ x1 = x3 ∨ x2 = x3 := by
  rcases h0 with rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl <;>
  simp

private theorem fanP2_not_equiv_P1xP1 :
    ¬ FanEquivGL 2 fanP2 fanP1xP1 ∧ ¬ ToricIsoData 2 fanP2 fanP1xP1 := by
  have hne : ¬ FanEquivGL 2 fanP2 fanP1xP1 := by
    rintro ⟨A, _, h21⟩
    obtain ⟨s0, hs0, hq0⟩ := h21 ⟨[vec2 1 0, vec2 0 1]⟩ (by simp [fanP1xP1])
    obtain ⟨s1, hs1, hq1⟩ := h21 ⟨[vec2 (-1) 0, vec2 0 1]⟩ (by simp [fanP1xP1])
    obtain ⟨s2, hs2, hq2⟩ := h21 ⟨[vec2 (-1) 0, vec2 0 (-1)]⟩ (by simp [fanP1xP1])
    obtain ⟨s3, hs3, hq3⟩ := h21 ⟨[vec2 1 0, vec2 0 (-1)]⟩ (by simp [fanP1xP1])
    simp only [fanP2, List.mem_cons, List.not_mem_nil, or_false] at hs0 hs1 hs2 hs3
    rcases pigeonhole_4_3 hs0 hs1 hs2 hs3 with h | h | h | h | h | h
    · rw [h] at hq0; exact quad_distinct_01 (sameCone_trans_symm hq0 hq1)
    · rw [h] at hq0; exact quad_distinct_02 (sameCone_trans_symm hq0 hq2)
    · rw [h] at hq0; exact quad_distinct_03 (sameCone_trans_symm hq0 hq3)
    · rw [h] at hq1; exact quad_distinct_12 (sameCone_trans_symm hq1 hq2)
    · rw [h] at hq1; exact quad_distinct_13 (sameCone_trans_symm hq1 hq3)
    · rw [h] at hq2; exact quad_distinct_23 (sameCone_trans_symm hq2 hq3)
  exact ⟨hne, fun h => hne ((toricIsoData_iff_fanEquivGL 2 fanP2 fanP1xP1).mp h)⟩

end OMA.S_mo_259352

theorem OMA.solution : type_of% @OMA.S_mo_259352.main :=
  ⟨OMA.S_mo_259352.dualMonoid_submonoid_and_saturated,
   OMA.S_mo_259352.cuspidal_obstruction,
   OMA.S_mo_259352.toricIsoData_iff_fanEquivGL,
   OMA.S_mo_259352.fanEquivGL_equiv,
   OMA.S_mo_259352.fanP2_equiv_sheared,
   OMA.S_mo_259352.fanP2_not_equiv_P1xP1⟩
