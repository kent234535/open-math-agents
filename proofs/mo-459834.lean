import OMAStatements.S_mo_459834

namespace OMA.S_mo_459834

/-! ### Finite sum lemmas -/

private theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFin]
    rw [sumFin_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFin_zero : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumFin, sumFin_zero n]
    omega

private theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFin_sub : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_sub (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFin_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, c, _ => by simp only [sumFin, Int.mul_zero]
  | n + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_mul_left c (fun i => f i.castSucc), Int.mul_add]

private theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, c => by simp only [sumFin, Int.zero_mul]
  | n + 1, f, c => by
    simp only [sumFin]
    rw [sumFin_mul_right (fun i => f i.castSucc) c, Int.add_mul]

private theorem sumFin_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j))
  | 0, n, _ => by
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | m + 1, n, f => by
    simp only [sumFin]
    rw [sumFin_comm (fun i j => f i.castSucc j)]
    exact (sumFin_add (fun j => sumFin m (fun i => f i.castSucc j))
                      (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)).symm

private theorem sumFin_single : ∀ {n : Nat} (k : Fin n) (f : Fin n → Int),
    (∀ j : Fin n, j ≠ k → f j = 0) → sumFin n f = f k
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    simp only [sumFin]
    rcases Decidable.em (k.val = n) with hkn | hkn
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      subst hk
      have h0 : sumFin n (fun i => f i.castSucc) = 0 := by
        rw [sumFin_congr (fun i => h i.castSucc (by
          intro heq
          have := congrArg (Fin.val : Fin (n + 1) → Nat) heq
          exact Nat.ne_of_lt i.isLt this))]
        exact sumFin_zero n
      rw [h0, Int.zero_add]
    · have hklt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk : k = k'.castSucc := Fin.ext rfl
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 :=
        h ⟨n, Nat.lt_succ_self n⟩ (by
          intro heq
          have := congrArg (Fin.val : Fin (n + 1) → Nat) heq
          exact hkn this.symm)
      rw [hlast, Int.add_zero]
      have hrec : sumFin n (fun i => f i.castSucc) = f k'.castSucc :=
        sumFin_single k' (fun i => f i.castSucc) (fun j hj => h j.castSucc (by
          intro heq
          apply hj
          exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq)))
      rw [hrec, ← hk]

private theorem sumFin_pair : ∀ {n : Nat} (k₁ k₂ : Fin n) (f : Fin n → Int),
    k₁ ≠ k₂ → (∀ j : Fin n, j ≠ k₁ → j ≠ k₂ → f j = 0) →
    sumFin n f = f k₁ + f k₂
  | 0, k₁, _, _, _, _ => Fin.elim0 k₁
  | n + 1, k₁, k₂, f, hne, h => by
    simp only [sumFin]
    rcases Decidable.em (k₁.val = n) with h1 | h1
    · have hk₁ : k₁ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h1
      subst hk₁
      have h2lt : k₂.val < n := by
        have : k₂.val ≠ n := fun heq => hne (Fin.ext heq.symm)
        omega
      let k₂' : Fin n := ⟨k₂.val, h2lt⟩
      have hk₂ : k₂ = k₂'.castSucc := Fin.ext rfl
      have hrec : sumFin n (fun i => f i.castSucc) = f k₂'.castSucc :=
        sumFin_single k₂' (fun i => f i.castSucc) (fun j hj =>
          h j.castSucc
            (fun heq => Nat.ne_of_lt j.isLt (congrArg (Fin.val : Fin (n + 1) → Nat) heq))
            (fun heq => hj (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq))))
      rw [hrec, ← hk₂, Int.add_comm]
    · rcases Decidable.em (k₂.val = n) with h2 | h2
      · have hk₂ : k₂ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h2
        subst hk₂
        have h1lt : k₁.val < n := by omega
        let k₁' : Fin n := ⟨k₁.val, h1lt⟩
        have hk₁ : k₁ = k₁'.castSucc := Fin.ext rfl
        have hrec : sumFin n (fun i => f i.castSucc) = f k₁'.castSucc :=
          sumFin_single k₁' (fun i => f i.castSucc) (fun j hj =>
            h j.castSucc
              (fun heq => hj (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq)))
              (fun heq => Nat.ne_of_lt j.isLt (congrArg (Fin.val : Fin (n + 1) → Nat) heq)))
        rw [hrec, ← hk₁]
      · have h1lt : k₁.val < n := by omega
        have h2lt : k₂.val < n := by omega
        let k₁' : Fin n := ⟨k₁.val, h1lt⟩
        let k₂' : Fin n := ⟨k₂.val, h2lt⟩
        have hk₁ : k₁ = k₁'.castSucc := Fin.ext rfl
        have hk₂ : k₂ = k₂'.castSucc := Fin.ext rfl
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 :=
          h ⟨n, Nat.lt_succ_self n⟩
            (fun heq => h1 (congrArg (Fin.val : Fin (n + 1) → Nat) heq).symm)
            (fun heq => h2 (congrArg (Fin.val : Fin (n + 1) → Nat) heq).symm)
        rw [hlast, Int.add_zero]
        have hne' : k₁' ≠ k₂' := fun heq => hne (Fin.ext (congrArg (Fin.val : Fin n → Nat) heq))
        have hrec := sumFin_pair k₁' k₂' (fun i => f i.castSucc) hne' (fun j hj1 hj2 =>
          h j.castSucc
            (fun heq => hj1 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq)))
            (fun heq => hj2 (Fin.ext (congrArg (Fin.val : Fin (n + 1) → Nat) heq))))
        rw [hrec, ← hk₁, ← hk₂]

private theorem sumFin_nonneg : ∀ {n : Nat} {f : Fin n → Int},
    (∀ i, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
    simp only [sumFin]
    have h1 := sumFin_nonneg (fun i => h i.castSucc)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

private theorem sumFin_ge_single : ∀ {n : Nat} (k : Fin n) {f : Fin n → Int},
    (∀ i, 0 ≤ f i) → f k ≤ sumFin n f
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, f, h => by
    simp only [sumFin]
    rcases Decidable.em (k.val = n) with hkn | hkn
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
      subst hk
      have h1 := sumFin_nonneg (fun i => h i.castSucc)
      omega
    · have hklt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk : k = k'.castSucc := Fin.ext rfl
      have h1 := sumFin_ge_single k' (fun i => h i.castSucc)
      have h2 := h ⟨n, Nat.lt_succ_self n⟩
      rw [hk]
      omega

/-! ### Part 1: Matrix trace duality for the Springer fibre differential -/

private theorem matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc sumFin n (fun k => sumFin n (fun m => A i m * B m k) * C k j)
      = sumFin n (fun k => sumFin n (fun m => A i m * B m k * C k j)) :=
        sumFin_congr (fun k => (sumFin_mul_right (fun m => A i m * B m k) (C k j)).symm)
    _ = sumFin n (fun m => sumFin n (fun k => A i m * B m k * C k j)) := sumFin_comm _
    _ = sumFin n (fun m => sumFin n (fun k => A i m * (B m k * C k j))) :=
        sumFin_congr (fun m => sumFin_congr (fun k => Int.mul_assoc (A i m) (B m k) (C k j)))
    _ = sumFin n (fun m => A i m * sumFin n (fun k => B m k * C k j)) :=
        sumFin_congr (fun m => sumFin_mul_left (A i m) (fun k => B m k * C k j))

private theorem matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [sumFin_comm]
  exact sumFin_congr (fun j => sumFin_congr (fun i => Int.mul_comm (A i j) (B j i)))

private theorem matTrace_mul_projLowerWeak {n : Nat} (Z A : Mat n) (hZ : IsUpper Z) :
    matTrace (matMul Z (projLowerWeak A)) = matTrace (matMul Z A) := by
  simp only [matTrace, matMul, projLowerWeak]
  refine sumFin_congr (fun i => sumFin_congr (fun k => ?_))
  rcases Decidable.em (i.val ≤ k.val) with hik | hik
  · simp [hik]
  · have hki : k.val < i.val := by omega
    rw [hZ i k hki, Int.zero_mul, Int.zero_mul]

private theorem trace_duality {n : Nat} (x Y Z : Mat n)
    (_hx : IsStrictlyUpper x) (_hY : IsStrictlyLower Y) (hZ : IsUpper Z) :
    matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul (matBracket Z x) Y) := by
  rw [springerDiff, matTrace_mul_projLowerWeak Z (matBracket x Y) hZ]
  have hL : matTrace (matMul Z (matBracket x Y)) =
      matTrace (matMul Z (matMul x Y)) - matTrace (matMul Z (matMul Y x)) := by
    simp only [matTrace, matMul, matBracket]
    rw [← sumFin_sub]
    refine sumFin_congr (fun i => ?_)
    rw [← sumFin_sub]
    exact sumFin_congr (fun k => Int.mul_sub (Z i k) (matMul x Y k i) (matMul Y x k i))
  have hR : matTrace (matMul (matBracket Z x) Y) =
      matTrace (matMul (matMul Z x) Y) - matTrace (matMul (matMul x Z) Y) := by
    simp only [matTrace, matMul, matBracket]
    rw [← sumFin_sub]
    refine sumFin_congr (fun i => ?_)
    rw [← sumFin_sub]
    exact sumFin_congr (fun k => Int.sub_mul (matMul Z x i k) (matMul x Z i k) (Y k i))
  rw [hL, hR, matMul_assoc Z x Y]
  have hcyc : matTrace (matMul Z (matMul Y x)) = matTrace (matMul (matMul x Z) Y) := by
    rw [← matMul_assoc Z Y x, matTrace_mul_comm (matMul Z Y) x, ← matMul_assoc x Z Y]
  rw [hcyc]

private theorem matTrace_mul_elemMat {n : Nat} (a b : Fin n) (A : Mat n) :
    matTrace (matMul (elemMat a b) A) = A b a := by
  simp only [matTrace, matMul, elemMat]
  rw [sumFin_single a]
  · rw [sumFin_single b]
    · simp
    · intro k hk
      simp [hk]
  · intro i hi
    rw [sumFin_congr (g := fun _ => 0) (fun k => by simp [hi])]
    exact sumFin_zero n

private theorem springerTangent_iff_orth {n : Nat} (x Y : Mat n)
    (hx : IsStrictlyUpper x) (hY : IsStrictlyLower Y) :
    InSpringerTangent x Y ↔
      ∀ Z : Mat n, IsUpper Z → matTrace (matMul (matBracket Z x) Y) = 0 := by
  constructor
  · intro hT Z hZ
    rw [← trace_duality x Y Z hx hY hZ, hT.2]
    simp only [matTrace, matMul, matZero]
    rw [sumFin_congr (g := fun _ => 0) (fun i => by
      rw [sumFin_congr (g := fun _ => 0) (fun k => Int.mul_zero (Z i k))]
      exact sumFin_zero n)]
    exact sumFin_zero n
  · intro horth
    refine ⟨hY, ?_⟩
    funext i j
    simp only [matZero]
    rcases Decidable.em (j.val ≤ i.val) with hji | hji
    · have hZ : IsUpper (elemMat j i) := by
        intro a b hba
        simp only [elemMat]
        split
        · next h =>
          rcases h with ⟨ha, hb⟩
          subst ha; subst hb; omega
        · rfl
      have h1 := horth (elemMat j i) hZ
      rw [← trace_duality x Y (elemMat j i) hx hY hZ, matTrace_mul_elemMat j i] at h1
      exact h1
    · simp [springerDiff, projLowerWeak, hji]

/-! ### Part 2: Borel conjugacy invariance of superdiagonal support -/

private theorem upper_mul_diag {n : Nat} {b bInv : Mat n}
    (hb : IsUpper b) (hbInv : IsUpper bInv) (hId : matMul b bInv = matId n) (i : Fin n) :
    b i i * bInv i i = 1 := by
  have h := congrFun (congrFun hId i) i
  simp only [matMul, matId, ↓reduceIte] at h
  rw [sumFin_single i] at h
  · exact h
  · intro k hk
    rcases Decidable.em (k.val < i.val) with hki | hki
    · rw [hb i k hki, Int.zero_mul]
    · have hik : i.val < k.val := by
        have : k.val ≠ i.val := fun heq => hk (Fin.ext heq)
        omega
      rw [hbInv k i hik, Int.mul_zero]

private theorem borel_superdiag_entry {n : Nat} {b bInv x : Mat n}
    (hb : IsUpper b) (hbInv : IsUpper bInv) (hx : IsStrictlyUpper x)
    (i : Fin n) (hi : i.val + 1 < n) :
    matMul (matMul b x) bInv i ⟨i.val + 1, hi⟩ =
      b i i * x i ⟨i.val + 1, hi⟩ * bInv ⟨i.val + 1, hi⟩ ⟨i.val + 1, hi⟩ := by
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  have hbx_le : ∀ k : Fin n, k.val ≤ i.val → matMul b x i k = 0 := by
    intro k hk
    simp only [matMul]
    rw [sumFin_congr (fun m => by
      rcases Decidable.em (m.val < i.val) with hmi | hmi
      · rw [hb i m hmi, Int.zero_mul]
      · have hkm : k.val ≤ m.val := by omega
        rw [hx m k hkm, Int.mul_zero])]
    exact sumFin_zero n
  have hbx_i1 : matMul b x i i1 = b i i * x i i1 := by
    simp only [matMul]
    rw [sumFin_single i]
    intro m hm
    rcases Decidable.em (m.val < i.val) with hmi | hmi
    · rw [hb i m hmi, Int.zero_mul]
    · have h1m : i1.val ≤ m.val := by
        have : m.val ≠ i.val := fun heq => hm (Fin.ext heq)
        show i.val + 1 ≤ m.val
        omega
      rw [hx m i1 h1m, Int.mul_zero]
  simp only [matMul]
  change sumFin n (fun k => matMul b x i k * bInv k i1) = b i i * x i i1 * bInv i1 i1
  rw [sumFin_single i1]
  · rw [hbx_i1]
  · intro k hk
    rcases Decidable.em (k.val ≤ i.val) with hki | hki
    · rw [hbx_le k hki, Int.zero_mul]
    · have hi1k : i1.val < k.val := by
        have : k.val ≠ i.val + 1 := fun heq => hk (Fin.ext heq)
        show i.val + 1 < k.val
        omega
      rw [hbInv k i1 hi1k, Int.mul_zero]

private theorem borel_superdiag_inv {n : Nat} (x y : Mat n)
    (hx : IsStrictlyUpper x) (hconj : IsBorelConjugate x y)
    (i : Fin n) (hi : i.val + 1 < n) :
    y i ⟨i.val + 1, hi⟩ = 0 ↔ x i ⟨i.val + 1, hi⟩ = 0 := by
  rcases hconj with ⟨b, bInv, hb, hbInv, hId, _, hxy⟩
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  have heq : y i i1 = b i i * x i i1 * bInv i1 i1 := by
    rw [← hxy]
    exact borel_superdiag_entry hb hbInv hx i hi
  have hd1 : b i i * bInv i i = 1 := upper_mul_diag hb hbInv hId i
  have hd2 : b i1 i1 * bInv i1 i1 = 1 := upper_mul_diag hb hbInv hId i1
  have hb0 : b i i ≠ 0 := by
    intro h0; rw [h0, Int.zero_mul] at hd1; omega
  have hbi0 : bInv i1 i1 ≠ 0 := by
    intro h0; rw [h0, Int.mul_zero] at hd2; omega
  rw [heq]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h2
    · rcases Int.mul_eq_zero.mp h1 with h3 | h4
      · exact absurd h3 hb0
      · exact h4
    · exact absurd h2 hbi0
  · intro h
    rw [h, Int.mul_zero, Int.zero_mul]

/-! ### Part 3: Zero and regular nilpotents -/

private theorem zero_tangent {n : Nat} (Y : Mat n) (hY : IsStrictlyLower Y) :
    InSpringerTangent (matZero n) Y := by
  refine ⟨hY, ?_⟩
  funext i j
  simp only [springerDiff, projLowerWeak, matBracket, matMul, matZero]
  have h1 : sumFin n (fun k => (0 : Int) * Y k j) = 0 := by
    rw [sumFin_congr (fun k => Int.zero_mul (Y k j))]; exact sumFin_zero n
  have h2 : sumFin n (fun k => Y i k * (0 : Int)) = 0 := by
    rw [sumFin_congr (fun k => Int.mul_zero (Y i k))]; exact sumFin_zero n
  rw [h1, h2]
  simp

private theorem regularNilp_strictUpper (n : Nat) : IsStrictlyUpper (regularNilp n) := by
  intro i j hji
  simp only [regularNilp]
  split
  · next h => omega
  · rfl

private theorem regularNilp_pow (n m : Nat) :
    matPow (regularNilp n) m = fun i j => if i.val + m = j.val then 1 else 0 := by
  induction m with
  | zero =>
    funext i j
    simp only [matPow, matId]
    rcases Decidable.em (i = j) with rfl | hne
    · simp
    · have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
      simp [hne, hval]
  | succ m ih =>
    funext i j
    simp only [matPow, ih, matMul, regularNilp]
    rcases Decidable.em (i.val + 1 < n) with hlt | hlt
    · let i1 : Fin n := ⟨i.val + 1, hlt⟩
      rw [sumFin_single i1]
      · simp only [i1, ↓reduceIte, Int.one_mul]
        rcases Decidable.em (i.val + 1 + m = j.val) with h | h
        · have h' : i.val + (m + 1) = j.val := by omega
          simp [h, h']
        · have h' : ¬(i.val + (m + 1) = j.val) := by omega
          simp [h, h']
      · intro k hk
        have hne : i.val + 1 ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [hne]
    · have h0 : sumFin n (fun k => (if i.val + 1 = k.val then (1 : Int) else 0) *
          (if k.val + m = j.val then 1 else 0)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun k => by
          have : i.val + 1 ≠ k.val := by omega
          simp [this])]
        exact sumFin_zero n
      rw [h0]
      have hne : ¬(i.val + (m + 1) = j.val) := by omega
      simp [hne]

private theorem regularNilp_pow_n (n : Nat) : matPow (regularNilp n) n = matZero n := by
  rw [regularNilp_pow]
  funext i j
  have : ¬(i.val + n = j.val) := by omega
  simp [matZero, this]

private theorem regularNilp_mul_left {n : Nat} (Y : Mat n) (i j : Fin n) :
    matMul (regularNilp n) Y i j =
      if h : i.val + 1 < n then Y ⟨i.val + 1, h⟩ j else 0 := by
  simp only [matMul, regularNilp]
  split
  · next hlt =>
    let i1 : Fin n := ⟨i.val + 1, hlt⟩
    rw [sumFin_single i1]
    · simp [i1]
    · intro k hk
      have hne : i.val + 1 ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp [hne]
  · next hlt =>
    rw [sumFin_congr (g := fun _ => 0) (fun k => by
      have : i.val + 1 ≠ k.val := by omega
      simp [this])]
    exact sumFin_zero n

private theorem regularNilp_mul_right {n : Nat} (Y : Mat n) (i j : Fin n) :
    matMul Y (regularNilp n) i j =
      if h : 0 < j.val then Y i ⟨j.val - 1, by omega⟩ else 0 := by
  simp only [matMul, regularNilp]
  split
  · next hpos =>
    let j1 : Fin n := ⟨j.val - 1, by omega⟩
    rw [sumFin_single j1]
    · have heq : j1.val + 1 = j.val := by show j.val - 1 + 1 = j.val; omega
      simp [heq]; rfl
    · intro k hk
      have hne : k.val + 1 ≠ j.val := fun heq => hk (Fin.ext (by show k.val = j.val - 1; omega))
      simp [hne]
  · next hpos =>
    rw [sumFin_congr (g := fun _ => 0) (fun k => by
      have : k.val + 1 ≠ j.val := by omega
      simp [this])]
    exact sumFin_zero n

private theorem regularNilp_tangent_zero {n : Nat} (Y : Mat n)
    (hT : InSpringerTangent (regularNilp n) Y) : Y = matZero n := by
  have hcol : ∀ (m : Nat) (j : Fin n), j.val = m → ∀ a : Fin n, Y a j = 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj a
      rcases Decidable.em (a.val ≤ j.val) with haj | haj
      · exact hT.1 a j haj
      · let i : Fin n := ⟨a.val - 1, by omega⟩
        have hji : j.val ≤ i.val := by show j.val ≤ a.val - 1; omega
        have heq := congrFun (congrFun hT.2 i) j
        simp only [springerDiff, projLowerWeak, hji, ↓reduceIte, matBracket, matZero,
          regularNilp_mul_left, regularNilp_mul_right] at heq
        have hi1 : i.val + 1 < n := by show a.val - 1 + 1 < n; omega
        have hj0 : ¬(0 < j.val) := by omega
        simp only [hi1, hj0, ↓reduceDIte, Int.sub_zero] at heq
        have hai : (⟨i.val + 1, hi1⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
        rw [hai] at heq
        exact heq
    | succ m ih =>
      intro j hj a
      rcases Decidable.em (a.val ≤ j.val) with haj | haj
      · exact hT.1 a j haj
      · let i : Fin n := ⟨a.val - 1, by omega⟩
        have hji : j.val ≤ i.val := by show j.val ≤ a.val - 1; omega
        have heq := congrFun (congrFun hT.2 i) j
        simp only [springerDiff, projLowerWeak, hji, ↓reduceIte, matBracket, matZero,
          regularNilp_mul_left, regularNilp_mul_right] at heq
        have hi1 : i.val + 1 < n := by show a.val - 1 + 1 < n; omega
        have hjpos : 0 < j.val := by omega
        simp only [hi1, hjpos, ↓reduceDIte] at heq
        have hprev : Y i ⟨j.val - 1, by omega⟩ = 0 := ih ⟨j.val - 1, by omega⟩ (by show j.val - 1 = m; omega) i
        rw [hprev, Int.sub_zero] at heq
        have hai : (⟨i.val + 1, hi1⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
        rw [hai] at heq
        exact heq
  funext a j
  exact hcol j.val j rfl a

/-! ### Part 4: Subregular hook type `(n-1, 1)` for all `n ≥ 2` and all `k < n - 1` -/

private theorem subregNilp_strictUpper (n : Nat) (k : Fin (n - 1)) :
    IsStrictlyUpper (subregNilp n k) := by
  intro i j hji
  simp only [subregNilp]
  split
  · next h => rcases h with ⟨h1, _⟩ | ⟨_, _, h1, h2⟩ <;> omega
  · rfl

private def subregLvl (k i : Nat) : Nat :=
  if i ≤ k then i else i - 1

private theorem subregNilp_lvl_step {n : Nat} {k : Fin (n - 1)} {i j : Fin n}
    (hn : 2 ≤ n) (h : subregNilp n k i j ≠ 0) :
    subregLvl k.val j.val = subregLvl k.val i.val + 1 := by
  simp only [subregNilp] at h
  split at h
  · next hcond =>
    simp only [subregLvl]
    rcases hcond with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩
    · rcases Decidable.em (i.val ≤ k.val) with hik | hik
      · have hiklt : i.val < k.val := by omega
        have hjk : j.val ≤ k.val := by omega
        simp [hik, hjk]; omega
      · have hjk : ¬(j.val ≤ k.val) := by omega
        simp [hik, hjk]; omega
    · have hik : i.val ≤ k.val := by omega
      have hjk : ¬(j.val ≤ k.val) := by omega
      simp [hik, hjk]; omega
  · exact absurd rfl h

private theorem subregNilp_pow_lvl {n : Nat} {k : Fin (n - 1)} (hn : 2 ≤ n) :
    ∀ (m : Nat) (i j : Fin n),
      matPow (subregNilp n k) m i j ≠ 0 →
      subregLvl k.val j.val = subregLvl k.val i.val + m
  | 0, i, j, h => by
    simp only [matPow, matId] at h
    split at h
    · next heq => subst heq; omega
    · exact absurd rfl h
  | m + 1, i, j, h => by
    simp only [matPow, matMul] at h
    -- If all summands were 0, the sum would be 0.
    have hex : ∀ r : Fin n,
        (subregNilp n k i r * matPow (subregNilp n k) m r j = 0) ∨
        (subregLvl k.val j.val = subregLvl k.val i.val + (m + 1)) := by
      intro r
      rcases Decidable.em (subregNilp n k i r = 0) with hr1 | hr1
      · left; rw [hr1, Int.zero_mul]
      · rcases Decidable.em (matPow (subregNilp n k) m r j = 0) with hr2 | hr2
        · left; rw [hr2, Int.mul_zero]
        · right
          have h1 := subregNilp_lvl_step hn hr1
          have h2 := subregNilp_pow_lvl hn m r j hr2
          omega
    rcases Decidable.em (subregLvl k.val j.val = subregLvl k.val i.val + (m + 1)) with heq | hne
    · exact heq
    · exfalso
      apply h
      rw [sumFin_congr (fun r => by
        rcases hex r with h0 | hbad
        · exact h0
        · exact absurd hbad hne)]
      exact sumFin_zero n

private theorem subregNilp_pow_zero {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 1) = matZero n := by
  funext i j
  simp only [matZero]
  rcases Decidable.em (matPow (subregNilp n k) (n - 1) i j = 0) with h0 | hne
  · exact h0
  · exfalso
    have hlvl := subregNilp_pow_lvl hn (n - 1) i j hne
    have hbound : subregLvl k.val j.val ≤ n - 2 := by
      simp only [subregLvl]
      split
      · omega
      · omega
    omega

private theorem subregNilp_nonneg {n : Nat} (k : Fin (n - 1)) (i j : Fin n) :
    0 ≤ subregNilp n k i j := by
  simp only [subregNilp]
  split <;> omega

private theorem subregNilp_pow_nonneg {n : Nat} (k : Fin (n - 1)) :
    ∀ (m : Nat) (i j : Fin n), 0 ≤ matPow (subregNilp n k) m i j
  | 0, i, j => by simp only [matPow, matId]; split <;> omega
  | m + 1, i, j => by
    simp only [matPow, matMul]
    exact sumFin_nonneg (fun r => Int.mul_nonneg (subregNilp_nonneg k i r)
                                                 (subregNilp_pow_nonneg k m r j))

private def subregPath (n : Nat) (k : Fin (n - 1)) (t : Nat) : Nat :=
  if k.val = 0 then t + 1
  else if k.val = n - 2 then t
  else if t ≤ k.val then t else t + 1

private theorem subregPath_lt {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) {t : Nat} (ht : t ≤ n - 2) :
    subregPath n k t < n := by
  simp only [subregPath]
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem subregPath_edge {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) {t : Nat}
    (ht : t + 1 ≤ n - 2) :
    subregNilp n k ⟨subregPath n k t, subregPath_lt hn k (by omega)⟩
                   ⟨subregPath n k (t + 1), subregPath_lt hn k ht⟩ = 1 := by
  dsimp only [subregNilp]
  split
  · rfl
  · next hnot =>
    exfalso; apply hnot
    dsimp only [subregPath]
    rcases Decidable.em (k.val = 0) with hk0 | hk0
    · left; rw [if_pos hk0, if_pos hk0]; omega
    · rcases Decidable.em (k.val = n - 2) with hkn | hkn
      · left; rw [if_neg hk0, if_pos hkn, if_neg hk0, if_pos hkn]; omega
      · rw [if_neg hk0, if_neg hkn, if_neg hk0, if_neg hkn]
        rcases Decidable.em (t < k.val) with htk | htk
        · left
          rw [if_pos (by omega : t ≤ k.val), if_pos (by omega : t + 1 ≤ k.val)]
          omega
        · rcases Decidable.em (t = k.val) with hteq | hteq
          · right
            rw [if_pos (by omega : t ≤ k.val), if_neg (by omega : ¬(t + 1 ≤ k.val))]
            omega
          · left
            rw [if_neg (by omega : ¬(t ≤ k.val)), if_neg (by omega : ¬(t + 1 ≤ k.val))]
            omega

private theorem subregNilp_pow_path_ge_one {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    ∀ (m : Nat) (_hm : m ≤ n - 2),
      1 ≤ matPow (subregNilp n k) m
            ⟨subregPath n k (n - 2 - m), subregPath_lt hn k (by omega)⟩
            ⟨subregPath n k (n - 2), subregPath_lt hn k (Nat.le_refl _)⟩
  | 0, _ => by
    simp only [matPow, matId, Nat.sub_zero, ↓reduceIte]
    omega
  | m + 1, hm => by
    simp only [matPow, matMul]
    let mid : Fin n := ⟨subregPath n k (n - 2 - m), subregPath_lt hn k (by omega)⟩
    have hge := sumFin_ge_single mid (f := fun r =>
      subregNilp n k ⟨subregPath n k (n - 2 - (m + 1)), subregPath_lt hn k (by omega)⟩ r *
      matPow (subregNilp n k) m r ⟨subregPath n k (n - 2), subregPath_lt hn k (Nat.le_refl _)⟩)
      (fun r => Int.mul_nonneg (subregNilp_nonneg k _ r) (subregNilp_pow_nonneg k m r _))
    have hidx : n - 2 - (m + 1) + 1 = n - 2 - m := by omega
    have hedge : subregNilp n k ⟨subregPath n k (n - 2 - (m + 1)), subregPath_lt hn k (by omega)⟩ mid = 1 := by
      have h := subregPath_edge hn k (t := n - 2 - (m + 1)) (by omega)
      simp only [hidx] at h
      exact h
    have hih := subregNilp_pow_path_ge_one hn k m (by omega)
    rw [hedge, Int.one_mul] at hge
    dsimp only [mid] at hge
    omega

private theorem subregNilp_pow_ne_zero {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 2) ≠ matZero n := by
  intro heq
  have h1 := subregNilp_pow_path_ge_one hn k (n - 2) (Nat.le_refl _)
  have h2 := congrFun (congrFun heq
    ⟨subregPath n k (n - 2 - (n - 2)), subregPath_lt hn k (by omega)⟩)
    ⟨subregPath n k (n - 2), subregPath_lt hn k (Nat.le_refl _)⟩
  simp only [matZero] at h2
  omega

private theorem subregNilp_mul_left {n : Nat} (k : Fin (n - 1)) (Y : Mat n) (i j : Fin n) :
    matMul (subregNilp n k) Y i j =
      if h1 : i.val ≠ k.val ∧ i.val + 1 < n then Y ⟨i.val + 1, h1.2⟩ j
      else if h2 : 0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val then Y ⟨k.val + 2, h2.2.1⟩ j
      else 0 := by
  simp only [matMul, subregNilp]
  split
  · next h1 =>
    let i1 : Fin n := ⟨i.val + 1, h1.2⟩
    rw [sumFin_single i1]
    · have : (i.val + 1 = i1.val ∧ i.val ≠ k.val) := ⟨rfl, h1.1⟩
      simp [this]
    · intro r hr
      have hne : ¬((i.val + 1 = r.val ∧ i.val ≠ k.val) ∨
          (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ r.val = k.val + 2)) := by
        intro hc
        rcases hc with ⟨ha, _⟩ | ⟨_, _, ha, _⟩
        · exact hr (Fin.ext ha.symm)
        · exact h1.1 ha
      simp [hne]
  · next h1 =>
    split
    · next h2 =>
      let i2 : Fin n := ⟨k.val + 2, h2.2.1⟩
      rw [sumFin_single i2]
      · have : (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ i2.val = k.val + 2) :=
          ⟨h2.1, h2.2.1, h2.2.2, rfl⟩
        simp [this]; rfl
      · intro r hr
        have hne : ¬((i.val + 1 = r.val ∧ i.val ≠ k.val) ∨
            (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ r.val = k.val + 2)) := by
          intro hc
          rcases hc with ⟨_, hb⟩ | ⟨_, _, _, hd⟩
          · exact hb h2.2.2
          · exact hr (Fin.ext hd)
        simp [hne]
    · next h2 =>
      rw [sumFin_congr (g := fun _ => 0) (fun r => by
        have hne : ¬((i.val + 1 = r.val ∧ i.val ≠ k.val) ∨
            (0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val ∧ r.val = k.val + 2)) := by
          intro hc
          rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, hc', _⟩
          · exact h1 ⟨hb, by omega⟩
          · exact h2 ⟨ha, hb, hc'⟩
        simp [hne])]
      exact sumFin_zero n

private theorem subregNilp_mul_right {n : Nat} (k : Fin (n - 1)) (Y : Mat n) (i j : Fin n) :
    matMul Y (subregNilp n k) i j =
      if h1 : 0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2 then
        Y i ⟨k.val + 1, by omega⟩ + Y i ⟨k.val, by omega⟩
      else if h2 : 0 < j.val ∧ j.val ≠ k.val + 1 then
        Y i ⟨j.val - 1, by omega⟩
      else 0 := by
  simp only [matMul, subregNilp]
  split
  · next h1 =>
    let r1 : Fin n := ⟨k.val + 1, by omega⟩
    let r2 : Fin n := ⟨k.val, by omega⟩
    have hne12 : r1 ≠ r2 := by
      intro heq
      have hval : k.val + 1 = k.val := congrArg Fin.val heq
      omega
    rw [sumFin_pair r1 r2 _ hne12]
    · have hc1 : (r1.val + 1 = j.val ∧ r1.val ≠ k.val) := by
        show (k.val + 1 + 1 = j.val ∧ k.val + 1 ≠ k.val); omega
      have hc2 : (0 < k.val ∧ k.val + 2 < n ∧ r2.val = k.val ∧ j.val = k.val + 2) :=
        ⟨h1.1, h1.2.1, rfl, h1.2.2⟩
      simp [hc1, hc2]; rfl
    · intro r hr1 hr2
      have hne : ¬((r.val + 1 = j.val ∧ r.val ≠ k.val) ∨
          (0 < k.val ∧ k.val + 2 < n ∧ r.val = k.val ∧ j.val = k.val + 2)) := by
        intro hc
        rcases hc with ⟨ha, _⟩ | ⟨_, _, hc', _⟩
        · exact hr1 (Fin.ext (by show r.val = k.val + 1; omega))
        · exact hr2 (Fin.ext hc')
      simp [hne]
  · next h1 =>
    split
    · next h2 =>
      let r1 : Fin n := ⟨j.val - 1, by omega⟩
      rw [sumFin_single r1]
      · have hc1 : (r1.val + 1 = j.val ∧ r1.val ≠ k.val) := by
          show (j.val - 1 + 1 = j.val ∧ j.val - 1 ≠ k.val); omega
        simp [hc1]; rfl
      · intro r hr
        have hne : ¬((r.val + 1 = j.val ∧ r.val ≠ k.val) ∨
            (0 < k.val ∧ k.val + 2 < n ∧ r.val = k.val ∧ j.val = k.val + 2)) := by
          intro hc
          rcases hc with ⟨ha, _⟩ | ⟨ha, hb, _, hd⟩
          · exact hr (Fin.ext (by show r.val = j.val - 1; omega))
          · exact h1 ⟨ha, hb, hd⟩
        simp [hne]
    · next h2 =>
      rw [sumFin_congr (g := fun _ => 0) (fun r => by
        have hne : ¬((r.val + 1 = j.val ∧ r.val ≠ k.val) ∨
            (0 < k.val ∧ k.val + 2 < n ∧ r.val = k.val ∧ j.val = k.val + 2)) := by
          intro hc
          rcases hc with ⟨ha, hb⟩ | ⟨ha, hb, _, hd⟩
          · exact h2 ⟨by omega, by omega⟩
          · exact h1 ⟨ha, hb, hd⟩
        simp [hne])]
      exact sumFin_zero n

private theorem subregNilp_tangent_iff {n : Nat} (hn : 2 ≤ n) (k : Fin (n - 1)) (Y : Mat n) :
    InSpringerTangent (subregNilp n k) Y ↔
      ∃ c : Int, Y = matSmul c (elemMat ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩) := by
  let ek1 : Fin n := ⟨k.val + 1, by omega⟩
  let ek0 : Fin n := ⟨k.val, by omega⟩
  constructor
  · intro hT
    refine ⟨Y ek1 ek0, ?_⟩
    -- Helper: extract `[x, Y]_{i, j} = 0` for `j ≤ i`
    have hbr : ∀ i j : Fin n, j.val ≤ i.val →
        matMul (subregNilp n k) Y i j = matMul Y (subregNilp n k) i j := by
      intro i j hji
      have heq := congrFun (congrFun hT.2 i) j
      simp only [springerDiff, projLowerWeak, hji, ↓reduceIte, matBracket, matZero] at heq
      omega
    -- Step 1: For all `j < k`, column `j` of `Y` is identically `0`.
    have hlt_k : ∀ (m : Nat) (j : Fin n), j.val = m → j.val < k.val → ∀ a : Fin n, Y a j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj hjk a
        rcases Decidable.em (a.val ≤ j.val) with haj | haj
        · exact hT.1 a j haj
        · rcases Decidable.em (a.val = k.val + 1) with hak | hak
          · -- First show `Y k j = 0` (since `j < k`, take `i = k - 1`)
            have hYkj : Y ek0 j = 0 := by
              let i : Fin n := ⟨k.val - 1, by omega⟩
              have h := hbr i j (by show j.val ≤ k.val - 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h
              have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show k.val - 1 ≠ k.val ∧ k.val - 1 + 1 < n; omega
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2) := by omega
              have hR2 : ¬(0 < j.val ∧ j.val ≠ k.val + 1) := by omega
              rw [dif_pos hL, dif_neg hR1, dif_neg hR2] at h
              have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = ek0 := Fin.ext (by show k.val - 1 + 1 = k.val; omega)
              rw [heqi] at h; exact h
            -- Now `k = n - 2` vs `k < n - 2`
            let j1 : Fin n := ⟨j.val + 1, by omega⟩
            rcases Decidable.em (k.val + 2 < n) with hk2 | hk2
            · -- `0 < k < n - 2`: use `(k, j+1)` then `(k+1, j+1)`
              have h1 := hbr ek0 j1 (by show j.val + 1 ≤ k.val; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h1
              have hL1 : ¬(ek0.val ≠ k.val ∧ ek0.val + 1 < n) := by simp [ek0]
              have hL2 : 0 < k.val ∧ k.val + 2 < n ∧ ek0.val = k.val := ⟨by omega, hk2, rfl⟩
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j1.val = k.val + 2) := by show ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val + 1 = k.val + 2); omega
              have hR2 : 0 < j1.val ∧ j1.val ≠ k.val + 1 := by show 0 < j.val + 1 ∧ j.val + 1 ≠ k.val + 1; omega
              rw [dif_neg hL1, dif_pos hL2, dif_neg hR1, dif_pos hR2] at h1
              have hj1eq : (⟨j1.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val + 1 - 1 = j.val; omega)
              rw [hj1eq, hYkj] at h1
              have h2 := hbr ek1 j1 (by show j.val + 1 ≤ k.val + 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h2
              have hL1' : ek1.val ≠ k.val ∧ ek1.val + 1 < n := by show k.val + 1 ≠ k.val ∧ k.val + 1 + 1 < n; omega
              rw [dif_pos hL1', dif_neg hR1, dif_pos hR2] at h2
              rw [hj1eq] at h2
              have heq2 : (⟨ek1.val + 1, hL1'.2⟩ : Fin n) = ⟨k.val + 2, hk2⟩ := Fin.ext (by show k.val + 1 + 1 = k.val + 2; omega)
              rw [heq2, h1] at h2
              have haeq : a = ek1 := Fin.ext hak
              rw [haeq]; exact h2.symm
            · -- `k = n - 2`: use `(k+1, j+1)` where left side is 0!
              have h2 := hbr ek1 j1 (by show j.val + 1 ≤ k.val + 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h2
              have hL1' : ¬(ek1.val ≠ k.val ∧ ek1.val + 1 < n) := by show ¬(k.val + 1 ≠ k.val ∧ k.val + 1 + 1 < n); omega
              have hL2' : ¬(0 < k.val ∧ k.val + 2 < n ∧ ek1.val = k.val) := by omega
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j1.val = k.val + 2) := by omega
              have hR2 : 0 < j1.val ∧ j1.val ≠ k.val + 1 := by show 0 < j.val + 1 ∧ j.val + 1 ≠ k.val + 1; omega
              rw [dif_neg hL1', dif_neg hL2', dif_neg hR1, dif_pos hR2] at h2
              have hj1eq : (⟨j1.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val + 1 - 1 = j.val; omega)
              rw [hj1eq] at h2
              have haeq : a = ek1 := Fin.ext hak
              rw [haeq]; exact h2.symm
          · let i : Fin n := ⟨a.val - 1, by omega⟩
            have h := hbr i j (by show j.val ≤ a.val - 1; omega)
            rw [subregNilp_mul_left, subregNilp_mul_right] at h
            have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show a.val - 1 ≠ k.val ∧ a.val - 1 + 1 < n; omega
            have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2) := by omega
            have hR2 : ¬(0 < j.val ∧ j.val ≠ k.val + 1) := by omega
            rw [dif_pos hL, dif_neg hR1, dif_neg hR2] at h
            have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
            rw [heqi] at h; exact h
      | succ m ih =>
        intro j hj hjk a
        have hprev : ∀ b : Fin n, Y b ⟨j.val - 1, by omega⟩ = 0 :=
          ih ⟨j.val - 1, by omega⟩ (by show j.val - 1 = m; omega) (by show j.val - 1 < k.val; omega)
        rcases Decidable.em (a.val ≤ j.val) with haj | haj
        · exact hT.1 a j haj
        · rcases Decidable.em (a.val = k.val + 1) with hak | hak
          · have hYkj : Y ek0 j = 0 := by
              let i : Fin n := ⟨k.val - 1, by omega⟩
              have h := hbr i j (by show j.val ≤ k.val - 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h
              have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show k.val - 1 ≠ k.val ∧ k.val - 1 + 1 < n; omega
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2) := by omega
              have hR2 : 0 < j.val ∧ j.val ≠ k.val + 1 := by omega
              rw [dif_pos hL, dif_neg hR1, dif_pos hR2] at h
              rw [hprev i] at h
              have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = ek0 := Fin.ext (by show k.val - 1 + 1 = k.val; omega)
              rw [heqi] at h; exact h
            let j1 : Fin n := ⟨j.val + 1, by omega⟩
            rcases Decidable.em (k.val + 2 < n) with hk2 | hk2
            · have h1 := hbr ek0 j1 (by show j.val + 1 ≤ k.val; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h1
              have hL1 : ¬(ek0.val ≠ k.val ∧ ek0.val + 1 < n) := by simp [ek0]
              have hL2 : 0 < k.val ∧ k.val + 2 < n ∧ ek0.val = k.val := ⟨by omega, hk2, rfl⟩
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j1.val = k.val + 2) := by show ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val + 1 = k.val + 2); omega
              have hR2 : 0 < j1.val ∧ j1.val ≠ k.val + 1 := by show 0 < j.val + 1 ∧ j.val + 1 ≠ k.val + 1; omega
              rw [dif_neg hL1, dif_pos hL2, dif_neg hR1, dif_pos hR2] at h1
              have hj1eq : (⟨j1.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val + 1 - 1 = j.val; omega)
              rw [hj1eq, hYkj] at h1
              have h2 := hbr ek1 j1 (by show j.val + 1 ≤ k.val + 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h2
              have hL1' : ek1.val ≠ k.val ∧ ek1.val + 1 < n := by show k.val + 1 ≠ k.val ∧ k.val + 1 + 1 < n; omega
              rw [dif_pos hL1', dif_neg hR1, dif_pos hR2] at h2
              rw [hj1eq] at h2
              have heq2 : (⟨ek1.val + 1, hL1'.2⟩ : Fin n) = ⟨k.val + 2, hk2⟩ := Fin.ext (by show k.val + 1 + 1 = k.val + 2; omega)
              rw [heq2, h1] at h2
              have haeq : a = ek1 := Fin.ext hak
              rw [haeq]; exact h2.symm
            · have h2 := hbr ek1 j1 (by show j.val + 1 ≤ k.val + 1; omega)
              rw [subregNilp_mul_left, subregNilp_mul_right] at h2
              have hL1' : ¬(ek1.val ≠ k.val ∧ ek1.val + 1 < n) := by show ¬(k.val + 1 ≠ k.val ∧ k.val + 1 + 1 < n); omega
              have hL2' : ¬(0 < k.val ∧ k.val + 2 < n ∧ ek1.val = k.val) := by omega
              have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j1.val = k.val + 2) := by omega
              have hR2 : 0 < j1.val ∧ j1.val ≠ k.val + 1 := by show 0 < j.val + 1 ∧ j.val + 1 ≠ k.val + 1; omega
              rw [dif_neg hL1', dif_neg hL2', dif_neg hR1, dif_pos hR2] at h2
              have hj1eq : (⟨j1.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by show j.val + 1 - 1 = j.val; omega)
              rw [hj1eq] at h2
              have haeq : a = ek1 := Fin.ext hak
              rw [haeq]; exact h2.symm
          · let i : Fin n := ⟨a.val - 1, by omega⟩
            have h := hbr i j (by show j.val ≤ a.val - 1; omega)
            rw [subregNilp_mul_left, subregNilp_mul_right] at h
            have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show a.val - 1 ≠ k.val ∧ a.val - 1 + 1 < n; omega
            have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2) := by omega
            have hR2 : 0 < j.val ∧ j.val ≠ k.val + 1 := by omega
            rw [dif_pos hL, dif_neg hR1, dif_pos hR2] at h
            rw [hprev i] at h
            have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
            rw [heqi] at h; exact h
    -- Step 2: In column `k`, `Y a ek0 = 0` for all `a ≠ ek1`.
    have hcol_k : ∀ a : Fin n, a ≠ ek1 → Y a ek0 = 0 := by
      intro a ha
      rcases Decidable.em (a.val ≤ k.val) with hak | hak
      · exact hT.1 a ek0 hak
      · have hgt : k.val + 1 < a.val := by
          have : a.val ≠ k.val + 1 := fun heq => ha (Fin.ext heq)
          omega
        let i : Fin n := ⟨a.val - 1, by omega⟩
        have h := hbr i ek0 (by show k.val ≤ a.val - 1; omega)
        rw [subregNilp_mul_left, subregNilp_mul_right] at h
        have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show a.val - 1 ≠ k.val ∧ a.val - 1 + 1 < n; omega
        have hR1 : ¬(0 < k.val ∧ k.val + 2 < n ∧ ek0.val = k.val + 2) := by show ¬(0 < k.val ∧ k.val + 2 < n ∧ k.val = k.val + 2); omega
        rw [dif_pos hL, dif_neg hR1] at h
        have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
        rw [heqi] at h
        split at h
        · next hR2 =>
          have hkpos : 0 < k.val := hR2.1
          have hkk : (⟨ek0.val - 1, by omega⟩ : Fin n) = ⟨k.val - 1, by omega⟩ := rfl
          rw [hkk, hlt_k (k.val - 1) ⟨k.val - 1, by omega⟩ rfl (by show k.val - 1 < k.val; omega) i] at h
          exact h
        · exact h
    -- Step 3: For all `j > k`, column `j` of `Y` is identically `0`.
    have hgt_k : ∀ (m : Nat) (j : Fin n), j.val = m → k.val < j.val → ∀ a : Fin n, Y a j = 0 := by
      intro m
      induction m with
      | zero => intro j hj hkj; omega
      | succ m ih =>
        intro j hj hkj a
        rcases Decidable.em (a.val ≤ j.val) with haj | haj
        · exact hT.1 a j haj
        · let i : Fin n := ⟨a.val - 1, by omega⟩
          have h := hbr i j (by show j.val ≤ a.val - 1; omega)
          rw [subregNilp_mul_left, subregNilp_mul_right] at h
          have hL : i.val ≠ k.val ∧ i.val + 1 < n := by show a.val - 1 ≠ k.val ∧ a.val - 1 + 1 < n; omega
          rw [dif_pos hL] at h
          have heqi : (⟨i.val + 1, hL.2⟩ : Fin n) = a := Fin.ext (by show a.val - 1 + 1 = a.val; omega)
          rw [heqi] at h
          split at h
          · next hR1 =>
            have h1 : Y i ⟨k.val + 1, by omega⟩ = 0 :=
              ih ⟨k.val + 1, by omega⟩ (by show k.val + 1 = m; omega) (by show k.val < k.val + 1; omega) i
            have h2 : Y i ek0 = 0 := hcol_k i (by
              intro heq
              have hval : a.val - 1 = k.val + 1 := congrArg Fin.val heq
              omega)
            have hek0 : (⟨k.val, by omega⟩ : Fin n) = ek0 := rfl
            rw [h1, hek0, h2, Int.add_zero] at h
            exact h
          · split at h
            · next hR2 =>
              have hprev : Y i ⟨j.val - 1, by omega⟩ = 0 :=
                ih ⟨j.val - 1, by omega⟩ (by show j.val - 1 = m; omega) (by show k.val < j.val - 1; omega) i
              rw [hprev] at h
              exact h
            · exact h
    -- Combine Steps 1, 2, 3
    funext a j
    simp only [matSmul, elemMat]
    change Y a j = Y ek1 ek0 * (if a = ek1 ∧ j = ek0 then 1 else 0)
    rcases Decidable.em (a = ek1 ∧ j = ek0) with ⟨rfl, rfl⟩ | hne
    · simp
    · rw [if_neg hne, Int.mul_zero]
      rcases Decidable.em (j.val < k.val) with hjk | hjk
      · exact hlt_k j.val j rfl hjk a
      · rcases Decidable.em (j.val = k.val) with hjeq | hjeq
        · have hj : j = ek0 := Fin.ext hjeq
          subst hj
          have ha : a ≠ ek1 := fun heq => hne ⟨heq, rfl⟩
          exact hcol_k a ha
        · exact hgt_k j.val j rfl (by omega) a
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [matSmul, elemMat]
      split
      · next h =>
        rcases h with ⟨rfl, rfl⟩
        change k.val + 1 ≤ k.val at hij
        omega
      · exact Int.mul_zero c
    · funext i j
      simp only [springerDiff, projLowerWeak, matZero]
      split
      · next hji =>
        simp only [matBracket]
        rw [subregNilp_mul_left, subregNilp_mul_right]
        have hL0 : (if h1 : i.val ≠ k.val ∧ i.val + 1 < n then
            matSmul c (elemMat ek1 ek0) ⟨i.val + 1, h1.2⟩ j
          else if h2 : 0 < k.val ∧ k.val + 2 < n ∧ i.val = k.val then
            matSmul c (elemMat ek1 ek0) ⟨k.val + 2, h2.2.1⟩ j
          else 0) = 0 := by
          split
          · next h1 =>
            simp only [matSmul, elemMat]
            have : ¬((⟨i.val + 1, h1.2⟩ : Fin n) = ek1 ∧ j = ek0) := by
              intro ⟨ha, _⟩
              have hval : i.val + 1 = k.val + 1 := congrArg Fin.val ha
              exact h1.1 (by omega)
            simp [this]
          · split
            · next h2 =>
              simp only [matSmul, elemMat]
              have : ¬((⟨k.val + 2, h2.2.1⟩ : Fin n) = ek1 ∧ j = ek0) := by
                intro ⟨ha, _⟩
                have := congrArg Fin.val ha
                change k.val + 2 = k.val + 1 at this
                omega
              simp [this]
            · rfl
        have hR0 : (if h1 : 0 < k.val ∧ k.val + 2 < n ∧ j.val = k.val + 2 then
            matSmul c (elemMat ek1 ek0) i ⟨k.val + 1, by omega⟩ +
            matSmul c (elemMat ek1 ek0) i ⟨k.val, by omega⟩
          else if h2 : 0 < j.val ∧ j.val ≠ k.val + 1 then
            matSmul c (elemMat ek1 ek0) i ⟨j.val - 1, by omega⟩
          else 0) = 0 := by
          split
          · next h1 =>
            simp only [matSmul, elemMat]
            have ha1 : ¬(i = ek1 ∧ (⟨k.val + 1, by omega⟩ : Fin n) = ek0) := by
              intro ⟨_, hb⟩
              have := congrArg Fin.val hb
              change k.val + 1 = k.val at this
              omega
            have ha2 : ¬(i = ek1 ∧ (⟨k.val, by omega⟩ : Fin n) = ek0) := by
              intro ⟨ha, _⟩
              have := congrArg Fin.val ha
              change i.val = k.val + 1 at this
              omega
            simp [ha1, ha2]
          · split
            · next h2 =>
              simp only [matSmul, elemMat]
              have ha1 : ¬(i = ek1 ∧ (⟨j.val - 1, by omega⟩ : Fin n) = ek0) := by
                intro ⟨_, hb⟩
                have hval : j.val - 1 = k.val := congrArg Fin.val hb
                exact h2.2 (by omega)
              simp [ha1]
            · rfl
        rw [hL0, hR0]
        rfl
      · rfl

private theorem subregNilp_not_conjugate {n : Nat} (hn : 2 ≤ n) (k₁ k₂ : Fin (n - 1))
    (hne : k₁ ≠ k₂) : ¬ IsBorelConjugate (subregNilp n k₁) (subregNilp n k₂) := by
  intro hconj
  let i : Fin n := ⟨k₁.val, by omega⟩
  have hi : i.val + 1 < n := by show k₁.val + 1 < n; omega
  have hiff := borel_superdiag_inv (subregNilp n k₁) (subregNilp n k₂)
    (subregNilp_strictUpper n k₁) hconj i hi
  have h1 : subregNilp n k₁ i ⟨i.val + 1, hi⟩ = 0 := by
    simp only [subregNilp]
    split
    · next hc =>
      exfalso
      rcases hc with ⟨_, hb⟩ | ⟨_, _, _, hd⟩
      · exact hb rfl
      · omega
    · rfl
  have h2 : subregNilp n k₂ i ⟨i.val + 1, hi⟩ = 1 := by
    dsimp only [subregNilp]
    split
    · rfl
    · next hc =>
      exfalso
      apply hc
      left
      exact ⟨rfl, fun heq => hne (Fin.ext heq)⟩
  have h0 := hiff.mpr h1
  rw [h2] at h0
  omega

/-! ### Part 5: Two-row type `(2, 2)` in `sl_4` -/

private theorem fin4_forall (P : Fin 4 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

private theorem mat4_eq {A B : Mat 4}
    (h : ∀ i j : Fin 4, A i j = B i j) : A = B :=
  funext (fun i => funext (fun j => h i j))

private theorem sumFin4 (f : Fin 4 → Int) :
    sumFin 4 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  simp only [sumFin, Int.zero_add]
  rfl

private theorem twoRowC1_strictUpper : IsStrictlyUpper twoRowC1 := by
  intro i j hji
  revert j i
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> (intro hji; revert hji; decide)

private theorem twoRowC2_strictUpper : IsStrictlyUpper twoRowC2 := by
  intro i j hji
  revert j i
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> (intro hji; revert hji; decide)

private theorem twoRowSing_strictUpper : IsStrictlyUpper twoRowSing := by
  intro i j hji
  revert j i
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> (intro hji; revert hji; decide)

private theorem twoRowC1_sq : matPow twoRowC1 2 = matZero 4 := by
  apply mat4_eq
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> decide

private theorem twoRowC2_sq : matPow twoRowC2 2 = matZero 4 := by
  apply mat4_eq
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> decide

private theorem twoRowSing_sq : matPow twoRowSing 2 = matZero 4 := by
  apply mat4_eq
  refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;> decide

private theorem twoRowC1_ne_zero : twoRowC1 ≠ matZero 4 := by
  intro h
  have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  revert h01; decide

private theorem twoRowC2_ne_zero : twoRowC2 ≠ matZero 4 := by
  intro h
  have h12 := congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
  revert h12; decide

private theorem twoRowSing_ne_zero : twoRowSing ≠ matZero 4 := by
  intro h
  have h02 := congrFun (congrFun h ⟨0, by decide⟩) ⟨2, by decide⟩
  revert h02; decide

private theorem twoRowC1_not_conj_C2 : ¬ IsBorelConjugate twoRowC1 twoRowC2 := by
  intro hconj
  have hiff := borel_superdiag_inv twoRowC1 twoRowC2 twoRowC1_strictUpper hconj
    ⟨0, by decide⟩ (by decide)
  have h2 : twoRowC2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by decide
  have h1 := hiff.mp h2
  revert h1; decide

private theorem twoRowC1_tangent_iff (Y : Mat 4) :
    InSpringerTangent twoRowC1 Y ↔
      ∃ a b : Int, Y = matAdd
        (matSmul a (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩))
        (matSmul b (matAdd (elemMat ⟨2, by decide⟩ ⟨0, by decide⟩)
                           (elemMat ⟨3, by decide⟩ ⟨1, by decide⟩))) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  constructor
  · intro hT
    have hL : ∀ i j : Fin 4, i.val ≤ j.val → Y i j = 0 := hT.1
    have eq00 := congrFun (congrFun hT.2 f0) f0
    have eq22 := congrFun (congrFun hT.2 f2) f2
    have eq20 := congrFun (congrFun hT.2 f2) f0
    have eq21 := congrFun (congrFun hT.2 f2) f1
    simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowC1,
      matAdd, elemMat, matZero, f0, f1, f2] at eq00 eq22 eq20 eq21
    refine ⟨Y f2 f1, Y f2 f0, ?_⟩
    apply mat4_eq
    refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
      (simp [matAdd, matSmul, elemMat, f0, f1, f2]; try (first | exact hL _ _ (by decide) | omega))
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      revert j i
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        (intro hij; first | (exfalso; revert hij; decide) | simp [matAdd, matSmul, elemMat])
    · apply mat4_eq
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowC1,
          matAdd, matSmul, elemMat, matZero]

private theorem twoRowC2_tangent_iff (Y : Mat 4) :
    InSpringerTangent twoRowC2 Y ↔
      ∃ a b : Int, Y = matAdd
        (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
        (matSmul b (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  constructor
  · intro hT
    have hL : ∀ i j : Fin 4, i.val ≤ j.val → Y i j = 0 := hT.1
    have eq00 := congrFun (congrFun hT.2 f0) f0
    have eq10 := congrFun (congrFun hT.2 f1) f0
    have eq11 := congrFun (congrFun hT.2 f1) f1
    have eq32 := congrFun (congrFun hT.2 f3) f2
    simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowC2,
      matAdd, elemMat, matZero, f0, f1, f2, f3] at eq00 eq10 eq11 eq32
    refine ⟨Y f1 f0, Y f3 f2, ?_⟩
    apply mat4_eq
    refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
      (simp [matAdd, matSmul, elemMat, f0, f1, f2, f3]; try (first | exact hL _ _ (by decide) | omega))
  · rintro ⟨a, b, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      revert j i
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        (intro hij; first | (exfalso; revert hij; decide) | simp [matAdd, matSmul, elemMat])
    · apply mat4_eq
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowC2,
          matAdd, matSmul, elemMat, matZero]

private theorem twoRowSing_tangent_iff (Y : Mat 4) :
    InSpringerTangent twoRowSing Y ↔
      ∃ a b c : Int, Y = matAdd
        (matAdd (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
                (matSmul b (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩)))
        (matSmul c (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩)) := by
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  constructor
  · intro hT
    have hL : ∀ i j : Fin 4, i.val ≤ j.val → Y i j = 0 := hT.1
    have eq00 := congrFun (congrFun hT.2 f0) f0
    have eq10 := congrFun (congrFun hT.2 f1) f0
    have eq11 := congrFun (congrFun hT.2 f1) f1
    simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowSing,
      matAdd, elemMat, matZero, f0, f1] at eq00 eq10 eq11
    refine ⟨Y f1 f0, Y f2 f1, Y f3 f2, ?_⟩
    apply mat4_eq
    refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
      (simp [matAdd, matSmul, elemMat, f0, f1, f2, f3]; try (first | exact hL _ _ (by decide) | omega))
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      revert j i
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        (intro hij; first | (exfalso; revert hij; decide) | simp [matAdd, matSmul, elemMat])
    · apply mat4_eq
      refine fin4_forall _ ?_ ?_ ?_ ?_ <;> refine fin4_forall _ ?_ ?_ ?_ ?_ <;>
        simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin4, twoRowSing,
          matAdd, matSmul, elemMat, matZero]

end OMA.S_mo_459834

theorem OMA.solution : type_of% @OMA.S_mo_459834.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x Y Z hx hY hZ
    exact OMA.S_mo_459834.trace_duality x Y Z hx hY hZ
  · intro n x Y hx hY
    exact OMA.S_mo_459834.springerTangent_iff_orth x Y hx hY
  · intro n x y hx hconj i hi
    exact OMA.S_mo_459834.borel_superdiag_inv x y hx hconj i hi
  · intro n Y hY
    exact OMA.S_mo_459834.zero_tangent Y hY
  · intro n
    exact ⟨OMA.S_mo_459834.regularNilp_strictUpper n,
           OMA.S_mo_459834.regularNilp_pow_n n,
           fun Y hT => OMA.S_mo_459834.regularNilp_tangent_zero Y hT⟩
  · intro n hn
    refine ⟨fun k => ⟨OMA.S_mo_459834.subregNilp_strictUpper n k,
                      OMA.S_mo_459834.subregNilp_pow_zero hn k,
                      OMA.S_mo_459834.subregNilp_pow_ne_zero hn k,
                      fun Y => OMA.S_mo_459834.subregNilp_tangent_iff hn k Y⟩,
            fun k₁ k₂ hne => OMA.S_mo_459834.subregNilp_not_conjugate hn k₁ k₂ hne⟩
  · exact ⟨OMA.S_mo_459834.twoRowC1_strictUpper,
           OMA.S_mo_459834.twoRowC1_sq,
           OMA.S_mo_459834.twoRowC1_ne_zero,
           OMA.S_mo_459834.twoRowC2_strictUpper,
           OMA.S_mo_459834.twoRowC2_sq,
           OMA.S_mo_459834.twoRowC2_ne_zero,
           OMA.S_mo_459834.twoRowSing_strictUpper,
           OMA.S_mo_459834.twoRowSing_sq,
           OMA.S_mo_459834.twoRowSing_ne_zero,
           OMA.S_mo_459834.twoRowC1_not_conj_C2,
           OMA.S_mo_459834.twoRowC1_tangent_iff,
           OMA.S_mo_459834.twoRowC2_tangent_iff,
           OMA.S_mo_459834.twoRowSing_tangent_iff⟩
