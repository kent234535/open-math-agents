import OMAStatements.S_mo_47690

/-!
# Complete Constructive Proof for mo-47690

Pure constructive Lean 4 proof (axioms `[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_47690.main`, establishing all four parts:
1. Exact Nakajima dimension identity `repSpaceDim - 2 * gaugeGroupDim = nakajimaDim = <w + mu, v>`,
   Weyl reflection equivariance `mu(reflectDimVec Q k v w, w) = weylReflect Q k (mu(v, w))`,
   and dimension invariance `nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w`;
2. Self-Langlands-duality `C^vee = C^T = C` and transpose pairing `<C v1, v2> = <v1, C^vee v2>`;
3. Swap invariance and exact block quadratic form identity
   `(v, w)^T C^(2) (v, w) = w^T C w - nakajimaDim Q v w` for `doubledCopyQuiver Q = Q box A_2`;
4. Concrete Dynkin type transition on `A_1` (positive definite), `A_2` (affine null vector),
   and `A_3` (strictly indefinite with value `-4`).
-/

namespace OMA.P_mo_47690

open OMA.S_mo_47690

/-! ## Section 1: Finite Sums and Linear Algebra Identities over `Int` -/

private theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

private theorem sumFin_zero {n : Nat} : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private theorem sumFin_single {n : Nat} (k : Fin n) (c : Int) :
    sumFin n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    if hkn : k.val < n then
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      rw [if_neg hne, Int.add_zero]
      have hcongr : sumFin n (fun i : Fin n => if i.castSucc = k then c else 0) =
                    sumFin n (fun i : Fin n => if i = ⟨k.val, hkn⟩ then c else 0) := by
        apply sumFin_congr
        intro i
        if heq : i = ⟨k.val, hkn⟩ then
          have heq' : i.castSucc = k := Fin.ext (by rw [heq]; rfl)
          rw [if_pos heq, if_pos heq']
        else
          have hne' : i.castSucc ≠ k := by
            intro h; apply heq; exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
          rw [if_neg heq, if_neg hne']
      rw [hcongr, ih ⟨k.val, hkn⟩]
    else
      have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [if_pos hkeq.symm]
      have hz : sumFin n (fun i : Fin n => if i.castSucc = k then c else 0) = 0 := by
        have hcongr : sumFin n (fun i : Fin n => if i.castSucc = k then c else 0) =
                      sumFin n (fun _ => 0) := by
          apply sumFin_congr
          intro i
          have hne : i.castSucc ≠ k := by
            intro h
            have hv := congrArg Fin.val h
            have hcs : i.castSucc.val = i.val := rfl
            have := i.isLt
            omega
          rw [if_neg hne]
        rw [hcongr, sumFin_zero]
      rw [hz, Int.zero_add]

private theorem sumFin_comm {m n : Nat} (F : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => F i j)) =
    sumFin n (fun j => sumFin m (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => F i.castSucc j), ← sumFin_add]

private theorem sumFin_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, by omega⟩) +
    sumFin b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [sumFin, Int.add_zero]
    rfl
  | succ b ih =>
    change sumFin (a + b + 1) f = _
    simp only [sumFin]
    rw [ih (fun k => f k.castSucc)]
    have h1 : sumFin a (fun i : Fin a => f (⟨i.val, by omega⟩ : Fin (a + b)).castSucc) =
              sumFin a (fun i : Fin a => f ⟨i.val, by omega⟩) :=
      sumFin_congr (fun _ => rfl)
    have h2 : sumFin b (fun j : Fin b => f (⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc) =
              sumFin b (fun j : Fin b => f ⟨a + j.castSucc.val, by omega⟩) :=
      sumFin_congr (fun _ => rfl)
    rw [h1, h2]
    omega

private theorem dot_comm {n : Nat} (u v : Fin n → Int) : dot u v = dot v u := by
  unfold dot
  apply sumFin_congr
  intro i
  exact Int.mul_comm (u i) (v i)

private theorem dot_add_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (fun i => u1 i + u2 i) v = dot u1 v + dot u2 v := by
  unfold dot
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  exact Int.add_mul (u1 i) (u2 i) (v i)

private theorem dot_sub_left {n : Nat} (u1 u2 v : Fin n → Int) :
    dot (fun i => u1 i - u2 i) v = dot u1 v - dot u2 v := by
  unfold dot
  rw [← sumFin_sub]
  apply sumFin_congr
  intro i
  exact Int.sub_mul (u1 i) (u2 i) (v i)

private theorem dot_add_right {n : Nat} (u v1 v2 : Fin n → Int) :
    dot u (fun i => v1 i + v2 i) = dot u v1 + dot u v2 := by
  rw [dot_comm, dot_add_left, dot_comm v1 u, dot_comm v2 u]

private theorem dot_transpose {n : Nat} (M : Fin n → Fin n → Int) (v1 v2 : Fin n → Int) :
    dot (matVec M v1) v2 = dot v1 (matVec (langlandsDual M) v2) := by
  unfold dot matVec langlandsDual
  have h1 : sumFin n (fun i => sumFin n (fun j => M i j * v1 j) * v2 i) =
            sumFin n (fun i => sumFin n (fun j => (M i j * v1 j) * v2 i)) := by
    apply sumFin_congr
    intro i
    exact (sumFin_mul_right _ _).symm
  have h2 : sumFin n (fun j => v1 j * sumFin n (fun i => M i j * v2 i)) =
            sumFin n (fun j => sumFin n (fun i => v1 j * (M i j * v2 i))) := by
    apply sumFin_congr
    intro j
    exact (sumFin_mul_left _ _).symm
  rw [h1, h2, sumFin_comm]
  apply sumFin_congr
  intro j
  apply sumFin_congr
  intro i
  rw [Int.mul_comm (M i j) (v1 j), Int.mul_assoc]

/-! ## Section 2: Cartan Matrix Identities and Part 1 (Nakajima Dimension & Reflections) -/

private theorem cartan_symm {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    langlandsDual (cartanMatrix Q) i j = cartanMatrix Q i j := by
  unfold langlandsDual cartanMatrix
  if h : j = i then
    rw [if_pos h, if_pos h.symm]
  else
    rw [if_neg h, if_neg (fun h' => h h'.symm), Q.adj_symm j i]

private theorem cartan_eq_two_sub_adj {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix Q i j = (if i = j then 2 else 0) - adjInt Q i j := by
  unfold cartanMatrix adjInt
  if h : i = j then
    rw [if_pos h, if_pos h, h, Q.adj_diag j]
    rfl
  else
    rw [if_neg h, if_neg h]
    omega

private theorem matVec_cartan_eq {n : Nat} (Q : LoopFreeQuiver n) (v : Fin n → Int) (i : Fin n) :
    matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
  unfold matVec
  have h1 : sumFin n (fun j => cartanMatrix Q i j * v j) =
            sumFin n (fun j => (if j = i then 2 * v i else 0) - adjInt Q i j * v j) := by
    apply sumFin_congr
    intro j
    rw [cartan_eq_two_sub_adj, Int.sub_mul]
    if h : j = i then
      rw [if_pos h, if_pos h.symm, h]
    else
      rw [if_neg h, if_neg (fun h' => h h'.symm), Int.zero_mul]
  rw [h1, sumFin_sub, sumFin_single i (2 * v i)]

private theorem quadForm_cartan_eq {n : Nat} (Q : LoopFreeQuiver n) (v : Fin n → Int) :
    quadForm (cartanMatrix Q) v = 2 * dot v v - quadForm (adjInt Q) v := by
  unfold quadForm dot
  have h1 : sumFin n (fun i => v i * matVec (cartanMatrix Q) v i) =
            sumFin n (fun i => 2 * (v i * v i) - v i * matVec (adjInt Q) v i) := by
    apply sumFin_congr
    intro i
    rw [matVec_cartan_eq, Int.mul_sub]
    have hmul : v i * (2 * v i) = 2 * (v i * v i) := by
      rw [Int.mul_left_comm]
    rw [hmul]
  rw [h1, sumFin_sub, sumFin_mul_left]

private theorem reflectDimVec_eq_shift {n : Nat} (Q : LoopFreeQuiver n) (k : Fin n)
    (v w : Fin n → Int) (i : Fin n) :
    reflectDimVec Q k v w i = v i + (if i = k then nakajimaWeight Q v w k else 0) := by
  unfold reflectDimVec nakajimaWeight
  if h : i = k then
    rw [if_pos h, if_pos h, h, matVec_cartan_eq]
    omega
  else
    rw [if_neg h, if_neg h, Int.add_zero]

private theorem matVec_add_single {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int)
    (k : Fin n) (δ : Int) (i : Fin n) :
    matVec M (fun j => v j + (if j = k then δ else 0)) i = matVec M v i + M i k * δ := by
  unfold matVec
  have h1 : sumFin n (fun j => M i j * (v j + (if j = k then δ else 0))) =
            sumFin n (fun j => M i j * v j + (if j = k then M i k * δ else 0)) := by
    apply sumFin_congr
    intro j
    rw [Int.mul_add]
    if h : j = k then
      rw [if_pos h, if_pos h, h]
    else
      rw [if_neg h, if_neg h, Int.mul_zero]
  rw [h1, sumFin_add, sumFin_single k (M i k * δ)]

private theorem dot_single_left {n : Nat} (k : Fin n) (δ : Int) (u : Fin n → Int) :
    dot (fun i => if i = k then δ else 0) u = δ * u k := by
  unfold dot
  have h1 : sumFin n (fun i => (if i = k then δ else 0) * u i) =
            sumFin n (fun i => if i = k then δ * u k else 0) := by
    apply sumFin_congr
    intro i
    if h : i = k then
      rw [if_pos h, if_pos h, h]
    else
      rw [if_neg h, if_neg h, Int.zero_mul]
  rw [h1, sumFin_single k (δ * u k)]

private theorem prove_part1 :
    ∀ (n : Nat) (Q : LoopFreeQuiver n) (v w : Fin n → Int),
      repSpaceDim Q v w - 2 * gaugeGroupDim v = nakajimaDim Q v w ∧
      nakajimaDim Q v w = dot (fun i => w i + nakajimaWeight Q v w i) v ∧
      ∀ (k : Fin n),
        (∀ i, nakajimaWeight Q (reflectDimVec Q k v w) w i =
              weylReflect Q k (nakajimaWeight Q v w) i) ∧
        nakajimaDim Q (reflectDimVec Q k v w) w = nakajimaDim Q v w := by
  intro n Q v w
  have hdim1 : repSpaceDim Q v w - 2 * gaugeGroupDim v = nakajimaDim Q v w := by
    unfold repSpaceDim gaugeGroupDim nakajimaDim
    rw [quadForm_cartan_eq]
    omega
  have hdim2 : nakajimaDim Q v w = dot (fun i => w i + nakajimaWeight Q v w i) v := by
    unfold nakajimaDim nakajimaWeight quadForm
    have hsum : dot (fun i => w i + (w i - matVec (cartanMatrix Q) v i)) v =
                dot (fun i => (w i + w i) - matVec (cartanMatrix Q) v i) v := by
      unfold dot
      apply sumFin_congr
      intro i
      dsimp only
      have : w i + (w i - matVec (cartanMatrix Q) v i) = (w i + w i) - matVec (cartanMatrix Q) v i := by omega
      rw [this]
    rw [hsum, dot_sub_left, dot_add_left, dot_comm w v, dot_comm (matVec (cartanMatrix Q) v) v]
    omega
  refine ⟨hdim1, hdim2, ?_⟩
  intro k
  let δ := nakajimaWeight Q v w k
  let v' := reflectDimVec Q k v w
  have hv'_eq : ∀ i, v' i = v i + (if i = k then δ else 0) :=
    reflectDimVec_eq_shift Q k v w
  have hCv' : ∀ i, matVec (cartanMatrix Q) v' i =
      matVec (cartanMatrix Q) v i + cartanMatrix Q i k * δ := by
    intro i
    have hcongr : matVec (cartanMatrix Q) v' i =
                  matVec (cartanMatrix Q) (fun j => v j + (if j = k then δ else 0)) i := by
      unfold matVec
      apply sumFin_congr
      intro j
      rw [hv'_eq j]
    rw [hcongr, matVec_add_single]
  have hwt : ∀ i, nakajimaWeight Q v' w i = weylReflect Q k (nakajimaWeight Q v w) i := by
    intro i
    unfold nakajimaWeight weylReflect
    rw [hCv' i]
    have hmul : cartanMatrix Q i k * δ = δ * cartanMatrix Q i k := Int.mul_comm _ _
    dsimp only [δ, nakajimaWeight] at hmul ⊢
    omega
  have hinv : nakajimaDim Q v' w = nakajimaDim Q v w := by
    unfold nakajimaDim quadForm
    have hdot_v'w : dot v' w = dot v w + δ * w k := by
      have hcongr : dot v' w = dot (fun i => v i + (if i = k then δ else 0)) w := by
        unfold dot; apply sumFin_congr; intro i; rw [hv'_eq i]
      rw [hcongr, dot_add_left, dot_single_left]
    have hdot_v'Cv' : dot v' (matVec (cartanMatrix Q) v') =
        dot v (matVec (cartanMatrix Q) v) +
        2 * (δ * matVec (cartanMatrix Q) v k) + 2 * (δ * δ) := by
      have hcongr1 : dot v' (matVec (cartanMatrix Q) v') =
                     dot (fun i => v i + (if i = k then δ else 0))
                         (fun i => matVec (cartanMatrix Q) v i + cartanMatrix Q i k * δ) := by
        unfold dot; apply sumFin_congr; intro i; rw [hv'_eq i, hCv' i]
      rw [hcongr1, dot_add_left, dot_add_right, dot_add_right, dot_single_left, dot_single_left]
      have hCkk : cartanMatrix Q k k = 2 := by unfold cartanMatrix; rw [if_pos rfl]
      have hcross : dot v (fun i => cartanMatrix Q i k * δ) = δ * matVec (cartanMatrix Q) v k := by
        unfold dot matVec
        have h1 : sumFin n (fun i => v i * (cartanMatrix Q i k * δ)) =
                  sumFin n (fun i => δ * (cartanMatrix Q k i * v i)) := by
          apply sumFin_congr
          intro i
          have hsym := cartan_symm Q k i
          unfold langlandsDual at hsym
          rw [hsym, Int.mul_comm (cartanMatrix Q k i) δ, ← Int.mul_assoc,
              Int.mul_comm (v i) δ, Int.mul_assoc, Int.mul_comm (v i) (cartanMatrix Q k i)]
        rw [h1, sumFin_mul_left]
      rw [hCkk, hcross]
      have hsq : δ * (2 * δ) = 2 * (δ * δ) := by rw [Int.mul_left_comm]
      rw [hsq]
      omega
    rw [hdot_v'w, hdot_v'Cv']
    have hδ : δ = w k - matVec (cartanMatrix Q) v k := rfl
    have hzero : 2 * (δ * w k) - (2 * (δ * matVec (cartanMatrix Q) v k) + 2 * (δ * δ)) = 0 := by
      have hsub : δ * w k - δ * matVec (cartanMatrix Q) v k = δ * δ := by
        rw [← Int.mul_sub, ← hδ]
      omega
    omega
  exact ⟨hwt, hinv⟩

/-! ## Section 3: Part 2 (Self-Langlands-Duality) -/

private theorem prove_part2 :
    ∀ (n : Nat) (Q : LoopFreeQuiver n),
      (∀ i j, langlandsDual (cartanMatrix Q) i j = cartanMatrix Q i j) ∧
      ∀ (v1 v2 : Fin n → Int),
        dot (matVec (cartanMatrix Q) v1) v2 =
        dot v1 (matVec (langlandsDual (cartanMatrix Q)) v2) := by
  intro n Q
  exact ⟨cartan_symm Q, fun v1 v2 => dot_transpose (cartanMatrix Q) v1 v2⟩

/-! ## Section 4: Part 3 (Attaching a Second Copy of `Q`: `Q box A_2`) -/

private theorem swapIdx_inj {n : Nat} {i j : Fin (n + n)} (h : swapIdx i = swapIdx j) : i = j := by
  have hv := congrArg Fin.val h
  unfold swapIdx at hv
  if hi : i.val < n then
    rw [dif_pos hi] at hv
    if hj : j.val < n then
      rw [dif_pos hj] at hv
      exact Fin.ext (by dsimp only at hv; omega)
    else
      rw [dif_neg hj] at hv
      dsimp only at hv
      omega
  else
    rw [dif_neg hi] at hv
    if hj : j.val < n then
      rw [dif_pos hj] at hv
      dsimp only at hv
      omega
    else
      rw [dif_neg hj] at hv
      exact Fin.ext (by dsimp only at hv; omega)

private theorem doubled_cartan_swap {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin (n + n)) :
    cartanMatrix (doubledCopyQuiver Q) (swapIdx i) (swapIdx j) =
    cartanMatrix (doubledCopyQuiver Q) i j := by
  unfold cartanMatrix
  if hij : i = j then
    rw [if_pos hij, if_pos (congrArg swapIdx hij)]
  else
    have hne : swapIdx i ≠ swapIdx j := fun h => hij (swapIdx_inj h)
    rw [if_neg hij, if_neg hne]
    congr 1
    congr 1
    unfold doubledCopyQuiver swapIdx
    if hi : i.val < n then
      if hj : j.val < n then
        have hi' : ¬ (i.val + n < n) := by omega
        have hj' : ¬ (j.val + n < n) := by omega
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        have heqi : (⟨i.val + n - n, by omega⟩ : Fin n) = ⟨i.val, hi⟩ := Fin.ext (by dsimp only; omega)
        have heqj : (⟨j.val + n - n, by omega⟩ : Fin n) = ⟨j.val, hj⟩ := Fin.ext (by dsimp only; omega)
        rw [heqi, heqj]
      else
        have hi' : ¬ (i.val + n < n) := by omega
        have hj' : j.val - n < n := by omega
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        have h1 : i.val + n - n = i.val := by omega
        rw [h1]
    else
      if hj : j.val < n then
        have hi' : i.val - n < n := by omega
        have hj' : ¬ (j.val + n < n) := by omega
        simp only [hi, hj, hi', hj', ↓reduceDIte]
        have h1 : j.val + n - n = j.val := by omega
        rw [h1]
      else
        have hi' : i.val - n < n := by omega
        have hj' : j.val - n < n := by omega
        simp only [hi, hj, hi', hj', ↓reduceDIte]

private theorem prove_part3 :
    ∀ (n : Nat) (Q : LoopFreeQuiver n),
      (∀ i j, cartanMatrix (doubledCopyQuiver Q) (swapIdx i) (swapIdx j) =
              cartanMatrix (doubledCopyQuiver Q) i j) ∧
      ∀ (v w : Fin n → Int),
        quadForm (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) =
        quadForm (cartanMatrix Q) w - nakajimaDim Q v w := by
  intro n Q
  refine ⟨doubled_cartan_swap Q, ?_⟩
  intro v w
  have htop : ∀ i : Fin n,
      matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) ⟨i.val, by omega⟩ =
      matVec (cartanMatrix Q) v i - w i := by
    intro i
    unfold matVec
    rw [sumFin_split n n]
    have h1 : sumFin n (fun j : Fin n =>
        cartanMatrix (doubledCopyQuiver Q) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *
        joinVec v w ⟨j.val, by omega⟩) =
        sumFin n (fun j : Fin n => cartanMatrix Q i j * v j) := by
      apply sumFin_congr
      intro j
      have hjv : joinVec v w ⟨j.val, by omega⟩ = v j := by
        unfold joinVec; rw [dif_pos j.isLt]
      rw [hjv]
      congr 1
      unfold cartanMatrix doubledCopyQuiver
      dsimp only
      if hij : i = j then
        have hij' : (⟨i.val, by omega⟩ : Fin (n + n)) = ⟨j.val, by omega⟩ := by
          subst hij; rfl
        rw [if_pos hij, if_pos hij']
      else
        have hij' : (⟨i.val, by omega⟩ : Fin (n + n)) ≠ ⟨j.val, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; exact this)
        rw [if_neg hij, if_neg hij', dif_pos i.isLt, dif_pos j.isLt]
    have h2 : sumFin n (fun j : Fin n =>
        cartanMatrix (doubledCopyQuiver Q) ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ *
        joinVec v w ⟨n + j.val, by omega⟩) = -(w i) := by
      have hcongr : sumFin n (fun j : Fin n =>
          cartanMatrix (doubledCopyQuiver Q) ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ *
          joinVec v w ⟨n + j.val, by omega⟩) =
          sumFin n (fun j : Fin n => if j = i then -(w i) else 0) := by
        apply sumFin_congr
        intro j
        have hnotlt : ¬ (n + j.val < n) := by omega
        have hjw : joinVec v w ⟨n + j.val, by omega⟩ = w j := by
          unfold joinVec; rw [dif_neg hnotlt]
          have : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          rw [this]
        have hne : (⟨i.val, by omega⟩ : Fin (n + n)) ≠ ⟨n + j.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := i.isLt; omega
        rw [hjw]
        unfold cartanMatrix doubledCopyQuiver
        dsimp only
        rw [if_neg hne, dif_pos i.isLt, dif_neg hnotlt]
        if hji : j = i then
          have heq : i.val = n + j.val - n := by rw [hji]; omega
          rw [if_pos heq, if_pos hji, hji]
          omega
        else
          have hne' : i.val ≠ n + j.val - n := fun h => hji (Fin.ext (by omega))
          rw [if_neg hne', if_neg hji]
          simp
      rw [hcongr, sumFin_single i (-(w i))]
    rw [h1, h2]
    omega
  have hbot : ∀ i : Fin n,
      matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) ⟨n + i.val, by omega⟩ =
      matVec (cartanMatrix Q) w i - v i := by
    intro i
    unfold matVec
    rw [sumFin_split n n]
    have hnotlti : ¬ (n + i.val < n) := by omega
    have h1 : sumFin n (fun j : Fin n =>
        cartanMatrix (doubledCopyQuiver Q) ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ *
        joinVec v w ⟨j.val, by omega⟩) = -(v i) := by
      have hcongr : sumFin n (fun j : Fin n =>
          cartanMatrix (doubledCopyQuiver Q) ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ *
          joinVec v w ⟨j.val, by omega⟩) =
          sumFin n (fun j : Fin n => if j = i then -(v i) else 0) := by
        apply sumFin_congr
        intro j
        have hjv : joinVec v w ⟨j.val, by omega⟩ = v j := by
          unfold joinVec; rw [dif_pos j.isLt]
        have hne : (⟨n + i.val, by omega⟩ : Fin (n + n)) ≠ ⟨j.val, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := j.isLt; omega
        rw [hjv]
        unfold cartanMatrix doubledCopyQuiver
        dsimp only
        rw [if_neg hne, dif_neg hnotlti, dif_pos j.isLt]
        if hji : j = i then
          have heq : n + i.val - n = j.val := by rw [hji]; omega
          rw [if_pos heq, if_pos hji, hji]
          omega
        else
          have hne' : n + i.val - n ≠ j.val := fun h => hji (Fin.ext (by omega))
          rw [if_neg hne', if_neg hji]
          simp
      rw [hcongr, sumFin_single i (-(v i))]
    have h2 : sumFin n (fun j : Fin n =>
        cartanMatrix (doubledCopyQuiver Q) ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ *
        joinVec v w ⟨n + j.val, by omega⟩) =
        sumFin n (fun j : Fin n => cartanMatrix Q i j * w j) := by
      apply sumFin_congr
      intro j
      have hnotltj : ¬ (n + j.val < n) := by omega
      have hjw : joinVec v w ⟨n + j.val, by omega⟩ = w j := by
        unfold joinVec; rw [dif_neg hnotltj]
        have : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [this]
      rw [hjw]
      congr 1
      unfold cartanMatrix doubledCopyQuiver
      dsimp only
      if hij : i = j then
        have hij' : (⟨n + i.val, by omega⟩ : Fin (n + n)) = ⟨n + j.val, by omega⟩ := by
          subst hij; rfl
        rw [if_pos hij, if_pos hij']
      else
        have hij' : (⟨n + i.val, by omega⟩ : Fin (n + n)) ≠ ⟨n + j.val, by omega⟩ := by
          intro h; apply hij; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)
        rw [if_neg hij, if_neg hij', dif_neg hnotlti, dif_neg hnotltj]
        have heqi : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        have heqj : (⟨n + j.val - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
        rw [heqi, heqj]
    rw [h1, h2]
    omega
  unfold quadForm dot nakajimaDim
  rw [sumFin_split n n]
  have houter1 : sumFin n (fun i : Fin n =>
      joinVec v w ⟨i.val, by omega⟩ *
      matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) ⟨i.val, by omega⟩) =
      sumFin n (fun i : Fin n => v i * matVec (cartanMatrix Q) v i) -
      sumFin n (fun i : Fin n => v i * w i) := by
    rw [← sumFin_sub]
    apply sumFin_congr
    intro i
    have hiv : joinVec v w ⟨i.val, by omega⟩ = v i := by unfold joinVec; rw [dif_pos i.isLt]
    rw [hiv, htop i, Int.mul_sub]
  have houter2 : sumFin n (fun i : Fin n =>
      joinVec v w ⟨n + i.val, by omega⟩ *
      matVec (cartanMatrix (doubledCopyQuiver Q)) (joinVec v w) ⟨n + i.val, by omega⟩) =
      sumFin n (fun i : Fin n => w i * matVec (cartanMatrix Q) w i) -
      sumFin n (fun i : Fin n => v i * w i) := by
    rw [← sumFin_sub]
    apply sumFin_congr
    intro i
    have hnotlti : ¬ (n + i.val < n) := by omega
    have hiw : joinVec v w ⟨n + i.val, by omega⟩ = w i := by
      unfold joinVec; rw [dif_neg hnotlti]
      have : (⟨n + i.val - n, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rw [this]
    rw [hiw, hbot i, Int.mul_sub, Int.mul_comm (w i) (v i)]
  rw [houter1, houter2]
  change (sumFin n fun i => v i * matVec (cartanMatrix Q) v i) - (sumFin n fun i => v i * w i) +
         ((sumFin n fun i => w i * matVec (cartanMatrix Q) w i) - (sumFin n fun i => v i * w i)) =
         (sumFin n fun i => w i * matVec (cartanMatrix Q) w i) -
         (2 * (sumFin n fun i => v i * w i) - (sumFin n fun i => v i * matVec (cartanMatrix Q) v i))
  omega

/-! ## Section 5: Part 4 (Concrete Dynkin Type Transition: `A_1`, `A_2`, `A_3`) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  if h : 0 ≤ a then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg

private theorem int_sq_pos_of_ne_zero (a : Int) (h : a ≠ 0) : 0 < a * a := by
  if hp : 0 < a then
    exact Int.mul_pos hp hp
  else
    have hneg : 0 < -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hsq]
    exact Int.mul_pos hneg hneg

private theorem prove_part4 :
    (nakajimaDim quiverA1 (fun _ => 1) (fun _ => 3) = 4) ∧
    (∀ x : Fin (1 + 1) → Int, (∃ i, x i ≠ 0) →
      0 < quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x) ∧
    (nakajimaDim quiverA2 (fun _ => 1) (fun _ => 1) = 2) ∧
    (∀ i, nakajimaWeight quiverA2 (fun _ => 1) (fun _ => 1) i = 0) ∧
    (quadForm (cartanMatrix (doubledCopyQuiver quiverA2)) (fun _ => 1) = 0) ∧
    (quadForm (cartanMatrix (doubledCopyQuiver quiverA3))
      (joinVec (fun i => if i.val = 1 then 2 else 1) (fun i => if i.val = 1 then 2 else 1)) = -4) := by
  have ha1_pos : ∀ x : Fin (1 + 1) → Int, (∃ i, x i ≠ 0) →
      0 < quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x := by
    intro x ⟨i, hi⟩
    let a := x ⟨0, by decide⟩
    let b := x ⟨1, by decide⟩
    have hform : quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x =
        (a - b) * (a - b) + a * a + b * b := by
      unfold quadForm dot matVec sumFin
      dsimp only [Fin.castSucc, Fin.castLE, cartanMatrix, doubledCopyQuiver, quiverA1]
      have hsub : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have hab : a * b = b * a := Int.mul_comm a b
      change (0 + a * (0 + 2 * a + (-1) * b)) + b * (0 + (-1) * a + 2 * b) =
             (a - b) * (a - b) + a * a + b * b
      rw [hsub, Int.zero_add, Int.zero_add, Int.zero_add,
          Int.mul_add, Int.mul_add,
          Int.mul_left_comm a 2 a, Int.mul_left_comm b 2 b,
          Int.mul_left_comm a (-1) b, Int.mul_left_comm b (-1) a, hab]
      omega
    rw [hform]
    have hsq_ab := int_sq_nonneg (a - b)
    have hsq_a := int_sq_nonneg a
    have hsq_b := int_sq_nonneg b
    match i with
    | ⟨0, _⟩ =>
      have ha_pos : 0 < a * a := int_sq_pos_of_ne_zero a hi
      omega
    | ⟨1, _⟩ =>
      have hb_pos : 0 < b * b := int_sq_pos_of_ne_zero b hi
      omega
  have ha2_wt : ∀ i, nakajimaWeight quiverA2 (fun _ => 1) (fun _ => 1) i = 0 := by
    intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  exact ⟨rfl, ha1_pos, rfl, ha2_wt, rfl, rfl⟩

end OMA.P_mo_47690

theorem OMA.solution : type_of% @OMA.S_mo_47690.main :=
  ⟨OMA.P_mo_47690.prove_part1,
   OMA.P_mo_47690.prove_part2,
   OMA.P_mo_47690.prove_part3,
   OMA.P_mo_47690.prove_part4⟩
