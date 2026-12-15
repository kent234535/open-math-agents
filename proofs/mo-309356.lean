import OMAStatements.S_mo_309356

namespace OMA.P_mo_309356

open OMA.S_mo_309356

/-! ## Section 1: Field Arithmetic, Finite Sums & Algebra Bilinearity -/

private theorem f_add_zero {K : Type} (F : FieldData K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add_cancel {K : Type} (F : FieldData K) (a : K) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

private theorem f_mul_one {K : Type} (F : FieldData K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib {K : Type} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_add_left_cancel {K : Type} (F : FieldData K) {a b c : K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, f_neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_mul_zero {K : Type} (F : FieldData K) (a : K) : F.mul a F.zero = F.zero := by
  apply f_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, f_add_zero]

private theorem f_zero_mul {K : Type} (F : FieldData K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_neg_eq_of_add_eq_zero {K : Type} (F : FieldData K) {a b : K}
    (h : F.add a b = F.zero) : b = F.neg a := by
  apply f_add_left_cancel F (a := a)
  rw [h, F.add_neg_cancel]

private theorem f_mul_neg {K : Type} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_eq_of_add_eq_zero F
  rw [← F.left_distrib, F.add_neg_cancel, f_mul_zero]

private theorem f_neg_mul {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_inv_mul_cancel {K : Type} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_mul_eq_zero {K : Type} (F : FieldData K) {a b : K}
    (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h1
    exact h1

private theorem f_add_assoc_comm {K : Type} (F : FieldData K) (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

private theorem kSumAux_congr {K : Type} (F : FieldData K) {k n : Nat} (h : k ≤ n)
    {f g : Fin n → K} (hfg : ∀ i : Fin n, f i = g i) :
    kSumAux F k n h f = kSumAux F k n h g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [kSumAux, ih (Nat.le_of_succ_le h), hfg]

private theorem kSum_congr {K : Type} (F : FieldData K) {n : Nat}
    {f g : Fin n → K} (hfg : ∀ i : Fin n, f i = g i) :
    kSum F f = kSum F g :=
  kSumAux_congr F (Nat.le_refl n) hfg

private theorem kSumAux_zero {K : Type} (F : FieldData K) {k n : Nat} (h : k ≤ n) :
    kSumAux F k n h (fun _ => F.zero) = F.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [kSumAux, ih (Nat.le_of_succ_le h), F.zero_add]

private theorem kSum_zero {K : Type} (F : FieldData K) {n : Nat} :
    kSum F (fun _ : Fin n => F.zero) = F.zero :=
  kSumAux_zero F (Nat.le_refl n)

private theorem kSumAux_add {K : Type} (F : FieldData K) {k n : Nat} (h : k ≤ n)
    (f g : Fin n → K) :
    kSumAux F k n h (fun i => F.add (f i) (g i)) =
    F.add (kSumAux F k n h f) (kSumAux F k n h g) := by
  induction k with
  | zero => simp only [kSumAux, F.zero_add]
  | succ k ih =>
    simp only [kSumAux, ih (Nat.le_of_succ_le h)]
    exact f_add_assoc_comm F _ _ _ _

private theorem kSum_add {K : Type} (F : FieldData K) {n : Nat} (f g : Fin n → K) :
    kSum F (fun i => F.add (f i) (g i)) = F.add (kSum F f) (kSum F g) :=
  kSumAux_add F (Nat.le_refl n) f g

private theorem kSumAux_mul_left {K : Type} (F : FieldData K) {k n : Nat} (h : k ≤ n)
    (c : K) (f : Fin n → K) :
    kSumAux F k n h (fun i => F.mul c (f i)) = F.mul c (kSumAux F k n h f) := by
  induction k with
  | zero => simp only [kSumAux, f_mul_zero]
  | succ k ih =>
    simp only [kSumAux, ih (Nat.le_of_succ_le h), F.left_distrib]

private theorem kSum_mul_left {K : Type} (F : FieldData K) {n : Nat} (c : K) (f : Fin n → K) :
    kSum F (fun i => F.mul c (f i)) = F.mul c (kSum F f) :=
  kSumAux_mul_left F (Nat.le_refl n) c f

private theorem kSum_mul_right {K : Type} (F : FieldData K) {n : Nat} (f : Fin n → K) (c : K) :
    kSum F (fun i => F.mul (f i) c) = F.mul (kSum F f) c := by
  rw [kSum_congr F (fun i => F.mul_comm (f i) c), kSum_mul_left, F.mul_comm]

private theorem kSumAux_comm {K : Type} (F : FieldData K) {k m n : Nat} (h : k ≤ m)
    (f : Fin m → Fin n → K) :
    kSumAux F k m h (fun i => kSum F (fun j => f i j)) =
    kSum F (fun j => kSumAux F k m h (fun i => f i j)) := by
  induction k with
  | zero => simp only [kSumAux, kSum_zero]
  | succ k ih =>
    simp only [kSumAux, ih (Nat.le_of_succ_le h), kSum_add]

private theorem kSum_comm {K : Type} (F : FieldData K) {m n : Nat} (f : Fin m → Fin n → K) :
    kSum F (fun i => kSum F (fun j => f i j)) = kSum F (fun j => kSum F (fun i => f i j)) :=
  kSumAux_comm F (Nat.le_refl m) f

private theorem kSumAux_ite_eq {K : Type} (F : FieldData K) {k n : Nat} (h : k ≤ n)
    (p : Fin n) (v : K) :
    kSumAux F k n h (fun i => if i = p then v else F.zero) =
    if p.val < k then v else F.zero := by
  induction k with
  | zero => simp [kSumAux]
  | succ k ih =>
    simp only [kSumAux, ih (Nat.le_of_succ_le h)]
    by_cases hlt : p.val < k
    · have hne : (⟨k, h⟩ : Fin n) ≠ p := fun heq => by rw [← heq] at hlt; exact Nat.lt_irrefl k hlt
      have hlt2 : p.val < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
      rw [if_pos hlt, if_neg hne, if_pos hlt2, f_add_zero]
    · by_cases heq : p.val = k
      · have hfin : (⟨k, h⟩ : Fin n) = p := Fin.ext heq.symm
        have hlt2 : p.val < k + 1 := by omega
        rw [if_neg hlt, if_pos hfin, if_pos hlt2, F.zero_add]
      · have hne : (⟨k, h⟩ : Fin n) ≠ p := fun hfin => heq (congrArg Fin.val hfin).symm
        have hlt2 : ¬ (p.val < k + 1) := by omega
        rw [if_neg hlt, if_neg hne, if_neg hlt2, F.zero_add]

private theorem kSum_ite_eq {K : Type} (F : FieldData K) {n : Nat} (p : Fin n) (v : K) :
    kSum F (fun i => if i = p then v else F.zero) = v := by
  unfold kSum
  rw [kSumAux_ite_eq F (Nat.le_refl n) p v, if_pos p.isLt]

private theorem kSum_eq_zero_of_all_zero {K : Type} (F : FieldData K) {n : Nat}
    {f : Fin n → K} (hf : ∀ i, f i = F.zero) : kSum F f = F.zero := by
  rw [kSum_congr F hf, kSum_zero]

private theorem kSum_split {K : Type} (F : FieldData K) (a b : Nat) (f : Fin (a + b) → K) :
    kSum F f =
    F.add (kSum F (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (kSum F (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
  have haux : ∀ (k : Nat) (hk : k ≤ b),
      kSumAux F (a + k) (a + b) (Nat.add_le_add_left hk a) f =
      F.add (kSum F (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
            (kSumAux F k b hk (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [kSumAux, f_add_zero]
      have hsame : ∀ (m : Nat) (hm : m ≤ a),
          kSumAux F m (a + b) (Nat.le_trans hm (Nat.le_add_right a b)) f =
          kSumAux F m a hm (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm => simp only [kSumAux, ihm (Nat.le_of_succ_le hm)]
      exact hsame a (Nat.le_refl a)
    | succ k ih =>
      change F.add (kSumAux F (a + k) (a + b) (Nat.add_le_add_left (Nat.le_of_succ_le hk) a) f) (f ⟨a + k, _⟩) =
        F.add (kSum F (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (F.add (kSumAux F k b (Nat.le_of_succ_le hk) (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)) (f ⟨a + k, _⟩))
      rw [ih (Nat.le_of_succ_le hk), F.add_assoc]
  exact haux b (Nat.le_refl b)

private theorem algMul_zero_left {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (y : Fin d → K) : algMul F A (algZero F d) y = algZero F d := by
  funext k; unfold algMul algZero
  apply kSum_eq_zero_of_all_zero; intro i
  apply kSum_eq_zero_of_all_zero; intro j
  rw [f_zero_mul, f_zero_mul]

private theorem algMul_zero_right {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (x : Fin d → K) : algMul F A x (algZero F d) = algZero F d := by
  funext k; unfold algMul algZero
  apply kSum_eq_zero_of_all_zero; intro i
  apply kSum_eq_zero_of_all_zero; intro j
  rw [f_mul_zero, f_zero_mul]

private theorem algMul_add_left {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (x y z : Fin d → K) :
    algMul F A (algAdd F x y) z = algAdd F (algMul F A x z) (algMul F A y z) := by
  funext k; unfold algMul algAdd
  rw [← kSum_add]
  apply kSum_congr; intro i
  rw [← kSum_add]
  apply kSum_congr; intro j
  rw [f_right_distrib, f_right_distrib]

private theorem algMul_add_right {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (x y z : Fin d → K) :
    algMul F A x (algAdd F y z) = algAdd F (algMul F A x y) (algMul F A x z) := by
  funext k; unfold algMul algAdd
  rw [← kSum_add]
  apply kSum_congr; intro i
  rw [← kSum_add]
  apply kSum_congr; intro j
  rw [F.left_distrib, f_right_distrib]

private theorem algMul_smul_left {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (c : K) (x y : Fin d → K) :
    algMul F A (algSmul F c x) y = algSmul F c (algMul F A x y) := by
  funext k; unfold algMul algSmul
  rw [← kSum_mul_left]
  apply kSum_congr; intro i
  rw [← kSum_mul_left]
  apply kSum_congr; intro j
  rw [F.mul_assoc c (x i) (y j), F.mul_assoc c]

private theorem algMul_smul_right {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (c : K) (x y : Fin d → K) :
    algMul F A x (algSmul F c y) = algSmul F c (algMul F A x y) := by
  funext k; unfold algMul algSmul
  rw [← kSum_mul_left]
  apply kSum_congr; intro i
  rw [← kSum_mul_left]
  apply kSum_congr; intro j
  rw [← F.mul_assoc (x i) c (y j), F.mul_comm (x i) c, F.mul_assoc c (x i) (y j), F.mul_assoc c]

private theorem algMul_stdVec {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (i j k : Fin d) : algMul F A (stdVec F i) (stdVec F j) k = A.sc i j k := by
  unfold algMul stdVec
  rw [kSum_congr F (g := fun a => if a = i then A.sc i j k else F.zero) (fun a => by
    by_cases ha : a = i
    · subst ha
      rw [if_pos rfl, if_pos rfl]
      rw [kSum_congr F (g := fun b => if b = j then A.sc a j k else F.zero) (fun b => by
        by_cases hb : b = j
        · subst hb; rw [if_pos rfl, if_pos rfl, F.one_mul, F.one_mul]
        · rw [if_neg hb, if_neg hb, f_mul_zero, f_zero_mul])]
      exact kSum_ite_eq F j (A.sc a j k)
    · rw [if_neg ha, if_neg ha]
      apply kSum_eq_zero_of_all_zero; intro b
      rw [f_zero_mul, f_zero_mul])]
  exact kSum_ite_eq F i (A.sc i j k)

private theorem kSum_mem_ideal {K : Type} (F : FieldData K) {d n : Nat}
    {A : FinAlg F d} (I : TwoSidedIdeal F A) (f : Fin n → (Fin d → K))
    (hf : ∀ i : Fin n, I.mem (f i)) :
    I.mem (fun k => kSum F (fun i => f i k)) := by
  have haux : ∀ (m : Nat) (hm : m ≤ n), I.mem (fun k => kSumAux F m n hm (fun i => f i k)) := by
    intro m hm
    induction m with
    | zero => exact I.zero_mem
    | succ m ih =>
      exact I.add_mem _ _ (ih (Nat.le_of_succ_le hm)) (hf ⟨m, hm⟩)
  exact haux n (Nat.le_refl n)

private theorem isAssocUnital_of_sc {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (hassoc : ∀ i j l m : Fin d,
      kSum F (fun r => F.mul (A.sc i j r) (A.sc r l m)) =
      kSum F (fun r => F.mul (A.sc i r m) (A.sc j l r)))
    (honeL : ∀ j k : Fin d, kSum F (fun i => F.mul (A.one i) (A.sc i j k)) = if k = j then F.one else F.zero)
    (honeR : ∀ i k : Fin d, kSum F (fun j => F.mul (A.one j) (A.sc i j k)) = if k = i then F.one else F.zero) :
    IsAssocUnital F A := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; funext m; unfold algMul
    have hL :
        kSum F (fun r => kSum F (fun l =>
          F.mul (F.mul (kSum F (fun i => kSum F (fun j => F.mul (F.mul (x i) (y j)) (A.sc i j r)))) (z l)) (A.sc r l m))) =
        kSum F (fun i => kSum F (fun j => kSum F (fun l =>
          F.mul (F.mul (F.mul (x i) (y j)) (z l)) (kSum F (fun r => F.mul (A.sc i j r) (A.sc r l m)))))) := by
      rw [kSum_congr F (fun r => kSum_congr F (fun l => by
        rw [← kSum_mul_right, ← kSum_mul_right]))]
      rw [kSum_congr F (fun r => kSum_comm F _), kSum_comm F]
      apply kSum_congr; intro i
      rw [kSum_congr F (fun r => kSum_congr F (fun l => by
        rw [← kSum_mul_right, ← kSum_mul_right]))]
      rw [kSum_congr F (fun r => kSum_comm F _), kSum_comm F]
      apply kSum_congr; intro j
      rw [kSum_comm F]
      apply kSum_congr; intro l
      rw [← kSum_mul_left]
      apply kSum_congr; intro r
      rw [F.mul_assoc (x i) (y j) (A.sc i j r), F.mul_assoc (x i) _ (z l), F.mul_assoc (x i) _ (A.sc r l m),
          F.mul_assoc (x i) (y j) (z l), F.mul_assoc (x i) _ (F.mul (A.sc i j r) (A.sc r l m))]
      congr 1
      rw [F.mul_assoc (y j) (A.sc i j r) (z l), F.mul_assoc (y j) _ (A.sc r l m),
          F.mul_assoc (y j) (z l) _]
      congr 1
      rw [F.mul_comm (A.sc i j r) (z l), F.mul_assoc]
    have hR :
        kSum F (fun i => kSum F (fun r =>
          F.mul (F.mul (x i) (kSum F (fun j => kSum F (fun l => F.mul (F.mul (y j) (z l)) (A.sc j l r))))) (A.sc i r m))) =
        kSum F (fun i => kSum F (fun j => kSum F (fun l =>
          F.mul (F.mul (F.mul (x i) (y j)) (z l)) (kSum F (fun r => F.mul (A.sc i r m) (A.sc j l r)))))) := by
      apply kSum_congr; intro i
      rw [kSum_congr F (fun r => by rw [← kSum_mul_left, ← kSum_mul_right]), kSum_comm F]
      apply kSum_congr; intro j
      rw [kSum_congr F (fun r => by rw [← kSum_mul_left, ← kSum_mul_right]), kSum_comm F]
      apply kSum_congr; intro l
      rw [← kSum_mul_left]
      apply kSum_congr; intro r
      rw [F.mul_assoc (x i) _ (A.sc i r m), F.mul_assoc (x i) (y j) (z l),
          F.mul_assoc (x i) _ (F.mul (A.sc i r m) (A.sc j l r))]
      congr 1
      rw [F.mul_assoc (y j) (z l) (A.sc j l r), F.mul_assoc (y j) _ (A.sc i r m),
          F.mul_assoc (y j) (z l) _]
      congr 1
      rw [F.mul_assoc (z l) (A.sc j l r) (A.sc i r m), F.mul_comm (A.sc j l r) (A.sc i r m)]
    rw [hL, hR]
    apply kSum_congr; intro i
    apply kSum_congr; intro j
    apply kSum_congr; intro l
    rw [hassoc i j l m]
  · intro x; funext k; unfold algMul
    rw [kSum_comm F]
    rw [kSum_congr F (g := fun j => if j = k then x k else F.zero) (fun j => by
      have h1 : kSum F (fun i => F.mul (F.mul (A.one i) (x j)) (A.sc i j k)) =
          F.mul (x j) (kSum F (fun i => F.mul (A.one i) (A.sc i j k))) := by
        rw [← kSum_mul_left]
        apply kSum_congr; intro i
        rw [F.mul_comm (A.one i) (x j), F.mul_assoc]
      rw [h1, honeL j k]
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl, if_pos rfl, f_mul_one]
      · rw [if_neg (Ne.symm hjk), if_neg hjk, f_mul_zero])]
    exact kSum_ite_eq F k (x k)
  · intro x; funext k; unfold algMul
    rw [kSum_congr F (g := fun i => if i = k then x k else F.zero) (fun i => by
      have h1 : kSum F (fun j => F.mul (F.mul (x i) (A.one j)) (A.sc i j k)) =
          F.mul (x i) (kSum F (fun j => F.mul (A.one j) (A.sc i j k))) := by
        rw [← kSum_mul_left]
        apply kSum_congr; intro j
        rw [F.mul_assoc]
      rw [h1, honeR i k]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, if_pos rfl, f_mul_one]
      · rw [if_neg (Ne.symm hik), if_neg hik, f_mul_zero])]
    exact kSum_ite_eq F k (x k)

/-! ## Section 2: Part 1 — Local Algebras, Zimmermann-Rickard Derived Invariance & `K[x]/(x^n)` -/

private theorem part1a_local_idempotents {K : Type} (F : FieldData K)
    {d : Nat} (A : FinAlg F d) (hA : IsAssocUnital F A) (hloc : IsLocalAlg F A)
    (e : Fin d → K) (he : IsIdempotent F A e) :
    e = algZero F d ∨ e = A.one := by
  rcases hloc with ⟨_, R, hR1, hRiff⟩
  by_cases hu : IsUnitElem F A e
  · right
    rcases hu with ⟨b, _, hba⟩
    have h1 : algMul F A b (algMul F A e e) = algMul F A b e := congrArg (algMul F A b) he
    rw [← hA.1 b e e, hba, hA.2.1 e] at h1
    exact h1
  · left
    have heR : R.mem e := (hRiff e).mpr hu
    let e' : Fin d → K := algAdd F A.one (algSmul F (F.neg F.one) e)
    have hu' : IsUnitElem F A e' := by
      by_cases h : IsUnitElem F A e'
      · exact h
      · exfalso
        have he'R : R.mem e' := (hRiff e').mpr h
        have hsum : algAdd F e e' = A.one := by
          funext k; dsimp only [e', algAdd, algSmul]
          rw [f_neg_mul, F.one_mul, F.add_comm (A.one k), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
        have h1R : R.mem A.one := hsum ▸ R.add_mem e e' heR he'R
        exact hR1 h1R
    rcases hu' with ⟨b, _, hba⟩
    have hprod : algMul F A e' e = algZero F d := by
      dsimp only [e']
      rw [algMul_add_left, hA.2.1 e, algMul_smul_left, he]
      funext k; unfold algAdd algSmul algZero
      rw [f_neg_mul, F.one_mul, F.add_neg_cancel]
    have h1 := congrArg (algMul F A b) hprod
    rw [← hA.1 b e' e, hba, hA.2.1 e, algMul_zero_right] at h1
    exact h1

private theorem find_min_pos_aux (r : Nat → Nat) :
    ∀ (m : Nat), (∃ j, j ≤ m ∧ r j > 0) → ∃ a, r a > 0 ∧ ∀ t, t < a → r t = 0
  | 0, ⟨j, hj, hrj⟩ =>
    ⟨0, by have h0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst h0; exact hrj, fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩
  | m + 1, ⟨j, hj, hrj⟩ =>
    if h : ∃ t, t ≤ m ∧ r t > 0 then
      find_min_pos_aux r m h
    else
      have hjm : j = m + 1 := by
        by_cases hle : j ≤ m
        · exact False.elim (h ⟨j, hle, hrj⟩)
        · omega
      ⟨m + 1, hjm ▸ hrj, fun t ht => by
        by_cases hrt : r t = 0
        · exact hrt
        · exact False.elim (h ⟨t, by omega, Nat.pos_of_ne_zero hrt⟩)⟩

private theorem find_max_pos_aux (r : Nat → Nat) :
    ∀ (m : Nat), (∃ j, j ≤ m ∧ r j > 0) → ∃ b, b ≤ m ∧ r b > 0 ∧ ∀ t, b < t → t ≤ m → r t = 0
  | 0, ⟨j, hj, hrj⟩ =>
    ⟨0, Nat.le_refl 0, by have h0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst h0; exact hrj, fun _ h1 h2 => by omega⟩
  | m + 1, ⟨j, hj, hrj⟩ =>
    if h : r (m + 1) > 0 then
      ⟨m + 1, Nat.le_refl _, h, fun _ h1 h2 => by omega⟩
    else
      have hex : ∃ j', j' ≤ m ∧ r j' > 0 := by
        refine ⟨j, ?_, hrj⟩
        by_cases heq : j = m + 1
        · subst heq; exact False.elim (h hrj)
        · omega
      let ⟨b, hbm, hrb, hmax⟩ := find_max_pos_aux r m hex
      ⟨b, Nat.le_trans hbm (Nat.le_succ m), hrb, fun t hbt htm => by
        by_cases ht : t = m + 1
        · subst ht; omega
        · exact hmax t hbt (by omega)⟩

private theorem algMatNeg_mem_ideal {K : Type} (F : FieldData K) {d p q : Nat}
    {A : FinAlg F d} (R : TwoSidedIdeal F A) (M : Fin p → Fin q → (Fin d → K))
    (hM : ∀ r c, R.mem (M r c)) (r : Fin p) (c : Fin q) :
    R.mem (algMatNeg F M r c) := by
  have heq : algMatNeg F M r c = algSmul F (F.neg F.one) (M r c) := by
    funext k; unfold algMatNeg algSmul; rw [f_neg_mul, F.one_mul]
  rw [heq]; exact R.smul_mem _ _ (hM r c)

private theorem algMatMul_mem_ideal_left {K : Type} (F : FieldData K) {d p q r : Nat}
    {A : FinAlg F d} (R : TwoSidedIdeal F A)
    (M : Fin p → Fin q → (Fin d → K)) (N : Fin q → Fin r → (Fin d → K))
    (hM : ∀ i l, R.mem (M i l)) (i : Fin p) (j : Fin r) :
    R.mem (algMatMul F A M N i j) := by
  exact kSum_mem_ideal F R (fun l => algMul F A (M i l) (N l j)) (fun l => R.right_mul_mem _ _ (hM i l))

private theorem algMatMul_mem_ideal_right {K : Type} (F : FieldData K) {d p q r : Nat}
    {A : FinAlg F d} (R : TwoSidedIdeal F A)
    (M : Fin p → Fin q → (Fin d → K)) (N : Fin q → Fin r → (Fin d → K))
    (hN : ∀ l j, R.mem (N l j)) (i : Fin p) (j : Fin r) :
    R.mem (algMatMul F A M N i j) := by
  exact kSum_mem_ideal F R (fun l => algMul F A (M i l) (N l j)) (fun l => R.left_mul_mem _ _ (hN l j))

private theorem part1b_zimmermann_rickard {K : Type} (F : FieldData K)
    {d : Nat} (A : FinAlg F d) (R : TwoSidedIdeal F A)
    (_hA : IsAssocUnital F A) (hR1 : ¬ R.mem A.one)
    (C : FreeComplex F A) (hmin : IsMinimalComplex F A R C) (htilt : HasNoPosSelfExt F A C)
    (i j : Nat) (hi : C.rank i > 0) (hj : C.rank j > 0) : i = j := by
  by_cases hij : i = j
  · exact hij
  · exfalso
    have hile : i ≤ C.hi := by
      by_cases h : C.hi < i
      · have := C.bounded_hi i h; omega
      · omega
    have hjle : j ≤ C.hi := by
      by_cases h : C.hi < j
      · have := C.bounded_hi j h; omega
      · omega
    rcases find_min_pos_aux C.rank C.hi ⟨i, hile, hi⟩ with ⟨a, hra, hmin_a⟩
    rcases find_max_pos_aux C.rank C.hi ⟨i, hile, hi⟩ with ⟨b, _, hrb, hmax_b_le⟩
    have hmax_b : ∀ t, b < t → C.rank t = 0 := by
      intro t hbt
      by_cases hle : t ≤ C.hi
      · exact hmax_b_le t hbt hle
      · exact C.bounded_hi t (by omega)
    have hab : a < b := by
      have hai : a ≤ i := by
        by_cases h : i < a
        · have := hmin_a i h; omega
        · omega
      have haj : a ≤ j := by
        by_cases h : j < a
        · have := hmin_a j h; omega
        · omega
      have hib : i ≤ b := by
        by_cases h : b < i
        · have := hmax_b i h; omega
        · omega
      have hjb : j ≤ b := by
        by_cases h : b < j
        · have := hmax_b j h; omega
        · omega
      omega
    let k : Nat := b - a
    have hkpos : k > 0 := by omega
    have hka : k + a = b := by omega
    let f : ChainMapShift F A C k := {
      map := fun m r c =>
        if m = a then (if r.val = 0 ∧ c.val = 0 then A.one else algZero F d) else algZero F d
      comm := fun m => by
        funext r c
        by_cases hma : m = a
        · subst hma
          have h0 : C.rank (k + (m + 1)) = 0 := hmax_b (k + (m + 1)) (by omega)
          exact False.elim (Nat.not_lt_zero r.val (h0 ▸ r.isLt))
        · by_cases hma1 : m + 1 = a
          · have h0 : C.rank m = 0 := hmin_a m (by omega)
            exact False.elim (Nat.not_lt_zero c.val (h0 ▸ c.isLt))
          · funext t; unfold algMatMul
            rw [kSum_eq_zero_of_all_zero F (fun l => by
              simp only [if_neg hma]; rw [algMul_zero_right]; rfl)]
            rw [kSum_eq_zero_of_all_zero F (fun l => by
              simp only [if_neg hma1]; rw [algMul_zero_left]; rfl)]
    }
    rcases htilt k hkpos f with ⟨h, h0, hsucc⟩
    have hra0 : 0 < C.rank a := hra
    have hrb0 : 0 < C.rank (k + a) := by rw [hka]; exact hrb
    have hfa : f.map a ⟨0, hrb0⟩ ⟨0, hra0⟩ = A.one := by
      dsimp only [f]; rw [if_pos rfl, if_pos ⟨rfl, rfl⟩]
    have hmem : R.mem (f.map a ⟨0, hrb0⟩ ⟨0, hra0⟩) := by
      cases a with
      | zero =>
        rw [h0]
        exact algMatMul_mem_ideal_right F R (h 0) (C.diff 0) (fun l c => hmin 0 l c) ⟨0, hrb0⟩ ⟨0, hra0⟩
      | succ a' =>
        rw [hsucc a']
        apply R.add_mem
        · apply algMatMul_mem_ideal_left F R (shiftDiff F A C k a') (h a')
          intro r c
          unfold shiftDiff
          split
          · exact hmin (k + a') r c
          · exact algMatNeg_mem_ideal F R (C.diff (k + a')) (fun r' c' => hmin (k + a') r' c') r c
        · exact algMatMul_mem_ideal_right F R (h (a' + 1)) (C.diff (a' + 1))
            (fun l c => hmin (a' + 1) l c) ⟨0, hrb0⟩ ⟨0, hra0⟩
    rw [hfa] at hmem
    exact hR1 hmem

private theorem truncPoly_isAssocUnital {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1) :
    IsAssocUnital F (truncPolyAlg F n hn) := by
  apply isAssocUnital_of_sc
  · intro i j l m
    by_cases hsum : i.val + j.val + l.val = m.val
    · have hij : i.val + j.val < n := by omega
      have hjl : j.val + l.val < n := by omega
      rw [kSum_congr F (g := fun r : Fin n => if r = ⟨i.val + j.val, hij⟩ then F.one else F.zero) (fun r => by
        unfold truncPolyAlg; dsimp only
        by_cases hr : r = ⟨i.val + j.val, hij⟩
        · subst hr; rw [if_pos rfl, if_pos rfl, if_pos hsum, F.one_mul]
        · have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          rw [if_neg hne, if_neg hr, f_zero_mul])]
      rw [kSum_ite_eq F ⟨i.val + j.val, hij⟩ F.one]
      rw [kSum_congr F (g := fun r : Fin n => if r = ⟨j.val + l.val, hjl⟩ then F.one else F.zero) (fun r => by
        unfold truncPolyAlg; dsimp only
        by_cases hr : r = ⟨j.val + l.val, hjl⟩
        · subst hr
          have h1 : i.val + (j.val + l.val) = m.val := by omega
          rw [if_pos h1, if_pos rfl, if_pos rfl, F.one_mul]
        · have hne : j.val + l.val ≠ r.val := fun h => hr (Fin.ext h.symm)
          rw [if_neg hne, if_neg hr, f_mul_zero])]
      rw [kSum_ite_eq F ⟨j.val + l.val, hjl⟩ F.one]
    · rw [kSum_eq_zero_of_all_zero F (fun r => by
        unfold truncPolyAlg; dsimp only
        by_cases h1 : i.val + j.val = r.val
        · have h2 : r.val + l.val ≠ m.val := by omega
          rw [if_pos h1, if_neg h2, f_mul_zero]
        · rw [if_neg h1, f_zero_mul])]
      rw [kSum_eq_zero_of_all_zero F (fun r => by
        unfold truncPolyAlg; dsimp only
        by_cases h2 : j.val + l.val = r.val
        · have h1 : i.val + r.val ≠ m.val := by omega
          rw [if_neg h1, f_zero_mul]
        · rw [if_neg h2, f_mul_zero])]
  · intro j k
    unfold truncPolyAlg stdVec; dsimp only
    rw [kSum_congr F (g := fun i : Fin n => if i = ⟨0, hn⟩ then (if k = j then F.one else F.zero) else F.zero) (fun i => by
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; rw [if_pos rfl, if_pos rfl, F.one_mul]
        by_cases hkj : k = j
        · subst hkj; rw [if_pos rfl, if_pos (Nat.zero_add _)]
        · have hne : 0 + j.val ≠ k.val := fun h => hkj (Fin.ext (by omega))
          rw [if_neg hkj, if_neg hne]
      · rw [if_neg hi, if_neg hi, f_zero_mul])]
    exact kSum_ite_eq F ⟨0, hn⟩ _
  · intro i k
    unfold truncPolyAlg stdVec; dsimp only
    rw [kSum_congr F (g := fun j : Fin n => if j = ⟨0, hn⟩ then (if k = i then F.one else F.zero) else F.zero) (fun j => by
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; rw [if_pos rfl, if_pos rfl, F.one_mul]
        by_cases hki : k = i
        · subst hki; rw [if_pos rfl, if_pos (Nat.add_zero _)]
        · have hne : i.val + 0 ≠ k.val := fun h => hki (Fin.ext (by omega))
          rw [if_neg hki, if_neg hne]
      · rw [if_neg hj, if_neg hj, f_zero_mul])]
    exact kSum_ite_eq F ⟨0, hn⟩ _

private theorem truncPoly_mul_comm {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1)
    (x y : Fin n → K) :
    algMul F (truncPolyAlg F n hn) x y = algMul F (truncPolyAlg F n hn) y x := by
  funext k; unfold algMul truncPolyAlg; dsimp only
  rw [kSum_comm F]
  apply kSum_congr; intro j
  apply kSum_congr; intro i
  rw [F.mul_comm (x i) (y j), Nat.add_comm i.val j.val]

private theorem truncPoly_mul_coord {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1)
    (x y : Fin n → K) (k : Fin n) :
    algMul F (truncPolyAlg F n hn) x y k =
    kSumAux F (k.val + 1) n k.isLt (fun i =>
      if h : i.val ≤ k.val then F.mul (x i) (y ⟨k.val - i.val, by omega⟩) else F.zero) := by
  unfold algMul truncPolyAlg; dsimp only
  have hinner : ∀ i : Fin n,
      kSum F (fun j : Fin n => F.mul (F.mul (x i) (y j)) (if i.val + j.val = k.val then F.one else F.zero)) =
      if h : i.val ≤ k.val then F.mul (x i) (y ⟨k.val - i.val, by omega⟩) else F.zero := by
    intro i
    by_cases hle : i.val ≤ k.val
    · rw [dif_pos hle]
      let p : Fin n := ⟨k.val - i.val, by omega⟩
      rw [kSum_congr F (g := fun j : Fin n => if j = p then F.mul (x i) (y p) else F.zero) (fun j => by
        by_cases hj : j = p
        · subst hj
          have hsum : i.val + p.val = k.val := by dsimp only [p]; omega
          rw [if_pos hsum, if_pos rfl, f_mul_one]
        · have hne : i.val + j.val ≠ k.val := fun h => hj (Fin.ext (by dsimp only [p]; omega))
          rw [if_neg hne, if_neg hj, f_mul_zero])]
      exact kSum_ite_eq F p (F.mul (x i) (y p))
    · rw [dif_neg hle]
      apply kSum_eq_zero_of_all_zero; intro j
      have hne : i.val + j.val ≠ k.val := by omega
      rw [if_neg hne, f_mul_zero]
  rw [kSum_congr F hinner]
  have htail : ∀ (m : Nat) (hm : m ≤ n), k.val + 1 ≤ m →
      kSumAux F m n hm (fun i => if h : i.val ≤ k.val then F.mul (x i) (y ⟨k.val - i.val, by omega⟩) else F.zero) =
      kSumAux F (k.val + 1) n k.isLt (fun i => if h : i.val ≤ k.val then F.mul (x i) (y ⟨k.val - i.val, by omega⟩) else F.zero) := by
    intro m hm hkm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases heq : m + 1 = k.val + 1
      · have hm_eq : m = k.val := Nat.succ.inj heq
        subst hm_eq; rfl
      · simp only [kSumAux]
        have hnot : ¬ m ≤ k.val := by omega
        rw [dif_neg hnot, f_add_zero]
        exact ih (Nat.le_of_succ_le hm) (by omega)
  exact htail n (Nat.le_refl n) k.isLt

private def truncPolyInvCoeff {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1)
    (a : Fin n → K) : (k : Nat) → k < n → K
  | 0, _ => F.inv (a ⟨0, hn⟩)
  | k + 1, hk =>
    F.neg (F.mul (F.inv (a ⟨0, hn⟩))
      (kSumAux F (k + 1) n (Nat.le_of_lt hk) (fun i =>
        if h : i.val ≤ k then
          F.mul (a ⟨k + 1 - i.val, by omega⟩) (truncPolyInvCoeff F n hn a i.val i.isLt)
        else F.zero)))

private theorem truncPoly_isLocal {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1) :
    IsLocalAlg F (truncPolyAlg F n hn) := by
  have hmul0 : ∀ x y : Fin n → K,
      algMul F (truncPolyAlg F n hn) x y ⟨0, hn⟩ = F.mul (x ⟨0, hn⟩) (y ⟨0, hn⟩) := by
    intro x y
    rw [truncPoly_mul_coord]
    simp only [kSumAux, F.zero_add, Nat.le_refl, ↓reduceDIte, Nat.sub_zero]
  constructor
  · intro h
    have h0 := congrFun h ⟨0, hn⟩
    unfold truncPolyAlg stdVec algZero at h0; simp at h0
    exact F.zero_ne_one h0.symm
  · let R : TwoSidedIdeal F (truncPolyAlg F n hn) := {
      mem := fun x => x ⟨0, hn⟩ = F.zero
      zero_mem := rfl
      add_mem := fun x y hx hy => by unfold algAdd; rw [hx, hy, F.zero_add]
      smul_mem := fun c x hx => by unfold algSmul; rw [hx, f_mul_zero]
      left_mul_mem := fun a x hx => by rw [hmul0, hx, f_mul_zero]
      right_mul_mem := fun x a hx => by rw [hmul0, hx, f_zero_mul]
    }
    refine ⟨R, ?_, ?_⟩
    · dsimp only [R]; unfold truncPolyAlg stdVec; simp; exact F.zero_ne_one.symm
    · intro a
      constructor
      · intro ha0 ⟨b, hab, _⟩
        have h0 := congrFun hab ⟨0, hn⟩
        rw [hmul0, ha0, f_zero_mul] at h0
        unfold truncPolyAlg stdVec at h0; simp at h0
        exact F.zero_ne_one h0
      · intro hnotu
        by_cases ha0 : a ⟨0, hn⟩ = F.zero
        · exact ha0
        · exfalso; apply hnotu
          let b : Fin n → K := fun k => truncPolyInvCoeff F n hn a k.val k.isLt
          have hab : algMul F (truncPolyAlg F n hn) a b = (truncPolyAlg F n hn).one := by
            funext k
            rw [truncPoly_mul_comm, truncPoly_mul_coord]
            cases k with
            | mk kv hkv =>
            cases kv with
            | zero =>
              simp only [kSumAux, F.zero_add, Nat.le_refl, ↓reduceDIte, Nat.sub_zero, b, truncPolyInvCoeff]
              rw [f_inv_mul_cancel F ha0]
              unfold truncPolyAlg stdVec; simp
            | succ m =>
              have hkne : (⟨m + 1, hkv⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h => Nat.succ_ne_zero m (congrArg Fin.val h)
              dsimp only [truncPolyAlg, stdVec]; rw [if_neg hkne]
              have hsplit :
                  kSumAux F (m + 1 + 1) n hkv (fun i => if h : i.val ≤ m + 1 then F.mul (b i) (a ⟨m + 1 - i.val, by omega⟩) else F.zero) =
                  F.add
                    (kSumAux F (m + 1) n (Nat.le_of_lt hkv) (fun i =>
                      if h : i.val ≤ m then F.mul (a ⟨m + 1 - i.val, by omega⟩) (b i) else F.zero))
                    (F.mul (b ⟨m + 1, hkv⟩) (a ⟨0, hn⟩)) := by
                change F.add (kSumAux F (m + 1) n (Nat.le_of_lt hkv) (fun i => if h : i.val ≤ m + 1 then F.mul (b i) (a ⟨m + 1 - i.val, by omega⟩) else F.zero)) _ = _
                simp only [Nat.le_refl, ↓reduceDIte, Nat.sub_self]
                congr 1
                have hcong : ∀ (r : Nat) (hr : r ≤ m + 1),
                    kSumAux F r n (Nat.le_trans hr (Nat.le_of_lt hkv))
                      (fun i => if h : i.val ≤ m + 1 then F.mul (b i) (a ⟨m + 1 - i.val, by omega⟩) else F.zero) =
                    kSumAux F r n (Nat.le_trans hr (Nat.le_of_lt hkv))
                      (fun i => if h : i.val ≤ m then F.mul (a ⟨m + 1 - i.val, by omega⟩) (b i) else F.zero) := by
                  intro r hr
                  induction r with
                  | zero => rfl
                  | succ r ihr =>
                    simp only [kSumAux, ihr (Nat.le_of_succ_le hr)]
                    congr 1
                    have hrm : r ≤ m := by omega
                    have hrk : r ≤ m + 1 := by omega
                    rw [dif_pos hrk, dif_pos hrm, F.mul_comm]
                exact hcong (m + 1) (Nat.le_refl _)
              rw [hsplit]
              have hb_succ : b ⟨m + 1, hkv⟩ =
                  F.neg (F.mul (F.inv (a ⟨0, hn⟩))
                    (kSumAux F (m + 1) n (Nat.le_of_lt hkv) (fun i =>
                      if h : i.val ≤ m then F.mul (a ⟨m + 1 - i.val, by omega⟩) (b i) else F.zero))) := by
                simp only [b, truncPolyInvCoeff]
              rw [hb_succ, f_neg_mul, F.mul_assoc, F.mul_comm (kSumAux _ _ _ _ _) (a ⟨0, hn⟩), ← F.mul_assoc,
                  f_inv_mul_cancel F ha0, F.one_mul, F.add_neg_cancel]
          exact ⟨b, hab, by rw [truncPoly_mul_comm]; exact hab⟩

private theorem part1d_non_rigid {K : Type} (F : FieldData K) (n a : Nat)
    (_hn : n ≥ 2) (ha1 : 1 ≤ a) (han : a < n) : ¬ Ext1TruncPolyZero F n a := by
  intro hext
  let v : Fin a → K := stdVec F ⟨a - 1, by omega⟩
  have hker : mulByXPower F a (n - a) v = algZero F a := by
    funext k
    unfold mulByXPower algZero
    by_cases hge : n - a ≤ k.val
    · rw [dif_pos hge]
      unfold v stdVec
      have hne : (⟨k.val - (n - a), by omega⟩ : Fin a) ≠ ⟨a - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg hne]
    · rw [dif_neg hge]
  rcases hext v hker with ⟨h, hv⟩
  have hcoord := congrFun hv ⟨a - 1, by omega⟩
  unfold v stdVec mulByXPower at hcoord
  have hnot : ¬ (a ≤ a - 1) := by omega
  rw [if_pos rfl, dif_neg hnot] at hcoord
  exact F.zero_ne_one hcoord.symm

/-! ## Section 3: Part 2 — Auslander Algebras `Γ_n` Are Associative, Unital, and Quasi-Hereditary -/

private theorem auslanderTriple_succ_of_lt {n : Nat} (idx : Fin (auslanderDim (n + 1)))
    (h : idx.val < auslanderDim n) :
    auslanderTriple (n + 1) idx =
    ((auslanderTriple n ⟨idx.val, h⟩).1.succ,
     (auslanderTriple n ⟨idx.val, h⟩).2.1.succ,
     (auslanderTriple n ⟨idx.val, h⟩).2.2) := by
  change (if h' : idx.val < auslanderDim n then
    let (i, j, t) := auslanderTriple n ⟨idx.val, h'⟩
    (i.succ, j.succ, t) else _) = _
  rw [dif_pos h]

private theorem auslanderTriple_valid :
    ∀ (n : Nat) (idx : Fin (auslanderDim n)),
      (auslanderTriple n idx).2.2 ≤ min (auslanderTriple n idx).1.val (auslanderTriple n idx).2.1.val
  | 0, idx => Fin.elim0 idx
  | n + 1, idx => by
    by_cases h : idx.val < auslanderDim n
    · rw [auslanderTriple_succ_of_lt idx h]
      have ih := auslanderTriple_valid n ⟨idx.val, h⟩
      generalize htr : auslanderTriple n ⟨idx.val, h⟩ = tr at ih ⊢
      rcases tr with ⟨a, b, c⟩
      dsimp only [Fin.succ] at ih ⊢
      omega
    · unfold auslanderTriple; rw [dif_neg h]; dsimp only
      exact Nat.le_refl _

private theorem auslanderTriple_lt_of_lt {n : Nat} (idx : Fin (auslanderDim (n + 1)))
    (h : idx.val < auslanderDim n) :
    (auslanderTriple (n + 1) idx).2.2 < min (auslanderTriple (n + 1) idx).1.val (auslanderTriple (n + 1) idx).2.1.val := by
  rw [auslanderTriple_succ_of_lt idx h]
  have hv := auslanderTriple_valid n ⟨idx.val, h⟩
  generalize htr : auslanderTriple n ⟨idx.val, h⟩ = tr at hv ⊢
  rcases tr with ⟨a, b, c⟩
  dsimp only [Fin.succ] at hv ⊢
  omega

private theorem auslanderTriple_eq_of_ge {n : Nat} (idx : Fin (auslanderDim (n + 1)))
    (h : ¬ idx.val < auslanderDim n) :
    (auslanderTriple (n + 1) idx).2.2 = min (auslanderTriple (n + 1) idx).1.val (auslanderTriple (n + 1) idx).2.1.val := by
  unfold auslanderTriple
  rw [dif_neg h]

private theorem auslanderTriple_inj :
    ∀ (n : Nat) {p q : Fin (auslanderDim n)},
      auslanderTriple n p = auslanderTriple n q → p = q
  | 0, p, _, _ => Fin.elim0 p
  | n + 1, p, q, heq => by
    by_cases hp : p.val < auslanderDim n
    · by_cases hq : q.val < auslanderDim n
      · rw [auslanderTriple_succ_of_lt p hp, auslanderTriple_succ_of_lt q hq] at heq
        have htr : auslanderTriple n ⟨p.val, hp⟩ = auslanderTriple n ⟨q.val, hq⟩ := by
          generalize auslanderTriple n ⟨p.val, hp⟩ = tp at heq ⊢
          generalize auslanderTriple n ⟨q.val, hq⟩ = tq at heq ⊢
          rcases tp with ⟨a1, b1, c1⟩
          rcases tq with ⟨a2, b2, c2⟩
          have h1 : a1 = a2 := Fin.ext (Nat.succ.inj (congrArg (fun x => x.1.val) heq))
          have h2 : b1 = b2 := Fin.ext (Nat.succ.inj (congrArg (fun x => x.2.1.val) heq))
          have h3 : c1 = c2 := congrArg (fun x => x.2.2) heq
          rw [h1, h2, h3]
        have hsub : (⟨p.val, hp⟩ : Fin (auslanderDim n)) = ⟨q.val, hq⟩ := auslanderTriple_inj n htr
        have hval : p.val = q.val := congrArg (fun x : Fin (auslanderDim n) => x.val) hsub
        exact Fin.ext hval
      · exfalso
        have hlt := auslanderTriple_lt_of_lt p hp
        have hge := auslanderTriple_eq_of_ge q hq
        rw [heq] at hlt
        omega
    · by_cases hq : q.val < auslanderDim n
      · exfalso
        have hlt := auslanderTriple_lt_of_lt q hq
        have hge := auslanderTriple_eq_of_ge p hp
        rw [← heq] at hlt
        omega
      · have h1 : (p.val - auslanderDim n) / (n + 1) = (q.val - auslanderDim n) / (n + 1) := by
          have := congrArg (fun x => x.1.val) heq
          unfold auslanderTriple at this
          rw [dif_neg hp, dif_neg hq] at this
          exact this
        have h2 : (p.val - auslanderDim n) % (n + 1) = (q.val - auslanderDim n) % (n + 1) := by
          have := congrArg (fun x => x.2.1.val) heq
          unfold auslanderTriple at this
          rw [dif_neg hp, dif_neg hq] at this
          exact this
        have hrem : p.val - auslanderDim n = q.val - auslanderDim n := by
          have hd1 := Nat.div_add_mod (p.val - auslanderDim n) (n + 1)
          have hd2 := Nat.div_add_mod (q.val - auslanderDim n) (n + 1)
          rw [h1, h2] at hd1
          omega
        exact Fin.ext (by omega)

private def auslanderIdx :
    (n : Nat) → (i j : Fin n) → (t : Nat) → t ≤ min i.val j.val → Fin (auslanderDim n)
  | 0, i, _, _, _ => Fin.elim0 i
  | n + 1, i, j, t, ht =>
    if h : t < min i.val j.val then
      let sub := auslanderIdx n ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ t (by dsimp only; omega)
      ⟨sub.val, Nat.lt_of_lt_of_le sub.isLt (Nat.le_add_right _ _)⟩
    else
      ⟨auslanderDim n + i.val * (n + 1) + j.val, by
        change auslanderDim n + i.val * (n + 1) + j.val < auslanderDim n + (n + 1) * (n + 1)
        have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
        have hj : j.val < n + 1 := j.isLt
        have hmul : i.val * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hi
        have hsq : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega⟩

private theorem auslanderTriple_idx :
    ∀ (n : Nat) (i j : Fin n) (t : Nat) (ht : t ≤ min i.val j.val),
      auslanderTriple n (auslanderIdx n i j t ht) = (i, j, t)
  | 0, i, _, _, _ => Fin.elim0 i
  | n + 1, i, j, t, ht => by
    unfold auslanderIdx
    split
    · rename_i h
      let sub := auslanderIdx n ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ t (by dsimp only; omega)
      rw [auslanderTriple_succ_of_lt _ sub.isLt]
      have ih := auslanderTriple_idx n ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ t (by dsimp only; omega)
      change ((auslanderTriple n sub).1.succ, (auslanderTriple n sub).2.1.succ, (auslanderTriple n sub).2.2) = (i, j, t)
      rw [ih]
      dsimp only
      have hi : (⟨i.val - 1, by omega⟩ : Fin n).succ = i := Fin.ext (by dsimp only [Fin.succ]; omega)
      have hj : (⟨j.val - 1, by omega⟩ : Fin n).succ = j := Fin.ext (by dsimp only [Fin.succ]; omega)
      rw [hi, hj]
    · rename_i h
      have hge : ¬ (auslanderDim n + i.val * (n + 1) + j.val < auslanderDim n) := by omega
      unfold auslanderTriple
      rw [dif_neg hge]
      dsimp only
      have hsub : auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n = j.val + (n + 1) * i.val := by
        rw [Nat.mul_comm (n + 1) i.val]; omega
      have hdiv : (auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n) / (n + 1) = i.val := by
        rw [hsub, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n) % (n + 1) = j.val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hrem_lt : auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n < (n + 1) * (n + 1) := by
        have hi' : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
        have hmul : i.val * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hi'
        have hsq : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
        have hj' := j.isLt
        omega
      have hi : (⟨(auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n) / (n + 1),
          Nat.div_lt_of_lt_mul hrem_lt⟩ : Fin (n + 1)) = i := Fin.ext hdiv
      have hj : (⟨(auslanderDim n + i.val * (n + 1) + j.val - auslanderDim n) % (n + 1),
          Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = j := Fin.ext hmod
      have hteq : min i.val j.val = t := by omega
      rw [hi, hj, hdiv, hmod, hteq]

private theorem auslander_sc_unique {K : Type} (F : FieldData K) (n : Nat)
    (p q r : Fin (auslanderDim n))
    {j k i j' : Fin n} {s t : Nat}
    (hp : auslanderTriple n p = (j, k, s))
    (hq : auslanderTriple n q = (i, j', t)) :
    (auslanderTruncPoly F n).sc p q r =
    if h : j = j' ∧ (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val then
      if r = auslanderIdx n i k ((j.val - i.val) + t + (k.val - j.val) + s - (k.val - i.val)) (by omega)
      then F.one else F.zero
    else F.zero := by
  dsimp only [auslanderTruncPoly]
  rw [hp, hq]
  generalize hr : auslanderTriple n r = tr
  rcases tr with ⟨i', k', u⟩
  dsimp only
  by_cases hcond : j = j' ∧ (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val
  · rw [dif_pos hcond]
    let u0 := (j.val - i.val) + t + (k.val - j.val) + s - (k.val - i.val)
    have hu0 : u0 ≤ min i.val k.val := by omega
    let r0 := auslanderIdx n i k u0 hu0
    have hr0 : auslanderTriple n r0 = (i, k, u0) := auslanderTriple_idx n i k u0 hu0
    by_cases hrr0 : r = r0
    · rw [if_pos hrr0]
      have htr : (i', k', u) = (i, k, u0) := by rw [← hr, hrr0, hr0]
      have hi' : i = i' := (congrArg (fun x => x.1) htr).symm
      have hk' : k = k' := (congrArg (fun x => x.2.1) htr).symm
      have hu' : u = u0 := congrArg (fun x => x.2.2) htr
      have heq : (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u := by
        rw [hu']; dsimp only [u0]; omega
      rw [if_pos ⟨hcond.1, hi', hk', hcond.2, heq⟩]
    · rw [if_neg hrr0]
      have hnot : ¬ (j = j' ∧ i = i' ∧ k = k' ∧
          (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
          (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u) := by
        intro ⟨_, hi', hk', _, heq⟩
        apply hrr0
        apply auslanderTriple_inj n
        rw [hr, hr0]
        have hu' : u = u0 := by dsimp only [u0]; omega
        rw [← hi', ← hk', hu']
      rw [if_neg hnot]
  · rw [dif_neg hcond]
    have hnot : ¬ (j = j' ∧ i = i' ∧ k = k' ∧
        (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
        (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u) := by
      intro ⟨h1, _, _, h2, _⟩
      exact hcond ⟨h1, h2⟩
    rw [if_neg hnot]

private theorem auslander_isAssocUnital {K : Type} (F : FieldData K) (n : Nat) :
    IsAssocUnital F (auslanderTruncPoly F n) := by
  apply isAssocUnital_of_sc
  · intro p q l m
    have hL :
        kSum F (fun r => F.mul ((auslanderTruncPoly F n).sc p q r) ((auslanderTruncPoly F n).sc r l m)) =
        let (j, k, s) := auslanderTriple n p
        let (i, j', t) := auslanderTriple n q
        let (h, i', w) := auslanderTriple n l
        let (h', k', v) := auslanderTriple n m
        if j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
           (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
           (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v
        then F.one else F.zero := by
      generalize hp : auslanderTriple n p = tp; rcases tp with ⟨j, k, s⟩
      generalize hq : auslanderTriple n q = tq; rcases tq with ⟨i, j', t⟩
      generalize hl : auslanderTriple n l = tl; rcases tl with ⟨h, i', w⟩
      generalize hm : auslanderTriple n m = tm; rcases tm with ⟨h', k', v⟩
      dsimp only
      by_cases hcond1 : j = j' ∧ (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val
      · let u0 := (j.val - i.val) + t + (k.val - j.val) + s - (k.val - i.val)
        have hu0 : u0 ≤ min i.val k.val := by omega
        let r0 := auslanderIdx n i k u0 hu0
        have hr0 : auslanderTriple n r0 = (i, k, u0) := auslanderTriple_idx n i k u0 hu0
        rw [kSum_congr F (g := fun r => if r = r0 then (auslanderTruncPoly F n).sc r0 l m else F.zero) (fun r => by
          rw [auslander_sc_unique F n p q r hp hq, dif_pos hcond1]
          by_cases hrr0 : r = r0
          · subst hrr0; rw [if_pos rfl, if_pos rfl, F.one_mul]
          · rw [if_neg hrr0, if_neg hrr0, f_zero_mul])]
        rw [kSum_ite_eq]
        dsimp only [auslanderTruncPoly]
        rw [hr0, hl, hm]
        dsimp only
        have hu0_eq : (k.val - i.val) + u0 = (j.val - i.val) + t + (k.val - j.val) + s := by
          dsimp only [u0]; omega
        by_cases hall : j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v
        · rw [if_pos hall]
          have hgoal : i = i' ∧ h = h' ∧ k = k' ∧
              (i.val - h.val) + w + (k.val - i.val) + u0 ≤ k.val ∧
              (i.val - h.val) + w + (k.val - i.val) + u0 = (k.val - h.val) + v := by
            refine ⟨hall.2.1, hall.2.2.1, hall.2.2.2.1, ?_, ?_⟩ <;> omega
          rw [if_pos hgoal]
        · rw [if_neg hall]
          have hnot : ¬ (i = i' ∧ h = h' ∧ k = k' ∧
              (i.val - h.val) + w + (k.val - i.val) + u0 ≤ k.val ∧
              (i.val - h.val) + w + (k.val - i.val) + u0 = (k.val - h.val) + v) := by
            intro ⟨h1, h2, h3, h4, h5⟩
            apply hall
            refine ⟨hcond1.1, h1, h2, h3, ?_, ?_⟩ <;> omega
          rw [if_neg hnot]
      · have hnot : ¬ (j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v) := by
          intro ⟨h1, _, _, _, h4, _⟩
          exact hcond1 ⟨h1, by omega⟩
        rw [if_neg hnot]
        apply kSum_eq_zero_of_all_zero; intro r
        rw [auslander_sc_unique F n p q r hp hq, dif_neg hcond1, f_zero_mul]
    have hR :
        kSum F (fun r => F.mul ((auslanderTruncPoly F n).sc p r m) ((auslanderTruncPoly F n).sc q l r)) =
        let (j, k, s) := auslanderTriple n p
        let (i, j', t) := auslanderTriple n q
        let (h, i', w) := auslanderTriple n l
        let (h', k', v) := auslanderTriple n m
        if j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
           (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
           (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v
        then F.one else F.zero := by
      generalize hp : auslanderTriple n p = tp; rcases tp with ⟨j, k, s⟩
      generalize hq : auslanderTriple n q = tq; rcases tq with ⟨i, j', t⟩
      generalize hl : auslanderTriple n l = tl; rcases tl with ⟨h, i', w⟩
      generalize hm : auslanderTriple n m = tm; rcases tm with ⟨h', k', v⟩
      dsimp only
      by_cases hcond2 : i = i' ∧ (i.val - h.val) + w + (j'.val - i.val) + t ≤ j'.val
      · let u0 := (i.val - h.val) + w + (j'.val - i.val) + t - (j'.val - h.val)
        have hu0 : u0 ≤ min h.val j'.val := by omega
        let r0 := auslanderIdx n h j' u0 hu0
        have hr0 : auslanderTriple n r0 = (h, j', u0) := auslanderTriple_idx n h j' u0 hu0
        rw [kSum_congr F (g := fun r => if r = r0 then (auslanderTruncPoly F n).sc p r0 m else F.zero) (fun r => by
          rw [auslander_sc_unique F n q l r hq hl, dif_pos hcond2]
          by_cases hrr0 : r = r0
          · subst hrr0; rw [if_pos rfl, if_pos rfl, f_mul_one]
          · rw [if_neg hrr0, if_neg hrr0, f_mul_zero])]
        rw [kSum_ite_eq]
        dsimp only [auslanderTruncPoly]
        rw [hp, hr0, hm]
        dsimp only
        have hu0_eq : (j'.val - h.val) + u0 = (i.val - h.val) + w + (j'.val - i.val) + t := by
          dsimp only [u0]; omega
        by_cases hall : j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v
        · rw [if_pos hall]
          have hjj' : j.val = j'.val := congrArg Fin.val hall.1
          have hgoal : j = j' ∧ h = h' ∧ k = k' ∧
              (j.val - h.val) + u0 + (k.val - j.val) + s ≤ k.val ∧
              (j.val - h.val) + u0 + (k.val - j.val) + s = (k.val - h.val) + v := by
            refine ⟨hall.1, hall.2.2.1, hall.2.2.2.1, ?_, ?_⟩ <;> omega
          rw [if_pos hgoal]
        · rw [if_neg hall]
          have hnot : ¬ (j = j' ∧ h = h' ∧ k = k' ∧
              (j.val - h.val) + u0 + (k.val - j.val) + s ≤ k.val ∧
              (j.val - h.val) + u0 + (k.val - j.val) + s = (k.val - h.val) + v) := by
            intro ⟨h1, h2, h3, h4, h5⟩
            apply hall
            have hjj' : j.val = j'.val := congrArg Fin.val h1
            refine ⟨h1, hcond2.1, h2, h3, ?_, ?_⟩ <;> omega
          rw [if_neg hnot]
      · have hnot : ¬ (j = j' ∧ i = i' ∧ h = h' ∧ k = k' ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
            (i.val - h.val) + w + (j.val - i.val) + t + (k.val - j.val) + s = (k.val - h.val) + v) := by
          intro ⟨h1, h2, _, _, h4, _⟩
          have hjj' : j.val = j'.val := congrArg Fin.val h1
          exact hcond2 ⟨h2, by omega⟩
        rw [if_neg hnot]
        apply kSum_eq_zero_of_all_zero; intro r
        rw [auslander_sc_unique F n q l r hq hl, dif_neg hcond2, f_mul_zero]
    rw [hL, hR]
  · intro q r
    generalize hq : auslanderTriple n q = tq; rcases tq with ⟨i, j, t⟩
    let p0 := auslanderIdx n j j 0 (Nat.zero_le _)
    have hp0 : auslanderTriple n p0 = (j, j, 0) := auslanderTriple_idx n j j 0 (Nat.zero_le _)
    rw [kSum_congr F (g := fun p => if p = p0 then (if r = q then F.one else F.zero) else F.zero) (fun p => by
      by_cases hpp0 : p = p0
      · subst hpp0
        rw [if_pos rfl]
        have hone : (auslanderTruncPoly F n).one p0 = F.one := by
          dsimp only [auslanderTruncPoly]; rw [hp0]; simp
        rw [hone, F.one_mul, auslander_sc_unique F n p0 q r hp0 hq]
        have hvt := auslanderTriple_valid n q
        rw [hq] at hvt; dsimp only at hvt
        have hc : j = j ∧ (j.val - i.val) + t + (j.val - j.val) + 0 ≤ j.val := ⟨rfl, by omega⟩
        rw [dif_pos hc]
        have hidx : auslanderIdx n i j ((j.val - i.val) + t + (j.val - j.val) + 0 - (j.val - i.val)) (by omega) = q := by
          apply auslanderTriple_inj n
          rw [auslanderTriple_idx, hq]
          congr 2; omega
        rw [hidx]
      · rw [if_neg hpp0]
        dsimp only [auslanderTruncPoly]
        generalize hp : auslanderTriple n p = tp; rcases tp with ⟨a, b, s⟩
        dsimp only
        by_cases h1 : a = b ∧ s = 0
        · rw [if_pos h1, F.one_mul]
          have hne : a ≠ j := by
            intro haj
            apply hpp0; apply auslanderTriple_inj n
            rw [hp, hp0, ← h1.1, h1.2, haj]
          rw [hq]; dsimp only
          have hnot : ¬ (a = j ∧ i = (auslanderTriple n r).1 ∧ b = (auslanderTriple n r).2.1 ∧
              (a.val - i.val) + t + (b.val - a.val) + s ≤ b.val ∧
              (a.val - i.val) + t + (b.val - a.val) + s = (b.val - i.val) + (auslanderTriple n r).2.2) :=
            fun h => hne h.1
          rw [if_neg hnot]
        · rw [if_neg h1, f_zero_mul])]
    exact kSum_ite_eq F p0 (if r = q then F.one else F.zero)
  · intro p r
    generalize hp : auslanderTriple n p = tp; rcases tp with ⟨j, k, s⟩
    let q0 := auslanderIdx n j j 0 (Nat.zero_le _)
    have hq0 : auslanderTriple n q0 = (j, j, 0) := auslanderTriple_idx n j j 0 (Nat.zero_le _)
    rw [kSum_congr F (g := fun q => if q = q0 then (if r = p then F.one else F.zero) else F.zero) (fun q => by
      by_cases hqq0 : q = q0
      · subst hqq0
        rw [if_pos rfl]
        have hone : (auslanderTruncPoly F n).one q0 = F.one := by
          dsimp only [auslanderTruncPoly]; rw [hq0]; simp
        rw [hone, F.one_mul, auslander_sc_unique F n p q0 r hp hq0]
        have hvs := auslanderTriple_valid n p
        rw [hp] at hvs; dsimp only at hvs
        have hc : j = j ∧ (j.val - j.val) + 0 + (k.val - j.val) + s ≤ k.val := ⟨rfl, by omega⟩
        rw [dif_pos hc]
        have hidx : auslanderIdx n j k ((j.val - j.val) + 0 + (k.val - j.val) + s - (k.val - j.val)) (by omega) = p := by
          apply auslanderTriple_inj n
          rw [auslanderTriple_idx, hp]
          congr 2; omega
        rw [hidx]
      · rw [if_neg hqq0]
        dsimp only [auslanderTruncPoly]
        generalize hq : auslanderTriple n q = tq; rcases tq with ⟨a, b, t⟩
        dsimp only
        by_cases h1 : a = b ∧ t = 0
        · rw [if_pos h1, F.one_mul]
          have hne : j ≠ b := by
            intro hjb
            apply hqq0; apply auslanderTriple_inj n
            rw [hq, hq0, h1.1, h1.2, hjb]
          rw [hp]; dsimp only
          have hnot : ¬ (j = b ∧ a = (auslanderTriple n r).1 ∧ k = (auslanderTriple n r).2.1 ∧
              (j.val - a.val) + t + (k.val - j.val) + s ≤ k.val ∧
              (j.val - a.val) + t + (k.val - j.val) + s = (k.val - a.val) + (auslanderTriple n r).2.2) :=
            fun h => hne h.1
          rw [if_neg hnot]
        · rw [if_neg h1, f_zero_mul])]
    exact kSum_ite_eq F q0 (if r = p then F.one else F.zero)

private theorem auslander_sc_zero_of_ge {K : Type} (F : FieldData K) (n : Nat)
    (p q r : Fin (auslanderDim (n + 1))) (hr : r.val < auslanderDim n)
    (hge : ¬ p.val < auslanderDim n ∨ ¬ q.val < auslanderDim n) :
    (auslanderTruncPoly F (n + 1)).sc p q r = F.zero := by
  dsimp only [auslanderTruncPoly]
  have hrlt := auslanderTriple_lt_of_lt r hr
  generalize hp : auslanderTriple (n + 1) p = tp; rcases tp with ⟨j, k, s⟩
  generalize hq : auslanderTriple (n + 1) q = tq; rcases tq with ⟨i, j', t⟩
  generalize hrr : auslanderTriple (n + 1) r = tr; rcases tr with ⟨i', k', u⟩
  rw [hrr] at hrlt; dsimp only at hrlt ⊢
  have hnot : ¬ (j = j' ∧ i = i' ∧ k = k' ∧
      (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
      (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u) := by
    intro ⟨hjj', hii', hkk', hle, heq⟩
    have hjv : j.val = j'.val := congrArg Fin.val hjj'
    have hiv : i.val = i'.val := congrArg Fin.val hii'
    have hkv : k.val = k'.val := congrArg Fin.val hkk'
    rcases hge with hpge | hqge
    · have hpeq := auslanderTriple_eq_of_ge p hpge
      rw [hp] at hpeq; dsimp only at hpeq
      omega
    · have hqeq := auslanderTriple_eq_of_ge q hqge
      rw [hq] at hqeq; dsimp only at hqeq
      omega
  rw [if_neg hnot]

private theorem auslander_sc_sub {K : Type} (F : FieldData K) (n : Nat)
    (p q r : Fin (auslanderDim n)) :
    (auslanderTruncPoly F (n + 1)).sc
      ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ =
    (auslanderTruncPoly F n).sc p q r := by
  dsimp only [auslanderTruncPoly]
  rw [auslanderTriple_succ_of_lt _ p.isLt, auslanderTriple_succ_of_lt _ q.isLt, auslanderTriple_succ_of_lt _ r.isLt]
  have hvr := auslanderTriple_valid n r
  generalize hp0 : auslanderTriple n p = tp; rcases tp with ⟨j, k, s⟩
  generalize hq0 : auslanderTriple n q = tq; rcases tq with ⟨i, j', t⟩
  generalize hr0 : auslanderTriple n r = tr; rcases tr with ⟨i', k', u⟩
  rw [hr0] at hvr; dsimp only at hvr ⊢
  by_cases hcond : j = j' ∧ i = i' ∧ k = k' ∧
      (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
      (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u
  · rw [if_pos hcond]
    have hcond' : j.succ = j'.succ ∧ i.succ = i'.succ ∧ k.succ = k'.succ ∧
        (j.succ.val - i.succ.val) + t + (k.succ.val - j.succ.val) + s ≤ k.succ.val ∧
        (j.succ.val - i.succ.val) + t + (k.succ.val - j.succ.val) + s = (k.succ.val - i.succ.val) + u := by
      refine ⟨congrArg Fin.succ hcond.1, congrArg Fin.succ hcond.2.1, congrArg Fin.succ hcond.2.2.1, ?_, ?_⟩ <;>
        (dsimp only [Fin.succ]; omega)
    rw [if_pos hcond']
  · rw [if_neg hcond]
    have hnot' : ¬ (j.succ = j'.succ ∧ i.succ = i'.succ ∧ k.succ = k'.succ ∧
        (j.succ.val - i.succ.val) + t + (k.succ.val - j.succ.val) + s ≤ k.succ.val ∧
        (j.succ.val - i.succ.val) + t + (k.succ.val - j.succ.val) + s = (k.succ.val - i.succ.val) + u) := by
      intro ⟨h1, h2, h3, _, h5⟩
      apply hcond
      have h1' : j = j' := Fin.ext (Nat.succ.inj (congrArg Fin.val h1))
      have h2' : i = i' := Fin.ext (Nat.succ.inj (congrArg Fin.val h2))
      have h3' : k = k' := Fin.ext (Nat.succ.inj (congrArg Fin.val h3))
      have hi' : i.val = i'.val := congrArg Fin.val h2'
      have hk' : k.val = k'.val := congrArg Fin.val h3'
      dsimp only [Fin.succ] at h5
      exact ⟨h1', h2', h3', by omega, by omega⟩
    rw [if_neg hnot']

private theorem auslander_isQuasiHereditary {K : Type} (F : FieldData K) :
    ∀ n : Nat, IsQuasiHereditary F (auslanderTruncPoly F n)
  | 0 => IsQuasiHereditary.zero (auslanderTruncPoly F 0)
  | n + 1 => by
    let d := auslanderDim n
    let D := auslanderDim (n + 1)
    let A := auslanderTruncPoly F (n + 1)
    let B := auslanderTruncPoly F n
    have hD_eq : D = d + (n + 1) * (n + 1) := rfl
    have hd_lt : d < D := by
      have hpos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
      omega
    -- Step 1: Two-sided ideal J1 = {x | ∀ r < d, x r = 0}
    let J1 : TwoSidedIdeal F A := {
      mem := fun x => ∀ r : Fin D, r.val < d → x r = F.zero
      zero_mem := fun _ _ => rfl
      add_mem := fun x y hx hy r hr => by unfold algAdd; rw [hx r hr, hy r hr, F.zero_add]
      smul_mem := fun c x hx r hr => by unfold algSmul; rw [hx r hr, f_mul_zero]
      left_mul_mem := fun a x hx r hr => by
        unfold algMul
        apply kSum_eq_zero_of_all_zero; intro p
        apply kSum_eq_zero_of_all_zero; intro q
        by_cases hq : q.val < d
        · rw [hx q hq, f_mul_zero, f_zero_mul]
        · rw [auslander_sc_zero_of_ge F n p q r hr (Or.inr hq), f_mul_zero]
      right_mul_mem := fun x a hx r hr => by
        unfold algMul
        apply kSum_eq_zero_of_all_zero; intro p
        apply kSum_eq_zero_of_all_zero; intro q
        by_cases hp : p.val < d
        · rw [hx p hp, f_zero_mul, f_zero_mul]
        · rw [auslander_sc_zero_of_ge F n p q r hr (Or.inl hp), f_mul_zero]
    }
    -- Step 2: Quotient A / J1 ≅ B
    let pi : (Fin D → K) → (Fin d → K) := fun x r => x ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩
    have hquot : AlgQuotient F A J1 B := by
      refine ⟨⟨pi, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro x y; rfl
      · intro c x; rfl
      · funext r
        dsimp only [pi, A, B, auslanderTruncPoly]
        rw [auslanderTriple_succ_of_lt _ r.isLt]
        generalize auslanderTriple n r = tr; rcases tr with ⟨i, j, t⟩
        dsimp only
        by_cases h : i = j ∧ t = 0
        · rw [if_pos h, if_pos ⟨congrArg Fin.succ h.1, h.2⟩]
        · rw [if_neg h, if_neg (fun h' => h ⟨Fin.ext (Nat.succ.inj (congrArg Fin.val h'.1)), h'.2⟩)]
      · intro x y; funext r
        dsimp only [pi]
        unfold algMul
        have hsplit : ∀ (g : Fin (auslanderDim (n + 1)) → K),
            kSum F g = F.add
              (kSum F (fun i : Fin d => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩))
              (kSum F (fun j : Fin ((n + 1) * (n + 1)) => g ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩)) :=
          fun g => kSum_split F d ((n + 1) * (n + 1)) g
        rw [hsplit]
        have htail1 : kSum F (fun j : Fin ((n + 1) * (n + 1)) =>
            kSum F (fun q => F.mul (F.mul (x ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩) (y q))
              (A.sc ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩ q ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩))) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro j
          apply kSum_eq_zero_of_all_zero; intro q
          rw [auslander_sc_zero_of_ge F n _ _ _ r.isLt (Or.inl (by dsimp only; omega)), f_mul_zero]
        rw [htail1, f_add_zero]
        apply kSum_congr; intro p
        rw [hsplit]
        have htail2 : kSum F (fun j : Fin ((n + 1) * (n + 1)) =>
            F.mul (F.mul (x ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩)
                         (y ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩))
              (A.sc ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
                    ⟨d + j.val, Nat.add_lt_add_left j.isLt d⟩
                    ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro j
          rw [auslander_sc_zero_of_ge F n _ _ _ r.isLt (Or.inr (by dsimp only; omega)), f_mul_zero]
        rw [htail2, f_add_zero]
        apply kSum_congr; intro q
        rw [auslander_sc_sub F n p q r]
      · intro y
        refine ⟨fun r => if h : r.val < d then y ⟨r.val, h⟩ else F.zero, ?_⟩
        funext r; dsimp only [pi]; rw [dif_pos r.isLt]
      · intro x
        constructor
        · intro hpi r hr
          exact congrFun hpi ⟨r.val, hr⟩
        · intro hx
          funext r; exact hx ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ r.isLt
    -- Step 3: Primitive heredity ideal J1 with idempotent e0 = stdVec ⟨d, hd_lt⟩
    let e0idx : Fin D := ⟨d, hd_lt⟩
    let e0 : Fin D → K := stdVec F e0idx
    have he0_tr : auslanderTriple (n + 1) e0idx = (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩, 0) := by
      have hidx : e0idx = auslanderIdx (n + 1) ⟨0, Nat.succ_pos n⟩ ⟨0, Nat.succ_pos n⟩ 0 (Nat.zero_le _) := by
        apply Fin.ext; unfold auslanderIdx; simp [e0idx, d]
      rw [hidx, auslanderTriple_idx]
    -- Helper: uIdx k = d + k (triple (0, k, 0)), vIdx i = d + i*(n+1) (triple (i, 0, 0))
    let uIdx : Fin (n + 1) → Fin D := fun k =>
      auslanderIdx (n + 1) ⟨0, Nat.succ_pos n⟩ k 0 (Nat.zero_le _)
    let vIdx : Fin (n + 1) → Fin D := fun i =>
      auslanderIdx (n + 1) i ⟨0, Nat.succ_pos n⟩ 0 (Nat.zero_le _)
    have huIdx_val : ∀ k : Fin (n + 1), (uIdx k).val = d + k.val := by
      intro k; unfold uIdx auslanderIdx; simp [d]
    have hvIdx_val : ∀ i : Fin (n + 1), (vIdx i).val = d + i.val * (n + 1) := by
      intro i; unfold vIdx auslanderIdx; simp [d]
    have huIdx_tr : ∀ k : Fin (n + 1), auslanderTriple (n + 1) (uIdx k) = (⟨0, Nat.succ_pos n⟩, k, 0) :=
      fun k => auslanderTriple_idx (n + 1) ⟨0, Nat.succ_pos n⟩ k 0 (Nat.zero_le _)
    have hvIdx_tr : ∀ i : Fin (n + 1), auslanderTriple (n + 1) (vIdx i) = (i, ⟨0, Nat.succ_pos n⟩, 0) :=
      fun i => auslanderTriple_idx (n + 1) i ⟨0, Nat.succ_pos n⟩ 0 (Nat.zero_le _)
    -- Multiplication with e0 on right
    have hsc_right_e0 : ∀ (p r : Fin D),
        A.sc p e0idx r = if ∃ k : Fin (n + 1), p = uIdx k ∧ r = uIdx k then F.one else F.zero := by
      intro p r
      generalize hp : auslanderTriple (n + 1) p = tp; rcases tp with ⟨j, k, s⟩
      rw [auslander_sc_unique F (n + 1) p e0idx r hp he0_tr]
      by_cases hex : ∃ k' : Fin (n + 1), p = uIdx k' ∧ r = uIdx k'
      · rcases hex with ⟨k', hpk', hrk'⟩
        rw [if_pos ⟨k', hpk', hrk'⟩]
        have htp : (j, k, s) = (⟨0, Nat.succ_pos n⟩, k', 0) := by rw [← hp, hpk', huIdx_tr]
        have hj0 : j = ⟨0, Nat.succ_pos n⟩ := congrArg (fun x => x.1) htp
        have hkk' : k = k' := congrArg (fun x => x.2.1) htp
        have hs0 : s = 0 := congrArg (fun x => x.2.2) htp
        have hc : j = ⟨0, Nat.succ_pos n⟩ ∧ (j.val - 0) + 0 + (k.val - j.val) + s ≤ k.val := by
          refine ⟨hj0, ?_⟩; rw [hj0, hs0]; dsimp only; omega
        rw [dif_pos hc]
        have hreq : r = auslanderIdx (n + 1) ⟨0, Nat.succ_pos n⟩ k
            ((j.val - 0) + 0 + (k.val - j.val) + s - (k.val - 0)) (by omega) := by
          apply auslanderTriple_inj (n + 1)
          rw [hrk', huIdx_tr, auslanderTriple_idx, hkk']
          congr 2; rw [hj0, hs0]; dsimp only; omega
        rw [if_pos hreq]
      · rw [if_neg hex]
        by_cases hc : j = ⟨0, Nat.succ_pos n⟩ ∧ (j.val - 0) + 0 + (k.val - j.val) + s ≤ k.val
        · rw [dif_pos hc]
          have hs0 : s = 0 := by rw [hc.1] at hc; dsimp only at hc; omega
          have hpk : p = uIdx k := by
            apply auslanderTriple_inj (n + 1)
            rw [hp, huIdx_tr, hc.1, hs0]
          have hrne : r ≠ auslanderIdx (n + 1) ⟨0, Nat.succ_pos n⟩ k
              ((j.val - 0) + 0 + (k.val - j.val) + s - (k.val - 0)) (by omega) := by
            intro hreq
            apply hex; refine ⟨k, hpk, ?_⟩
            rw [hreq]; apply auslanderTriple_inj (n + 1)
            rw [auslanderTriple_idx, huIdx_tr]
            congr 2; rw [hc.1, hs0]; dsimp only; omega
          rw [if_neg hrne]
        · rw [dif_neg hc]
    -- Multiplication with e0 on left
    have hsc_left_e0 : ∀ (q r : Fin D),
        A.sc e0idx q r = if ∃ i : Fin (n + 1), q = vIdx i ∧ r = vIdx i then F.one else F.zero := by
      intro q r
      generalize hq : auslanderTriple (n + 1) q = tq; rcases tq with ⟨i, j', t⟩
      rw [auslander_sc_unique F (n + 1) e0idx q r he0_tr hq]; dsimp only
      by_cases hex : ∃ i' : Fin (n + 1), q = vIdx i' ∧ r = vIdx i'
      · rcases hex with ⟨i', hqi', hri'⟩
        rw [if_pos ⟨i', hqi', hri'⟩]
        have htq : (i, j', t) = (i', ⟨0, Nat.succ_pos n⟩, 0) := by rw [← hq, hqi', hvIdx_tr]
        have hii' : i = i' := congrArg (fun x => x.1) htq
        have hj0 : j' = ⟨0, Nat.succ_pos n⟩ := congrArg (fun x => x.2.1) htq
        have ht0 : t = 0 := congrArg (fun x => x.2.2) htq
        have hc : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = j' ∧ (0 - i.val) + t + (0 - 0) + 0 ≤ 0 := by
          refine ⟨hj0.symm, ?_⟩; rw [ht0]; omega
        rw [dif_pos hc]
        have hreq : r = auslanderIdx (n + 1) i ⟨0, Nat.succ_pos n⟩
            ((0 - i.val) + t + (0 - 0) + 0 - (0 - i.val)) (by omega) := by
          apply auslanderTriple_inj (n + 1)
          rw [hri', hvIdx_tr, auslanderTriple_idx, hii']
          congr 2; rw [ht0]; omega
        rw [if_pos hreq]
      · rw [if_neg hex]
        by_cases hc : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = j' ∧ (0 - i.val) + t + (0 - 0) + 0 ≤ 0
        · rw [dif_pos hc]
          have ht0 : t = 0 := by omega
          have hqi : q = vIdx i := by
            apply auslanderTriple_inj (n + 1)
            rw [hq, hvIdx_tr, ← hc.1, ht0]
          have hrne : r ≠ auslanderIdx (n + 1) i ⟨0, Nat.succ_pos n⟩
              ((0 - i.val) + t + (0 - 0) + 0 - (0 - i.val)) (by omega) := by
            intro hreq
            apply hex; refine ⟨i, hqi, ?_⟩
            rw [hreq]; apply auslanderTriple_inj (n + 1)
            rw [auslanderTriple_idx, hvIdx_tr]
            congr 2; omega
          rw [if_neg hrne]
        · rw [dif_neg hc]
    -- Compute (a * e0) r and (e0 * b) r
    have hmul_e0_right : ∀ (a : Fin D → K) (r : Fin D),
        algMul F A a e0 r = kSum F (fun k : Fin (n + 1) => F.mul (a (uIdx k)) (stdVec F (uIdx k) r)) := by
      intro a r
      unfold algMul
      have hinner : ∀ p : Fin D,
          kSum F (fun q => F.mul (F.mul (a p) (e0 q)) (A.sc p q r)) =
          F.mul (a p) (A.sc p e0idx r) := by
        intro p
        rw [kSum_congr F (g := fun q => if q = e0idx then F.mul (a p) (A.sc p e0idx r) else F.zero) (fun q => by
          unfold e0 stdVec
          by_cases hq : q = e0idx
          · subst hq; rw [if_pos rfl, if_pos rfl, f_mul_one]
          · rw [if_neg hq, if_neg hq, f_mul_zero, f_zero_mul])]
        exact kSum_ite_eq F e0idx _
      rw [kSum_congr F hinner]
      by_cases hex : ∃ k : Fin (n + 1), r = uIdx k
      · rcases hex with ⟨k0, hrk0⟩
        rw [kSum_congr F (g := fun p => if p = uIdx k0 then a (uIdx k0) else F.zero) (fun p => by
          rw [hsc_right_e0 p r]
          by_cases hp : p = uIdx k0
          · subst hp; rw [if_pos ⟨k0, rfl, hrk0⟩, if_pos rfl, f_mul_one]
          · rw [if_neg hp]
            have hnot : ¬ ∃ k : Fin (n + 1), p = uIdx k ∧ r = uIdx k := by
              intro ⟨k, hpk, hrk⟩
              have hkk0 : k = k0 := by
                have := hrk.symm.trans hrk0
                have hv1 := huIdx_val k; have hv2 := huIdx_val k0
                exact Fin.ext (by have := congrArg Fin.val this; omega)
              exact hp (hkk0 ▸ hpk)
            rw [if_neg hnot, f_mul_zero])]
        rw [kSum_ite_eq]
        rw [kSum_congr F (g := fun k : Fin (n + 1) => if k = k0 then a (uIdx k0) else F.zero) (fun k => by
          unfold stdVec
          by_cases hk : k = k0
          · subst hk; rw [if_pos hrk0, if_pos rfl, f_mul_one]
          · have hne : r ≠ uIdx k := by
              intro h; apply hk
              have hv1 := huIdx_val k; have hv2 := huIdx_val k0
              have := congrArg Fin.val (hrk0.symm.trans h)
              exact Fin.ext (by omega)
            rw [if_neg hne, if_neg hk, f_mul_zero])]
        exact (kSum_ite_eq F k0 _).symm
      · have hL0 : kSum F (fun p => F.mul (a p) (A.sc p e0idx r)) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro p
          rw [hsc_right_e0 p r, if_neg (fun ⟨k, _, hrk⟩ => hex ⟨k, hrk⟩), f_mul_zero]
        have hR0 : kSum F (fun k : Fin (n + 1) => F.mul (a (uIdx k)) (stdVec F (uIdx k) r)) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro k
          unfold stdVec; rw [if_neg (fun h => hex ⟨k, h⟩), f_mul_zero]
        rw [hL0, hR0]
    have hmul_e0_left : ∀ (b : Fin D → K) (r : Fin D),
        algMul F A e0 b r = kSum F (fun i : Fin (n + 1) => F.mul (b (vIdx i)) (stdVec F (vIdx i) r)) := by
      intro b r
      unfold algMul
      rw [kSum_congr F (g := fun p => if p = e0idx then kSum F (fun q => F.mul (b q) (A.sc e0idx q r)) else F.zero) (fun p => by
        unfold e0 stdVec
        by_cases hp : p = e0idx
        · subst hp; rw [if_pos rfl, if_pos rfl]
          apply kSum_congr; intro q; rw [F.one_mul]
        · rw [if_neg hp, if_neg hp]
          apply kSum_eq_zero_of_all_zero; intro q; rw [f_zero_mul, f_zero_mul])]
      rw [kSum_ite_eq]
      by_cases hex : ∃ i : Fin (n + 1), r = vIdx i
      · rcases hex with ⟨i0, hri0⟩
        rw [kSum_congr F (g := fun q => if q = vIdx i0 then b (vIdx i0) else F.zero) (fun q => by
          rw [hsc_left_e0 q r]
          by_cases hq : q = vIdx i0
          · subst hq; rw [if_pos ⟨i0, rfl, hri0⟩, if_pos rfl, f_mul_one]
          · rw [if_neg hq]
            have hnot : ¬ ∃ i : Fin (n + 1), q = vIdx i ∧ r = vIdx i := by
              intro ⟨i, hqi, hri⟩
              have hii0 : i = i0 := by
                have := congrArg Fin.val (hri.symm.trans hri0)
                have hv1 := hvIdx_val i; have hv2 := hvIdx_val i0
                have hmul : i.val * (n + 1) = i0.val * (n + 1) := by omega
                exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hmul)
              exact hq (hii0 ▸ hqi)
            rw [if_neg hnot, f_mul_zero])]
        rw [kSum_ite_eq]
        rw [kSum_congr F (g := fun i : Fin (n + 1) => if i = i0 then b (vIdx i0) else F.zero) (fun i => by
          unfold stdVec
          by_cases hi : i = i0
          · subst hi; rw [if_pos hri0, if_pos rfl, f_mul_one]
          · have hne : r ≠ vIdx i := by
              intro h; apply hi
              have := congrArg Fin.val (hri0.symm.trans h)
              have hv1 := hvIdx_val i; have hv2 := hvIdx_val i0
              have hmul : i0.val * (n + 1) = i.val * (n + 1) := by omega
              exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hmul).symm
            rw [if_neg hne, if_neg hi, f_mul_zero])]
        exact (kSum_ite_eq F i0 _).symm
      · have hL0 : kSum F (fun q => F.mul (b q) (A.sc e0idx q r)) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro q
          rw [hsc_left_e0 q r, if_neg (fun ⟨i, _, hri⟩ => hex ⟨i, hri⟩), f_mul_zero]
        have hR0 : kSum F (fun i : Fin (n + 1) => F.mul (b (vIdx i)) (stdVec F (vIdx i) r)) = F.zero := by
          apply kSum_eq_zero_of_all_zero; intro i
          unfold stdVec; rw [if_neg (fun h => hex ⟨i, h⟩), f_mul_zero]
        rw [hL0, hR0]
    -- u_k * v_i = stdVec (d + i*(n+1) + k)
    let uvIdx : Fin (n + 1) → Fin (n + 1) → Fin D := fun k i =>
      auslanderIdx (n + 1) i k (min i.val k.val) (Nat.le_refl _)
    have huvIdx_val : ∀ (k i : Fin (n + 1)), (uvIdx k i).val = d + i.val * (n + 1) + k.val := by
      intro k i; unfold uvIdx auslanderIdx; simp [d]
    have huv_mul : ∀ (k i : Fin (n + 1)),
        algMul F A (stdVec F (uIdx k)) (stdVec F (vIdx i)) = stdVec F (uvIdx k i) := by
      intro k i; funext r
      rw [algMul_stdVec, auslander_sc_unique F (n + 1) (uIdx k) (vIdx i) r (huIdx_tr k) (hvIdx_tr i)]
      have hc : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ ∧
          (0 - i.val) + 0 + (k.val - 0) + 0 ≤ k.val := ⟨rfl, by omega⟩
      rw [dif_pos hc]
      have hidx : auslanderIdx (n + 1) i k ((0 - i.val) + 0 + (k.val - 0) + 0 - (k.val - i.val)) (by omega) =
          uvIdx k i := by
        apply auslanderTriple_inj (n + 1)
        rw [auslanderTriple_idx, auslanderTriple_idx]
        congr 2; omega
      rw [hidx]; rfl
    have he0_idem : IsIdempotent F A e0 := by
      funext r
      rw [algMul_stdVec, hsc_right_e0 e0idx r]
      have h0 : e0idx = uIdx ⟨0, Nat.succ_pos n⟩ := Fin.ext (by rw [huIdx_val]; dsimp only [e0idx]; omega)
      unfold e0 stdVec
      by_cases hr : r = e0idx
      · subst hr; rw [if_pos ⟨⟨0, Nat.succ_pos n⟩, h0, h0⟩, if_pos rfl]
      · rw [if_neg hr, if_neg (fun ⟨k, h1, h2⟩ => by
          have hk0 : k = ⟨0, Nat.succ_pos n⟩ := by
            have := congrArg Fin.val (h0.symm.trans h1)
            rw [huIdx_val, huIdx_val] at this; exact Fin.ext (by dsimp only at this; omega)
          exact hr (h2.trans (hk0 ▸ h0.symm)))]
    have he0_ne : e0 ≠ algZero F D := by
      intro h; have h0 := congrFun h e0idx
      unfold e0 stdVec algZero at h0; rw [if_pos rfl] at h0
      exact F.zero_ne_one h0.symm
    have he0Ae0 : ∀ a : Fin D → K, ∃ c : K, algMul F A (algMul F A e0 a) e0 = algSmul F c e0 := by
      intro a
      refine ⟨a e0idx, ?_⟩
      funext r
      rw [hmul_e0_right]
      have h0 : e0idx = uIdx ⟨0, Nat.succ_pos n⟩ := Fin.ext (by rw [huIdx_val]; dsimp only [e0idx]; omega)
      have hv0 : e0idx = vIdx ⟨0, Nat.succ_pos n⟩ := Fin.ext (by rw [hvIdx_val]; dsimp only [e0idx]; omega)
      rw [kSum_congr F (g := fun k : Fin (n + 1) =>
          if k = ⟨0, Nat.succ_pos n⟩ then F.mul (a e0idx) (e0 r) else F.zero) (fun k => by
        rw [hmul_e0_left]
        by_cases hk : k = ⟨0, Nat.succ_pos n⟩
        · subst hk
          rw [if_pos rfl]
          have hsum : kSum F (fun i : Fin (n + 1) => F.mul (a (vIdx i)) (stdVec F (vIdx i) (uIdx ⟨0, Nat.succ_pos n⟩))) = a e0idx := by
            rw [kSum_congr F (g := fun i : Fin (n + 1) => if i = ⟨0, Nat.succ_pos n⟩ then a e0idx else F.zero) (fun i => by
              unfold stdVec
              by_cases hi : i = ⟨0, Nat.succ_pos n⟩
              · subst hi; rw [if_pos (h0.symm.trans hv0), if_pos rfl, ← hv0, f_mul_one]
              · have hne : uIdx ⟨0, Nat.succ_pos n⟩ ≠ vIdx i := by
                  intro heq; apply hi
                  have hval := congrArg Fin.val heq
                  rw [huIdx_val, hvIdx_val] at hval
                  have hmul : i.val * (n + 1) = 0 := by dsimp only at hval; omega
                  rcases Nat.mul_eq_zero.mp hmul with h1 | h2
                  · exact Fin.ext h1
                  · exact False.elim (Nat.succ_ne_zero n h2)
                rw [if_neg hne, if_neg hi, f_mul_zero])]
            exact kSum_ite_eq F ⟨0, Nat.succ_pos n⟩ (a e0idx)
          rw [hsum, ← h0]
        · rw [if_neg hk]
          have hsum0 : kSum F (fun i : Fin (n + 1) => F.mul (a (vIdx i)) (stdVec F (vIdx i) (uIdx k))) = F.zero := by
            apply kSum_eq_zero_of_all_zero; intro i
            unfold stdVec
            have hne : uIdx k ≠ vIdx i := by
              intro heq; apply hk
              have hval := congrArg Fin.val heq
              rw [huIdx_val, hvIdx_val] at hval
              have hlt := k.isLt
              have hki : k.val = i.val * (n + 1) := by omega
              cases hi : i.val with
              | zero => rw [hi, Nat.zero_mul] at hki; exact Fin.ext hki
              | succ m =>
                rw [hi] at hki
                have hge : (m + 1) * (n + 1) ≥ n + 1 := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                omega
            rw [if_neg hne, f_mul_zero]
          rw [hsum0, f_zero_mul])]
      rw [kSum_ite_eq]; rfl
    have hher : IsPrimHeredityIdeal F A J1 e0 := by
      refine ⟨he0_idem, he0_ne, he0Ae0, n + 1, n + 1, fun k => stdVec F (uIdx k), fun i => stdVec F (vIdx i), ?_, ?_, ?_⟩
      · -- Basis of A e0
        refine ⟨?_, ?_, ?_⟩
        · intro c hc k
          have hk := hc (uIdx k)
          rw [kSum_congr F (g := fun j : Fin (n + 1) => if j = k then c k else F.zero) (fun j => by
            dsimp only; unfold stdVec
            by_cases hjk : j = k
            · subst hjk; rw [if_pos rfl, if_pos rfl, f_mul_one]
            · have hne : uIdx k ≠ uIdx j := by
                intro h; apply hjk
                have := congrArg Fin.val h; rw [huIdx_val, huIdx_val] at this
                exact Fin.ext (by omega)
              rw [if_neg hne, if_neg hjk, f_mul_zero])] at hk
          rw [kSum_ite_eq] at hk; exact hk
        · intro k
          refine ⟨stdVec F (uIdx k), ?_⟩
          funext r; rw [hmul_e0_right]
          rw [kSum_congr F (g := fun j : Fin (n + 1) => if j = k then stdVec F (uIdx k) r else F.zero) (fun j => by
            by_cases hjk : j = k
            · subst hjk; unfold stdVec; rw [if_pos rfl, if_pos rfl, F.one_mul]
            · have hne : uIdx j ≠ uIdx k := by
                intro h; apply hjk
                have := congrArg Fin.val h; rw [huIdx_val, huIdx_val] at this
                exact Fin.ext (by omega)
              unfold stdVec; rw [if_neg hne, if_neg hjk, f_zero_mul])]
          exact (kSum_ite_eq F k _).symm
        · intro x ⟨a, ha⟩
          refine ⟨fun k => a (uIdx k), fun r => by rw [ha, hmul_e0_right]⟩
      · -- Basis of e0 A
        refine ⟨?_, ?_, ?_⟩
        · intro c hc i
          have hi := hc (vIdx i)
          rw [kSum_congr F (g := fun j : Fin (n + 1) => if j = i then c i else F.zero) (fun j => by
            dsimp only; unfold stdVec
            by_cases hji : j = i
            · subst hji; rw [if_pos rfl, if_pos rfl, f_mul_one]
            · have hne : vIdx i ≠ vIdx j := by
                intro h; apply hji
                have := congrArg Fin.val h; rw [hvIdx_val, hvIdx_val] at this
                have hmul : i.val * (n + 1) = j.val * (n + 1) := by omega
                exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hmul).symm
              rw [if_neg hne, if_neg hji, f_mul_zero])] at hi
          rw [kSum_ite_eq] at hi; exact hi
        · intro i
          refine ⟨stdVec F (vIdx i), ?_⟩
          funext r; rw [hmul_e0_left]
          rw [kSum_congr F (g := fun j : Fin (n + 1) => if j = i then stdVec F (vIdx i) r else F.zero) (fun j => by
            by_cases hji : j = i
            · subst hji; unfold stdVec; rw [if_pos rfl, if_pos rfl, F.one_mul]
            · have hne : vIdx j ≠ vIdx i := by
                intro h; apply hji
                have := congrArg Fin.val h; rw [hvIdx_val, hvIdx_val] at this
                have hmul : j.val * (n + 1) = i.val * (n + 1) := by omega
                exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) hmul)
              unfold stdVec; rw [if_neg hne, if_neg hji, f_zero_mul])]
          exact (kSum_ite_eq F i _).symm
        · intro y ⟨b, hb⟩
          refine ⟨fun i => b (vIdx i), fun r => by rw [hb, hmul_e0_left]⟩
      · -- Basis of J1 via u_k * v_i = stdVec (uvIdx k i)
        let phi : Fin ((n + 1) * (n + 1)) → Fin D := fun idx =>
          uvIdx ⟨idx.val / (n + 1), Nat.div_lt_of_lt_mul idx.isLt⟩
                ⟨idx.val % (n + 1), Nat.mod_lt idx.val (Nat.succ_pos n)⟩
        have hphi_inj : ∀ idx1 idx2 : Fin ((n + 1) * (n + 1)), phi idx1 = phi idx2 → idx1 = idx2 := by
          intro idx1 idx2 h
          have hv := congrArg Fin.val h
          dsimp only [phi] at hv
          rw [huvIdx_val, huvIdx_val] at hv
          dsimp only at hv
          have hrem : (idx1.val % (n + 1)) * (n + 1) + idx1.val / (n + 1) =
              (idx2.val % (n + 1)) * (n + 1) + idx2.val / (n + 1) := by omega
          have hlt1 : idx1.val / (n + 1) < n + 1 := Nat.div_lt_of_lt_mul idx1.isLt
          have hlt2 : idx2.val / (n + 1) < n + 1 := Nat.div_lt_of_lt_mul idx2.isLt
          have hdiv1 : ((idx1.val % (n + 1)) * (n + 1) + idx1.val / (n + 1)) / (n + 1) = idx1.val % (n + 1) := by
            rw [Nat.add_comm, Nat.mul_comm (idx1.val % (n + 1)) (n + 1),
                Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hlt1, Nat.zero_add]
          have hdiv2 : ((idx2.val % (n + 1)) * (n + 1) + idx2.val / (n + 1)) / (n + 1) = idx2.val % (n + 1) := by
            rw [Nat.add_comm, Nat.mul_comm (idx2.val % (n + 1)) (n + 1),
                Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hlt2, Nat.zero_add]
          have hmod_eq : idx1.val % (n + 1) = idx2.val % (n + 1) := by
            rw [← hdiv1, hrem, hdiv2]
          have hdiv_eq : idx1.val / (n + 1) = idx2.val / (n + 1) := by
            rw [hmod_eq] at hrem; omega
          have hd1 := Nat.div_add_mod idx1.val (n + 1)
          have hd2 := Nat.div_add_mod idx2.val (n + 1)
          rw [hdiv_eq, hmod_eq] at hd1
          exact Fin.ext (by omega)
        have hphi_ge : ∀ idx : Fin ((n + 1) * (n + 1)), d ≤ (phi idx).val := by
          intro idx; dsimp only [phi]; rw [huvIdx_val]; omega
        have hphi_surj : ∀ r : Fin D, ¬ r.val < d → ∃ idx : Fin ((n + 1) * (n + 1)), phi idx = r := by
          intro r hr
          let rem := r.val - d
          have hrem : rem < (n + 1) * (n + 1) := by omega
          let i : Fin (n + 1) := ⟨rem / (n + 1), Nat.div_lt_of_lt_mul hrem⟩
          let k : Fin (n + 1) := ⟨rem % (n + 1), Nat.mod_lt rem (Nat.succ_pos n)⟩
          have hidx_lt : k.val * (n + 1) + i.val < (n + 1) * (n + 1) := by
            have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
            have hmul : k.val * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hk
            have hsq : n * (n + 1) + (n + 1) = (n + 1) * (n + 1) := by rw [Nat.add_mul, Nat.one_mul]
            omega
          refine ⟨⟨k.val * (n + 1) + i.val, hidx_lt⟩, ?_⟩
          apply Fin.ext
          dsimp only [phi]; rw [huvIdx_val]; dsimp only
          have hd : (k.val * (n + 1) + i.val) / (n + 1) = k.val := by
            rw [Nat.add_comm, Nat.mul_comm k.val (n + 1),
                Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt i.isLt, Nat.zero_add]
          have hm : (k.val * (n + 1) + i.val) % (n + 1) = i.val := by
            rw [Nat.add_comm, Nat.mul_comm k.val (n + 1),
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
          rw [hd, hm]
          have hdm := Nat.div_add_mod rem (n + 1)
          dsimp only [i, k, rem] at hdm ⊢
          rw [Nat.mul_comm ((r.val - d) / (n + 1)) (n + 1)]
          omega
        have hbasis_eq : ∀ idx : Fin ((n + 1) * (n + 1)),
            algMul F A
              (stdVec F (uIdx ⟨idx.val / (n + 1), Nat.div_lt_of_lt_mul idx.isLt⟩))
              (stdVec F (vIdx ⟨idx.val % (n + 1), Nat.mod_lt idx.val (Nat.succ_pos n)⟩)) =
            stdVec F (phi idx) := fun idx => huv_mul _ _
        refine ⟨?_, ?_, ?_⟩
        · intro c hc idx
          have hcoord := hc (phi idx)
          rw [kSum_congr F (g := fun j => if j = idx then c idx else F.zero) (fun j => by
            dsimp only; rw [hbasis_eq j]
            unfold stdVec
            by_cases hji : j = idx
            · subst hji; rw [if_pos rfl, if_pos rfl, f_mul_one]
            · have hne : phi idx ≠ phi j := fun h => hji (hphi_inj j idx h.symm)
              rw [if_neg hne, if_neg hji, f_mul_zero])] at hcoord
          rw [kSum_ite_eq] at hcoord; exact hcoord
        · intro idx r hr
          dsimp only; rw [hbasis_eq idx]
          unfold stdVec
          have hne : r ≠ phi idx := fun h => by have := hphi_ge idx; rw [← h] at this; omega
          rw [if_neg hne]
        · intro x hx
          refine ⟨fun idx => x (phi idx), fun r => ?_⟩
          by_cases hr : r.val < d
          · rw [hx r hr]
            symm; apply kSum_eq_zero_of_all_zero; intro idx
            dsimp only; rw [hbasis_eq idx]; unfold stdVec
            have hne : r ≠ phi idx := fun h => by have := hphi_ge idx; rw [← h] at this; omega
            rw [if_neg hne, f_mul_zero]
          · rcases hphi_surj r hr with ⟨idx0, hidx0⟩
            rw [kSum_congr F (g := fun idx => if idx = idx0 then x r else F.zero) (fun idx => by
              dsimp only; rw [hbasis_eq idx]; unfold stdVec
              by_cases h : idx = idx0
              · subst h; rw [hidx0, if_pos rfl, if_pos rfl, f_mul_one]
              · have hne : r ≠ phi idx := fun heq => h (hphi_inj idx idx0 (heq.symm.trans hidx0.symm))
                rw [if_neg hne, if_neg h, f_mul_zero])]
            exact (kSum_ite_eq F idx0 (x r)).symm
    exact IsQuasiHereditary.step A B J1 e0
      (auslander_isAssocUnital F (n + 1)) (auslander_isAssocUnital F n)
      hher hquot (auslander_isQuasiHereditary F n)

/-! ## Section 4: Part 3 — `Π(A_2)` Is Frobenius & `End_{Π(A_2)}(P_1 ⊕ P_2 ⊕ S_1)` Is Quasi-Hereditary -/

private theorem kSum_fin4 {K : Type} (F : FieldData K) (f : Fin 4 → K) :
    kSum F f = F.add (F.add (F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)) (f ⟨3, by omega⟩) := by
  simp only [kSum, kSumAux, F.zero_add]

private theorem preprojA2_mul_0 {K : Type} (F : FieldData K) (x y : Fin 4 → K) :
    algMul F (preprojA2 F) x y ⟨0, by omega⟩ = F.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) := by
  unfold algMul; rw [kSum_fin4]
  simp only [kSum_fin4, preprojA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem preprojA2_mul_1 {K : Type} (F : FieldData K) (x y : Fin 4 → K) :
    algMul F (preprojA2 F) x y ⟨1, by omega⟩ = F.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩) := by
  unfold algMul; rw [kSum_fin4]
  simp only [kSum_fin4, preprojA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem preprojA2_mul_2 {K : Type} (F : FieldData K) (x y : Fin 4 → K) :
    algMul F (preprojA2 F) x y ⟨2, by omega⟩ =
    F.add (F.mul (x ⟨1, by omega⟩) (y ⟨2, by omega⟩)) (F.mul (x ⟨2, by omega⟩) (y ⟨0, by omega⟩)) := by
  unfold algMul; rw [kSum_fin4]
  simp only [kSum_fin4, preprojA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem preprojA2_mul_3 {K : Type} (F : FieldData K) (x y : Fin 4 → K) :
    algMul F (preprojA2 F) x y ⟨3, by omega⟩ =
    F.add (F.mul (x ⟨0, by omega⟩) (y ⟨3, by omega⟩)) (F.mul (x ⟨3, by omega⟩) (y ⟨1, by omega⟩)) := by
  unfold algMul; rw [kSum_fin4]
  simp only [kSum_fin4, preprojA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem preprojA2_isAssocUnital {K : Type} (F : FieldData K) :
    IsAssocUnital F (preprojA2 F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [preprojA2_mul_0, preprojA2_mul_0, preprojA2_mul_0, preprojA2_mul_0, F.mul_assoc]
    | 1 => rw [preprojA2_mul_1, preprojA2_mul_1, preprojA2_mul_1, preprojA2_mul_1, F.mul_assoc]
    | 2 =>
      rw [preprojA2_mul_2, preprojA2_mul_1, preprojA2_mul_2, preprojA2_mul_2, preprojA2_mul_2, preprojA2_mul_0]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | 3 =>
      rw [preprojA2_mul_3, preprojA2_mul_0, preprojA2_mul_3, preprojA2_mul_3, preprojA2_mul_3, preprojA2_mul_1]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | _ + 4 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [preprojA2_mul_0]; dsimp only [preprojA2]; simp [F.one_mul]
    | 1 => rw [preprojA2_mul_1]; dsimp only [preprojA2]; simp [F.one_mul]
    | 2 => rw [preprojA2_mul_2]; dsimp only [preprojA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | 3 => rw [preprojA2_mul_3]; dsimp only [preprojA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | _ + 4 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [preprojA2_mul_0]; dsimp only [preprojA2]; simp [f_mul_one]
    | 1 => rw [preprojA2_mul_1]; dsimp only [preprojA2]; simp [f_mul_one]
    | 2 => rw [preprojA2_mul_2]; dsimp only [preprojA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | 3 => rw [preprojA2_mul_3]; dsimp only [preprojA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | _ + 4 => omega

private theorem preprojA2_isFrobenius {K : Type} (F : FieldData K) :
    IsFrobeniusAlg F (preprojA2 F) := by
  let beta : (Fin 4 → K) → (Fin 4 → K) → K := fun x y =>
    F.add (algMul F (preprojA2 F) x y ⟨2, by omega⟩) (algMul F (preprojA2 F) x y ⟨3, by omega⟩)
  refine ⟨beta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; dsimp only [beta]; rw [algMul_add_left]; unfold algAdd
    rw [F.add_assoc, ← F.add_assoc (algMul F (preprojA2 F) y z ⟨2, by omega⟩),
        F.add_comm (algMul F (preprojA2 F) y z ⟨2, by omega⟩), F.add_assoc, ← F.add_assoc]
  · intro c x y; dsimp only [beta]; rw [algMul_smul_left]; unfold algSmul; rw [← F.left_distrib]
  · intro x y z; dsimp only [beta]; rw [algMul_add_right]; unfold algAdd
    rw [F.add_assoc, ← F.add_assoc (algMul F (preprojA2 F) x z ⟨2, by omega⟩),
        F.add_comm (algMul F (preprojA2 F) x z ⟨2, by omega⟩), F.add_assoc, ← F.add_assoc]
  · intro c x y; dsimp only [beta]; rw [algMul_smul_right]; unfold algSmul; rw [← F.left_distrib]
  · intro x y z; dsimp only [beta]; rw [(preprojA2_isAssocUnital F).1 x y z]
  · intro x hx; funext k
    have h0 := hx (stdVec F ⟨3, by omega⟩)
    have h1 := hx (stdVec F ⟨2, by omega⟩)
    have h2 := hx (stdVec F ⟨0, by omega⟩)
    have h3 := hx (stdVec F ⟨1, by omega⟩)
    dsimp only [beta] at h0 h1 h2 h3
    rw [preprojA2_mul_2, preprojA2_mul_3] at h0 h1 h2 h3
    unfold stdVec at h0 h1 h2 h3
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_zero, f_mul_one, F.zero_add, f_add_zero] at h0 h1 h2 h3
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | _ + 4 => omega
  · intro y hy; funext k
    have h0 := hy (stdVec F ⟨2, by omega⟩)
    have h1 := hy (stdVec F ⟨3, by omega⟩)
    have h2 := hy (stdVec F ⟨1, by omega⟩)
    have h3 := hy (stdVec F ⟨0, by omega⟩)
    dsimp only [beta] at h0 h1 h2 h3
    rw [preprojA2_mul_2, preprojA2_mul_3] at h0 h1 h2 h3
    unfold stdVec at h0 h1 h2 h3
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_zero_mul, F.one_mul, F.zero_add, f_add_zero] at h0 h1 h2 h3
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | _ + 4 => omega

private theorem kSum_fin1 {K : Type} (F : FieldData K) (f : Fin 1 → K) :
    kSum F f = f ⟨0, by omega⟩ := by
  simp only [kSum, kSumAux, F.zero_add]

private theorem kSum_fin2 {K : Type} (F : FieldData K) (f : Fin 2 → K) :
    kSum F f = F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
  simp only [kSum, kSumAux, F.zero_add]

private theorem kSum_fin3 {K : Type} (F : FieldData K) (f : Fin 3 → K) :
    kSum F f = F.add (F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩) := by
  simp only [kSum, kSumAux, F.zero_add]

private theorem kSum_fin7 {K : Type} (F : FieldData K) (f : Fin 7 → K) :
    kSum F f =
    F.add (F.add (F.add (F.add (F.add (F.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩))
      (f ⟨3, by omega⟩)) (f ⟨4, by omega⟩)) (f ⟨5, by omega⟩)) (f ⟨6, by omega⟩) := by
  simp only [kSum, kSumAux, F.zero_add]

private theorem endClusterA2_mul_0 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨0, by omega⟩ = F.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_1 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨1, by omega⟩ = F.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_2 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨2, by omega⟩ = F.mul (x ⟨2, by omega⟩) (y ⟨2, by omega⟩) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_3 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨3, by omega⟩ =
    F.add (F.mul (x ⟨2, by omega⟩) (y ⟨3, by omega⟩)) (F.mul (x ⟨3, by omega⟩) (y ⟨0, by omega⟩)) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_4 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨4, by omega⟩ =
    F.add (F.mul (x ⟨1, by omega⟩) (y ⟨4, by omega⟩)) (F.mul (x ⟨4, by omega⟩) (y ⟨2, by omega⟩)) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_5 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨5, by omega⟩ =
    F.add (F.mul (x ⟨0, by omega⟩) (y ⟨5, by omega⟩)) (F.mul (x ⟨5, by omega⟩) (y ⟨1, by omega⟩)) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_mul_6 {K : Type} (F : FieldData K) (x y : Fin 7 → K) :
    algMul F (endClusterA2 F) x y ⟨6, by omega⟩ =
    F.add (F.add (F.mul (x ⟨1, by omega⟩) (y ⟨6, by omega⟩)) (F.mul (x ⟨4, by omega⟩) (y ⟨3, by omega⟩)))
          (F.mul (x ⟨6, by omega⟩) (y ⟨0, by omega⟩)) := by
  unfold algMul; rw [kSum_fin7]
  simp only [kSum_fin7, endClusterA2]; simp [f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem endClusterA2_isAssocUnital {K : Type} (F : FieldData K) :
    IsAssocUnital F (endClusterA2 F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0, endClusterA2_mul_0, endClusterA2_mul_0, endClusterA2_mul_0, F.mul_assoc]
    | 1 => rw [endClusterA2_mul_1, endClusterA2_mul_1, endClusterA2_mul_1, endClusterA2_mul_1, F.mul_assoc]
    | 2 => rw [endClusterA2_mul_2, endClusterA2_mul_2, endClusterA2_mul_2, endClusterA2_mul_2, F.mul_assoc]
    | 3 =>
      rw [endClusterA2_mul_3, endClusterA2_mul_2, endClusterA2_mul_3, endClusterA2_mul_3, endClusterA2_mul_3, endClusterA2_mul_0]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | 4 =>
      rw [endClusterA2_mul_4, endClusterA2_mul_1, endClusterA2_mul_4, endClusterA2_mul_4, endClusterA2_mul_4, endClusterA2_mul_2]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | 5 =>
      rw [endClusterA2_mul_5, endClusterA2_mul_0, endClusterA2_mul_5, endClusterA2_mul_5, endClusterA2_mul_5, endClusterA2_mul_1]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | 6 =>
      rw [endClusterA2_mul_6, endClusterA2_mul_1, endClusterA2_mul_4, endClusterA2_mul_6,
          endClusterA2_mul_6, endClusterA2_mul_6, endClusterA2_mul_3, endClusterA2_mul_0]
      rw [f_right_distrib, f_right_distrib, f_right_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
      rw [F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc]
      simp only [F.add_assoc]
      congr 1; congr 1
      rw [← F.add_assoc (F.mul (x ⟨4, by omega⟩) (F.mul (y ⟨2, by omega⟩) (z ⟨3, by omega⟩))),
          F.add_comm (F.mul (x ⟨4, by omega⟩) (F.mul (y ⟨2, by omega⟩) (z ⟨3, by omega⟩))),
          F.add_assoc]
    | _ + 7 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [endClusterA2]; simp [F.one_mul]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [endClusterA2]; simp [F.one_mul]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [endClusterA2]; simp [F.one_mul]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [endClusterA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [endClusterA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [endClusterA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [endClusterA2]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | _ + 7 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [endClusterA2]; simp [f_mul_one]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [endClusterA2]; simp [f_mul_one]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [endClusterA2]; simp [f_mul_one]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [endClusterA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [endClusterA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [endClusterA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [endClusterA2]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | _ + 7 => omega

private def pathA2Alg {K : Type} (F : FieldData K) : FinAlg F 3 where
  sc := fun i j k =>
    if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨
       (i.val = 1 ∧ j.val = 1 ∧ k.val = 1) ∨
       (i.val = 0 ∧ j.val = 2 ∧ k.val = 2) ∨
       (i.val = 2 ∧ j.val = 1 ∧ k.val = 2)
    then F.one else F.zero
  one := fun k => if k.val = 0 ∨ k.val = 1 then F.one else F.zero

private theorem pathA2_mul_0 {K : Type} (F : FieldData K) (x y : Fin 3 → K) :
    algMul F (pathA2Alg F) x y ⟨0, by omega⟩ = F.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) := by
  unfold algMul; rw [kSum_fin3]
  simp [kSum_fin3, pathA2Alg, f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem pathA2_mul_1 {K : Type} (F : FieldData K) (x y : Fin 3 → K) :
    algMul F (pathA2Alg F) x y ⟨1, by omega⟩ = F.mul (x ⟨1, by omega⟩) (y ⟨1, by omega⟩) := by
  unfold algMul; rw [kSum_fin3]
  simp [kSum_fin3, pathA2Alg, f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem pathA2_mul_2 {K : Type} (F : FieldData K) (x y : Fin 3 → K) :
    algMul F (pathA2Alg F) x y ⟨2, by omega⟩ =
    F.add (F.mul (x ⟨0, by omega⟩) (y ⟨2, by omega⟩)) (F.mul (x ⟨2, by omega⟩) (y ⟨1, by omega⟩)) := by
  unfold algMul; rw [kSum_fin3]
  simp [kSum_fin3, pathA2Alg, f_mul_zero, f_mul_one, f_add_zero, F.zero_add]

private theorem pathA2_isAssocUnital {K : Type} (F : FieldData K) :
    IsAssocUnital F (pathA2Alg F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [pathA2_mul_0, pathA2_mul_0, pathA2_mul_0, pathA2_mul_0, F.mul_assoc]
    | 1 => rw [pathA2_mul_1, pathA2_mul_1, pathA2_mul_1, pathA2_mul_1, F.mul_assoc]
    | 2 =>
      rw [pathA2_mul_2, pathA2_mul_0, pathA2_mul_2, pathA2_mul_2, pathA2_mul_2, pathA2_mul_1]
      rw [f_right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]
    | _ + 3 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [pathA2_mul_0]; dsimp only [pathA2Alg]; simp [F.one_mul]
    | 1 => rw [pathA2_mul_1]; dsimp only [pathA2Alg]; simp [F.one_mul]
    | 2 => rw [pathA2_mul_2]; dsimp only [pathA2Alg]; simp [F.one_mul, f_zero_mul, f_add_zero]
    | _ + 3 => omega
  · intro x; funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [pathA2_mul_0]; dsimp only [pathA2Alg]; simp [f_mul_one]
    | 1 => rw [pathA2_mul_1]; dsimp only [pathA2Alg]; simp [f_mul_one]
    | 2 => rw [pathA2_mul_2]; dsimp only [pathA2Alg]; simp [f_mul_one, f_mul_zero, F.zero_add]
    | _ + 3 => omega

private def fieldAlg {K : Type} (F : FieldData K) : FinAlg F 1 where
  sc := fun _ _ _ => F.one
  one := fun _ => F.one

private def zeroAlg {K : Type} (F : FieldData K) : FinAlg F 0 where
  sc := fun i _ _ => Fin.elim0 i
  one := fun i => Fin.elim0 i

private theorem fieldAlg_mul_0 {K : Type} (F : FieldData K) (x y : Fin 1 → K) :
    algMul F (fieldAlg F) x y ⟨0, by omega⟩ = F.mul (x ⟨0, by omega⟩) (y ⟨0, by omega⟩) := by
  unfold algMul; rw [kSum_fin1, kSum_fin1]; dsimp only [fieldAlg]; rw [f_mul_one]

private theorem fieldAlg_isAssocUnital {K : Type} (F : FieldData K) :
    IsAssocUnital F (fieldAlg F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z; funext k; rcases k with ⟨kv, hkv⟩
    have hk : kv = 0 := by omega
    subst hk; rw [fieldAlg_mul_0, fieldAlg_mul_0, fieldAlg_mul_0, fieldAlg_mul_0, F.mul_assoc]
  · intro x; funext k; rcases k with ⟨kv, hkv⟩
    have hk : kv = 0 := by omega
    subst hk; rw [fieldAlg_mul_0]; dsimp only [fieldAlg]; rw [F.one_mul]
  · intro x; funext k; rcases k with ⟨kv, hkv⟩
    have hk : kv = 0 := by omega
    subst hk; rw [fieldAlg_mul_0]; dsimp only [fieldAlg]; rw [f_mul_one]

private theorem zeroAlg_isAssocUnital {K : Type} (F : FieldData K) :
    IsAssocUnital F (zeroAlg F) :=
  ⟨fun _ _ _ => funext (fun i => Fin.elim0 i),
   fun _ => funext (fun i => Fin.elim0 i),
   fun _ => funext (fun i => Fin.elim0 i)⟩

private theorem fieldAlg_isQuasiHereditary {K : Type} (F : FieldData K) :
    IsQuasiHereditary F (fieldAlg F) := by
  let I : TwoSidedIdeal F (fieldAlg F) := {
    mem := fun _ => True
    zero_mem := trivial
    add_mem := fun _ _ _ _ => trivial
    smul_mem := fun _ _ _ => trivial
    left_mul_mem := fun _ _ _ => trivial
    right_mul_mem := fun _ _ _ => trivial
  }
  let e : Fin 1 → K := stdVec F ⟨0, by omega⟩
  have hher : IsPrimHeredityIdeal F (fieldAlg F) I e := by
    refine ⟨?_, ?_, ?_, 1, 1, fun _ => e, fun _ => e, ?_, ?_, ?_⟩
    · funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
      subst hk; rw [fieldAlg_mul_0]; unfold e stdVec; simp [F.one_mul]
    · intro h; have h0 := congrFun h ⟨0, by omega⟩
      unfold e stdVec algZero at h0; simp at h0; exact F.zero_ne_one h0.symm
    · intro a; refine ⟨a ⟨0, by omega⟩, ?_⟩
      funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
      subst hk; rw [fieldAlg_mul_0, fieldAlg_mul_0]; unfold e stdVec algSmul
      simp only [↓reduceIte, F.one_mul, f_mul_one]
    · refine ⟨?_, fun _ => ⟨e, ?_⟩, fun x _ => ⟨fun _ => x ⟨0, by omega⟩, fun k => ?_⟩⟩
      · intro c hc i; have h0 := hc ⟨0, by omega⟩
        rw [kSum_fin1] at h0; unfold e stdVec at h0; simp only [↓reduceIte, f_mul_one] at h0
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]; exact h0
      · funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
        subst hk; rw [fieldAlg_mul_0]; unfold e stdVec; simp [F.one_mul]
      · rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
        subst hk; rw [kSum_fin1]; unfold e stdVec; simp only [↓reduceIte, f_mul_one]
    · refine ⟨?_, fun _ => ⟨e, ?_⟩, fun y _ => ⟨fun _ => y ⟨0, by omega⟩, fun k => ?_⟩⟩
      · intro c hc i; have h0 := hc ⟨0, by omega⟩
        rw [kSum_fin1] at h0; unfold e stdVec at h0; simp only [↓reduceIte, f_mul_one] at h0
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]; exact h0
      · funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
        subst hk; rw [fieldAlg_mul_0]; unfold e stdVec; simp [F.one_mul]
      · rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
        subst hk; rw [kSum_fin1]; unfold e stdVec; simp only [↓reduceIte, f_mul_one]
    · refine ⟨?_, fun _ => trivial, fun x _ => ⟨fun _ => x ⟨0, by omega⟩, fun k => ?_⟩⟩
      · intro c hc i; have h0 := hc ⟨0, by omega⟩
        rw [kSum_fin1] at h0; dsimp only at h0
        rw [fieldAlg_mul_0] at h0; unfold e stdVec at h0
        simp only [↓reduceIte, F.one_mul, f_mul_one] at h0
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]; exact h0
      · rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
        subst hk; rw [kSum_fin1]; dsimp only
        rw [fieldAlg_mul_0]; unfold e stdVec
        simp only [↓reduceIte, F.one_mul, f_mul_one]
  have hquot : AlgQuotient F (fieldAlg F) I (zeroAlg F) := by
    refine ⟨⟨fun _ i => Fin.elim0 i, fun _ _ => funext (fun i => Fin.elim0 i),
      fun _ _ => funext (fun i => Fin.elim0 i), funext (fun i => Fin.elim0 i),
      fun _ _ => funext (fun i => Fin.elim0 i)⟩,
      fun y => ⟨algZero F 1, funext (fun i => Fin.elim0 i)⟩,
      fun _ => ⟨fun _ => trivial, fun _ => funext (fun i => Fin.elim0 i)⟩⟩
  exact IsQuasiHereditary.step (fieldAlg F) (zeroAlg F) I e
    (fieldAlg_isAssocUnital F) (zeroAlg_isAssocUnital F) hher hquot
    (IsQuasiHereditary.zero (zeroAlg F))

private theorem pathA2_isQuasiHereditary {K : Type} (F : FieldData K) :
    IsQuasiHereditary F (pathA2Alg F) := by
  let I : TwoSidedIdeal F (pathA2Alg F) := {
    mem := fun x => x ⟨1, by omega⟩ = F.zero
    zero_mem := rfl
    add_mem := fun x y hx hy => by unfold algAdd; rw [hx, hy, F.zero_add]
    smul_mem := fun c x hx => by unfold algSmul; rw [hx, f_mul_zero]
    left_mul_mem := fun a x hx => by rw [pathA2_mul_1, hx, f_mul_zero]
    right_mul_mem := fun x a hx => by rw [pathA2_mul_1, hx, f_zero_mul]
  }
  let e : Fin 3 → K := stdVec F ⟨0, by omega⟩
  let u : Fin 1 → (Fin 3 → K) := fun _ => e
  let v : Fin 2 → (Fin 3 → K) := fun i => if i.val = 0 then stdVec F ⟨0, by omega⟩ else stdVec F ⟨2, by omega⟩
  have hher : IsPrimHeredityIdeal F (pathA2Alg F) I e := by
    refine ⟨?_, ?_, ?_, 1, 2, u, v, ?_, ?_, ?_⟩
    · funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => rw [pathA2_mul_0]; unfold e stdVec; simp [F.one_mul]
      | 1 => rw [pathA2_mul_1]; unfold e stdVec; simp [f_zero_mul]
      | 2 => rw [pathA2_mul_2]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
      | _ + 3 => omega
    · intro h; have h0 := congrFun h ⟨0, by omega⟩
      unfold e stdVec algZero at h0; simp at h0; exact F.zero_ne_one h0.symm
    · intro a; refine ⟨a ⟨0, by omega⟩, ?_⟩
      funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => rw [pathA2_mul_0, pathA2_mul_0]; unfold e stdVec algSmul; simp [F.one_mul, f_mul_one]
      | 1 => rw [pathA2_mul_1, pathA2_mul_1]; unfold e stdVec algSmul; simp [f_zero_mul, f_mul_zero]
      | 2 => rw [pathA2_mul_2, pathA2_mul_0, pathA2_mul_2]; unfold e stdVec algSmul
             simp [f_mul_zero, f_zero_mul, F.zero_add]
      | _ + 3 => omega
    · -- Basis of A e: {e}
      refine ⟨?_, ?_, ?_⟩
      · intro c hc i; have h0 := hc ⟨0, by omega⟩
        rw [kSum_fin1] at h0; dsimp only [u] at h0; unfold e stdVec at h0
        simp only [↓reduceIte, f_mul_one] at h0
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hi]; exact h0
      · intro _; refine ⟨e, ?_⟩
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [pathA2_mul_0]; dsimp only [u]; unfold e stdVec; simp [F.one_mul]
        | 1 => rw [pathA2_mul_1]; dsimp only [u]; unfold e stdVec; simp [f_zero_mul]
        | 2 => rw [pathA2_mul_2]; dsimp only [u]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | _ + 3 => omega
      · intro x ⟨a, ha⟩; refine ⟨fun _ => a ⟨0, by omega⟩, fun k => ?_⟩
        rw [ha, kSum_fin1]; dsimp only [u]; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [pathA2_mul_0]
        | 1 => rw [pathA2_mul_1]; unfold e stdVec; simp [f_mul_zero]
        | 2 => rw [pathA2_mul_2]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | _ + 3 => omega
    · -- Basis of e A: {stdVec 0, stdVec 2}
      refine ⟨?_, ?_, ?_⟩
      · intro c hc i
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h0 := hc ⟨0, by omega⟩
          rw [kSum_fin2] at h0; dsimp only [v] at h0; unfold stdVec at h0
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero] at h0
          exact h0
        | 1 =>
          have h2 := hc ⟨2, by omega⟩
          rw [kSum_fin2] at h2; dsimp only [v] at h2; unfold stdVec at h2
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, F.zero_add] at h2
          exact h2
        | _ + 2 => omega
      · intro i; refine ⟨v i, ?_⟩
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          funext k; rcases k with ⟨kv, hkv⟩
          match kv with
          | 0 => rw [pathA2_mul_0]; dsimp only [v]; unfold e stdVec; simp [F.one_mul]
          | 1 => rw [pathA2_mul_1]; dsimp only [v]; unfold e stdVec; simp [f_zero_mul]
          | 2 => rw [pathA2_mul_2]; dsimp only [v]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
          | _ + 3 => omega
        | 1 =>
          funext k; rcases k with ⟨kv, hkv⟩
          match kv with
          | 0 => rw [pathA2_mul_0]; dsimp only [v]; unfold e stdVec; simp [f_mul_zero]
          | 1 => rw [pathA2_mul_1]; dsimp only [v]; unfold e stdVec; simp [f_zero_mul]
          | 2 => rw [pathA2_mul_2]; dsimp only [v]; unfold e stdVec; simp [F.one_mul, f_zero_mul, f_add_zero]
          | _ + 3 => omega
        | _ + 2 => omega
      · intro y ⟨b, hb⟩
        refine ⟨fun i => if i.val = 0 then b ⟨0, by omega⟩ else b ⟨2, by omega⟩, fun k => ?_⟩
        rw [hb, kSum_fin2]; dsimp only [v]; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [pathA2_mul_0]; unfold e stdVec; simp [F.one_mul, f_mul_one, f_mul_zero, f_add_zero]
        | 1 => rw [pathA2_mul_1]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 2 => rw [pathA2_mul_2]; unfold e stdVec; simp [F.one_mul, f_zero_mul, f_mul_one, f_mul_zero, f_add_zero, F.zero_add]
        | _ + 3 => omega
    · -- Basis of I: {e * stdVec 0, e * stdVec 2}
      have hprod0 : algMul F (pathA2Alg F) (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) = stdVec F ⟨0, by omega⟩ := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [pathA2_mul_0]; dsimp only [u, v]; unfold e stdVec; simp [F.one_mul]
        | 1 => rw [pathA2_mul_1]; dsimp only [u, v]; unfold e stdVec; simp [f_zero_mul]
        | 2 => rw [pathA2_mul_2]; dsimp only [u, v]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | _ + 3 => omega
      have hprod1 : algMul F (pathA2Alg F) (u ⟨0, by omega⟩) (v ⟨1, by omega⟩) = stdVec F ⟨2, by omega⟩ := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [pathA2_mul_0]; dsimp only [u, v]; unfold e stdVec; simp [f_mul_zero]
        | 1 => rw [pathA2_mul_1]; dsimp only [u, v]; unfold e stdVec; simp [f_zero_mul]
        | 2 => rw [pathA2_mul_2]; dsimp only [u, v]; unfold e stdVec; simp [F.one_mul, f_zero_mul, f_add_zero]
        | _ + 3 => omega
      refine ⟨?_, ?_, ?_⟩
      · intro c hc i; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h0 := hc ⟨0, by omega⟩
          rw [kSum_fin2] at h0; dsimp only at h0
          rw [hprod0, hprod1] at h0; unfold stdVec at h0
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero] at h0
          exact h0
        | 1 =>
          have h2 := hc ⟨2, by omega⟩
          rw [kSum_fin2] at h2; dsimp only at h2
          rw [hprod0, hprod1] at h2; unfold stdVec at h2
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, F.zero_add] at h2
          exact h2
        | _ + 2 => omega
      · intro idx; rcases idx with ⟨iv, hiv⟩
        match iv with
        | 0 => dsimp only [I]; rw [hprod0]; unfold stdVec; simp
        | 1 => dsimp only [I]; rw [hprod1]; unfold stdVec; simp
        | _ + 2 => omega
      · intro x hx
        refine ⟨fun i => if i.val = 0 then x ⟨0, by omega⟩ else x ⟨2, by omega⟩, fun k => ?_⟩
        rw [kSum_fin2]; dsimp only
        rw [hprod0, hprod1]; unfold stdVec
        rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => simp [f_mul_one, f_mul_zero, f_add_zero]
        | 1 => rw [hx]; simp [f_mul_zero, F.zero_add]
        | 2 => simp [f_mul_one, f_mul_zero, F.zero_add]
        | _ + 3 => omega
  let pi : (Fin 3 → K) → (Fin 1 → K) := fun x _ => x ⟨1, by omega⟩
  have hquot : AlgQuotient F (pathA2Alg F) I (fieldAlg F) := by
    refine ⟨⟨pi, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
    · funext k; dsimp only [pi, pathA2Alg, fieldAlg]; simp
    · intro x y; funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
      subst hk; dsimp only [pi]; rw [pathA2_mul_1, fieldAlg_mul_0]
    · intro y; refine ⟨fun k => if k.val = 1 then y ⟨0, by omega⟩ else F.zero, ?_⟩
      funext k; rcases k with ⟨kv, hkv⟩; have hk : kv = 0 := by omega
      subst hk; dsimp only [pi]; simp
    · intro x
      constructor
      · intro h; exact congrFun h ⟨0, by omega⟩
      · intro hx; funext k; exact hx
  exact IsQuasiHereditary.step (pathA2Alg F) (fieldAlg F) I e
    (pathA2_isAssocUnital F) (fieldAlg_isAssocUnital F) hher hquot
    (fieldAlg_isQuasiHereditary F)

private theorem endClusterA2_isQuasiHereditary {K : Type} (F : FieldData K) :
    IsQuasiHereditary F (endClusterA2 F) := by
  let A := endClusterA2 F
  let I : TwoSidedIdeal F A := {
    mem := fun x => x ⟨0, by omega⟩ = F.zero ∧ x ⟨1, by omega⟩ = F.zero ∧ x ⟨5, by omega⟩ = F.zero
    zero_mem := ⟨rfl, rfl, rfl⟩
    add_mem := fun x y hx hy => ⟨by unfold algAdd; rw [hx.1, hy.1, F.zero_add],
      by unfold algAdd; rw [hx.2.1, hy.2.1, F.zero_add],
      by unfold algAdd; rw [hx.2.2, hy.2.2, F.zero_add]⟩
    smul_mem := fun c x hx => ⟨by unfold algSmul; rw [hx.1, f_mul_zero],
      by unfold algSmul; rw [hx.2.1, f_mul_zero],
      by unfold algSmul; rw [hx.2.2, f_mul_zero]⟩
    left_mul_mem := fun a x hx =>
      ⟨by rw [endClusterA2_mul_0, hx.1, f_mul_zero],
       by rw [endClusterA2_mul_1, hx.2.1, f_mul_zero],
       by rw [endClusterA2_mul_5, hx.2.2, hx.2.1, f_mul_zero, f_mul_zero, F.zero_add]⟩
    right_mul_mem := fun x a hx =>
      ⟨by rw [endClusterA2_mul_0, hx.1, f_zero_mul],
       by rw [endClusterA2_mul_1, hx.2.1, f_zero_mul],
       by rw [endClusterA2_mul_5, hx.1, hx.2.2, f_zero_mul, f_zero_mul, F.zero_add]⟩
  }
  let e : Fin 7 → K := stdVec F ⟨2, by omega⟩
  let u : Fin 2 → (Fin 7 → K) := fun i => if i.val = 0 then stdVec F ⟨2, by omega⟩ else stdVec F ⟨4, by omega⟩
  let v : Fin 2 → (Fin 7 → K) := fun i => if i.val = 0 then stdVec F ⟨2, by omega⟩ else stdVec F ⟨3, by omega⟩
  have hprod00 : algMul F A (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) = stdVec F ⟨2, by omega⟩ := by
    funext k; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [u, v]; unfold stdVec; simp [F.one_mul]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [u, v]; unfold stdVec; simp [f_mul_zero, F.zero_add]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [u, v]; unfold stdVec; simp [f_mul_zero, F.zero_add]
    | _ + 7 => omega
  have hprod01 : algMul F A (u ⟨0, by omega⟩) (v ⟨1, by omega⟩) = stdVec F ⟨3, by omega⟩ := by
    funext k; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [u, v]; unfold stdVec; simp [f_mul_zero]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [u, v]; unfold stdVec; simp [F.one_mul, f_zero_mul, f_add_zero]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | _ + 7 => omega
  have hprod10 : algMul F A (u ⟨1, by omega⟩) (v ⟨0, by omega⟩) = stdVec F ⟨4, by omega⟩ := by
    funext k; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.one_mul, F.zero_add]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [u, v]; unfold stdVec; simp [f_mul_zero, F.zero_add]
    | _ + 7 => omega
  have hprod11 : algMul F A (u ⟨1, by omega⟩) (v ⟨1, by omega⟩) = stdVec F ⟨6, by omega⟩ := by
    funext k; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [endClusterA2_mul_0]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 1 => rw [endClusterA2_mul_1]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 2 => rw [endClusterA2_mul_2]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul]
    | 3 => rw [endClusterA2_mul_3]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 4 => rw [endClusterA2_mul_4]; dsimp only [u, v]; unfold stdVec; simp [f_mul_zero, F.zero_add]
    | 5 => rw [endClusterA2_mul_5]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.zero_add]
    | 6 => rw [endClusterA2_mul_6]; dsimp only [u, v]; unfold stdVec; simp [f_zero_mul, F.one_mul, F.zero_add, f_add_zero]
    | _ + 7 => omega
  have hher : IsPrimHeredityIdeal F A I e := by
    refine ⟨?_, ?_, ?_, 2, 2, u, v, ?_, ?_, ?_⟩
    · exact hprod00
    · intro h; have h2 := congrFun h ⟨2, by omega⟩
      unfold e stdVec algZero at h2; simp at h2; exact F.zero_ne_one h2.symm
    · intro a; refine ⟨a ⟨2, by omega⟩, ?_⟩
      funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => rw [endClusterA2_mul_0, endClusterA2_mul_0]; unfold e stdVec algSmul; simp [f_zero_mul, f_mul_zero]
      | 1 => rw [endClusterA2_mul_1, endClusterA2_mul_1]; unfold e stdVec algSmul; simp [f_zero_mul, f_mul_zero]
      | 2 => rw [endClusterA2_mul_2, endClusterA2_mul_2]; unfold e stdVec algSmul; simp [F.one_mul, f_mul_one]
      | 3 => rw [endClusterA2_mul_3, endClusterA2_mul_2, endClusterA2_mul_3]
             unfold e stdVec algSmul; simp [f_mul_zero, f_zero_mul, F.zero_add]
      | 4 => rw [endClusterA2_mul_4, endClusterA2_mul_1, endClusterA2_mul_4]
             unfold e stdVec algSmul; simp [f_mul_zero, f_zero_mul, F.zero_add]
      | 5 => rw [endClusterA2_mul_5, endClusterA2_mul_0, endClusterA2_mul_5]
             unfold e stdVec algSmul; simp [f_mul_zero, f_zero_mul, F.zero_add]
      | 6 => rw [endClusterA2_mul_6, endClusterA2_mul_1, endClusterA2_mul_4, endClusterA2_mul_6]
             unfold e stdVec algSmul; simp [f_mul_zero, f_zero_mul, F.zero_add]
      | _ + 7 => omega
    · -- Basis of A e: {stdVec 2, stdVec 4}
      refine ⟨?_, ?_, ?_⟩
      · intro c hc i; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h2 := hc ⟨2, by omega⟩
          rw [kSum_fin2] at h2; dsimp only [u] at h2; unfold stdVec at h2
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero] at h2
          exact h2
        | 1 =>
          have h4 := hc ⟨4, by omega⟩
          rw [kSum_fin2] at h4; dsimp only [u] at h4; unfold stdVec at h4
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, F.zero_add] at h4
          exact h4
        | _ + 2 => omega
      · intro i; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact ⟨u ⟨0, by omega⟩, hprod00.symm⟩
        | 1 => exact ⟨u ⟨1, by omega⟩, hprod10.symm⟩
        | _ + 2 => omega
      · intro x ⟨a, ha⟩
        refine ⟨fun i => if i.val = 0 then a ⟨2, by omega⟩ else a ⟨4, by omega⟩, fun k => ?_⟩
        rw [ha, kSum_fin2]; dsimp only [u]; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [endClusterA2_mul_0]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | 1 => rw [endClusterA2_mul_1]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | 2 => rw [endClusterA2_mul_2]; unfold e stdVec; simp [f_mul_one, f_mul_zero, f_add_zero]
        | 3 => rw [endClusterA2_mul_3]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | 4 => rw [endClusterA2_mul_4]; unfold e stdVec; simp [f_mul_one, f_mul_zero, F.zero_add]
        | 5 => rw [endClusterA2_mul_5]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | 6 => rw [endClusterA2_mul_6]; unfold e stdVec; simp [f_mul_zero, F.zero_add]
        | _ + 7 => omega
    · -- Basis of e A: {stdVec 2, stdVec 3}
      refine ⟨?_, ?_, ?_⟩
      · intro c hc i; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h2 := hc ⟨2, by omega⟩
          rw [kSum_fin2] at h2; dsimp only [v] at h2; unfold stdVec at h2
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero] at h2
          exact h2
        | 1 =>
          have h3 := hc ⟨3, by omega⟩
          rw [kSum_fin2] at h3; dsimp only [v] at h3; unfold stdVec at h3
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, F.zero_add] at h3
          exact h3
        | _ + 2 => omega
      · intro i; rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => exact ⟨v ⟨0, by omega⟩, hprod00.symm⟩
        | 1 => exact ⟨v ⟨1, by omega⟩, hprod01.symm⟩
        | _ + 2 => omega
      · intro y ⟨b, hb⟩
        refine ⟨fun i => if i.val = 0 then b ⟨2, by omega⟩ else b ⟨3, by omega⟩, fun k => ?_⟩
        rw [hb, kSum_fin2]; dsimp only [v]; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [endClusterA2_mul_0]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 1 => rw [endClusterA2_mul_1]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 2 => rw [endClusterA2_mul_2]; unfold e stdVec; simp [F.one_mul, f_mul_one, f_mul_zero, f_add_zero]
        | 3 => rw [endClusterA2_mul_3]; unfold e stdVec; simp [F.one_mul, f_zero_mul, f_mul_one, f_mul_zero, f_add_zero, F.zero_add]
        | 4 => rw [endClusterA2_mul_4]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 5 => rw [endClusterA2_mul_5]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 6 => rw [endClusterA2_mul_6]; unfold e stdVec; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | _ + 7 => omega
    · -- Basis of I: {stdVec 2, stdVec 3, stdVec 4, stdVec 6}
      refine ⟨?_, ?_, ?_⟩
      · intro c hc idx; rcases idx with ⟨iv, hiv⟩
        match iv with
        | 0 =>
          have h2 := hc ⟨2, by omega⟩; rw [kSum_fin4] at h2; dsimp only at h2
          rw [hprod00, hprod01, hprod10, hprod11] at h2; unfold stdVec at h2
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero] at h2
          exact h2
        | 1 =>
          have h3 := hc ⟨3, by omega⟩; rw [kSum_fin4] at h3; dsimp only at h3
          rw [hprod00, hprod01, hprod10, hprod11] at h3; unfold stdVec at h3
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero, F.zero_add] at h3
          exact h3
        | 2 =>
          have h4 := hc ⟨4, by omega⟩; rw [kSum_fin4] at h4; dsimp only at h4
          rw [hprod00, hprod01, hprod10, hprod11] at h4; unfold stdVec at h4
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, f_add_zero, F.zero_add] at h4
          exact h4
        | 3 =>
          have h6 := hc ⟨6, by omega⟩; rw [kSum_fin4] at h6; dsimp only at h6
          rw [hprod00, hprod01, hprod10, hprod11] at h6; unfold stdVec at h6
          simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, f_mul_one, f_mul_zero, F.zero_add] at h6
          exact h6
        | _ + 4 => omega
      · intro idx; rcases idx with ⟨iv, hiv⟩
        match iv with
        | 0 => dsimp only [I]; rw [hprod00]; unfold stdVec; exact ⟨by simp, by simp, by simp⟩
        | 1 => dsimp only [I]; rw [hprod01]; unfold stdVec; exact ⟨by simp, by simp, by simp⟩
        | 2 => dsimp only [I]; rw [hprod10]; unfold stdVec; exact ⟨by simp, by simp, by simp⟩
        | 3 => dsimp only [I]; rw [hprod11]; unfold stdVec; exact ⟨by simp, by simp, by simp⟩
        | _ + 4 => omega
      · intro x hx
        refine ⟨fun idx =>
          if idx.val = 0 then x ⟨2, by omega⟩
          else if idx.val = 1 then x ⟨3, by omega⟩
          else if idx.val = 2 then x ⟨4, by omega⟩
          else x ⟨6, by omega⟩, fun k => ?_⟩
        rw [kSum_fin4]; dsimp only
        rw [hprod00, hprod01, hprod10, hprod11]; unfold stdVec
        rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [hx.1]; simp [f_mul_zero, F.zero_add]
        | 1 => rw [hx.2.1]; simp [f_mul_zero, F.zero_add]
        | 2 => simp [f_mul_one, f_mul_zero, f_add_zero]
        | 3 => simp [f_mul_one, f_mul_zero, f_add_zero, F.zero_add]
        | 4 => simp [f_mul_one, f_mul_zero, f_add_zero, F.zero_add]
        | 5 => rw [hx.2.2]; simp [f_mul_zero, F.zero_add]
        | 6 => simp [f_mul_one, f_mul_zero, F.zero_add]
        | _ + 7 => omega
  let pi : (Fin 7 → K) → (Fin 3 → K) := fun x k =>
    if k.val = 0 then x ⟨0, by omega⟩
    else if k.val = 1 then x ⟨1, by omega⟩
    else x ⟨5, by omega⟩
  have hquot : AlgQuotient F A I (pathA2Alg F) := by
    refine ⟨⟨pi, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x y; funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega
    · intro c x; funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 | 1 | 2 => rfl
      | _ + 3 => omega
    · funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => dsimp only [pi, A, endClusterA2, pathA2Alg]; simp
      | 1 => dsimp only [pi, A, endClusterA2, pathA2Alg]; simp
      | 2 => dsimp only [pi, A, endClusterA2, pathA2Alg]; simp
      | _ + 3 => omega
    · intro x y; funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => dsimp only [pi]; simp only [↓reduceIte]; rw [endClusterA2_mul_0, pathA2_mul_0]; simp only [↓reduceIte]
      | 1 => dsimp only [pi]; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [endClusterA2_mul_1, pathA2_mul_1]; simp only [↓reduceIte, Nat.reduceEqDiff]
      | 2 => dsimp only [pi]; simp only [↓reduceIte, Nat.reduceEqDiff]; rw [endClusterA2_mul_5, pathA2_mul_2]; simp only [↓reduceIte, Nat.reduceEqDiff]
      | _ + 3 => omega
    · intro y
      refine ⟨fun k =>
        if k.val = 0 then y ⟨0, by omega⟩
        else if k.val = 1 then y ⟨1, by omega⟩
        else if k.val = 5 then y ⟨2, by omega⟩
        else F.zero, ?_⟩
      funext k; rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => dsimp only [pi]; simp
      | 1 => dsimp only [pi]; simp
      | 2 => dsimp only [pi]; simp
      | _ + 3 => omega
    · intro x
      constructor
      · intro h
        exact ⟨congrFun h ⟨0, by omega⟩, congrFun h ⟨1, by omega⟩, congrFun h ⟨2, by omega⟩⟩
      · intro hx; funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => exact hx.1
        | 1 => exact hx.2.1
        | 2 => exact hx.2.2
        | _ + 3 => omega
  exact IsQuasiHereditary.step A (pathA2Alg F) I e
    (endClusterA2_isAssocUnital F) (pathA2_isAssocUnital F) hher hquot
    (pathA2_isQuasiHereditary F)

/-! ## Section 5: Part 4 — Sharp Base-Algebra Obstructions & Assembly -/

private theorem kSum_prod {K : Type} (F : FieldData K) (p q : Nat) (f : Fin (p * q) → K) :
    kSum F f =
    kSum F (fun i : Fin p =>
      kSum F (fun j : Fin q =>
        f ⟨i.val * q + j.val, by
          have hi : i.val + 1 ≤ p := i.isLt
          have hmul : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hj := j.isLt
          omega⟩)) := by
  induction p with
  | zero =>
    have hzero : ∀ (m : Nat) (hm : m = 0) (g : Fin m → K), kSum F g = F.zero := by
      rintro _ rfl _; rfl
    rw [hzero _ (Nat.zero_mul q), hzero _ rfl]
  | succ p ih =>
    have heq : (p + 1) * q = p * q + q := by rw [Nat.add_mul, Nat.one_mul]
    let f' : Fin (p * q + q) → K := fun idx => f ⟨idx.val, by rw [heq]; exact idx.isLt⟩
    have hsame : kSum F f = kSum F f' := by
      have haux : ∀ (m1 m2 : Nat) (_ : m1 = m2) (h1 : m1 ≤ (p + 1) * q) (h2 : m2 ≤ p * q + q),
          kSumAux F m1 ((p + 1) * q) h1 f = kSumAux F m2 (p * q + q) h2 f' := by
        rintro m1 m2 rfl h1 h2
        induction m1 with
        | zero => rfl
        | succ m ihm => simp only [kSumAux, ihm (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2), f']
      exact haux ((p + 1) * q) (p * q + q) heq (Nat.le_refl _) (Nat.le_refl _)
    rw [hsame, kSum_split F (p * q) q f']
    have hrhs : kSum F (fun i : Fin (p + 1) =>
        kSum F (fun j : Fin q => f ⟨i.val * q + j.val, by
          have hi : i.val + 1 ≤ p + 1 := i.isLt
          have hmul : (i.val + 1) * q ≤ (p + 1) * q := Nat.mul_le_mul_right q hi
          rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt; omega⟩)) =
      F.add (kSum F (fun i : Fin p => kSum F (fun j : Fin q =>
        f ⟨i.val * q + j.val, by
          have hi : i.val + 1 ≤ p := i.isLt
          have hmul : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
          rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt; omega⟩)))
        (kSum F (fun j : Fin q => f ⟨p * q + j.val, by rw [heq]; exact Nat.add_lt_add_left j.isLt _⟩)) := by
      change F.add (kSumAux F p (p + 1) (Nat.le_succ p) _) _ = F.add (kSumAux F p p (Nat.le_refl p) _) _
      congr 1
      have hpre : ∀ (m : Nat) (h1 : m ≤ p + 1) (h2 : m ≤ p),
          kSumAux F m (p + 1) h1 (fun i : Fin (p + 1) =>
            kSum F (fun j : Fin q => f ⟨i.val * q + j.val, by
              have hi : i.val + 1 ≤ p + 1 := i.isLt
              have hmul : (i.val + 1) * q ≤ (p + 1) * q := Nat.mul_le_mul_right q hi
              rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt; omega⟩)) =
          kSumAux F m p h2 (fun i : Fin p =>
            kSum F (fun j : Fin q => f ⟨i.val * q + j.val, by
              have hi : i.val + 1 ≤ p := i.isLt
              have hmul : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
              rw [Nat.add_mul, Nat.one_mul] at hmul; have hj := j.isLt; omega⟩)) := by
        intro m h1 h2
        induction m with
        | zero => rfl
        | succ m ihm => simp only [kSumAux, ihm (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)]
      exact hpre p (Nat.le_succ p) (Nat.le_refl p)
    rw [hrhs]
    congr 1
    exact ih (fun idx => f ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (by rw [heq]; exact Nat.le_add_right _ _)⟩)

private theorem primHeredity_no_zero_div {K : Type} (F : FieldData K) {d : Nat}
    {A : FinAlg F d} {I : TwoSidedIdeal F A} {e : Fin d → K}
    (hher : IsPrimHeredityIdeal F A I e)
    {x y : Fin d → K} (hx : ∃ a, x = algMul F A a e) (hy : ∃ b, y = algMul F A e b)
    (hxy : algMul F A x y = algZero F d) :
    x = algZero F d ∨ y = algZero F d := by
  rcases hher with ⟨_, _, _, p, q, u, v, hu, hv, huv⟩
  rcases hu.2.2 x hx with ⟨α, hα⟩
  rcases hv.2.2 y hy with ⟨β, hβ⟩
  by_cases hα0 : ∀ i : Fin p, α i = F.zero
  · left; funext k; rw [hα k]
    apply kSum_eq_zero_of_all_zero; intro i; rw [hα0 i, f_zero_mul]
  · right
    have hex : ∃ i0 : Fin p, α i0 ≠ F.zero := by
      have : ¬ ∀ i : Fin p, α i = F.zero := hα0
      exact Classical.not_forall.mp this
    rcases hex with ⟨i0, hi0⟩
    have hcoeff_zero : ∀ idx : Fin (p * q),
        F.mul (α ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)⟩)
              (β ⟨idx.val % q, Nat.mod_lt idx.val (Nat.pos_of_ne_zero (fun hq0 => by
                have h0 : p * q = 0 := by rw [hq0, Nat.mul_zero]
                have hlt := idx.isLt; omega))⟩) = F.zero := by
      apply huv.1
      intro k
      have hprod : algMul F A x y k =
          kSum F (fun idx : Fin (p * q) =>
            have hq : 0 < q := Nat.pos_of_ne_zero (fun hq0 => by
              have h0 : p * q = 0 := by rw [hq0, Nat.mul_zero]
              have hlt := idx.isLt; omega)
            F.mul (F.mul (α ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)⟩)
                         (β ⟨idx.val % q, Nat.mod_lt idx.val hq⟩))
                  (algMul F A
                    (u ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)⟩)
                    (v ⟨idx.val % q, Nat.mod_lt idx.val hq⟩) k)) := by
        rw [kSum_prod]
        have hstep1 : algMul F A x y k =
            kSum F (fun i : Fin p => kSum F (fun j : Fin q =>
              F.mul (F.mul (α i) (β j)) (algMul F A (u i) (v j) k))) := by
          unfold algMul
          rw [kSum_congr F (fun r => kSum_congr F (fun s => by
            rw [hα r, hβ s, ← kSum_mul_right, ← kSum_mul_right]))]
          rw [kSum_congr F (fun r => kSum_comm F _), kSum_comm F]
          apply kSum_congr; intro i
          rw [kSum_congr F (fun r => kSum_congr F (fun s => by
            rw [← kSum_mul_left, ← kSum_mul_right]))]
          rw [kSum_congr F (fun r => kSum_comm F _), kSum_comm F]
          apply kSum_congr; intro j
          rw [← kSum_mul_left]
          apply kSum_congr; intro r
          rw [← kSum_mul_left]
          apply kSum_congr; intro s
          rw [F.mul_assoc (α i) (u i r) (F.mul (β j) (v j s)),
              F.mul_assoc (α i) _ (A.sc r s k),
              ← F.mul_assoc (u i r) (β j) (v j s),
              F.mul_comm (u i r) (β j),
              F.mul_assoc (β j) (u i r) (v j s),
              F.mul_assoc (β j) _ (A.sc r s k),
              ← F.mul_assoc (α i) (β j)]
        rw [hstep1]
        apply kSum_congr; intro i
        apply kSum_congr; intro j
        have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
        have hdiv : (i.val * q + j.val) / q = i.val := by
          rw [Nat.add_comm, Nat.mul_comm i.val q, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (i.val * q + j.val) % q = j.val := by
          rw [Nat.add_comm, Nat.mul_comm i.val q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        have hi_eq : (⟨(i.val * q + j.val) / q, Nat.div_lt_of_lt_mul (by
            have hi : i.val + 1 ≤ p := i.isLt
            have hmul : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have hj := j.isLt
            rw [Nat.mul_comm q p]; omega)⟩ : Fin p) = i := Fin.ext hdiv
        have hj_eq : (⟨(i.val * q + j.val) % q, Nat.mod_lt _ hqpos⟩ : Fin q) = j := Fin.ext hmod
        dsimp only
        rw [hi_eq, hj_eq]
      rw [← hprod, hxy]; rfl
    have hβ0 : ∀ j : Fin q, β j = F.zero := by
      intro j
      have hqpos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      have hlt : i0.val * q + j.val < p * q := by
        have hi : i0.val + 1 ≤ p := i0.isLt
        have hmul : (i0.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj := j.isLt; omega
      have h0 := hcoeff_zero ⟨i0.val * q + j.val, hlt⟩
      have hdiv : (i0.val * q + j.val) / q = i0.val := by
        rw [Nat.add_comm, Nat.mul_comm i0.val q, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (i0.val * q + j.val) % q = j.val := by
        rw [Nat.add_comm, Nat.mul_comm i0.val q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      have hi_eq : (⟨(i0.val * q + j.val) / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ hlt)⟩ : Fin p) = i0 := Fin.ext hdiv
      have hj_eq : (⟨(i0.val * q + j.val) % q, Nat.mod_lt _ hqpos⟩ : Fin q) = j := Fin.ext hmod
      dsimp only at h0
      rw [hi_eq, hj_eq] at h0
      rcases f_mul_eq_zero F h0 with h1 | h2
      · exact False.elim (hi0 h1)
      · exact h2
    funext k; rw [hβ k]
    apply kSum_eq_zero_of_all_zero; intro j; rw [hβ0 j, f_zero_mul]

private theorem part4a_truncPoly_not_qh {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 2) :
    ¬ IsQuasiHereditary F (truncPolyAlg F n (by omega)) := by
  intro hqh
  cases hqh with
  | zero => omega
  | step _ _ I e hA _ hher _ _ =>
    have he_triv := part1a_local_idempotents F (truncPolyAlg F n (by omega)) hA
      (truncPoly_isLocal F n (by omega)) e hher.1
    rcases he_triv with he0 | he1
    · exact hher.2.1 he0
    · let x : Fin n → K := stdVec F ⟨1, by omega⟩
      rcases hher.2.2.1 x with ⟨c, hc⟩
      rw [he1, hA.2.1 x, hA.2.2 x] at hc
      have h0 := congrFun hc ⟨0, by omega⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      dsimp only [x, truncPolyAlg, stdVec, algSmul] at h0 h1
      have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      have hne10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => Nat.one_ne_zero (congrArg Fin.val h)
      rw [if_neg hne01, if_pos rfl, f_mul_one] at h0
      rw [if_pos rfl, if_neg hne10, f_mul_zero] at h1
      exact F.zero_ne_one h1.symm

private theorem part4b_preprojA2_not_qh {K : Type} (F : FieldData K) :
    ¬ IsQuasiHereditary F (preprojA2 F) := by
  intro hqh
  cases hqh with
  | step _ _ I e _ _ hher _ _ =>
    have he_idem := hher.1
    have h0_eq : F.mul (e ⟨0, by omega⟩) (e ⟨0, by omega⟩) = e ⟨0, by omega⟩ := by
      have h := congrFun he_idem ⟨0, by omega⟩; rw [preprojA2_mul_0] at h; exact h
    have h1_eq : F.mul (e ⟨1, by omega⟩) (e ⟨1, by omega⟩) = e ⟨1, by omega⟩ := by
      have h := congrFun he_idem ⟨1, by omega⟩; rw [preprojA2_mul_1] at h; exact h
    have hidem_scalar : ∀ a : K, F.mul a a = a → a = F.zero ∨ a = F.one := by
      intro a ha
      by_cases h0 : a = F.zero
      · exact Or.inl h0
      · right
        have h1 := congrArg (F.mul (F.inv a)) ha
        rw [← F.mul_assoc, f_inv_mul_cancel F h0, F.one_mul] at h1
        exact h1
    rcases hidem_scalar (e ⟨0, by omega⟩) h0_eq with he0 | he0 <;>
    rcases hidem_scalar (e ⟨1, by omega⟩) h1_eq with he1 | he1
    · -- Case (0, 0): e = 0
      apply hher.2.1; funext k
      have h2 := congrFun he_idem ⟨2, by omega⟩
      rw [preprojA2_mul_2, he1, he0, f_zero_mul, f_mul_zero, F.zero_add] at h2
      have h3 := congrFun he_idem ⟨3, by omega⟩
      rw [preprojA2_mul_3, he0, he1, f_zero_mul, f_mul_zero, F.zero_add] at h3
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => exact he0
      | 1 => exact he1
      | 2 => exact h2.symm
      | 3 => exact h3.symm
      | _ + 4 => omega
    · -- Case (0, 1): b = stdVec 3 ∈ A e, a = stdVec 2 ∈ e A, b * a = 0
      let b : Fin 4 → K := stdVec F ⟨3, by omega⟩
      let a : Fin 4 → K := stdVec F ⟨2, by omega⟩
      have hb : b = algMul F (preprojA2 F) b e := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold b stdVec; simp [f_zero_mul]
        | 1 => rw [preprojA2_mul_1]; unfold b stdVec; simp [f_zero_mul]
        | 2 => rw [preprojA2_mul_2]; unfold b stdVec; simp [f_zero_mul, F.zero_add]
        | 3 => rw [preprojA2_mul_3, he1]; unfold b stdVec; simp [f_zero_mul, F.one_mul, F.zero_add]
        | _ + 4 => omega
      have ha : a = algMul F (preprojA2 F) e a := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold a stdVec; simp [f_mul_zero]
        | 1 => rw [preprojA2_mul_1]; unfold a stdVec; simp [f_mul_zero]
        | 2 => rw [preprojA2_mul_2, he1]; unfold a stdVec; simp [F.one_mul, f_mul_zero, f_add_zero]
        | 3 => rw [preprojA2_mul_3]; unfold a stdVec; simp [f_mul_zero, F.zero_add]
        | _ + 4 => omega
      have hba : algMul F (preprojA2 F) b a = algZero F 4 := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold b a stdVec algZero; simp [f_zero_mul]
        | 1 => rw [preprojA2_mul_1]; unfold b a stdVec algZero; simp [f_zero_mul]
        | 2 => rw [preprojA2_mul_2]; unfold b a stdVec algZero; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | 3 => rw [preprojA2_mul_3]; unfold b a stdVec algZero; simp [f_mul_zero, F.zero_add]
        | _ + 4 => omega
      rcases primHeredity_no_zero_div F hher ⟨b, hb⟩ ⟨a, ha⟩ hba with hb0 | ha0
      · have h3 := congrFun hb0 ⟨3, by omega⟩; unfold b stdVec algZero at h3; simp at h3
        exact F.zero_ne_one h3.symm
      · have h2 := congrFun ha0 ⟨2, by omega⟩; unfold a stdVec algZero at h2; simp at h2
        exact F.zero_ne_one h2.symm
    · -- Case (1, 0): a = stdVec 2 ∈ A e, b = stdVec 3 ∈ e A, a * b = 0
      let a : Fin 4 → K := stdVec F ⟨2, by omega⟩
      let b : Fin 4 → K := stdVec F ⟨3, by omega⟩
      have ha : a = algMul F (preprojA2 F) a e := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold a stdVec; simp [f_zero_mul]
        | 1 => rw [preprojA2_mul_1]; unfold a stdVec; simp [f_zero_mul]
        | 2 => rw [preprojA2_mul_2, he0]; unfold a stdVec; simp [f_zero_mul, F.one_mul, F.zero_add]
        | 3 => rw [preprojA2_mul_3]; unfold a stdVec; simp [f_zero_mul, F.zero_add]
        | _ + 4 => omega
      have hb : b = algMul F (preprojA2 F) e b := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold b stdVec; simp [f_mul_zero]
        | 1 => rw [preprojA2_mul_1]; unfold b stdVec; simp [f_mul_zero]
        | 2 => rw [preprojA2_mul_2]; unfold b stdVec; simp [f_mul_zero, F.zero_add]
        | 3 => rw [preprojA2_mul_3, he0]; unfold b stdVec; simp [F.one_mul, f_mul_zero, f_add_zero]
        | _ + 4 => omega
      have hab : algMul F (preprojA2 F) a b = algZero F 4 := by
        funext k; rcases k with ⟨kv, hkv⟩
        match kv with
        | 0 => rw [preprojA2_mul_0]; unfold a b stdVec algZero; simp [f_zero_mul]
        | 1 => rw [preprojA2_mul_1]; unfold a b stdVec algZero; simp [f_zero_mul]
        | 2 => rw [preprojA2_mul_2]; unfold a b stdVec algZero; simp [f_mul_zero, F.zero_add]
        | 3 => rw [preprojA2_mul_3]; unfold a b stdVec algZero; simp [f_zero_mul, f_mul_zero, F.zero_add]
        | _ + 4 => omega
      rcases primHeredity_no_zero_div F hher ⟨a, ha⟩ ⟨b, hb⟩ hab with ha0 | hb0
      · have h2 := congrFun ha0 ⟨2, by omega⟩; unfold a stdVec algZero at h2; simp at h2
        exact F.zero_ne_one h2.symm
      · have h3 := congrFun hb0 ⟨3, by omega⟩; unfold b stdVec algZero at h3; simp at h3
        exact F.zero_ne_one h3.symm
    · -- Case (1, 1): e * stdVec 0 * e = c • e fails on coords 0 and 1
      rcases hher.2.2.1 (stdVec F ⟨0, by omega⟩) with ⟨c, hc⟩
      have h0 := congrFun hc ⟨0, by omega⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      rw [preprojA2_mul_0, preprojA2_mul_0, he0] at h0
      rw [preprojA2_mul_1, preprojA2_mul_1, he1] at h1
      unfold stdVec algSmul at h0 h1
      simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, F.one_mul, f_mul_one] at h0 h1
      rw [he0, f_mul_one] at h0
      rw [he1, f_mul_one] at h1
      rw [← h0] at h1
      exact F.zero_ne_one h1

end OMA.P_mo_309356

theorem OMA.solution : type_of% @OMA.S_mo_309356.main := by
  intro K F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d A hA hloc e he
    exact OMA.P_mo_309356.part1a_local_idempotents F A hA hloc e he
  · intro d A R hA hR1 C hmin hnoext i j hi hj
    exact OMA.P_mo_309356.part1b_zimmermann_rickard F A R hA hR1 C hmin hnoext i j hi hj
  · intro n hn
    exact ⟨OMA.P_mo_309356.truncPoly_isAssocUnital F n hn, OMA.P_mo_309356.truncPoly_isLocal F n hn⟩
  · intro n a hn ha1 han
    exact OMA.P_mo_309356.part1d_non_rigid F n a hn ha1 han
  · intro n
    exact ⟨OMA.P_mo_309356.auslander_isAssocUnital F n, OMA.P_mo_309356.auslander_isQuasiHereditary F n⟩
  · exact ⟨OMA.P_mo_309356.preprojA2_isAssocUnital F, OMA.P_mo_309356.preprojA2_isFrobenius F,
      OMA.P_mo_309356.endClusterA2_isAssocUnital F, OMA.P_mo_309356.endClusterA2_isQuasiHereditary F⟩
  · exact ⟨fun n hn => OMA.P_mo_309356.part4a_truncPoly_not_qh F n hn, OMA.P_mo_309356.part4b_preprojA2_not_qh F⟩
