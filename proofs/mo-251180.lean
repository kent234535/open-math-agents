import OMAStatements.S_mo_251180

open OMA.S_mo_251180

/-! ### Private ring, finite-sum, and linear-algebra helpers -/

private theorem mul_zero_r {K : Type} (R : CommRingData K) (a : K) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, R.zero_mul]

private theorem right_distrib_r {K : Type} (R : CommRingData K) (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem add_right_neg_r {K : Type} (R : CommRingData K) (a : K) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem sub_eq_zero_imp {K : Type} (R : CommRingData K) {a b : K}
    (h : R.add a (R.neg b) = R.zero) : a = b := by
  have h1 := congrArg (fun x => R.add x b) h
  rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h1
  exact h1

private theorem neg_mul_l {K : Type} (R : CommRingData K) (a b : K) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← right_distrib_r, R.add_left_neg, R.zero_mul]
  have h2 := congrArg (fun x => R.add x (R.neg (R.mul a b))) h
  rw [R.add_assoc, add_right_neg_r, R.add_zero, R.zero_add] at h2
  exact h2

private theorem finSum_zero {K : Type} (R : CommRingData K) {n : Nat} :
    finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change R.add R.zero (finSum R (fun _ : Fin k => R.zero)) = R.zero
    rw [ih, R.zero_add]

private theorem finSum_congr {K : Type} (R : CommRingData K) {n : Nat} {f g : Fin n → K}
    (h : ∀ i, f i = g i) : finSum R f = finSum R g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change R.add (f ⟨0, _⟩) (finSum R (fun i => f i.succ)) =
      R.add (g ⟨0, _⟩) (finSum R (fun i => g i.succ))
    rw [h ⟨0, _⟩, ih (fun i => h i.succ)]

private theorem finSum_add {K : Type} (R : CommRingData K) {n : Nat} (f g : Fin n → K) :
    finSum R (fun i => R.add (f i) (g i)) = R.add (finSum R f) (finSum R g) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ k ih =>
    change R.add (R.add (f ⟨0, _⟩) (g ⟨0, _⟩)) (finSum R (fun i => R.add (f i.succ) (g i.succ))) =
      R.add (R.add (f ⟨0, _⟩) (finSum R (fun i => f i.succ)))
        (R.add (g ⟨0, _⟩) (finSum R (fun i => g i.succ)))
    rw [ih]
    rw [R.add_assoc, R.add_assoc]
    apply congrArg (R.add (f ⟨0, _⟩))
    rw [← R.add_assoc (g ⟨0, _⟩), R.add_comm (g ⟨0, _⟩) (finSum R (fun i => f i.succ)),
      R.add_assoc]

private theorem finSum_mul_left {K : Type} (R : CommRingData K) {n : Nat} (a : K) (f : Fin n → K) :
    finSum R (fun i => R.mul a (f i)) = R.mul a (finSum R f) := by
  induction n with
  | zero => exact (mul_zero_r R a).symm
  | succ k ih =>
    change R.add (R.mul a (f ⟨0, _⟩)) (finSum R (fun i => R.mul a (f i.succ))) =
      R.mul a (R.add (f ⟨0, _⟩) (finSum R (fun i => f i.succ)))
    rw [ih, R.left_distrib]

private theorem finSum_mul_right {K : Type} (R : CommRingData K) {n : Nat} (f : Fin n → K) (a : K) :
    finSum R (fun i => R.mul (f i) a) = R.mul (finSum R f) a := by
  rw [finSum_congr R (fun i => R.mul_comm (f i) a), finSum_mul_left, R.mul_comm]

private theorem finSum_swap {K : Type} (R : CommRingData K) {m n : Nat} (f : Fin m → Fin n → K) :
    finSum R (fun i => finSum R (fun j => f i j)) =
      finSum R (fun j => finSum R (fun i => f i j)) := by
  induction m with
  | zero =>
    change R.zero = finSum R (fun _ => R.zero)
    exact (finSum_zero R).symm
  | succ k ih =>
    change R.add (finSum R (fun j => f ⟨0, _⟩ j))
        (finSum R (fun i => finSum R (fun j => f i.succ j))) =
      finSum R (fun j => R.add (f ⟨0, _⟩ j) (finSum R (fun i => f i.succ j)))
    rw [ih, finSum_add]

private theorem finSum_ite_eq {K : Type} (R : CommRingData K) {n : Nat}
    (t : Fin n) (f : Fin n → K) :
    finSum R (fun i => if i = t then f i else R.zero) = f t := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    rcases t with ⟨tv, ht⟩
    cases tv with
    | zero =>
      change R.add (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, ht⟩ then f ⟨0, _⟩ else R.zero)
        (finSum R (fun i => if i.succ = ⟨0, ht⟩ then f i.succ else R.zero)) = f ⟨0, ht⟩
      have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨0, ht⟩ := rfl
      have hrest : (fun i : Fin k => if i.succ = (⟨0, ht⟩ : Fin (k + 1)) then f i.succ else R.zero) =
          fun _ => R.zero := by
        funext i
        have hne : i.succ ≠ (⟨0, ht⟩ : Fin (k + 1)) := fun h => Nat.succ_ne_zero i.val (congrArg Fin.val h)
        exact if_neg hne
      rw [if_pos h0, hrest, finSum_zero, R.add_zero]
    | succ tv' =>
      change R.add (if (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = ⟨tv' + 1, ht⟩ then f ⟨0, _⟩ else R.zero)
        (finSum R (fun i => if i.succ = ⟨tv' + 1, ht⟩ then f i.succ else R.zero)) = f ⟨tv' + 1, ht⟩
      have hne : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) ≠ ⟨tv' + 1, ht⟩ :=
        fun h => Nat.zero_ne_add_one tv' (congrArg Fin.val h)
      rw [if_neg hne, R.zero_add]
      let t' : Fin k := ⟨tv', Nat.lt_of_succ_lt_succ ht⟩
      have heq : (fun i : Fin k => if i.succ = (⟨tv' + 1, ht⟩ : Fin (k + 1)) then f i.succ else R.zero) =
          fun i : Fin k => if i = t' then f i.succ else R.zero := by
        funext i
        by_cases hi : i = t'
        · subst hi
          have hs : t'.succ = (⟨tv' + 1, ht⟩ : Fin (k + 1)) := rfl
          rw [if_pos hs, if_pos rfl]
        · have hs : i.succ ≠ (⟨tv' + 1, ht⟩ : Fin (k + 1)) := by
            intro h
            apply hi
            exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
          rw [if_neg hs, if_neg hi]
      rw [heq]
      exact ih t' (fun i => f i.succ)

private theorem dot_sub_left {K : Type} (R : CommRingData K) {N : Nat} (u v c : Fin N → K) :
    dot R (vecSub R u v) c = R.add (dot R u c) (R.neg (dot R v c)) := by
  unfold dot vecSub
  have h1 : (fun i => R.mul (R.add (u i) (R.neg (v i))) (c i)) =
      fun i => R.add (R.mul (u i) (c i)) (R.neg (R.mul (v i) (c i))) := by
    funext i
    rw [right_distrib_r, neg_mul_l]
  rw [h1, finSum_add]
  apply congrArg (R.add _)
  have h2 : (fun i => R.neg (R.mul (v i) (c i))) =
      fun i => R.mul (R.neg R.one) (R.mul (v i) (c i)) := by
    funext i
    rw [neg_mul_l, R.one_mul]
  rw [h2, finSum_mul_left, neg_mul_l, R.one_mul]

private def vecZero {K : Type} (R : CommRingData K) (N : Nat) : Fin N → K :=
  fun _ => R.zero

private theorem nf_zero_vec {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (i : Fin N) :
    G.nf (vecZero R N) i = R.zero := by
  have h : vecZero R N = fun k => R.mul R.zero (vecZero R N k) := by
    funext k
    exact (R.zero_mul R.zero).symm
  conv => lhs; rw [h]
  rw [G.nf_smul, R.zero_mul]

private theorem nf_finSum {K : Type} (R : CommRingData K) {N m k : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (f : Fin k → Fin N → K) (i : Fin N) :
    G.nf (fun u => finSum R (fun j => f j u)) i = finSum R (fun j => G.nf (f j) i) := by
  induction k with
  | zero => exact nf_zero_vec R G i
  | succ r ih =>
    change G.nf (fun u => R.add (f ⟨0, _⟩ u) (finSum R (fun j => f j.succ u))) i =
      R.add (G.nf (f ⟨0, _⟩) i) (finSum R (fun j => G.nf (f j.succ) i))
    rw [G.nf_add, ih]

private theorem vec_eq_basis_sum {K : Type} (R : CommRingData K) {N : Nat} (v : Fin N → K) :
    v = fun i => finSum R (fun u => R.mul (v u) (basisVec R u i)) := by
  funext i
  have h1 : (fun u : Fin N => R.mul (v u) (basisVec R u i)) =
      fun u : Fin N => if u = i then v u else R.zero := by
    funext u
    unfold basisVec
    by_cases h : u = i
    · subst h
      rw [if_pos rfl, if_pos rfl, R.mul_one]
    · have h' : i ≠ u := fun he => h he.symm
      rw [if_neg h', if_neg h, mul_zero_r]
  rw [h1, finSum_ite_eq]

private theorem nf_eq_dot_coPBW {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (v : Fin N → K) (t : Fin N) :
    G.nf v t = dot R v (coPBW R G t) := by
  conv => lhs; rw [vec_eq_basis_sum R v]
  rw [nf_finSum]
  apply finSum_congr
  intro u
  exact G.nf_smul (v u) (basisVec R u) t

/-! ### General Cooperad PBW / Dual Gröbner Basis Theorems -/

private theorem inOrtho_iff_span {K : Type} (R : CommRingData K) {N m : Nat}
    (gens : Fin m → Fin N → K) (c : Fin N → K) :
    InOrtho R gens c ↔ ∀ v : Fin N → K, InSpan R gens v → dot R v c = R.zero := by
  constructor
  · intro hortho v ⟨coeffs, hv⟩
    unfold dot
    have h1 : (fun i => R.mul (v i) (c i)) =
        fun i => finSum R (fun j => R.mul (coeffs j) (R.mul (gens j i) (c i))) := by
      funext i
      rw [hv i, ← finSum_mul_right]
      apply finSum_congr
      intro j
      exact R.mul_assoc (coeffs j) (gens j i) (c i)
    rw [h1, finSum_swap]
    have h2 : (fun j => finSum R (fun i => R.mul (coeffs j) (R.mul (gens j i) (c i)))) =
        fun _ => R.zero := by
      funext j
      rw [finSum_mul_left]
      have hj : finSum R (fun i => R.mul (gens j i) (c i)) = R.zero := hortho j
      rw [hj, mul_zero_r]
    rw [h2, finSum_zero]
  · intro hall j
    apply hall (gens j)
    refine ⟨basisVec R j, ?_⟩
    intro i
    have h1 : (fun k : Fin m => R.mul (basisVec R j k) (gens k i)) =
        fun k : Fin m => if k = j then gens k i else R.zero := by
      funext k
      unfold basisVec
      by_cases h : k = j
      · subst h; rw [if_pos rfl, if_pos rfl, R.one_mul]
      · rw [if_neg h, if_neg h, R.zero_mul]
    rw [h1, finSum_ite_eq]

private theorem coPBW_inOrtho {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (t : Fin N) :
    InOrtho R gens (coPBW R G t) := by
  intro j
  rw [← nf_eq_dot_coPBW R G (gens j) t]
  exact G.nf_gen_zero j t

private theorem coPBW_unitriangular {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) {t s : Fin N}
    (hs : normal s = true) :
    coPBW R G t s = if s = t then R.one else R.zero := by
  unfold coPBW
  rw [G.nf_normal s t hs]
  unfold basisVec
  by_cases h : s = t
  · subst h; simp only [↓reduceIte]
  · have h' : t ≠ s := fun he => h he.symm
    rw [if_neg h', if_neg h]

private theorem coPBW_expand_eq {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (c : Fin N → K) (hc : InOrtho R gens c) (u : Fin N) :
    c u = coPBWExpand R G c u := by
  have hsub : dot R (vecSub R (basisVec R u) (G.nf (basisVec R u))) c = R.zero :=
    (inOrtho_iff_span R gens c).mp hc _ (G.nf_sub_inSpan (basisVec R u))
  rw [dot_sub_left] at hsub
  have heq : dot R (basisVec R u) c = dot R (G.nf (basisVec R u)) c :=
    sub_eq_zero_imp R hsub
  have hL : dot R (basisVec R u) c = c u := by
    unfold dot basisVec
    have h1 : (fun i : Fin N => R.mul (if i = u then R.one else R.zero) (c i)) =
        fun i : Fin N => if i = u then c i else R.zero := by
      funext i
      by_cases h : i = u
      · subst h; rw [if_pos rfl, if_pos rfl, R.one_mul]
      · rw [if_neg h, if_neg h, R.zero_mul]
    rw [h1, finSum_ite_eq]
  rw [hL] at heq
  rw [heq]
  unfold dot coPBWExpand coPBW
  apply finSum_congr
  intro t
  cases ht : normal t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [G.nf_supp (basisVec R u) t ht, R.zero_mul]
  · simp only [↓reduceIte, R.mul_comm]

private theorem coPBWExpand_eval_normal {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (coeffs : Fin N → K) {s : Fin N} (hs : normal s = true) :
    coPBWExpand R G coeffs s = coeffs s := by
  unfold coPBWExpand
  have h1 : (fun t : Fin N => if normal t then R.mul (coeffs t) (coPBW R G t s) else R.zero) =
      fun t : Fin N => if t = s then coeffs t else R.zero := by
    funext t
    by_cases h : t = s
    · subst h
      rw [if_pos rfl, hs, if_pos rfl, coPBW_unitriangular R G hs, if_pos rfl, R.mul_one]
    · rw [if_neg h]
      cases ht : normal t
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        have h' : s ≠ t := fun he => h he.symm
        rw [coPBW_unitriangular R G hs, if_neg h', mul_zero_r]
  rw [h1, finSum_ite_eq]

private theorem coPBW_linear_indep {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (coeffs : Fin N → K)
    (h0 : ∀ u : Fin N, coPBWExpand R G coeffs u = R.zero)
    (t : Fin N) (ht : normal t = true) :
    coeffs t = R.zero := by
  rw [← coPBWExpand_eval_normal R G coeffs ht]
  exact h0 t

private theorem coPBWExpand_inOrtho {K : Type} (R : CommRingData K) {N m : Nat}
    {gens : Fin m → Fin N → K} {normal : Fin N → Bool}
    (G : GroebnerNF R gens normal) (a : Fin N → K) :
    InOrtho R gens (coPBWExpand R G a) := by
  intro j
  unfold dot coPBWExpand
  have h1 : (fun i => R.mul (gens j i)
      (finSum R (fun t => if normal t then R.mul (a t) (coPBW R G t i) else R.zero))) =
      fun i => finSum R (fun t => if normal t then R.mul (a t) (R.mul (gens j i) (coPBW R G t i)) else R.zero) := by
    funext i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro t
    cases normal t
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero_r]
    · simp only [↓reduceIte]
      rw [← R.mul_assoc, R.mul_comm (gens j i) (a t), R.mul_assoc]
  rw [h1, finSum_swap]
  have h2 : (fun t => finSum R (fun i => if normal t then R.mul (a t) (R.mul (gens j i) (coPBW R G t i)) else R.zero)) =
      fun _ => R.zero := by
    funext t
    cases normal t
    · simp only [Bool.false_eq_true, ↓reduceIte, finSum_zero]
    · simp only [↓reduceIte]
      rw [finSum_mul_left]
      have ht : dot R (gens j) (coPBW R G t) = R.zero := coPBW_inOrtho R G t j
      unfold dot at ht
      rw [ht, mul_zero_r]
  rw [h2, finSum_zero]

/-! ### Concrete Weight-3 Catalan Tree Realizations (`Fin 5`) -/

private theorem finSum5_int (f : Fin 5 → Int) :
    finSum intRing f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ + (f ⟨4, by decide⟩ + 0)))) :=
  rfl

private theorem finSum4_int (f : Fin 4 → Int) :
    finSum intRing f = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ + (f ⟨3, by decide⟩ + 0))) :=
  rfl

private def assNF : GroebnerNF intRing pentagonGens assNormal where
  nf := fun v i =>
    if i = ⟨0, by decide⟩ then
      v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩
    else 0
  nf_add := fun u v i => by
    by_cases h : i = ⟨0, by decide⟩
    · simp only [if_pos h]
      change (u ⟨0, by decide⟩ + v ⟨0, by decide⟩) + (u ⟨1, by decide⟩ + v ⟨1, by decide⟩) +
          (u ⟨2, by decide⟩ + v ⟨2, by decide⟩) + (u ⟨3, by decide⟩ + v ⟨3, by decide⟩) +
          (u ⟨4, by decide⟩ + v ⟨4, by decide⟩) =
        (u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + u ⟨2, by decide⟩ + u ⟨3, by decide⟩ + u ⟨4, by decide⟩) +
          (v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩)
      omega
    · simp only [if_neg h]; rfl
  nf_smul := fun a u i => by
    by_cases h : i = ⟨0, by decide⟩
    · simp only [if_pos h]
      change a * u ⟨0, by decide⟩ + a * u ⟨1, by decide⟩ + a * u ⟨2, by decide⟩ +
          a * u ⟨3, by decide⟩ + a * u ⟨4, by decide⟩ =
        a * (u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + u ⟨2, by decide⟩ + u ⟨3, by decide⟩ + u ⟨4, by decide⟩)
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    · simp only [if_neg h]
      change (0 : Int) = a * 0
      exact (Int.mul_zero a).symm
  nf_supp := fun v i hi => by
    rcases i with ⟨iv, hv⟩
    match iv, hv with
    | 0, _ => simp [assNormal] at hi
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  nf_normal := fun t i ht => by
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ =>
      rcases i with ⟨iv, hiv⟩
      match iv, hiv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
    | 1, _ => simp [assNormal] at ht
    | 2, _ => simp [assNormal] at ht
    | 3, _ => simp [assNormal] at ht
    | 4, _ => simp [assNormal] at ht
  nf_sub_inSpan := fun v => by
    let c0 : Int := -(v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩)
    let c1 : Int := -(v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩)
    let c2 : Int := -(v ⟨3, by decide⟩ + v ⟨4, by decide⟩)
    let c3 : Int := -v ⟨4, by decide⟩
    let coeffs : Fin 5 → Int
      | ⟨0, _⟩ => c0
      | ⟨1, _⟩ => c1
      | ⟨2, _⟩ => c2
      | ⟨3, _⟩ => c3
      | ⟨4, _⟩ => 0
    refine ⟨coeffs, ?_⟩
    intro i
    rw [finSum5_int]
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      change v ⟨0, by decide⟩ + -(v ⟨0, by decide⟩ + v ⟨1, by decide⟩ + v ⟨2, by decide⟩ + v ⟨3, by decide⟩ + v ⟨4, by decide⟩) =
        c0 * 1 + (c1 * 0 + (c2 * 0 + (c3 * 0 + (0 * (-1) + 0))))
      omega
    | 1, _ =>
      change v ⟨1, by decide⟩ + -(0 : Int) =
        c0 * (-1) + (c1 * 1 + (c2 * 0 + (c3 * 0 + (0 * 0 + 0))))
      omega
    | 2, _ =>
      change v ⟨2, by decide⟩ + -(0 : Int) =
        c0 * 0 + (c1 * (-1) + (c2 * 1 + (c3 * 0 + (0 * 0 + 0))))
      omega
    | 3, _ =>
      change v ⟨3, by decide⟩ + -(0 : Int) =
        c0 * 0 + (c1 * 0 + (c2 * (-1) + (c3 * 1 + (0 * 0 + 0))))
      omega
    | 4, _ =>
      change v ⟨4, by decide⟩ + -(0 : Int) =
        c0 * 0 + (c1 * 0 + (c2 * 0 + (c3 * (-1) + (0 * 1 + 0))))
      omega
  nf_gen_zero := fun j i => by
    by_cases hi : i = ⟨0, by decide⟩
    · subst hi
      rcases j with ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
    · simp only [if_neg hi]; rfl

private theorem pentagon_inOrtho_iff (c : Fin 5 → Int) :
    InOrtho intRing pentagonGens c ↔ ∀ i : Fin 5, c i = c ⟨0, by decide⟩ := by
  constructor
  · intro h
    have h0 : 1 * c ⟨0, by decide⟩ + ((-1) * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨0, by decide⟩
    have h1 : 0 * c ⟨0, by decide⟩ + (1 * c ⟨1, by decide⟩ + ((-1) * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨1, by decide⟩
    have h2 : 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (1 * c ⟨2, by decide⟩ + ((-1) * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨2, by decide⟩
    have h3 : 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (1 * c ⟨3, by decide⟩ + ((-1) * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨3, by decide⟩
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => rfl
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega
    | 4, _ => omega
  · intro hall j
    have h1 := hall ⟨1, by decide⟩
    have h2 := hall ⟨2, by decide⟩
    have h3 := hall ⟨3, by decide⟩
    have h4 := hall ⟨4, by decide⟩
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ =>
      change 1 * c ⟨0, by decide⟩ + ((-1) * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 1, _ =>
      change 0 * c ⟨0, by decide⟩ + (1 * c ⟨1, by decide⟩ + ((-1) * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 2, _ =>
      change 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (1 * c ⟨2, by decide⟩ + ((-1) * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 3, _ =>
      change 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (1 * c ⟨3, by decide⟩ + ((-1) * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 4, _ =>
      change (-1) * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (1 * c ⟨4, by decide⟩ + 0)))) = 0
      omega

private def monNF : GroebnerNF intRing monGens monNormal where
  nf := fun v i => if i = ⟨4, by decide⟩ then v ⟨4, by decide⟩ else 0
  nf_add := fun u v i => by
    by_cases h : i = ⟨4, by decide⟩
    · simp only [if_pos h, intRing]
    · simp only [if_neg h, intRing]; rfl
  nf_smul := fun a u i => by
    by_cases h : i = ⟨4, by decide⟩
    · simp only [if_pos h, intRing]
    · simp only [if_neg h]
      change (0 : Int) = a * 0
      exact (Int.mul_zero a).symm
  nf_supp := fun v i hi => by
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => simp [monNormal] at hi
  nf_normal := fun t i ht => by
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ => simp [monNormal] at ht
    | 1, _ => simp [monNormal] at ht
    | 2, _ => simp [monNormal] at ht
    | 3, _ => simp [monNormal] at ht
    | 4, _ =>
      rcases i with ⟨iv, hiv⟩
      match iv, hiv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
  nf_sub_inSpan := fun v => by
    let coeffs : Fin 4 → Int
      | ⟨0, _⟩ => v ⟨0, by decide⟩
      | ⟨1, _⟩ => v ⟨1, by decide⟩
      | ⟨2, _⟩ => v ⟨2, by decide⟩
      | ⟨3, _⟩ => v ⟨3, by decide⟩
    refine ⟨coeffs, ?_⟩
    intro i
    rw [finSum4_int]
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
      change v ⟨0, by decide⟩ + -(0 : Int) = v ⟨0, by decide⟩ * 1 + (v ⟨1, by decide⟩ * 0 + (v ⟨2, by decide⟩ * 0 + (v ⟨3, by decide⟩ * 0 + 0)))
      omega
    | 1, _ =>
      change v ⟨1, by decide⟩ + -(0 : Int) = v ⟨0, by decide⟩ * 0 + (v ⟨1, by decide⟩ * 1 + (v ⟨2, by decide⟩ * 0 + (v ⟨3, by decide⟩ * 0 + 0)))
      omega
    | 2, _ =>
      change v ⟨2, by decide⟩ + -(0 : Int) = v ⟨0, by decide⟩ * 0 + (v ⟨1, by decide⟩ * 0 + (v ⟨2, by decide⟩ * 1 + (v ⟨3, by decide⟩ * 0 + 0)))
      omega
    | 3, _ =>
      change v ⟨3, by decide⟩ + -(0 : Int) = v ⟨0, by decide⟩ * 0 + (v ⟨1, by decide⟩ * 0 + (v ⟨2, by decide⟩ * 0 + (v ⟨3, by decide⟩ * 1 + 0)))
      omega
    | 4, _ =>
      change v ⟨4, by decide⟩ + -v ⟨4, by decide⟩ = v ⟨0, by decide⟩ * 0 + (v ⟨1, by decide⟩ * 0 + (v ⟨2, by decide⟩ * 0 + (v ⟨3, by decide⟩ * 0 + 0)))
      omega
  nf_gen_zero := fun j i => by
    by_cases hi : i = ⟨4, by decide⟩
    · subst hi
      rcases j with ⟨jv, hjv⟩
      match jv, hjv with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · simp only [if_neg hi]; rfl

private theorem mon_inOrtho_iff (c : Fin 5 → Int) :
    InOrtho intRing monGens c ↔ ∀ i : Fin 5, i ≠ ⟨4, by decide⟩ → c i = 0 := by
  constructor
  · intro h
    have h0 : 1 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨0, by decide⟩
    have h1 : 0 * c ⟨0, by decide⟩ + (1 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨1, by decide⟩
    have h2 : 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (1 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨2, by decide⟩
    have h3 : 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (1 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0 :=
      h ⟨3, by decide⟩
    intro i hi
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => omega
    | 3, _ => omega
    | 4, _ => exact False.elim (hi rfl)
  · intro hall j
    have h0 := hall ⟨0, by decide⟩ (by decide)
    have h1 := hall ⟨1, by decide⟩ (by decide)
    have h2 := hall ⟨2, by decide⟩ (by decide)
    have h3 := hall ⟨3, by decide⟩ (by decide)
    rcases j with ⟨jv, hjv⟩
    match jv, hjv with
    | 0, _ =>
      change 1 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 1, _ =>
      change 0 * c ⟨0, by decide⟩ + (1 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 2, _ =>
      change 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (1 * c ⟨2, by decide⟩ + (0 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega
    | 3, _ =>
      change 0 * c ⟨0, by decide⟩ + (0 * c ⟨1, by decide⟩ + (0 * c ⟨2, by decide⟩ + (1 * c ⟨3, by decide⟩ + (0 * c ⟨4, by decide⟩ + 0)))) = 0
      omega

theorem OMA.solution : type_of% @OMA.S_mo_251180.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K R N m gens normal G
    refine ⟨inOrtho_iff_span R gens,
      fun t _ => coPBW_inOrtho R G t,
      fun t s _ hs => coPBW_unitriangular R G hs,
      coPBW_expand_eq R G,
      fun coeffs _ h0 t ht => coPBW_linear_indep R G coeffs h0 t ht,
      ?_⟩
    intro a ha
    refine ⟨coPBWExpand_inOrtho R G a, ?_⟩
    intro i
    cases hi : normal i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (ha i hi).symm
    · simp only [↓reduceIte]
      exact coPBWExpand_eval_normal R G a hi
  · refine ⟨assNF, ?_, pentagon_inOrtho_iff⟩
    intro u
    rcases u with ⟨uv, huv⟩
    match uv, huv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  · refine ⟨monNF, ?_, mon_inOrtho_iff⟩
    intro u
    rcases u with ⟨uv, huv⟩
    match uv, huv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
