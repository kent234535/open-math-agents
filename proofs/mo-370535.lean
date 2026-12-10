import OMAStatements.S_mo_370535

open OMA.S_mo_370535

/-! ### Part 0: Finite sums and matrix algebra over Int -/

private theorem finSum_congr {n : Nat} {f g : Fin n → Int}
    (h : ∀ i : Fin n, f i = g i) : finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨k, Nat.lt_succ_self k⟩]

private theorem finSum_cast {m n : Nat} (heq : m = n) (f : Fin m → Int) (g : Fin n → Int)
    (h : ∀ i : Fin n, f ⟨i.val, heq.symm ▸ i.isLt⟩ = g i) : finSum f = finSum g := by
  subst heq
  exact finSum_congr h

private theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih, Int.zero_add]

private theorem finSum_const_one (n : Nat) :
    finSum (fun _ : Fin n => (1 : Int)) = Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih]
    rfl

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [Int.add_assoc, ← Int.add_assoc (finSum (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Int.add_comm (finSum (fun i : Fin k => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        Int.add_assoc, ← Int.add_assoc]

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -(f i)) = -(finSum f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.neg_add]

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (Int.mul_zero c).symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (Int.zero_mul c).symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.add_mul]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp only [finSum]
    exact (finSum_zero n).symm
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSum_add]

private theorem finSum_delta_left {n : Nat} (i : Fin n) (f : Fin n → Int) :
    finSum (fun j => kronDelta i j * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    dsimp only [finSum]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
    | inl hlt =>
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      have hlast : kronDelta i ⟨k, Nat.lt_succ_self k⟩ * f ⟨k, Nat.lt_succ_self k⟩ = 0 := by
        simp [kronDelta, hne]
      rw [hlast, Int.add_zero]
      exact ih ⟨i.val, hlt⟩ (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    | inr heq =>
      have hprev : finSum (fun j : Fin k =>
          kronDelta i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero k
        · intro j
          have hne : i.val ≠ j.val := by
            rw [heq]
            exact Nat.ne_of_gt j.isLt
          simp [kronDelta, hne]
      rw [hprev, Int.zero_add]
      have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq
      rw [hi]
      simp [kronDelta]

private theorem finSum_delta_right {n : Nat} (j : Fin n) (f : Fin n → Int) :
    finSum (fun i => f i * kronDelta i j) = f j := by
  have h : (fun i : Fin n => f i * kronDelta i j) = (fun i : Fin n => kronDelta j i * f i) := by
    funext i
    rw [Int.mul_comm]
    unfold kronDelta
    by_cases hij : i.val = j.val
    · simp [hij]
    · have hji : j.val ≠ i.val := fun h => hij h.symm
      simp [hij, hji]
  rw [h]
  exact finSum_delta_left j f

private theorem matMul_assoc {a b c d : Nat}
    (A : Fin a → Fin b → Int) (B : Fin b → Fin c → Int) (C : Fin c → Fin d → Int)
    (i : Fin a) (j : Fin d) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  dsimp only [matMul]
  calc
    finSum (fun t : Fin c => finSum (fun s : Fin b => A i s * B s t) * C t j)
      = finSum (fun t : Fin c => finSum (fun s : Fin b => (A i s * B s t) * C t j)) := by
          apply finSum_congr; intro t; exact (finSum_mul_right _ _).symm
    _ = finSum (fun s : Fin b => finSum (fun t : Fin c => (A i s * B s t) * C t j)) :=
          finSum_comm _
    _ = finSum (fun s : Fin b => finSum (fun t : Fin c => A i s * (B s t * C t j))) := by
          apply finSum_congr; intro s; apply finSum_congr; intro t; exact Int.mul_assoc _ _ _
    _ = finSum (fun s : Fin b => A i s * finSum (fun t : Fin c => B s t * C t j)) := by
          apply finSum_congr; intro s; exact finSum_mul_left _ _

private theorem matMul_congr_left {a b c : Nat}
    {A A' : Fin a → Fin b → Int} (h : ∀ i j, A i j = A' i j)
    (B : Fin b → Fin c → Int) (i : Fin a) (j : Fin c) :
    matMul A B i j = matMul A' B i j := by
  dsimp only [matMul]
  apply finSum_congr; intro t; rw [h i t]

private theorem matMul_congr_right {a b c : Nat}
    (A : Fin a → Fin b → Int) {B B' : Fin b → Fin c → Int} (h : ∀ i j, B i j = B' i j)
    (i : Fin a) (j : Fin c) :
    matMul A B i j = matMul A B' i j := by
  dsimp only [matMul]
  apply finSum_congr; intro t; rw [h t j]

private theorem matMul_id_left {a b : Nat} (B : Fin a → Fin b → Int) (i : Fin a) (j : Fin b) :
    matMul kronDelta B i j = B i j :=
  finSum_delta_left i (fun t => B t j)

private theorem matMul_id_right {a b : Nat} (A : Fin a → Fin b → Int) (i : Fin a) (j : Fin b) :
    matMul A kronDelta i j = A i j :=
  finSum_delta_right j (fun t => A i t)

private theorem matMul_neg_left {a b c : Nat}
    (A : Fin a → Fin b → Int) (B : Fin b → Fin c → Int) (i : Fin a) (j : Fin c) :
    matMul (fun u v => -(A u v)) B i j = -(matMul A B i j) := by
  dsimp only [matMul]
  rw [← finSum_neg]
  apply finSum_congr; intro t; exact Int.neg_mul _ _

private theorem matMul_neg_right {a b c : Nat}
    (A : Fin a → Fin b → Int) (B : Fin b → Fin c → Int) (i : Fin a) (j : Fin c) :
    matMul A (fun u v => -(B u v)) i j = -(matMul A B i j) := by
  dsimp only [matMul]
  rw [← finSum_neg]
  apply finSum_congr; intro t; exact Int.mul_neg _ _

private theorem matTranspose_mul {a b c : Nat}
    (A : Fin a → Fin b → Int) (B : Fin b → Fin c → Int) (i : Fin c) (j : Fin a) :
    matTranspose (matMul A B) i j = matMul (matTranspose B) (matTranspose A) i j := by
  dsimp only [matTranspose, matMul]
  apply finSum_congr; intro t; exact Int.mul_comm _ _

private theorem matTrace_mul_comm {m n : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin m → Int) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  dsimp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro j; apply finSum_congr; intro i; exact Int.mul_comm _ _

/-! ### Part 1: Derived Invariance under Euler Isometry -/

private theorem euler_rank_eq {L1 L2 : CartanLattice} (e : EulerIsometry L1 L2) :
    L1.rank = L2.rank := by
  have h1 : matTrace (matMul e.mat e.inv) = Int.ofNat L1.rank := by
    dsimp only [matTrace]
    rw [finSum_congr (g := fun _ => 1)]
    · exact finSum_const_one L1.rank
    · intro i
      rw [e.mul_inv i i]
      simp [kronDelta]
  have h2 : matTrace (matMul e.inv e.mat) = Int.ofNat L2.rank := by
    dsimp only [matTrace]
    rw [finSum_congr (g := fun _ => 1)]
    · exact finSum_const_one L2.rank
    · intro j
      rw [e.inv_mul j j]
      simp [kronDelta]
  have heq : Int.ofNat L1.rank = Int.ofNat L2.rank := by
    rw [← h1, matTrace_mul_comm, h2]
  exact Int.ofNat.inj heq

private theorem serre_coxeter_adjunction (L : CartanLattice) (i j : Fin L.rank) :
    matMul L.cartan (coxeterMat L) i j = -(matTranspose L.cartan i j) := by
  have h : coxeterMat L = fun u v => -(matMul L.cartanInv (matTranspose L.cartan) u v) := rfl
  rw [h, matMul_neg_right, ← matMul_assoc,
      matMul_congr_left L.mul_inv, matMul_id_left]

private theorem euler_coxeter_conj {L1 L2 : CartanLattice} (e : EulerIsometry L1 L2)
    (i j : Fin L2.rank) :
    matMul (matMul e.inv (coxeterMat L1)) e.mat i j = coxeterMat L2 i j := by
  have hC1 : ∀ u v : Fin L2.rank,
      matMul (matMul L2.cartan e.inv) (matMul (coxeterMat L1) e.mat) u v =
      -(matTranspose L2.cartan u v) := by
    intro u v
    calc
      matMul (matMul L2.cartan e.inv) (matMul (coxeterMat L1) e.mat) u v
        = matMul (matMul (matMul (matMul (matTranspose e.mat) L1.cartan) e.mat) e.inv)
                 (matMul (coxeterMat L1) e.mat) u v := by
            apply matMul_congr_left; intro a b
            exact matMul_congr_left (fun r s => (e.preserves_cartan r s).symm) e.inv a b
      _ = matMul (matMul (matMul (matTranspose e.mat) L1.cartan) (matMul e.mat e.inv))
                 (matMul (coxeterMat L1) e.mat) u v := by
            apply matMul_congr_left; intro a b; exact matMul_assoc _ _ _ a b
      _ = matMul (matMul (matTranspose e.mat) L1.cartan)
                 (matMul (coxeterMat L1) e.mat) u v := by
            apply matMul_congr_left; intro a b
            rw [matMul_congr_right _ e.mul_inv, matMul_id_right]
      _ = matMul (matTranspose e.mat)
                 (matMul L1.cartan (matMul (coxeterMat L1) e.mat)) u v :=
            matMul_assoc _ _ _ u v
      _ = matMul (matTranspose e.mat)
                 (matMul (matMul L1.cartan (coxeterMat L1)) e.mat) u v := by
            apply matMul_congr_right; intro a b; exact (matMul_assoc _ _ _ a b).symm
      _ = matMul (matTranspose e.mat)
                 (matMul (fun r s => -(matTranspose L1.cartan r s)) e.mat) u v := by
            apply matMul_congr_right; intro a b
            exact matMul_congr_left (serre_coxeter_adjunction L1) e.mat a b
      _ = -(matMul (matTranspose e.mat) (matMul (matTranspose L1.cartan) e.mat) u v) := by
            rw [matMul_congr_right _ (fun a b => matMul_neg_left _ _ a b), matMul_neg_right]
      _ = -(matTranspose (matMul (matMul (matTranspose e.mat) L1.cartan) e.mat) u v) := by
            apply congrArg Neg.neg
            rw [matTranspose_mul]
            apply matMul_congr_right
            intro r s
            exact (matTranspose_mul (matTranspose e.mat) L1.cartan r s).symm
      _ = -(matTranspose L2.cartan u v) := by
            apply congrArg Neg.neg
            exact e.preserves_cartan v u
  calc
    matMul (matMul e.inv (coxeterMat L1)) e.mat i j
      = matMul kronDelta (matMul (matMul e.inv (coxeterMat L1)) e.mat) i j :=
          (matMul_id_left _ i j).symm
    _ = matMul (matMul L2.cartanInv L2.cartan)
               (matMul (matMul e.inv (coxeterMat L1)) e.mat) i j :=
          matMul_congr_left (fun r s => (L2.inv_mul r s).symm) _ i j
    _ = matMul L2.cartanInv
               (matMul L2.cartan (matMul (matMul e.inv (coxeterMat L1)) e.mat)) i j :=
          matMul_assoc _ _ _ i j
    _ = matMul L2.cartanInv
               (matMul (matMul L2.cartan e.inv) (matMul (coxeterMat L1) e.mat)) i j := by
          apply matMul_congr_right; intro a b
          rw [matMul_congr_right L2.cartan (fun r s => matMul_assoc e.inv (coxeterMat L1) e.mat r s),
              ← matMul_assoc L2.cartan e.inv]
    _ = matMul L2.cartanInv (fun r s => -(matTranspose L2.cartan r s)) i j :=
          matMul_congr_right _ hC1 i j
    _ = coxeterMat L2 i j := matMul_neg_right _ _ i j

private theorem euler_coxeter_trace_eq {L1 L2 : CartanLattice} (e : EulerIsometry L1 L2) :
    coxeterTrace L1 = coxeterTrace L2 := by
  dsimp only [coxeterTrace]
  have h1 : matTrace (coxeterMat L2) = matTrace (matMul (matMul e.inv (coxeterMat L1)) e.mat) := by
    dsimp only [matTrace]
    apply finSum_congr; intro i; exact (euler_coxeter_conj e i i).symm
  rw [h1, matTrace_mul_comm]
  dsimp only [matTrace]
  apply finSum_congr; intro i
  rw [← matMul_assoc, matMul_congr_left e.mul_inv, matMul_id_left]

/-! ### Part 2: Kronecker Tensor Products and Happel-Lenzing Laws -/

private theorem finSum_append {a b : Nat} (h : Fin (a + b) → Int) :
    finSum h =
    finSum (fun i : Fin a => h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    finSum (fun j : Fin b => h ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    dsimp only [finSum]
    rw [Int.add_zero]
    rfl
  | succ k ih =>
    dsimp only [finSum]
    have hih := ih (fun t : Fin (a + k) => h ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
    exact Eq.trans (congrArg (· + h ⟨a + k, Nat.lt_succ_self (a + k)⟩) hih) (Int.add_assoc _ _ _)

private theorem finSum_prod {m n : Nat} (hn : 0 < n) (f : Fin m → Fin n → Int) :
    finSum (fun k : Fin (m * n) => f (prodFst hn k) (prodSnd hn k)) =
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) := by
  induction m with
  | zero =>
    exact finSum_cast (Nat.zero_mul n) _ (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ k ih =>
    have hmul : (k + 1) * n = k * n + n := Nat.succ_mul k n
    let h : Fin (k * n + n) → Int := fun t =>
      f (prodFst hn ⟨t.val, Nat.lt_of_lt_of_eq t.isLt hmul.symm⟩)
        (prodSnd hn ⟨t.val, Nat.lt_of_lt_of_eq t.isLt hmul.symm⟩)
    have hstep :
        finSum (fun t : Fin ((k + 1) * n) => f (prodFst hn t) (prodSnd hn t)) =
        finSum h :=
      finSum_cast hmul _ h (fun _ => rfl)
    rw [hstep, finSum_append h]
    dsimp only [finSum]
    apply congrArg₂ (· + ·)
    · rw [← ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
      apply finSum_congr; intro t
      rfl
    · apply finSum_congr; intro j
      have hdiv : (k * n + j.val) / n = k := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn,
            Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmod : (k * n + j.val) % n = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt j.isLt]
      have hlt : k * n + j.val < (k + 1) * n :=
        Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt (k * n)) hmul.symm
      have hf1 : prodFst hn ⟨k * n + j.val, hlt⟩ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hdiv
      have hf2 : prodSnd hn ⟨k * n + j.val, hlt⟩ = j := Fin.ext hmod
      dsimp only [h]
      rw [hf1, hf2]

private theorem kronMat_mul {m n : Nat} (hn : 0 < n)
    (A1 A2 : Fin m → Fin m → Int) (B1 B2 : Fin n → Fin n → Int)
    (i j : Fin (m * n)) :
    matMul (kronMat hn A1 B1) (kronMat hn A2 B2) i j =
    kronMat hn (matMul A1 A2) (matMul B1 B2) i j := by
  dsimp only [matMul, kronMat]
  rw [finSum_prod hn (fun s t => (A1 (prodFst hn i) s * B1 (prodSnd hn i) t) *
                                  (A2 s (prodFst hn j) * B2 t (prodSnd hn j)))]
  calc
    finSum (fun s : Fin m =>
      finSum (fun t : Fin n =>
        (A1 (prodFst hn i) s * B1 (prodSnd hn i) t) *
        (A2 s (prodFst hn j) * B2 t (prodSnd hn j))))
      = finSum (fun s : Fin m =>
          finSum (fun t : Fin n =>
            (A1 (prodFst hn i) s * A2 s (prodFst hn j)) *
            (B1 (prodSnd hn i) t * B2 t (prodSnd hn j)))) := by
          apply finSum_congr; intro s; apply finSum_congr; intro t
          rw [Int.mul_assoc, ← Int.mul_assoc (B1 (prodSnd hn i) t),
              Int.mul_comm (B1 (prodSnd hn i) t) (A2 s (prodFst hn j)),
              Int.mul_assoc (A2 s (prodFst hn j)), ← Int.mul_assoc]
    _ = finSum (fun s : Fin m =>
          (A1 (prodFst hn i) s * A2 s (prodFst hn j)) *
          finSum (fun t : Fin n => B1 (prodSnd hn i) t * B2 t (prodSnd hn j))) := by
          apply finSum_congr; intro s; exact finSum_mul_left _ _
    _ = finSum (fun s : Fin m => A1 (prodFst hn i) s * A2 s (prodFst hn j)) *
        finSum (fun t : Fin n => B1 (prodSnd hn i) t * B2 t (prodSnd hn j)) :=
          finSum_mul_right _ _

private theorem kronMat_delta {m n : Nat} (hn : 0 < n) (i j : Fin (m * n)) :
    kronMat hn kronDelta kronDelta i j = kronDelta i j := by
  dsimp only [kronMat, kronDelta, prodFst, prodSnd]
  by_cases hij : i.val = j.val
  · simp [hij]
  · have hne : ¬ (i.val / n = j.val / n ∧ i.val % n = j.val % n) := by
      rintro ⟨hd, hm⟩
      apply hij
      calc
        i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
        _ = n * (j.val / n) + j.val % n := by rw [hd, hm]
        _ = j.val := Nat.div_add_mod j.val n
    by_cases hd : i.val / n = j.val / n
    · have hm : i.val % n ≠ j.val % n := fun h => hne ⟨hd, h⟩
      simp [hij, hd, hm]
    · simp [hij, hd]

private theorem kronMat_trace {m n : Nat} (hn : 0 < n)
    (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int) :
    matTrace (kronMat hn A B) = matTrace A * matTrace B := by
  dsimp only [matTrace, kronMat]
  rw [finSum_prod hn (fun s t => A s s * B t t)]
  calc
    finSum (fun s : Fin m => finSum (fun t : Fin n => A s s * B t t))
      = finSum (fun s : Fin m => A s s * finSum (fun t : Fin n => B t t)) := by
          apply finSum_congr; intro s; exact finSum_mul_left _ _
    _ = finSum (fun s : Fin m => A s s) * finSum (fun t : Fin n => B t t) :=
          finSum_mul_right _ _

private def tensorCartan (L1 L2 : CartanLattice) (h2 : 0 < L2.rank) : CartanLattice where
  rank := L1.rank * L2.rank
  cartan := kronMat h2 L1.cartan L2.cartan
  cartanInv := kronMat h2 L1.cartanInv L2.cartanInv
  mul_inv i j := by
    rw [kronMat_mul]
    have h : kronMat h2 (matMul L1.cartan L1.cartanInv) (matMul L2.cartan L2.cartanInv) i j =
             kronMat h2 kronDelta kronDelta i j := by
      dsimp only [kronMat]
      rw [L1.mul_inv, L2.mul_inv]
    rw [h, kronMat_delta]
  inv_mul i j := by
    rw [kronMat_mul]
    have h : kronMat h2 (matMul L1.cartanInv L1.cartan) (matMul L2.cartanInv L2.cartan) i j =
             kronMat h2 kronDelta kronDelta i j := by
      dsimp only [kronMat]
      rw [L1.inv_mul, L2.inv_mul]
    rw [h, kronMat_delta]

private theorem tensorCartan_coxeter (L1 L2 : CartanLattice) (h2 : 0 < L2.rank)
    (i j : Fin (L1.rank * L2.rank)) :
    coxeterMat (tensorCartan L1 L2 h2) i j =
    -(kronMat h2 (coxeterMat L1) (coxeterMat L2) i j) := by
  dsimp only [coxeterMat, tensorCartan]
  have htr : matTranspose (kronMat h2 L1.cartan L2.cartan) =
             kronMat h2 (matTranspose L1.cartan) (matTranspose L2.cartan) := rfl
  rw [htr, kronMat_mul]
  dsimp only [kronMat, coxeterMat]
  rw [Int.neg_mul_neg]

private theorem tensorCartan_coxeterTrace (L1 L2 : CartanLattice) (h2 : 0 < L2.rank) :
    coxeterTrace (tensorCartan L1 L2 h2) = -(coxeterTrace L1 * coxeterTrace L2) := by
  dsimp only [coxeterTrace]
  rw [← kronMat_trace h2 (coxeterMat L1) (coxeterMat L2)]
  dsimp only [matTrace]
  rw [← finSum_neg]
  apply finSum_congr; intro i
  exact tensorCartan_coxeter L1 L2 h2 i i

private theorem isTensorProduct_trace {T L1 L2 : CartanLattice} {h2 : 0 < L2.rank}
    (hT : IsTensorProduct T L1 L2 h2) :
    T.rank = L1.rank * L2.rank ∧ coxeterTrace T = -(coxeterTrace L1 * coxeterTrace L2) := by
  rcases hT with ⟨eqRank, hcartan⟩
  refine ⟨eqRank, ?_⟩
  let iso : EulerIsometry T (tensorCartan L1 L2 h2) := {
    mat := fun i j => if i.val = j.val then 1 else 0
    inv := fun i j => if i.val = j.val then 1 else 0
    mul_inv := fun i j => by
      dsimp only [matMul]
      have h : finSum (fun t : Fin (L1.rank * L2.rank) =>
          (if i.val = t.val then (1 : Int) else 0) *
          (if t.val = j.val then (1 : Int) else 0)) =
          finSum (fun t : Fin T.rank => kronDelta i t * kronDelta t j) :=
        finSum_cast eqRank.symm _ _ (fun _ => rfl)
      exact h.trans (finSum_delta_left i (fun t => kronDelta t j))
    inv_mul := fun i j => by
      dsimp only [matMul]
      have h : finSum (fun t : Fin T.rank =>
          (if i.val = t.val then (1 : Int) else 0) *
          (if t.val = j.val then (1 : Int) else 0)) =
          finSum (fun t : Fin (L1.rank * L2.rank) => kronDelta i t * kronDelta t j) :=
        finSum_cast eqRank _ _ (fun _ => rfl)
      rw [h]
      exact finSum_delta_left i (fun t => kronDelta t j)
    preserves_cartan := fun i j => by
      let iT : Fin T.rank := ⟨i.val, eqRank.symm ▸ i.isLt⟩
      let jT : Fin T.rank := ⟨j.val, eqRank.symm ▸ j.isLt⟩
      have hinner : ∀ t : Fin T.rank,
          matMul (matTranspose (fun (u : Fin T.rank) (v : Fin (L1.rank * L2.rank)) =>
            if u.val = v.val then (1 : Int) else 0)) T.cartan i t = T.cartan iT t := by
        intro t
        dsimp only [matMul, matTranspose]
        have heq : (fun s : Fin T.rank => (if s.val = i.val then (1 : Int) else 0) * T.cartan s t) =
                   (fun s : Fin T.rank => kronDelta iT s * T.cartan s t) := by
          funext s
          dsimp only [kronDelta, iT]
          by_cases hsi : s.val = i.val
          · simp [hsi]
          · have his : i.val ≠ s.val := fun h => hsi h.symm
            simp [hsi, his]
        rw [heq]
        exact finSum_delta_left iT (fun s => T.cartan s t)
      have houter :
          matMul (matMul (matTranspose (fun (u : Fin T.rank) (v : Fin (L1.rank * L2.rank)) =>
            if u.val = v.val then (1 : Int) else 0)) T.cartan)
            (fun (u : Fin T.rank) (v : Fin (L1.rank * L2.rank)) =>
              if u.val = v.val then (1 : Int) else 0) i j = T.cartan iT jT := by
        have hstep :
            finSum (fun t : Fin T.rank =>
              matMul (matTranspose (fun (u : Fin T.rank) (v : Fin (L1.rank * L2.rank)) =>
                if u.val = v.val then (1 : Int) else 0)) T.cartan i t *
              (if t.val = j.val then (1 : Int) else 0)) =
            finSum (fun t : Fin T.rank => T.cartan iT t * kronDelta t jT) :=
          finSum_congr (fun t => congrArg (· * (if t.val = j.val then (1 : Int) else 0)) (hinner t))
        exact hstep.trans (finSum_delta_right jT (fun t => T.cartan iT t))
      exact houter.trans (hcartan i j)
  }
  rw [euler_coxeter_trace_eq iso, tensorCartan_coxeterTrace L1 L2 h2]

/-! ### Part 3: Prime-Rank Criterion & Coxeter-Trace Obstruction -/

private theorem prime_rank_derived_indecomposable (L : CartanLattice)
    (hp : IsPrimeNat L.rank) : IsDerivedIndecomposable L := by
  rintro ⟨L1, L2, T, h2, h1ge, h2ge, hT, ⟨e⟩⟩
  have hrT : T.rank = L1.rank * L2.rank := (isTensorProduct_trace hT).1
  have hrL : L1.rank * L2.rank = L.rank := ((euler_rank_eq e).trans hrT).symm
  cases hp.2 L1.rank L2.rank hrL with
  | inl h1 =>
    rw [h1] at h1ge
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h1ge)
  | inr h2eq =>
    rw [h2eq] at h2ge
    exact Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h2ge)

private theorem derived_decomposable_invariants (L : CartanLattice)
    (hd : IsDerivedTensorDecomposable L) :
    ∃ L1 L2 : CartanLattice,
      2 ≤ L1.rank ∧ 2 ≤ L2.rank ∧
      L.rank = L1.rank * L2.rank ∧
      coxeterTrace L = -(coxeterTrace L1 * coxeterTrace L2) := by
  rcases hd with ⟨L1, L2, T, h2, h1ge, h2ge, hT, ⟨e⟩⟩
  have hTT := isTensorProduct_trace hT
  exact ⟨L1, L2, h1ge, h2ge, (euler_rank_eq e).trans hTT.1,
         (euler_coxeter_trace_eq e).trans hTT.2⟩

/-! ### Part 4: Concrete Quiver Witnesses A_2, A_3, and D_4 ~= A_2 (x) A_2 -/

private theorem fin2_forall {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ i : Fin 2, P i := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => exact h0
  | succ i1 =>
    cases i1 with
    | zero => exact h1
    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

private theorem fin3_forall {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => exact h0
  | succ i1 =>
    cases i1 with
    | zero => exact h1
    | succ i2 =>
      cases i2 with
      | zero => exact h2
      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))

private theorem fin4_forall {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ i : Fin 4, P i := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => exact h0
  | succ i1 =>
    cases i1 with
    | zero => exact h1
    | succ i2 =>
      cases i2 with
      | zero => exact h2
      | succ i3 =>
        cases i3 with
        | zero => exact h3
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))))

private def cartanA2Inv (i j : Fin 2) : Int :=
  if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0

private def quiverA2 : CartanLattice where
  rank := 2
  cartan := cartanA2
  cartanInv := cartanA2Inv
  mul_inv := fin2_forall (fin2_forall rfl rfl) (fin2_forall rfl rfl)
  inv_mul := fin2_forall (fin2_forall rfl rfl) (fin2_forall rfl rfl)

private def cartanA3Inv (i j : Fin 3) : Int :=
  if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0

private def quiverA3 : CartanLattice where
  rank := 3
  cartan := cartanA3
  cartanInv := cartanA3Inv
  mul_inv := fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl)
  inv_mul := fin3_forall (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl) (fin3_forall rfl rfl rfl)

private def cartanD4Inv (i j : Fin 4) : Int :=
  if i.val = j.val then 1 else if i.val = 0 then -1 else 0

private def quiverD4 : CartanLattice where
  rank := 4
  cartan := cartanD4
  cartanInv := cartanD4Inv
  mul_inv := fin4_forall (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl)
  inv_mul := fin4_forall (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl)

private theorem prime_2 : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro a b hab
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hab
    exact False.elim (Nat.noConfusion hab)
  | succ a1 =>
    cases a1 with
    | zero => exact Or.inl rfl
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact False.elim (Nat.noConfusion hab)
        | succ b1 =>
          cases b1 with
          | zero => exact Or.inr rfl
          | succ b2 =>
            have hge : 4 ≤ 2 * (b2 + 2) := Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b2)))
            rw [hab] at hge
            exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge)))
      | succ a3 =>
        cases b with
        | zero =>
          rw [Nat.mul_zero] at hab
          exact False.elim (Nat.noConfusion hab)
        | succ b1 =>
          have hge : 3 ≤ (a3 + 3) * (b1 + 1) := by
            calc
              3 ≤ a3 + 3 := Nat.le_add_left 3 a3
              _ = (a3 + 3) * 1 := (Nat.mul_one _).symm
              _ ≤ (a3 + 3) * (b1 + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le b1))
          rw [hab] at hge
          exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge)))

private theorem prime_3 : IsPrimeNat 3 := by
  refine ⟨by decide, ?_⟩
  intro a b hab
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hab
    exact False.elim (Nat.noConfusion hab)
  | succ a1 =>
    cases a1 with
    | zero => exact Or.inl rfl
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact False.elim (Nat.noConfusion hab)
        | succ b1 =>
          cases b1 with
          | zero => exact False.elim (by cases hab)
          | succ b2 =>
            have hge : 4 ≤ 2 * (b2 + 2) := Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b2)))
            rw [hab] at hge
            exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge))))
      | succ a3 =>
        cases a3 with
        | zero =>
          cases b with
          | zero => exact False.elim (Nat.noConfusion hab)
          | succ b1 =>
            cases b1 with
            | zero => exact Or.inr rfl
            | succ b2 =>
              have hge : 6 ≤ 3 * (b2 + 2) := Nat.mul_le_mul_left 3 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b2)))
              rw [hab] at hge
              exact False.elim (Nat.not_succ_le_zero 2 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge))))
        | succ a4 =>
          cases b with
          | zero =>
            rw [Nat.mul_zero] at hab
            exact False.elim (Nat.noConfusion hab)
          | succ b1 =>
            have hge : 4 ≤ (a4 + 4) * (b1 + 1) := by
              calc
                4 ≤ a4 + 4 := Nat.le_add_left 4 a4
                _ = (a4 + 4) * 1 := (Nat.mul_one _).symm
                _ ≤ (a4 + 4) * (b1 + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le b1))
            rw [hab] at hge
            exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hge))))

/-- Explicit GL_4(Z) tilting isometry matrix P with P^T * C_{D_4} * P = C_{A_2 (x) A_2}. -/
private def tiltD4Mat (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 0 => -1 | 0, 3 => 1
  | 1, 1 => -1 | 1, 3 => -1
  | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1
  | _, _ => 0

/-- Inverse tilting matrix P^{-1}. -/
private def tiltD4Inv (i j : Fin 4) : Int :=
  match i.val, j.val with
  | 0, 3 => 1
  | 1, 0 => -1 | 1, 1 => -1 | 1, 3 => -1
  | 2, 0 => -1 | 2, 2 => -1 | 2, 3 => -1
  | 3, 0 => 1  | 3, 3 => 1
  | _, _ => 0

private def isoD4ToA2A2 :
    EulerIsometry quiverD4 (tensorCartan quiverA2 quiverA2 (by decide)) where
  mat := tiltD4Mat
  inv := tiltD4Inv
  mul_inv := fin4_forall (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl)
  inv_mul := fin4_forall (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl)
  preserves_cartan := fin4_forall (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl) (fin4_forall rfl rfl rfl rfl)

private theorem d4_derived_decomposable : IsDerivedTensorDecomposable quiverD4 :=
  ⟨quiverA2, quiverA2, tensorCartan quiverA2 quiverA2 (by decide), by decide,
   Nat.le_refl 2, Nat.le_refl 2, ⟨rfl, fun _ _ => rfl⟩, ⟨isoD4ToA2A2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_370535.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L1 L2 e
    exact ⟨euler_rank_eq e, serre_coxeter_adjunction L1,
           euler_coxeter_conj e, euler_coxeter_trace_eq e⟩
  · intro L1 L2 h2
    exact ⟨tensorCartan L1 L2 h2, ⟨rfl, fun _ _ => rfl⟩,
           ⟨rfl, tensorCartan_coxeter L1 L2 h2, tensorCartan_coxeterTrace L1 L2 h2⟩⟩
  · exact prime_rank_derived_indecomposable
  · exact derived_decomposable_invariants
  · refine ⟨quiverA2, quiverA3, quiverD4,
            ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩,
            prime_rank_derived_indecomposable quiverA2 prime_2,
            prime_rank_derived_indecomposable quiverA3 prime_3,
            d4_derived_decomposable,
            by decide, by decide, by decide⟩
