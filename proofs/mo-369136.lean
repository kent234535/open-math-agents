import OMAStatements.S_mo_369136

namespace OMA.P_mo_369136

open OMA.S_mo_369136

/-! ### 1. Legendre identity and exact `p`-adic divisibility of `k!` -/

private theorem natFact_dvd_of_le {a b : ℕ} (h : a ≤ b) : natFact a ∣ natFact b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.dvd_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact Nat.dvd_refl _
    · have hle : a ≤ b := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (natFact b) (b + 1))

private theorem pow_mul_fact_dvd_fact (p q : ℕ) (hp : 1 ≤ p) :
    p ^ q * natFact q ∣ natFact (p * q) := by
  induction q with
  | zero =>
    simp [natFact]
  | succ q ih =>
    have hpos : 1 ≤ p * (q + 1) := by
      have : p * 1 ≤ p * (q + 1) := Nat.mul_le_mul_left p (by omega)
      omega
    have hsplit : p * (q + 1) = (p * (q + 1) - 1) + 1 := by omega
    have hle : p * q ≤ p * (q + 1) - 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hrec : natFact (p * (q + 1)) = p * (q + 1) * natFact (p * (q + 1) - 1) := by
      conv_lhs => rw [hsplit]; unfold natFact
      rw [← hsplit]
    have hstep : p * (q + 1) * natFact (p * q) ∣ natFact (p * (q + 1)) := by
      rw [hrec]
      exact Nat.mul_dvd_mul_left (p * (q + 1)) (natFact_dvd_of_le hle)
    have hcomb : p ^ (q + 1) * natFact (q + 1) = (p * (q + 1)) * (p ^ q * natFact q) := by
      change p ^ (q + 1) * ((q + 1) * natFact q) = (p * (q + 1)) * (p ^ q * natFact q)
      rw [Nat.pow_succ, Nat.mul_assoc (p ^ q) p ((q + 1) * natFact q),
        Nat.mul_left_comm (p ^ q) p,
        Nat.mul_left_comm (p ^ q) (q + 1), ← Nat.mul_assoc p (q + 1)]
    rw [hcomb]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_left (p * (q + 1)) ih) hstep

private theorem legendre_aux (p : ℕ) (hp : 2 ≤ p) :
    ∀ k : ℕ,
      (p - 1) * legVal p k + digitSum p k = k ∧
      p ^ legVal p k ∣ natFact k ∧
      (0 < k → 1 ≤ digitSum p k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · unfold legVal digitSum natFact
      simp
    · have hlt : k / p < k := Nat.div_lt_self hk (by omega)
      rcases ih (k / p) hlt with ⟨hleg, hdvd, hdig⟩
      have hlv : legVal p k = k / p + legVal p (k / p) := by
        conv_lhs => unfold legVal
        simp [hp, hk]
      have hds : digitSum p k = k % p + digitSum p (k / p) := by
        conv_lhs => unfold digitSum
        simp [hp, hk]
      refine ⟨?_, ?_, ?_⟩
      · rw [hlv, hds, Nat.mul_add]
        have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hsub : (p - 1) * (k / p) + k / p = p * (k / p) := by
          have : (p - 1 + 1) * (k / p) = p * (k / p) := by
            have hp1 : p - 1 + 1 = p := by omega
            rw [hp1]
          rw [Nat.add_mul, Nat.one_mul] at this
          exact this
        omega
      · rw [hlv, Nat.pow_add]
        have h1 : p ^ (k / p) * p ^ legVal p (k / p) ∣ p ^ (k / p) * natFact (k / p) :=
          Nat.mul_dvd_mul_left _ hdvd
        have h2 : p ^ (k / p) * natFact (k / p) ∣ natFact (p * (k / p)) :=
          pow_mul_fact_dvd_fact p (k / p) (by omega)
        have h3 : natFact (p * (k / p)) ∣ natFact k :=
          natFact_dvd_of_le (Nat.mul_div_le k p)
        exact Nat.dvd_trans h1 (Nat.dvd_trans h2 h3)
      · intro _
        rw [hds]
        rcases Nat.eq_zero_or_pos (k / p) with hq0 | hqpos
        · have hmod : k % p = k := by
            have := Nat.div_add_mod k p
            rw [hq0, Nat.mul_zero, Nat.zero_add] at this
            exact this
          omega
        · have := hdig hqpos
          omega

/-! ### 2. PD-nilpotence dichotomy for `Z/p^n <- Z/p^m` -/

private theorem pd_nilpotence_good (p n : ℕ)
    (hpn : (3 ≤ p ∧ 1 ≤ n) ∨ (p = 2 ∧ 2 ≤ n)) :
    (∀ k : ℕ, legVal p k ≤ n * k) ∧
    (∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m + legVal p k ≤ n * k) := by
  have hp2 : 2 ≤ p := by omega
  constructor
  · intro k
    have hleg := (legendre_aux p hp2 k).1
    rcases hpn with ⟨hp3, hn1⟩ | ⟨rfl, hn2⟩
    · have hle1 : legVal p k ≤ (p - 1) * legVal p k := Nat.le_mul_of_pos_left _ (by omega)
      have hle2 : k ≤ n * k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hle2 : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn2
      omega
  · intro m
    rcases hpn with ⟨hp3, hn1⟩ | ⟨rfl, hn2⟩
    · refine ⟨2 * m, fun k hk => ?_⟩
      have hleg := (legendre_aux p hp2 k).1
      have h2l : 2 * legVal p k ≤ (p - 1) * legVal p k := Nat.mul_le_mul_right _ (by omega)
      have hnk : k ≤ n * k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · refine ⟨m, fun k hk => ?_⟩
      have hleg := (legendre_aux 2 (by decide) k).1
      have hnk : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn2
      omega

private theorem le_two_pow (r : ℕ) : r ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

private theorem pd_non_nilpotence_p2 :
    (∀ r : ℕ, legVal 2 (2 ^ r) = 2 ^ r - 1) ∧
    ∀ m : ℕ, 2 ≤ m → ¬ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m + legVal 2 k ≤ 1 * k := by
  have hpow : ∀ r : ℕ, legVal 2 (2 ^ r) = 2 ^ r - 1 := by
    intro r
    induction r with
    | zero =>
      have h0 : legVal 2 0 = 0 := by
        unfold legVal
        simp
      conv_lhs => unfold legVal
      simp [h0]
    | succ r ih =>
      have hpos : 0 < 2 ^ (r + 1) := Nat.pos_of_ne_zero (by
        have := Nat.one_le_two_pow (n := r + 1); omega)
      have hdiv : 2 ^ (r + 1) / 2 = 2 ^ r := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel (2 ^ r) (by decide)
      conv_lhs => unfold legVal
      simp only [Nat.le_refl, hpos, and_self, ↓reduceIte, hdiv, ih]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega
  refine ⟨hpow, ?_⟩
  intro m hm ⟨K, hK⟩
  have hle : K ≤ 2 ^ K := le_two_pow K
  have hbound := hK (2 ^ K) hle
  rw [hpow K, Nat.one_mul] at hbound
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  omega

/-! ### 3. Linear-algebraic classification of Hodge filtration liftings -/

private theorem matMul_go_dvd {m k n : ℕ} (D : ℤ)
    (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m) (j : Fin n)
    (hterm : ∀ t : Fin k, D ∣ A i t * B t j) :
    ∀ s : ℕ, D ∣ matMul.go A B i j s := by
  intro s
  induction s with
  | zero =>
    unfold matMul.go
    exact Int.dvd_zero D
  | succ s ih =>
    unfold matMul.go
    split
    · next h => exact Int.dvd_add ih (hterm ⟨s, h⟩)
    · exact ih

private theorem matMul_inIdeal {m k n : ℕ} {d0 : ℤ}
    {A : Fin m → Fin k → ℤ} {B : Fin k → Fin n → ℤ}
    (hA : matInIdeal d0 A) (hB : matInIdeal d0 B) (i : Fin m) (j : Fin n) :
    d0 * d0 ∣ matMul A B i j := by
  unfold matMul
  exact matMul_go_dvd (d0 * d0) A B i j (fun t => Int.mul_dvd_mul (hA i t) (hB t j)) k

private theorem dvd_of_add_dvd {M a b : ℤ} (hb : M ∣ b) :
    M ∣ (a + b) ↔ M ∣ a := by
  constructor
  · intro hab
    have h := Int.dvd_sub hab hb
    have heq : a + b - b = a := by omega
    rwa [heq] at h
  · intro ha
    exact Int.dvd_add ha hb

private theorem blockLift_idempotent_iff (d c : ℕ) (M d0 : ℤ) (E : BlockLift d c)
    (hM : M ∣ d0 * d0) (hI : E.inIdeal d0) :
    E.isIdempotentMod M ↔
      matModEq M E.X (fun _ _ => 0) ∧ matModEq M E.Z (fun _ _ => 0) := by
  rcases hI with ⟨hX, hY, hA, hZ⟩
  have hXX : ∀ i j, M ∣ matMul E.X E.X i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hX hX i j)
  have hYA : ∀ i j, M ∣ matMul E.Y E.A i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hY hA i j)
  have hXY : ∀ i j, M ∣ matMul E.X E.Y i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hX hY i j)
  have hYZ : ∀ i j, M ∣ matMul E.Y E.Z i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hY hZ i j)
  have hAX : ∀ i j, M ∣ matMul E.A E.X i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hA hX i j)
  have hZA : ∀ i j, M ∣ matMul E.Z E.A i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hZ hA i j)
  have hAY : ∀ i j, M ∣ matMul E.A E.Y i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hA hY i j)
  have hZZ : ∀ i j, M ∣ matMul E.Z E.Z i j := fun i j => Int.dvd_trans hM (matMul_inIdeal hZ hZ i j)
  unfold BlockLift.isIdempotentMod matModEq
  constructor
  · rintro ⟨c1, _, _, c4⟩
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have h1 := c1 i j
      have heq : 2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j =
          (E.X i j - 0) + (matMul E.X E.X i j + matMul E.Y E.A i j) := by omega
      rw [heq] at h1
      exact (dvd_of_add_dvd (Int.dvd_add (hXX i j) (hYA i j))).mp h1
    · have h4 := c4 i j
      have heq : matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j =
          (-E.Z i j) + (matMul E.A E.Y i j + matMul E.Z E.Z i j) := by omega
      rw [heq] at h4
      have hneg := (dvd_of_add_dvd (Int.dvd_add (hAY i j) (hZZ i j))).mp h4
      have hpos : M ∣ E.Z i j := Int.dvd_neg.mp hneg
      have hz0 : E.Z i j - 0 = E.Z i j := by omega
      rwa [hz0]
  · rintro ⟨hX0, hZ0⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · have heq : 2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j =
          (E.X i j - 0) + (matMul E.X E.X i j + matMul E.Y E.A i j) := by omega
      rw [heq]
      exact Int.dvd_add (hX0 i j) (Int.dvd_add (hXX i j) (hYA i j))
    · have heq : E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j =
          matMul E.X E.Y i j + matMul E.Y E.Z i j := by omega
      rw [heq]
      exact Int.dvd_add (hXY i j) (hYZ i j)
    · have heq : E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j =
          matMul E.A E.X i j + matMul E.Z E.A i j := by omega
      rw [heq]
      exact Int.dvd_add (hAX i j) (hZA i j)
    · have heq : matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j =
          (matMul E.A E.Y i j + matMul E.Z E.Z i j) - (E.Z i j - 0) := by omega
      rw [heq]
      exact Int.dvd_sub (Int.dvd_add (hAY i j) (hZZ i j)) (hZ0 i j)

private theorem matMul_go_add_right {m k n : ℕ}
    (A : Fin m → Fin k → ℤ) (B1 B2 : Fin k → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    ∀ s : ℕ, matMul.go A (fun t j' => B1 t j' + B2 t j') i j s =
      matMul.go A B1 i j s + matMul.go A B2 i j s := by
  intro s
  induction s with
  | zero =>
    unfold matMul.go
    rfl
  | succ s ih =>
    unfold matMul.go
    split
    · next h =>
      rw [ih, Int.mul_add]
      omega
    · exact ih

private theorem matMul_go_sub_left {m k n : ℕ}
    (A1 A2 : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (i : Fin m) (j : Fin n) :
    ∀ s : ℕ, matMul.go (fun i' t => A1 i' t - A2 i' t) B i j s =
      matMul.go A1 B i j s - matMul.go A2 B i j s := by
  intro s
  induction s with
  | zero =>
    unfold matMul.go
    rfl
  | succ s ih =>
    unfold matMul.go
    split
    · next h =>
      rw [ih, Int.sub_mul]
      omega
    · exact ih

private theorem matMul_go_basis {m k : ℕ} (A : Fin m → Fin k → ℤ) (i : Fin m) (j : Fin k) :
    ∀ s : ℕ, matMul.go A (fun t (_ : Fin 1) => if t = j then 1 else 0) i ⟨0, by decide⟩ s =
      if j.1 < s then A i j else 0 := by
  intro s
  induction s with
  | zero =>
    unfold matMul.go
    simp
  | succ s ih =>
    unfold matMul.go
    split
    · next h =>
      rw [ih]
      rcases decEq (⟨s, h⟩ : Fin k) j with heq | heq
      · have hne : j.1 ≠ s := by
          intro hval
          exact heq (Fin.ext hval.symm)
        have hiff : j.1 < s + 1 ↔ j.1 < s := by omega
        simp [heq, hiff]
      · have hval : j.1 = s := by
          cases heq
          rfl
        have hlt1 : ¬(j.1 < s) := by omega
        have hlt2 : j.1 < s + 1 := by omega
        simp [heq, hlt1, hlt2]
    · next h =>
      rw [ih]
      have hlt : j.1 < s := by omega
      have hlt' : j.1 < s + 1 := by omega
      simp [hlt, hlt']

private theorem hodge_graph_classification (d c : ℕ) (M d0 : ℤ)
    (A B : Fin c → Fin d → ℤ) (Y : Fin d → Fin c → ℤ)
    (hM : M ∣ d0 * d0) (hA : matInIdeal d0 A) (hY : matInIdeal d0 Y) :
    (∀ (u : Fin d → ℤ) (v : Fin c → ℤ) (i : Fin c),
      M ∣ (matVec A u i - matVec A (fun j => u j + matVec Y v j) i)) ∧
    ((∀ (u : Fin d → ℤ) (i : Fin c), M ∣ (matVec A u i - matVec B u i)) ↔
      matModEq M A B) := by
  constructor
  · intro u v i
    let z0 : Fin 1 := ⟨0, by decide⟩
    change M ∣ matMul.go A (fun t (_ : Fin 1) => u t) i z0 d -
      matMul.go A (fun t (_ : Fin 1) => u t + matVec Y v t) i z0 d
    rw [matMul_go_add_right A (fun t (_ : Fin 1) => u t) (fun t (_ : Fin 1) => matVec Y v t) i z0 d]
    have hdiff : matMul.go A (fun t (_ : Fin 1) => u t) i z0 d -
        (matMul.go A (fun t (_ : Fin 1) => u t) i z0 d +
         matMul.go A (fun t (_ : Fin 1) => matVec Y v t) i z0 d) =
        -matMul.go A (fun t (_ : Fin 1) => matVec Y v t) i z0 d := by omega
    rw [hdiff]
    apply Int.dvd_neg.mpr
    have hYv : ∀ t : Fin d, d0 ∣ matVec Y v t := by
      intro t
      unfold matVec matMul
      exact matMul_go_dvd d0 Y (fun r (_ : Fin 1) => v r) t z0
        (fun r => Int.dvd_mul_of_dvd_left (hY t r)) c
    exact Int.dvd_trans hM (matMul_go_dvd (d0 * d0) A (fun t (_ : Fin 1) => matVec Y v t) i z0
      (fun t => Int.mul_dvd_mul (hA i t) (hYv t)) d)
  · constructor
    · intro h i j
      have hj := h (fun t => if t = j then 1 else 0) i
      unfold matVec matMul at hj
      rw [matMul_go_basis A i j d, matMul_go_basis B i j d] at hj
      simpa [j.2] using hj
    · intro hAB u i
      unfold matVec matMul
      rw [← matMul_go_sub_left A B (fun t (_ : Fin 1) => u t) i ⟨0, by decide⟩ d]
      exact matMul_go_dvd M (fun i' t => A i' t - B i' t) (fun t (_ : Fin 1) => u t) i ⟨0, by decide⟩
        (fun t => Int.dvd_mul_of_dvd_left (hAB i t)) d

private theorem etale_rigidity (c : ℕ) (A B : Fin c → Fin 0 → ℤ) : A = B := by
  funext i j
  exact Fin.elim0 j

private theorem mult_rigidity (d : ℕ) (A B : Fin 0 → Fin d → ℤ) : A = B := by
  funext i
  exact Fin.elim0 i

end OMA.P_mo_369136

theorem OMA.solution : type_of% @OMA.S_mo_369136.main :=
  ⟨fun p k hp => OMA.P_mo_369136.legendre_aux p hp k,
   OMA.P_mo_369136.pd_nilpotence_good,
   OMA.P_mo_369136.pd_non_nilpotence_p2,
   OMA.P_mo_369136.blockLift_idempotent_iff,
   OMA.P_mo_369136.hodge_graph_classification,
   OMA.P_mo_369136.etale_rigidity,
   OMA.P_mo_369136.mult_rigidity⟩
