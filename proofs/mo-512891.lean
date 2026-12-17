import OMAStatements.S_mo_512891

namespace OMA.S_mo_512891

-- ============================================================================
-- Section 1: Elementary Number Theory (Euclid's Lemma & Fermat's Little Theorem)
-- ============================================================================

private theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) :
    ∀ n, P n := by
  have hall : ∀ n, ∀ m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      by_cases hlt : m < n
      · exact ih m hlt
      · have heq : m = n := by omega
        subst heq
        exact h m ih
  intro n
  exact h n (hall n)

private theorem isPrime_gcd_eq_one {p a : Nat} (hp : IsPrimeNat p) (hnd : ¬ p ∣ a) :
    Nat.gcd a p = 1 := by
  have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  rcases hp.2 (Nat.gcd a p) hd with h1 | h2
  · exact h1
  · exfalso
    have hda : Nat.gcd a p ∣ a := Nat.gcd_dvd_left a p
    rw [h2] at hda
    exact hnd hda

private theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd : Nat.gcd p a = 1 := by
      rw [Nat.gcd_comm]
      exact isPrime_gcd_eq_one hp ha
    have h1 : p ∣ Nat.gcd (p * b) (a * b) :=
      Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right, hgcd, Nat.one_mul] at h1
    exact h1

private def myFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * myFact n

private def myChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => myChoose n k + myChoose n (k + 1)

private theorem myChoose_self (n : Nat) : myChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [myChoose, ih]
    have hgt : ∀ a b, a < b → myChoose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [myChoose, iha b (by omega), iha (b + 1) (by omega), Nat.add_zero]
    rw [hgt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

private theorem myChoose_mul_fact :
    ∀ (n k : Nat), k ≤ n → myChoose n k * (myFact k * myFact (n - k)) = myFact n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [myChoose, myFact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have heq : k = n := by omega
        subst heq
        simp only [myChoose_self, Nat.sub_self, myFact, Nat.one_mul, Nat.mul_one]
      · have hk_le : k ≤ n := by omega
        have hk1_le : k + 1 ≤ n := by omega
        have h1 := ih k hk_le
        have h2 := ih (k + 1) hk1_le
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2]
        simp only [myChoose, Nat.add_mul]
        have term1 : myChoose n k * (myFact (k + 1) * myFact (n - k)) = (k + 1) * myFact n := by
          simp only [myFact]
          have hre : myChoose n k * ((k + 1) * myFact k * myFact (n - k)) =
              (k + 1) * (myChoose n k * (myFact k * myFact (n - k))) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (myChoose n k) (k + 1)]
          rw [hre, h1]
        have term2 : myChoose n (k + 1) * (myFact (k + 1) * myFact (n - k)) =
            (n - k) * myFact n := by
          have hfact_sub : myFact (n - k) = (n - k) * myFact (n - (k + 1)) := by
            conv => lhs; rw [hsub1]
            simp only [myFact, ← hsub1]
          rw [hfact_sub]
          have hre : myChoose n (k + 1) * (myFact (k + 1) * ((n - k) * myFact (n - (k + 1)))) =
              (n - k) * (myChoose n (k + 1) * (myFact (k + 1) * myFact (n - (k + 1)))) := by
            rw [Nat.mul_left_comm (myFact (k + 1)) (n - k),
                Nat.mul_left_comm (myChoose n (k + 1)) (n - k)]
          rw [hre, h2]
        rw [term1, term2, ← Nat.add_mul]
        have hsum : k + 1 + (n - k) = n + 1 := by omega
        rw [hsum]
        rfl

private theorem isPrime_dvd_myFact_iff {p n : Nat} (hp : IsPrimeNat p) :
    p ∣ myFact n ↔ p ≤ n := by
  induction n with
  | zero =>
    constructor
    · intro h
      have h1 : p ≤ 1 := Nat.le_of_dvd (by omega) h
      have := hp.1
      omega
    · intro h
      have := hp.1
      omega
  | succ n ih =>
    simp only [myFact]
    constructor
    · intro h
      rcases isPrime_dvd_mul hp h with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos n) h1
      · exact Nat.le_succ_of_le (ih.mp h2)
    · intro h
      by_cases hle : p ≤ n
      · exact Nat.dvd_mul_left_of_dvd (ih.mpr hle) (n + 1)
      · have heq : p = n + 1 := by omega
        subst heq
        exact Nat.dvd_mul_right (n + 1) (myFact n)

private theorem isPrime_dvd_myChoose {p k : Nat} (hp : IsPrimeNat p) (hk1 : 1 ≤ k) (hk2 : k < p) :
    p ∣ myChoose p k := by
  have hmul := myChoose_mul_fact p k (Nat.le_of_lt hk2)
  have hdp : p ∣ myFact p := (isPrime_dvd_myFact_iff hp).mpr (Nat.le_refl p)
  rw [← hmul] at hdp
  rcases isPrime_dvd_mul hp hdp with h1 | h2
  · exact h1
  · exfalso
    rcases isPrime_dvd_mul hp h2 with h3 | h4
    · have := (isPrime_dvd_myFact_iff hp).mp h3
      omega
    · have := (isPrime_dvd_myFact_iff hp).mp h4
      omega

private def natSumList (L : List Nat) (f : Nat → Nat) : Nat :=
  L.foldl (fun acc k => acc + f k) 0

private theorem natSumList_foldl (L : List Nat) (f : Nat → Nat) (init : Nat) :
    L.foldl (fun acc k => acc + f k) init = init + natSumList L f := by
  unfold natSumList
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem natSumList_cons (x : Nat) (xs : List Nat) (f : Nat → Nat) :
    natSumList (x :: xs) f = f x + natSumList xs f := by
  unfold natSumList
  simp only [List.foldl_cons, Nat.zero_add]
  exact natSumList_foldl xs f (f x)

private theorem natSumList_append (L1 L2 : List Nat) (f : Nat → Nat) :
    natSumList (L1 ++ L2) f = natSumList L1 f + natSumList L2 f := by
  induction L1 with
  | nil => simp [natSumList]
  | cons x xs ih =>
    rw [List.cons_append, natSumList_cons, natSumList_cons, ih, Nat.add_assoc]

private theorem natSumList_mul_left (L : List Nat) (c : Nat) (f : Nat → Nat) :
    natSumList L (fun k => c * f k) = c * natSumList L f := by
  induction L with
  | nil => simp [natSumList]
  | cons x xs ih =>
    rw [natSumList_cons, natSumList_cons, ih, Nat.mul_add]

private theorem natSumList_add (L : List Nat) (f g : Nat → Nat) :
    natSumList L (fun k => f k + g k) = natSumList L f + natSumList L g := by
  induction L with
  | nil => simp [natSumList]
  | cons x xs ih =>
    rw [natSumList_cons, natSumList_cons, natSumList_cons, ih]
    omega

private theorem natSumList_map_succ (L : List Nat) (f : Nat → Nat) :
    natSumList (L.map (· + 1)) f = natSumList L (fun k => f (k + 1)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, natSumList_cons, natSumList_cons, ih]

private theorem range_succ_cons (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv => lhs; rw [List.range_succ, ih]
    conv => rhs; rw [List.range_succ, List.map_append]
    rfl

private theorem nat_pow_add_one_mod {p n : Nat} (hp : IsPrimeNat p) :
    (n + 1) ^ p % p = (n ^ p + 1) % p := by
  have hbin : ∀ m, (n + 1) ^ m = natSumList (List.range (m + 1)) (fun k => myChoose m k * n ^ k) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
      have hA : natSumList (List.range (m + 1)) (fun k => myChoose m k * n ^ k) * n =
          natSumList (List.range (m + 1)) (fun k => myChoose m k * n ^ (k + 1)) := by
        rw [Nat.mul_comm, ← natSumList_mul_left]
        congr 1
        funext k
        rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm n (n ^ k)]
      have hs1 : natSumList [m + 1] (fun k => myChoose (m + 1) k * n ^ k) = n ^ (m + 1) := by
        simp [natSumList, myChoose_self]
      have hs2 : natSumList [m] (fun k => myChoose m k * n ^ (k + 1)) = n ^ (m + 1) := by
        simp [natSumList, myChoose_self]
      have h0_1 : myChoose (m + 1) 0 * n ^ 0 = 1 := by simp [myChoose]
      have h0_2 : myChoose m 0 * n ^ 0 = 1 := by simp [myChoose]
      rw [hA]
      conv => rhs; rw [List.range_succ (n := m + 1), natSumList_append, hs1, range_succ_cons m, natSumList_cons, natSumList_map_succ, h0_1]
      have hmid : natSumList (List.range m) (fun k => myChoose (m + 1) (k + 1) * n ^ (k + 1)) =
          natSumList (List.range m) (fun k => myChoose m k * n ^ (k + 1)) +
          natSumList (List.range m) (fun k => myChoose m (k + 1) * n ^ (k + 1)) := by
        rw [← natSumList_add]
        congr 1
        funext k
        simp only [myChoose, Nat.add_mul]
      rw [hmid]
      have hL1 : natSumList (List.range (m + 1)) (fun k => myChoose m k * n ^ (k + 1)) =
          natSumList (List.range m) (fun k => myChoose m k * n ^ (k + 1)) + n ^ (m + 1) := by
        rw [List.range_succ (n := m), natSumList_append, hs2]
      have hL2 : natSumList (List.range (m + 1)) (fun k => myChoose m k * n ^ k) =
          1 + natSumList (List.range m) (fun k => myChoose m (k + 1) * n ^ (k + 1)) := by
        rw [range_succ_cons m, natSumList_cons, natSumList_map_succ, h0_2]
      rw [hL1, hL2]
      omega
  rw [hbin p]
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hsplit : List.range (p + 1) = (0 :: (List.range (p - 1)).map (· + 1)) ++ [p] := by
    rw [List.range_succ]
    congr 1
    conv => lhs; rw [hp1]
    exact range_succ_cons (p - 1)
  rw [hsplit, natSumList_append, natSumList_cons]
  have h0 : myChoose p 0 * n ^ 0 = 1 := by simp [myChoose]
  have hlast : natSumList [p] (fun k => myChoose p k * n ^ k) = n ^ p := by
    simp [natSumList, myChoose_self]
  rw [h0, hlast]
  have hmid_dvd : ∀ (L : List Nat), (∀ k ∈ L, 1 ≤ k ∧ k < p) →
      p ∣ natSumList L (fun k => myChoose p k * n ^ k) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons x xs ihL =>
      intro hmem
      rw [natSumList_cons]
      have hx := hmem x List.mem_cons_self
      have hd1 : p ∣ myChoose p x * n ^ x :=
        Nat.dvd_mul_right_of_dvd (isPrime_dvd_myChoose hp hx.1 hx.2) (n ^ x)
      have hd2 := ihL (fun k hk => hmem k (List.mem_cons_of_mem x hk))
      exact Nat.dvd_add hd1 hd2
  have hmem : ∀ k ∈ (List.range (p - 1)).map (· + 1), 1 ≤ k ∧ k < p := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨j, hj, rfl⟩
    have hjlt := List.mem_range.mp hj
    have := hp.1
    omega
  rcases hmid_dvd _ hmem with ⟨q, hq⟩
  have hrew : 1 + p * q + n ^ p = (n ^ p + 1) + p * q := by omega
  rw [hq, hrew, Nat.add_mul_mod_self_left]

private theorem fermat_nat {p : Nat} (hp : IsPrimeNat p) (n : Nat) :
    n ^ p % p = n % p := by
  induction n with
  | zero =>
    have hp0 : p ≠ 0 := by have := hp.1; omega
    rw [Nat.zero_pow (Nat.pos_of_ne_zero hp0)]
  | succ n ih =>
    rw [nat_pow_add_one_mod hp, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fermat_int_ofNat {p : Nat} (hp : IsPrimeNat p) (n : Nat) :
    (p : Int) ∣ ((n : Int) ^ p - (n : Int)) := by
  have hp2 : 2 ≤ p := hp.1
  have hf := fermat_nat hp n
  have hge : n ≤ n ^ p := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      calc k + 1 = (k + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (k + 1) ^ p := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
  have hsub : (n ^ p - n) % p = 0 := by
    have hdiv : n ^ p - n = p * (n ^ p / p - n / p) := by
      have h1 := Nat.div_add_mod (n ^ p) p
      have h2 := Nat.div_add_mod n p
      rw [Nat.mul_sub]
      omega
    rw [hdiv, Nat.mul_mod_right]
  rcases Nat.dvd_of_mod_eq_zero hsub with ⟨q, hq⟩
  refine ⟨(q : Int), ?_⟩
  have hcast : ((n : Int) ^ p - (n : Int)) = ((n ^ p - n : Nat) : Int) := by
    rw [Int.natCast_sub hge, Int.natCast_pow]
  rw [hcast, hq, Int.natCast_mul]

private theorem fermat_int {p : Nat} (hp : IsPrimeNat p) (a : Int) :
    (p : Int) ∣ (a ^ p - a) := by
  cases a with
  | ofNat n => exact fermat_int_ofNat hp n
  | negSucc m =>
    let n : Nat := m + 1
    have ha_eq : Int.negSucc m = -(n : Int) := rfl
    rw [ha_eq]
    by_cases hp_eq2 : p = 2
    · subst hp_eq2
      have h2 : (-(n : Int)) ^ 2 - (-(n : Int)) = ((n * (n + 1) : Nat) : Int) := by
        rw [Int.pow_succ, Int.pow_one]
        simp only [Int.neg_mul_neg, Int.sub_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        rw [Int.mul_add, Int.mul_one]
      rw [h2]
      have heven : 2 ∣ n * (n + 1) := by
        by_cases hmod : n % 2 = 0
        · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hmod) (n + 1)
        · have hmod1 : (n + 1) % 2 = 0 := by omega
          exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hmod1) n
      rcases heven with ⟨q, hq⟩
      exact ⟨(q : Int), by rw [hq, Int.natCast_mul]⟩
    · have hodd : p % 2 = 1 := by
        by_cases hmod : p % 2 = 0
        · exfalso
          have h2d : 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
          rcases hp.2 2 h2d with h1 | h2
          · omega
          · exact hp_eq2 h2.symm
        · omega
      have hpow_neg : ∀ (k : Nat), (-(n : Int)) ^ (2 * k + 1) = -((n : Int) ^ (2 * k + 1)) := by
        intro k
        induction k with
        | zero => simp [Int.pow_one]
        | succ k ihk =>
          have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
          rw [hstep]
          conv => lhs; rw [Int.pow_succ, Int.pow_succ, ihk]
          conv => rhs; rw [Int.pow_succ, Int.pow_succ]
          rw [Int.neg_mul_neg, Int.mul_neg]
      have hpk : p = 2 * (p / 2) + 1 := by omega
      rw [hpk, hpow_neg (p / 2), ← hpk]
      rcases fermat_int_ofNat hp n with ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      rw [Int.mul_neg]
      omega

-- ============================================================================
-- Section 2: Matrix Powers, Closed Walks, and Cyclic-Shift Orbit Peeling
-- ============================================================================

private def listSum (L : List Int) : Int :=
  L.foldl (· + ·) 0

private theorem listSum_nil : listSum [] = 0 := rfl

private theorem listSum_foldl (L : List Int) (init : Int) :
    L.foldl (· + ·) init = init + listSum L := by
  unfold listSum
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + x), ih x, Int.add_assoc]

private theorem listSum_cons (x : Int) (xs : List Int) :
    listSum (x :: xs) = x + listSum xs := by
  unfold listSum
  simp only [List.foldl_cons, Int.zero_add]
  exact listSum_foldl xs x

private theorem listSum_append (L1 L2 : List Int) :
    listSum (L1 ++ L2) = listSum L1 + listSum L2 := by
  induction L1 with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    rw [List.cons_append, listSum_cons, listSum_cons, ih, Int.add_assoc]

private theorem listSum_map_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    listSum (L.map (fun x => c * f x)) = c * listSum (L.map f) := by
  induction L with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, Int.mul_add]

private theorem listSum_map_add {α : Type} (L : List α) (f g : α → Int) :
    listSum (L.map (fun x => f x + g x)) = listSum (L.map f) + listSum (L.map g) := by
  induction L with
  | nil => simp [listSum_nil]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    omega

private theorem listSum_flatMap {α β : Type} (L : List α) (g : α → List β) (w : β → Int) :
    listSum ((L.flatMap g).map w) = listSum (L.map (fun x => listSum ((g x).map w))) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, listSum_append, listSum_cons, ih]

private theorem finSum_eq_listSum_finRange (n : Nat) (f : Fin n → Int) :
    finSum n f = listSum ((List.finRange n).map f) := by
  unfold finSum
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      finSum.go n f k hk =
        listSum ((List.range k).map (fun j => if h : j < n then f ⟨j, h⟩ else 0)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [finSum.go]
      rw [ih (Nat.le_of_succ_le hk), List.range_succ, List.map_append, listSum_append]
      simp only [List.map_cons, List.map_nil, listSum_cons, listSum_nil, Int.add_zero]
      rw [dif_pos (Nat.lt_of_succ_le hk)]
  rw [hgo n (Nat.le_refl n)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < n := by simp at h1; exact h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, hi, ↓reduceDIte]
    rfl

private theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  simp only [finSum_eq_listSum_finRange]
  have hswap : ∀ (L1 : List (Fin n)) (L2 : List (Fin m)),
      listSum (L1.map (fun i => listSum (L2.map (fun j => f i j)))) =
      listSum (L2.map (fun j => listSum (L1.map (fun i => f i j)))) := by
    intro L1 L2
    induction L1 with
    | nil =>
      simp only [List.map_nil, listSum_nil]
      induction L2 with
      | nil => rfl
      | cons y ys ih2 =>
        simp only [List.map_cons, listSum_cons, Int.zero_add]
        exact ih2
    | cons x xs ih1 =>
      simp only [List.map_cons, listSum_cons, ih1]
      rw [← listSum_map_add]
  exact hswap (List.finRange n) (List.finRange m)

private theorem matMul_id_left {d : Nat} (A : Fin d → Fin d → Int) :
    matMul (matId d) A = A := by
  funext i j
  unfold matMul
  rw [finSum_eq_listSum_finRange]
  have hsingle : ∀ (L : List (Fin d)), L.Nodup →
      listSum (L.map (fun k => matId d i k * A k j)) = if i ∈ L then A i j else 0 := by
    intro L hnd
    induction L with
    | nil => simp [listSum_nil]
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
      simp only [List.map_cons, listSum_cons, ih hndxs]
      by_cases hix : i = x
      · subst hix
        simp only [matId, ↓reduceIte, Int.one_mul, List.mem_cons, true_or, hxnot, Int.add_zero]
      · simp only [matId, hix, ↓reduceIte, Int.zero_mul, Int.zero_add, List.mem_cons, false_or]
  rw [hsingle (List.finRange d) (List.nodup_finRange d)]
  simp only [List.mem_finRange, ↓reduceIte]

private theorem matMul_assoc {d : Nat} (A B C : Fin d → Fin d → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : ∀ k, finSum d (fun r => A i r * B r k) * C k j =
      finSum d (fun r => A i r * (B r k * C k j)) := by
    intro k
    simp only [finSum_eq_listSum_finRange]
    rw [Int.mul_comm, ← listSum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [Int.mul_comm, Int.mul_assoc]
  have h2 : ∀ r, A i r * finSum d (fun k => B r k * C k j) =
      finSum d (fun k => A i r * (B r k * C k j)) := by
    intro r
    simp only [finSum_eq_listSum_finRange, ← listSum_map_mul_left]
  simp only [h1, h2]
  exact finSum_comm (fun k r => A i r * (B r k * C k j))

private theorem matPow_succ_left {d : Nat} (A : Fin d → Fin d → Int) (m : Nat) :
    matPow A (m + 1) = matMul A (matPow A m) := by
  induction m with
  | zero =>
    simp only [matPow, matMul_id_left]
    funext i j
    unfold matMul
    rw [finSum_eq_listSum_finRange]
    have hsingle : ∀ (L : List (Fin d)), L.Nodup →
        listSum (L.map (fun k => A i k * matId d k j)) = if j ∈ L then A i j else 0 := by
      intro L hnd
      induction L with
      | nil => simp [listSum_nil]
      | cons x xs ih =>
        rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
        simp only [List.map_cons, listSum_cons, ih hndxs]
        by_cases hxj : x = j
        · subst hxj
          simp only [matId, ↓reduceIte, Int.mul_one, List.mem_cons, true_or, hxnot, Int.add_zero]
        · have hjx : j ≠ x := fun h => hxj h.symm
          simp only [matId, hxj, ↓reduceIte, Int.mul_zero, Int.zero_add, List.mem_cons, hjx, false_or]
    rw [hsingle (List.finRange d) (List.nodup_finRange d)]
    simp only [List.mem_finRange, ↓reduceIte]
  | succ m ih =>
    change matMul (matPow A (m + 1)) A = matMul A (matMul (matPow A m) A)
    rw [ih, matMul_assoc]

private def allLists (d : Nat) : Nat → List (List (Fin d))
  | 0 => [[]]
  | m + 1 => (List.finRange d).flatMap (fun x => (allLists d m).map (fun l => x :: l))

private theorem allLists_mem_iff {d m : Nat} (l : List (Fin d)) :
    l ∈ allLists d m ↔ l.length = m := by
  induction m generalizing l with
  | zero =>
    simp only [allLists, List.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨x, l', hl', rfl⟩
      simp only [List.length_cons, (ih l').mp hl']
    · intro hlen
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨x, xs, (ih xs).mpr hlen, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {L : List α} (hL : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rcases List.nodup_cons.mp hL with ⟨hxnot, hndxs⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact hxnot (hf y x hyx ▸ hy)

private theorem allLists_nodup (d m : Nat) : (allLists d m).Nodup := by
  induction m with
  | zero => simp [allLists]
  | succ m ih =>
    simp only [allLists]
    have hflat : ∀ (L : List (Fin d)), L.Nodup →
        (L.flatMap (fun x => (allLists d m).map (fun l => x :: l))).Nodup := by
      intro L hnd
      induction L with
      | nil => simp
      | cons x xs ihL =>
        rcases List.nodup_cons.mp hnd with ⟨hxnot, hndxs⟩
        simp only [List.flatMap_cons]
        apply List.nodup_append.mpr
        refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih, ihL hndxs, ?_⟩
        intro a ha b hb hab
        subst hab
        rcases List.mem_map.mp ha with ⟨l1, _, rfl⟩
        rcases List.mem_flatMap.mp hb with ⟨y, hy, hby⟩
        rcases List.mem_map.mp hby with ⟨l2, _, heq⟩
        have hxy : y = x := (List.cons.inj heq).1
        subst hxy
        exact hxnot hy
    exact hflat (List.finRange d) (List.nodup_finRange d)

private def pathProd {d : Nat} (A : Fin d → Fin d → Int) (i : Fin d) :
    List (Fin d) → Fin d → Int
  | [], j => A i j
  | x :: xs, j => A i x * pathProd A x xs j

private def cycleProd {d : Nat} (A : Fin d → Fin d → Int) : List (Fin d) → Int
  | [] => 1
  | x :: xs => pathProd A x xs x

private theorem matPow_eq_pathSum {d : Nat} (A : Fin d → Fin d → Int) (m : Nat) (i j : Fin d) :
    matPow A (m + 1) i j = listSum ((allLists d m).map (fun l => pathProd A i l j)) := by
  induction m generalizing i with
  | zero =>
    rw [matPow_succ_left]
    change matMul A (matId d) i j = listSum [A i j]
    have h1 : matMul A (matId d) i j = A i j := by
      have h := congrFun (congrFun (matPow_succ_left A 0) i) j
      simp only [matPow, matMul_id_left] at h
      exact h.symm
    rw [h1, listSum_cons, listSum_nil, Int.add_zero]
  | succ m ih =>
    rw [matPow_succ_left]
    unfold matMul
    rw [finSum_eq_listSum_finRange]
    simp only [allLists, listSum_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [ih k, ← listSum_map_mul_left]
    rfl

private theorem matTrace_pow_eq_cycleSum {d : Nat} (A : Fin d → Fin d → Int) (m : Nat) :
    matTrace (matPow A (m + 1)) = listSum ((allLists d (m + 1)).map (cycleProd A)) := by
  unfold matTrace
  rw [finSum_eq_listSum_finRange]
  simp only [allLists, listSum_flatMap, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact matPow_eq_pathSum A m i i

private theorem pathProd_append {d : Nat} (A : Fin d → Fin d → Int)
    (i : Fin d) (l1 : List (Fin d)) (k : Fin d) (l2 : List (Fin d)) (j : Fin d) :
    pathProd A i (l1 ++ k :: l2) j = pathProd A i l1 k * pathProd A k l2 j := by
  induction l1 generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pathProd, ih x, Int.mul_assoc]

private def rot1 {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

private def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterN f k x)

private theorem iterN_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterN f (k + 1) x = iterN f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f (iterN f (k + 1) x) = f (iterN f k (f x))
    rw [ih]

private theorem iterN_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterN f (a + b) x = iterN f a (iterN f b x) := by
  induction a with
  | zero => simp [iterN]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, iterN, iterN, ih]

private theorem rot1_length {α : Type} (l : List α) : (rot1 l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs => simp [rot1]

private theorem iterN_rot1_eq_drop_append_take {α : Type} (l : List α) (k : Nat) (hk : k ≤ l.length) :
    iterN rot1 k l = l.drop k ++ l.take k := by
  induction k with
  | zero => simp [iterN]
  | succ k ih =>
    rw [iterN, ih (Nat.le_of_succ_le hk)]
    have hlt : k < l.length := hk
    have hdrop : l.drop k = l[k]'hlt :: l.drop (k + 1) := List.drop_eq_getElem_cons hlt
    have htake : l.take (k + 1) = l.take k ++ [l[k]'hlt] := List.take_succ_eq_append_getElem hlt
    rw [hdrop, List.cons_append, rot1, htake, List.append_assoc]

private theorem iterN_rot1_self_length {α : Type} (l : List α) : iterN rot1 l.length l = l := by
  rw [iterN_rot1_eq_drop_append_take l l.length (Nat.le_refl _)]
  simp

private theorem iterN_mul {α : Type} (f : α → α) (l : α) (r : Nat) (h : iterN f r l = l) (m : Nat) :
    iterN f (m * r) l = l := by
  induction m with
  | zero => simp [iterN]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, iterN_add, ih, h]

private theorem iterN_gcd {α : Type} (f : α → α) (l : α) :
    ∀ a b, iterN f a l = l → iterN f b l = l → iterN f (Nat.gcd a b) l = l := by
  intro a
  refine nat_strong_ind (P := fun a => ∀ b, iterN f a l = l → iterN f b l = l → iterN f (Nat.gcd a b) l = l) ?_ a
  intro a ih b ha hb
  cases a with
  | zero => simpa using hb
  | succ a' =>
    have hpos : 0 < a' + 1 := Nat.succ_pos a'
    rw [Nat.gcd_rec]
    have hmod : iterN f (b % (a' + 1)) l = l := by
      have hdiv : (b / (a' + 1)) * (a' + 1) + b % (a' + 1) = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (a' + 1)
      have h1 : iterN f ((b / (a' + 1)) * (a' + 1)) (iterN f (b % (a' + 1)) l) = l := by
        rw [← iterN_add, hdiv, hb]
      have h2 : iterN f ((b / (a' + 1)) * (a' + 1)) (iterN f (b % (a' + 1)) l) =
          iterN f (b % (a' + 1)) (iterN f ((b / (a' + 1)) * (a' + 1)) l) := by
        rw [← iterN_add, ← iterN_add, Nat.add_comm]
      rw [h2, iterN_mul f l (a' + 1) ha (b / (a' + 1))] at h1
      exact h1
    exact ih (b % (a' + 1)) (Nat.mod_lt b hpos) (a' + 1) hmod ha

private theorem rot1_eq_self_imp_replicate {α : Type} (l : List α) (x : α)
    (hne : l = x :: l.tail) (hrot : rot1 l = l) :
    l = List.replicate l.length x := by
  have hall : ∀ (i : Nat) (hi : i < l.length), l[i]'hi = x := by
    intro i hi
    induction i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons y ys =>
        simp only [List.tail_cons, List.cons.injEq] at hne
        exact hne.1
    | succ i ih =>
      have h1 : i < l.length := by omega
      have hget : (rot1 l)[i]'(by rw [rot1_length]; exact h1) = l[i + 1]'hi := by
        cases l with
        | nil => simp at hi
        | cons y ys =>
          simp only [rot1]
          have hlt : i < ys.length := by simp at hi; omega
          rw [List.getElem_append_left hlt]
          rfl
      have hget2 : (rot1 l)[i]'(by rw [rot1_length]; exact h1) = l[i]'h1 := by
        congr 1
      rw [← hget, hget2]
      exact ih h1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_replicate]
    exact hall i h1

private theorem cycleProd_rot1 {d : Nat} (A : Fin d → Fin d → Int) (l : List (Fin d)) :
    cycleProd A (rot1 l) = cycleProd A l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [rot1, List.cons_append, cycleProd, pathProd]
      rw [pathProd_append A y ys x [] y]
      simp only [pathProd]
      rw [Int.mul_comm]

private theorem cycleProd_replicate {d : Nat} (A : Fin d → Fin d → Int) (i : Fin d) (m : Nat) :
    cycleProd A (List.replicate (m + 1) i) = (A i i) ^ (m + 1) := by
  induction m with
  | zero =>
    simp [List.replicate, cycleProd, pathProd, Int.pow_one]
  | succ m ih =>
    change A i i * cycleProd A (List.replicate (m + 1) i) = (A i i) ^ (m + 1 + 1)
    rw [ih]
    conv => rhs; rw [Int.pow_succ]
    rw [Int.mul_comm]

private def isConstList {d : Nat} : List (Fin d) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y == x)

private theorem isConstList_true_iff {d : Nat} (l : List (Fin d)) :
    isConstList l = true ↔ (l = [] ∨ ∃ x, l = List.replicate l.length x) := by
  cases l with
  | nil => simp [isConstList]
  | cons x xs =>
    simp only [isConstList, List.all_eq_true, beq_iff_eq, List.cons_ne_nil, false_or]
    constructor
    · intro hall
      refine ⟨x, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        rw [List.getElem_replicate]
        cases i with
        | zero => rfl
        | succ j =>
          have hj : j < xs.length := by simp at h1; omega
          exact hall (xs[j]'hj) (List.getElem_mem hj)
    · rintro ⟨y, heq⟩
      have hxy : x = y := by
        have h0 := congrArg (fun ll => ll[0]?) heq
        simp only [List.getElem?_cons_zero, List.length_cons, List.replicate] at h0
        exact Option.some.inj h0
      subst hxy
      intro z hz
      have hmem : z ∈ List.replicate (x :: xs).length x := by
        rw [← heq]
        exact List.mem_cons_of_mem x hz
      exact (List.mem_replicate.mp hmem).2

private theorem rot1_preserves_nonconst {d : Nat} (l : List (Fin d))
    (hnc : isConstList l = false) : isConstList (rot1 l) = false := by
  cases ht : isConstList (rot1 l) with
  | false => rfl
  | true =>
    exfalso
    rcases (isConstList_true_iff (rot1 l)).mp ht with hnil | ⟨x, hrep⟩
    · cases l with
      | nil => simp [isConstList] at hnc
      | cons y ys => simp [rot1] at hnil
    · have hlen := rot1_length l
      have hself : l = List.replicate l.length x := by
        have hrot_back : iterN rot1 (l.length - 1) (rot1 l) = l := by
          cases l with
          | nil => simp [isConstList] at hnc
          | cons y ys =>
            have h1 : iterN rot1 ys.length (rot1 (y :: ys)) = iterN rot1 (ys.length + 1) (y :: ys) :=
              (iterN_succ_right rot1 ys.length (y :: ys)).symm
            change iterN rot1 ys.length (rot1 (y :: ys)) = y :: ys
            rw [h1]
            exact iterN_rot1_self_length (y :: ys)
        have hrep_rot : ∀ k n, iterN rot1 k (List.replicate n x) = List.replicate n x := by
          intro k n
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [iterN, ihk]
            cases n with
            | zero => rfl
            | succ n =>
              simp only [List.replicate, rot1]
              apply List.ext_getElem
              · simp
              · intro i h1 h2
                change (List.replicate n x ++ [x])[i] = (List.replicate (n + 1) x)[i]
                rw [List.getElem_replicate]
                by_cases hlt : i < n
                · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate]
                · rw [List.getElem_append_right (by simp; omega)]
                  simp
        conv => lhs; rw [← hrot_back, hrep, hrep_rot, hlen]
      have ht2 : isConstList l = true := (isConstList_true_iff l).mpr (Or.inr ⟨x, hself⟩)
      rw [ht2] at hnc
      cases hnc

private theorem nonconst_orbit_nodup {d p : Nat} (hp : IsPrimeNat p)
    (l : List (Fin d)) (hlen : l.length = p) (hnc : isConstList l = false) :
    ((List.range p).map (fun k => iterN rot1 k l)).Nodup := by
  have hp2 : 2 ≤ p := hp.1
  have hinj : ∀ a b, a < p → b < p → iterN rot1 a l = iterN rot1 b l → a = b := by
    intro a b ha hb heq
    have hdiff_fix : ∀ u v, u < v → v < p → iterN rot1 u l = iterN rot1 v l → False := by
      intro u v huv hvp hfeq
      have hshift : iterN rot1 (v - u) l = l := by
        have h1 : iterN rot1 (p - u) (iterN rot1 u l) = l := by
          rw [← iterN_add, Nat.sub_add_cancel (by omega), ← hlen, iterN_rot1_self_length]
        have h2 : iterN rot1 (p - u) (iterN rot1 v l) = iterN rot1 (v - u) l := by
          rw [← iterN_add]
          have hadd : p - u + v = (v - u) + p := by omega
          rw [hadd, iterN_add, ← hlen, iterN_rot1_self_length]
        rw [← h2, ← hfeq, h1]
      have hfix_p : iterN rot1 p l = l := by rw [← hlen]; exact iterN_rot1_self_length l
      have hgcd1 : Nat.gcd (v - u) p = 1 := by
        apply isPrime_gcd_eq_one hp
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hrot1 : rot1 l = l := by
        have h := iterN_gcd rot1 l (v - u) p hshift hfix_p
        rw [hgcd1] at h
        exact h
      cases l with
      | nil => simp at hlen; omega
      | cons x xs =>
        have hrep := rot1_eq_self_imp_replicate (x :: xs) x rfl hrot1
        have ht : isConstList (x :: xs) = true := (isConstList_true_iff (x :: xs)).mpr (Or.inr ⟨x, hrep⟩)
        rw [ht] at hnc
        cases hnc
    by_cases hab : a = b
    · exact hab
    · exfalso
      by_cases hlt : a < b
      · exact hdiff_fix a b hlt hb heq
      · exact hdiff_fix b a (by omega) ha heq.symm
  have hnd : (List.range p).Nodup := List.nodup_range
  have hmap_nd : ∀ (L : List Nat), L.Nodup → (∀ k ∈ L, k < p) →
      (L.map (fun k => iterN rot1 k l)).Nodup := by
    intro L hL hlt
    induction L with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hL with ⟨hxnot, hndxs⟩
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hndxs (fun k hk => hlt k (List.mem_cons_of_mem x hk))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
      have heq := hinj y x (hlt y (List.mem_cons_of_mem x hy)) (hlt x List.mem_cons_self) hyx
      subst heq
      exact hxnot hy
  exact hmap_nd (List.range p) hnd (fun k hk => List.mem_range.mp hk)

private theorem orbit_peel_dvd {α : Type} [DecidableEq α] (p : Nat) (hp_pos : 0 < p)
    (f : α → α) (w : α → Int) (hw : ∀ x, w (f x) = w x) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → L.Nodup →
      (∀ x ∈ L, f x ∈ L) →
      (∀ x ∈ L, ((List.range p).map (fun k => iterN f k x)).Nodup) →
      (∀ x ∈ L, iterN f p x = x) →
      (p : Int) ∣ listSum (L.map w) := by
  intro n
  induction n with
  | zero =>
    intro L hlen _ _ _ _
    cases L with
    | nil => exact ⟨0, by simp [listSum_nil]⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hnd hclosed horb_nd hper
    cases L with
    | nil => exact ⟨0, by simp [listSum_nil]⟩
    | cons x xs =>
      let orb : List α := (List.range p).map (fun k => iterN f k x)
      let L' : List α := (x :: xs).filter (fun y => !orb.contains y)
      have hx_mem : x ∈ x :: xs := List.mem_cons_self
      have horb_sub : ∀ y ∈ orb, y ∈ x :: xs := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
        have hiter : ∀ m, iterN f m x ∈ x :: xs := by
          intro m
          induction m with
          | zero => exact hx_mem
          | succ m ihm =>
            rw [iterN]
            exact hclosed _ ihm
        exact hiter k
      have hwf : ∀ m, w (iterN f m x) = w x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [iterN, hw, ihm]
      have horb_sum : listSum (orb.map w) = (p : Int) * w x := by
        have hconst : ∀ m, listSum (((List.range m).map (fun k => iterN f k x)).map w) = (m : Int) * w x := by
          intro m
          induction m with
          | zero => simp [listSum_nil]
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.map_append, listSum_append, ihm]
            simp only [List.map_cons, List.map_nil, listSum_cons, listSum_nil, Int.add_zero, hwf]
            rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        exact hconst p
      have hsplit : ∀ (M : List α) (O : List α), M.Nodup → O.Nodup → (∀ y ∈ O, y ∈ M) →
          listSum (M.map w) = listSum ((M.filter (fun y => !O.contains y)).map w) + listSum (O.map w) := by
        intro M O hM hO hsub
        have hpart : ∀ (A : List α) (B : List α),
            listSum (A.map w) =
            listSum ((A.filter (fun y => !B.contains y)).map w) +
            listSum ((A.filter (fun y => B.contains y)).map w) := by
          intro A B
          induction A with
          | nil => simp [listSum_nil]
          | cons a as ihA =>
            simp only [List.map_cons, listSum_cons, List.filter_cons]
            cases hc : B.contains a with
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum_cons]
              rw [ihA]
              omega
            | false =>
              simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum_cons]
              rw [ihA]
              omega
        rw [hpart M O]
        congr 1
        have hperm : (M.filter (fun y => O.contains y)).Perm O := by
          apply (List.perm_ext_iff_of_nodup (hM.filter _) hO).mpr
          intro y
          simp only [List.mem_filter, List.contains_iff_mem]
          exact ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩
        have hsum_perm : ∀ {A B : List α}, A.Perm B → listSum (A.map w) = listSum (B.map w) := by
          intro A B hp_ab
          induction hp_ab with
          | nil => rfl
          | cons a _ ihp => simp only [List.map_cons, listSum_cons, ihp]
          | swap a b _ => simp only [List.map_cons, listSum_cons]; omega
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        exact hsum_perm hperm
      have hL'_eq : listSum ((x :: xs).map w) = listSum (L'.map w) + (p : Int) * w x := by
        rw [← horb_sum]
        exact hsplit (x :: xs) orb hnd (horb_nd x hx_mem) horb_sub
      have hL'_len : L'.length ≤ n := by
        have hxin : x ∈ orb :=
          List.mem_map.mpr ⟨0, List.mem_range.mpr hp_pos, rfl⟩
        have hct : orb.contains x = true := List.contains_iff_mem.mpr hxin
        have hlen_lt : L'.length < (x :: xs).length := by
          simp only [L', List.filter_cons, hct, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have := List.length_filter_le (fun y => !orb.contains y) xs
          omega
        omega
      have horb_closed : ∀ y ∈ orb, f y ∈ orb := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨k, hk, rfl⟩
        have hklt := List.mem_range.mp hk
        change iterN f (k + 1) x ∈ orb
        by_cases hlast : k + 1 < p
        · exact List.mem_map.mpr ⟨k + 1, List.mem_range.mpr hlast, rfl⟩
        · have heq : k + 1 = p := by omega
          rw [heq, hper x hx_mem]
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr hp_pos, rfl⟩
      have hL'_closed : ∀ y ∈ L', f y ∈ L' := by
        intro y hy
        have hyM := (List.mem_filter.mp hy).1
        have hyO := (List.mem_filter.mp hy).2
        refine List.mem_filter.mpr ⟨hclosed y hyM, ?_⟩
        cases hc : orb.contains (f y) with
        | false => rfl
        | true =>
          exfalso
          have hfy_in : f y ∈ orb := List.contains_iff_mem.mp hc
          have hiter_in : ∀ m, iterN f m (f y) ∈ orb := by
            intro m
            induction m with
            | zero => exact hfy_in
            | succ m ihm =>
              rw [iterN]
              exact horb_closed _ ihm
          have hy_in : y ∈ orb := by
            have h1 : iterN f (p - 1) (f y) = y := by
              rw [← iterN_succ_right, Nat.sub_add_cancel hp_pos]
              exact hper y hyM
            rw [← h1]
            exact hiter_in (p - 1)
          simp at hyO
          exact hyO hy_in
      have hL'_dvd : (p : Int) ∣ listSum (L'.map w) :=
        ih L' hL'_len (hnd.filter _) hL'_closed
          (fun y hy => horb_nd y (List.mem_filter.mp hy).1)
          (fun y hy => hper y (List.mem_filter.mp hy).1)
      rcases hL'_dvd with ⟨q, hq⟩
      refine ⟨q + w x, ?_⟩
      rw [hL'_eq, hq, Int.mul_add]

private theorem frobenius_trace_congr (d p : Nat) (A : Fin d → Fin d → Int) (hp : IsPrimeNat p) :
    (p : Int) ∣ (matTrace (matPow A p) - matTrace A) := by
  have hp2 : 2 ≤ p := hp.1
  have hp_eq : p = (p - 1) + 1 := by omega
  have htr : matTrace (matPow A p) = listSum ((allLists d p).map (cycleProd A)) := by
    conv => lhs; rw [hp_eq]
    rw [matTrace_pow_eq_cycleSum A (p - 1), ← hp_eq]
  rw [htr]
  have hsplit : ∀ (M : List (List (Fin d))),
      listSum (M.map (cycleProd A)) =
      listSum ((M.filter isConstList).map (cycleProd A)) +
      listSum ((M.filter (fun l => !isConstList l)).map (cycleProd A)) := by
    intro M
    induction M with
    | nil => simp [listSum_nil]
    | cons a as ih =>
      simp only [List.map_cons, listSum_cons, List.filter_cons]
      cases hc : isConstList a with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum_cons]
        rw [ih]; omega
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum_cons]
        rw [ih]; omega
  rw [hsplit (allLists d p)]
  have hconst_perm : ((allLists d p).filter isConstList).Perm
      ((List.finRange d).map (fun i => List.replicate p i)) := by
    apply (List.perm_ext_iff_of_nodup ((allLists_nodup d p).filter _)
      (nodup_map_inj (fun i j h => by
        have h0 := congrArg (fun ll => ll[0]?) h
        rw [hp_eq] at h0
        simp only [List.replicate, List.getElem?_cons_zero] at h0
        exact Option.some.inj h0) (List.nodup_finRange d))).mpr
    intro l
    simp only [List.mem_filter, allLists_mem_iff, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hlen, hct⟩
      rcases (isConstList_true_iff l).mp hct with rfl | ⟨x, hrep⟩
      · simp at hlen; omega
      · exact ⟨x, by rw [← hlen]; exact hrep.symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨List.length_replicate, ?_⟩
      exact (isConstList_true_iff _).mpr (Or.inr ⟨x, by simp⟩)
  have hsum_perm : ∀ {L1 L2 : List (List (Fin d))}, L1.Perm L2 →
      listSum (L1.map (cycleProd A)) = listSum (L2.map (cycleProd A)) := by
    intro L1 L2 hp_ab
    induction hp_ab with
    | nil => rfl
    | cons a _ ihp => simp only [List.map_cons, listSum_cons, ihp]
    | swap a b _ => simp only [List.map_cons, listSum_cons]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hconst_sum : listSum (((allLists d p).filter isConstList).map (cycleProd A)) =
      listSum ((List.finRange d).map (fun i => (A i i) ^ p)) := by
    rw [hsum_perm hconst_perm, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    conv => lhs; rw [hp_eq]
    rw [cycleProd_replicate A i (p - 1), ← hp_eq]
  have hconst_dvd : (p : Int) ∣
      (listSum (((allLists d p).filter isConstList).map (cycleProd A)) - matTrace A) := by
    rw [hconst_sum]
    unfold matTrace
    rw [finSum_eq_listSum_finRange]
    have hdiff : ∀ (L : List (Fin d)),
        (p : Int) ∣ (listSum (L.map (fun i => (A i i) ^ p)) - listSum (L.map (fun i => A i i))) := by
      intro L
      induction L with
      | nil => exact ⟨0, by simp [listSum_nil]⟩
      | cons i is ih =>
        simp only [List.map_cons, listSum_cons]
        rcases fermat_int hp (A i i) with ⟨q1, hq1⟩
        rcases ih with ⟨q2, hq2⟩
        refine ⟨q1 + q2, ?_⟩
        rw [Int.mul_add]
        omega
    exact hdiff (List.finRange d)
  let NC := (allLists d p).filter (fun l => !isConstList l)
  have hnc_dvd : (p : Int) ∣ listSum (NC.map (cycleProd A)) := by
    apply orbit_peel_dvd p (by omega) rot1 (cycleProd A) (cycleProd_rot1 A) NC.length NC (Nat.le_refl _)
    · exact (allLists_nodup d p).filter _
    · intro l hl
      have h1 := List.mem_filter.mp hl
      have hlen : l.length = p := (allLists_mem_iff l).mp h1.1
      have hnc : isConstList l = false := by
        cases hc : isConstList l with
        | false => rfl
        | true => simp [hc] at h1
      refine List.mem_filter.mpr ⟨(allLists_mem_iff (rot1 l)).mpr (by rw [rot1_length, hlen]), ?_⟩
      simp [rot1_preserves_nonconst l hnc]
    · intro l hl
      have h1 := List.mem_filter.mp hl
      have hlen : l.length = p := (allLists_mem_iff l).mp h1.1
      have hnc : isConstList l = false := by
        cases hc : isConstList l with
        | false => rfl
        | true => simp [hc] at h1
      exact nonconst_orbit_nodup hp l hlen hnc
    · intro l hl
      have hlen : l.length = p := (allLists_mem_iff l).mp (List.mem_filter.mp hl).1
      rw [← hlen]
      exact iterN_rot1_self_length l
  rcases hconst_dvd with ⟨q1, hq1⟩
  rcases hnc_dvd with ⟨q2, hq2⟩
  dsimp only [NC] at hq2
  refine ⟨q1 + q2, ?_⟩
  rw [Int.mul_add]
  omega

-- ============================================================================
-- Section 3: Non-Archimedean Newton Polygon Theorem for Elementary Symmetric Polynomials
-- ============================================================================

private theorem valLe_refl (a : Option Nat) : valLe a a := by
  cases a with
  | none => trivial
  | some n => exact Nat.le_refl n

private theorem valLe_antisymm {a b : Option Nat} (h1 : valLe a b) (h2 : valLe b a) :
    a = b := by
  cases a <;> cases b <;> simp only [valLe] at h1 h2
  · rfl
  · exact congrArg some (Nat.le_antisymm h1 h2)

private theorem valLe_of_valLt {a b : Option Nat} (h : valLt a b) : valLe a b := by
  cases a <;> cases b <;> simp only [valLt, valLe] at h ⊢
  exact Nat.le_of_lt h

private theorem valLt_of_valLt_valLe {a b c : Option Nat} (h1 : valLt a b) (h2 : valLe b c) :
    valLt a c := by
  cases a <;> cases b <;> cases c <;> simp only [valLt, valLe] at h1 h2 ⊢
  exact Nat.lt_of_lt_of_le h1 h2

private theorem valAdd_le_valAdd {a b c d : Option Nat} (h1 : valLe a c) (h2 : valLe b d) :
    valLe (valAdd a b) (valAdd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [valLe, valAdd] at h1 h2 ⊢
  exact Nat.add_le_add h1 h2

private theorem valAdd_comm (a b : Option Nat) : valAdd a b = valAdd b a := by
  cases a <;> cases b <;> simp [valAdd, Nat.add_comm]

private theorem valAdd_lt_right {a b c : Option Nat} (ha : a ≠ none) (h : valLt b c) :
    valLt (valAdd a b) (valAdd a c) := by
  cases a with
  | none => exact absurd rfl ha
  | some x =>
    cases b <;> cases c <;> simp only [valLt, valAdd] at h ⊢
    exact Nat.add_lt_add_left h x

private theorem valFinSum_succ (n : Nat) (f : Fin (n + 1) → Option Nat) :
    valFinSum (n + 1) f = valAdd (valFinSum n (fun i => f i.castSucc)) (f (Fin.last n)) := by
  unfold valFinSum
  simp only [valFinSum.go]
  congr 1
  have hgo : ∀ (k : Nat) (hk : k ≤ n),
      valFinSum.go (n + 1) f k (Nat.le_succ_of_le hk) =
      valFinSum.go n (fun i => f i.castSucc) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [valFinSum.go]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  exact hgo n (Nat.le_refl n)

private theorem valFinSum_congr (n : Nat) (f g : Fin n → Option Nat) (h : ∀ i, f i = g i) :
    valFinSum n f = valFinSum n g := by
  have heq : f = g := funext h
  rw [heq]

private theorem valFinSum_ne_none (n : Nat) (f : Fin n → Option Nat)
    (h : ∀ i, f i ≠ none) : valFinSum n f ≠ none := by
  induction n with
  | zero => intro hc; cases hc
  | succ n ih =>
    rw [valFinSum_succ]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    cases hv1 : valFinSum n (fun i => f i.castSucc) with
    | none => exact absurd hv1 h1
    | some a =>
      cases hv2 : f (Fin.last n) with
      | none => exact absurd hv2 h2
      | some b => intro hc; cases hc

private theorem ultrametric_eq_of_lt (R : ValuedCommRing) {a b : R.Carrier}
    (hlt : valLt (R.val a) (R.val b)) : R.val (R.add a b) = R.val a := by
  have hge : valLe (R.val a) (R.val (R.add a b)) :=
    R.val_add_ge a b (R.val a) (valLe_refl _) (valLe_of_valLt hlt)
  have hle : valLe (R.val (R.add a b)) (R.val a) := by
    have hcmp_or : valLe (R.val (R.add a b)) (R.val b) ∨ valLe (R.val b) (R.val (R.add a b)) := by
      cases R.val (R.add a b) with
      | none => exact Or.inr trivial
      | some x =>
        cases R.val b with
        | none => exact Or.inl trivial
        | some y =>
          by_cases hxy : x ≤ y
          · exact Or.inl hxy
          · exact Or.inr (by dsimp only [valLe]; omega)
    rcases hcmp_or with hcmp | hba
    · have ha_eq : a = R.add (R.add a b) (R.neg b) := by
        rw [R.add_assoc, R.add_neg, R.add_comm, R.zero_add]
      have hnb : valLe (R.val (R.add a b)) (R.val (R.neg b)) := by
        rw [R.val_neg]; exact hcmp
      have hres := R.val_add_ge (R.add a b) (R.neg b) (R.val (R.add a b)) (valLe_refl _) hnb
      rw [← ha_eq] at hres
      exact hres
    · exfalso
      have ha_eq : a = R.add (R.add a b) (R.neg b) := by
        rw [R.add_assoc, R.add_neg, R.add_comm, R.zero_add]
      have hnb : valLe (R.val b) (R.val (R.neg b)) := by
        rw [R.val_neg]; exact valLe_refl _
      have hres := R.val_add_ge (R.add a b) (R.neg b) (R.val b) hba hnb
      rw [← ha_eq] at hres
      cases h1 : R.val a with
      | none => rw [h1] at hlt; cases h2 : R.val b <;> rw [h2] at hlt <;> exact hlt
      | some x =>
        cases h2 : R.val b with
        | none => rw [h1, h2] at hres; exact hres
        | some y => rw [h1, h2] at hlt hres; simp only [valLt, valLe] at hlt hres; omega
  exact valLe_antisymm hle hge

private theorem elemSymm_gt_eq_zero (R : ValuedCommRing) (d : Nat) (lam : Fin d → R.Carrier)
    (k : Nat) (hk : d < k) : elemSymm R d lam k = R.zero := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [elemSymm]
      rw [ih (fun i => lam i.castSucc) (k + 1) (by omega),
          ih (fun i => lam i.castSucc) k (by omega),
          R.mul_comm, R.zero_mul, R.zero_add]

private theorem elemSymm_self_val (R : ValuedCommRing) (d : Nat) (lam : Fin d → R.Carrier) :
    R.val (elemSymm R d lam d) = valFinSum d (fun i => R.val (lam i)) := by
  induction d with
  | zero => exact R.val_one
  | succ d ih =>
    simp only [elemSymm]
    rw [elemSymm_gt_eq_zero R d (fun i => lam i.castSucc) (d + 1) (Nat.lt_succ_self d),
        R.zero_add, R.val_mul, ih (fun i => lam i.castSucc), valFinSum_succ, valAdd_comm]

private theorem newton_polygon_lower (R : ValuedCommRing) (d : Nat) (lam : Fin d → R.Carrier)
    (hsort : ∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j))) :
    ∀ (k : Nat) (hk : k ≤ d),
      valLe (valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
            (R.val (elemSymm R d lam k)) := by
  induction d with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [elemSymm, R.val_one]
    exact valLe_refl _
  | succ d ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [elemSymm, R.val_one]
      exact valLe_refl _
    | succ k =>
      simp only [elemSymm]
      let lam' : Fin d → R.Carrier := fun i => lam i.castSucc
      have hsort' : ∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam' i)) (R.val (lam' j)) :=
        fun i j hij => hsort i.castSucc j.castSucc hij
      apply R.val_add_ge
      · by_cases hkd : k + 1 ≤ d
        · have h1 := ih lam' hsort' (k + 1) hkd
          have heq : valFinSum (k + 1) (fun i => R.val (lam' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩)) =
              valFinSum (k + 1) (fun i => R.val (lam ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) := by
            apply valFinSum_congr; intro i; rfl
          rw [← heq]
          exact h1
        · rw [elemSymm_gt_eq_zero R d lam' (k + 1) (by omega), R.val_zero]
          trivial
      · rw [R.val_mul]
        have hkd : k ≤ d := by omega
        have h1 := ih lam' hsort' k hkd
        have hlast : valLe (R.val (lam ⟨k, hk⟩)) (R.val (lam (Fin.last d))) :=
          hsort ⟨k, hk⟩ (Fin.last d) hkd
        rw [valFinSum_succ, valAdd_comm]
        have hsum_eq : valFinSum k (fun i => R.val (lam' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩)) =
            valFinSum k (fun i => R.val (lam ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hk⟩)) := by
          apply valFinSum_congr; intro i; rfl
        have hlast_eq : R.val (lam ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩) =
            R.val (lam ⟨k, hk⟩) := rfl
        rw [hlast_eq, ← hsum_eq]
        exact valAdd_le_valAdd hlast h1

private theorem newton_polygon_vertex (R : ValuedCommRing) (d : Nat) (lam : Fin d → R.Carrier)
    (hsort : ∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam i)) (R.val (lam j))) :
    ∀ (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < d),
      valLt (R.val (lam ⟨k - 1, by omega⟩)) (R.val (lam ⟨k, hk2⟩)) →
      R.val (elemSymm R d lam k) =
        valFinSum k (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩)) := by
  induction d with
  | zero => intro k _ hk2; omega
  | succ d ih =>
    intro k hk1 hk2 hlt
    cases k with
    | zero => omega
    | succ k' =>
      simp only [elemSymm]
      let lam' : Fin d → R.Carrier := fun i => lam i.castSucc
      have hsort' : ∀ (i j : Fin d), i.val ≤ j.val → valLe (R.val (lam' i)) (R.val (lam' j)) :=
        fun i j hij => hsort i.castSucc j.castSucc hij
      have hA : R.val (elemSymm R d lam' (k' + 1)) =
          valFinSum (k' + 1) (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩)) := by
        by_cases heq : k' + 1 = d
        · subst heq
          rw [elemSymm_self_val R (k' + 1) lam']
          apply valFinSum_congr; intro i; rfl
        · have hklt : k' + 1 < d := by omega
          have h1 := ih lam' hsort' (k' + 1) (by omega) hklt hlt
          rw [h1]
          apply valFinSum_congr; intro i; rfl
      have hprefix_ne_none :
          valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)) ≠ none := by
        apply valFinSum_ne_none
        intro i hc
        have hle_i : valLe (R.val (lam ⟨i.val, by omega⟩)) (R.val (lam ⟨k', by omega⟩)) :=
          hsort ⟨i.val, by omega⟩ ⟨k', by omega⟩ (by dsimp only; omega)
        rw [hc] at hle_i
        cases hv : R.val (lam ⟨k', by omega⟩) with
        | none =>
          have hlt' : valLt (R.val (lam ⟨k', by omega⟩)) (R.val (lam ⟨k' + 1, hk2⟩)) := hlt
          rw [hv] at hlt'
          exact hlt'
        | some _ =>
          rw [hv] at hle_i
          exact hle_i
      have hB_gt : valLt (R.val (elemSymm R d lam' (k' + 1)))
          (R.val (R.mul (lam (Fin.last d)) (elemSymm R d lam' k'))) := by
        rw [hA, R.val_mul, valAdd_comm]
        have hkd : k' ≤ d := by omega
        have hlow := newton_polygon_lower R d lam' hsort' k' hkd
        have hlast : valLe (R.val (lam ⟨k' + 1, hk2⟩)) (R.val (lam (Fin.last d))) :=
          hsort ⟨k' + 1, hk2⟩ (Fin.last d) (by dsimp only [Fin.last]; omega)
        have hlt_last : valLt (R.val (lam ⟨k', by omega⟩)) (R.val (lam (Fin.last d))) :=
          valLt_of_valLt_valLe hlt hlast
        have hstep1 : valLt
            (valAdd (valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)))
                    (R.val (lam ⟨k', by omega⟩)))
            (valAdd (valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)))
                    (R.val (lam (Fin.last d)))) :=
          valAdd_lt_right hprefix_ne_none hlt_last
        have hsum_eq1 :
            valFinSum (k' + 1) (fun i => R.val (lam ⟨i.val, Nat.lt_trans i.isLt hk2⟩)) =
            valAdd (valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)))
                   (R.val (lam ⟨k', by omega⟩)) := by
          rw [valFinSum_succ]; rfl
        have hsum_eq2 :
            valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)) =
            valFinSum k' (fun i => R.val (lam' ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkd⟩)) := by
          apply valFinSum_congr; intro i; rfl
        rw [hsum_eq1]
        have hle_b : valLe
            (valAdd (valFinSum k' (fun i => R.val (lam ⟨i.val, by omega⟩)))
                    (R.val (lam (Fin.last d))))
            (valAdd (R.val (elemSymm R d lam' k')) (R.val (lam (Fin.last d)))) := by
          rw [hsum_eq2]
          exact valAdd_le_valAdd hlow (valLe_refl _)
        exact valLt_of_valLt_valLe hstep1 hle_b
      rw [ultrametric_eq_of_lt R hB_gt, hA]

-- ============================================================================
-- Section 4: Exact Verification for S_2^new(11), S_2^new(23), and S_2^new(37)
-- ============================================================================

private theorem mat2_comm_check (p q : Nat)
    (h : ∀ (i j : Fin 2), matMul (heckeS2_23 p) (heckeS2_23 q) i j =
                          matMul (heckeS2_23 q) (heckeS2_23 p) i j) :
    matMul (heckeS2_23 p) (heckeS2_23 q) = matMul (heckeS2_23 q) (heckeS2_23 p) := by
  funext i j
  exact h i j

end OMA.S_mo_512891

open OMA.S_mo_512891

theorem OMA.solution : type_of% @OMA.S_mo_512891.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d p A hp
    exact frobenius_trace_congr d p A hp
  · intro R d lam hsort
    exact ⟨newton_polygon_lower R d lam hsort, newton_polygon_vertex R d lam hsort⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
            ?_, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel,
            by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro p hp q hq
    apply mat2_comm_check p q
    have hall : ∀ p ∈ [2, 3, 5, 7], ∀ q ∈ [2, 3, 5, 7],
        ∀ (i j : Fin 2), matMul (heckeS2_23 p) (heckeS2_23 q) i j =
                         matMul (heckeS2_23 q) (heckeS2_23 p) i j := by
      decide
    exact hall p hp q hq
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
           by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
           by decide +kernel⟩
