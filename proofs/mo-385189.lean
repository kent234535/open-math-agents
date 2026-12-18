import OMAStatements.S_mo_385189

namespace OMA.P_mo_385189

open OMA.S_mo_385189

private theorem ab_add_zero (A : AbGroup) (x : A.G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (x : A.G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGroup) {x y z : A.G}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  apply ab_add_left_cancel A (x := A.zero)
  rw [ab_add_right_neg, A.zero_add]

private theorem ab_neg_add (A : AbGroup) (x y : A.G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_left_cancel A (x := A.add x y)
  rw [ab_add_right_neg]
  calc A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
    _ = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
          rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := by
          rw [A.add_assoc, ← A.add_assoc (A.neg x) y, A.add_comm (A.neg x) y,
            A.add_assoc y (A.neg x), ← A.add_assoc]

private theorem ab_neg_neg (A : AbGroup) (x : A.G) : A.neg (A.neg x) = x := by
  apply ab_add_left_cancel A (x := A.neg x)
  rw [ab_add_right_neg, A.add_left_neg]

private theorem ab_nsmul_zero (A : AbGroup) (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [AbGroup.nsmul]; rw [ih, A.zero_add]

private theorem ab_nsmul_add_right (A : AbGroup) (n : Nat) (x y : A.G) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => dsimp [AbGroup.nsmul]; rw [A.zero_add]
  | succ n ih =>
      dsimp [AbGroup.nsmul]
      rw [ih, A.add_assoc, ← A.add_assoc (A.nsmul n y) x, A.add_comm (A.nsmul n y) x,
        A.add_assoc x (A.nsmul n y), ← A.add_assoc]

private theorem ab_nsmul_neg (A : AbGroup) (n : Nat) (x : A.G) :
    A.nsmul n (A.neg x) = A.neg (A.nsmul n x) := by
  induction n with
  | zero => dsimp [AbGroup.nsmul]; rw [ab_neg_zero]
  | succ n ih => dsimp [AbGroup.nsmul]; rw [ih, ab_neg_add]

private theorem ab_nsmul_add_left (A : AbGroup) (m n : Nat) (x : A.G) :
    A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction n with
  | zero => dsimp [AbGroup.nsmul]; rw [ab_add_zero]
  | succ n ih =>
      rw [Nat.add_succ]
      dsimp [AbGroup.nsmul]
      rw [ih, A.add_assoc]

private theorem ab_nsmul_mul (A : AbGroup) (m n : Nat) (x : A.G) :
    A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => simp [AbGroup.nsmul]
  | succ m ih =>
      rw [Nat.succ_mul, ab_nsmul_add_left, ih]
      rfl

private theorem ab_zsmul_zero_right (A : AbGroup) (k : Int) : A.zsmul k A.zero = A.zero := by
  cases k with
  | ofNat n => exact ab_nsmul_zero A n
  | negSucc n => dsimp [AbGroup.zsmul]; rw [ab_nsmul_zero, ab_neg_zero]

private theorem ab_zsmul_one (A : AbGroup) (x : A.G) : A.zsmul 1 x = x := by
  change A.add A.zero x = x
  exact A.zero_add x

private theorem ab_zsmul_add_right (A : AbGroup) (k : Int) (x y : A.G) :
    A.zsmul k (A.add x y) = A.add (A.zsmul k x) (A.zsmul k y) := by
  cases k with
  | ofNat n => exact ab_nsmul_add_right A n x y
  | negSucc n => dsimp [AbGroup.zsmul]; rw [ab_nsmul_add_right, ab_neg_add]

private theorem ab_zsmul_neg_right (A : AbGroup) (k : Int) (x : A.G) :
    A.zsmul k (A.neg x) = A.neg (A.zsmul k x) := by
  cases k with
  | ofNat n => exact ab_nsmul_neg A n x
  | negSucc n => dsimp [AbGroup.zsmul]; rw [ab_nsmul_neg]

private theorem ab_zsmul_neg_left (A : AbGroup) (k : Int) (x : A.G) :
    A.zsmul (-k) x = A.neg (A.zsmul k x) := by
  cases k with
  | ofNat n =>
      cases n with
      | zero => dsimp [AbGroup.zsmul, AbGroup.nsmul]; rw [ab_neg_zero]
      | succ n => rfl
  | negSucc n =>
      change A.nsmul (n + 1) x = A.neg (A.neg (A.nsmul (n + 1) x))
      rw [ab_neg_neg]

private theorem ab_zsmul_sub_nat (A : AbGroup) (m n : Nat) (x : A.G) :
    A.zsmul ((m : Int) - (n : Int)) x = A.add (A.nsmul m x) (A.neg (A.nsmul n x)) := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hsub : ((n + k : Nat) : Int) - (n : Int) = Int.ofNat k := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hsub]
    dsimp [AbGroup.zsmul]
    rw [Nat.add_comm n k, ab_nsmul_add_left, A.add_assoc, ab_add_right_neg, ab_add_zero]
  · have hlt : m < n := Nat.lt_of_not_ge h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : (m : Int) - (n : Int) = Int.negSucc k := by omega
    rw [hsub]
    dsimp [AbGroup.zsmul]
    have hn : n = m + (k + 1) := by omega
    rw [hn]
    rw [ab_nsmul_add_left A m (k + 1) x, ab_neg_add, ← A.add_assoc, ab_add_right_neg, A.zero_add]

private theorem ab_zsmul_add_left (A : AbGroup) (a b : Int) (x : A.G) :
    A.zsmul (a + b) x = A.add (A.zsmul a x) (A.zsmul b x) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          exact ab_nsmul_add_left A m n x
      | negSucc n =>
          have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [h]
          exact ab_zsmul_sub_nat A m (n + 1) x
  | negSucc m =>
      cases b with
      | ofNat n =>
          have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
            simp only [Int.ofNat_eq_natCast]; omega
          rw [h, ab_zsmul_sub_nat, A.add_comm]
          rfl
      | negSucc n =>
          have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
          rw [h]
          dsimp [AbGroup.zsmul]
          have hadd : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [hadd, ab_nsmul_add_left, ab_neg_add]

private theorem ab_zsmul_ofNat (A : AbGroup) (n : Nat) (x : A.G) :
    A.zsmul (Int.ofNat n) x = A.nsmul n x := rfl

private theorem ab_zsmul_mul (A : AbGroup) (a b : Int) (x : A.G) :
    A.zsmul (a * b) x = A.zsmul a (A.zsmul b x) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          exact ab_nsmul_mul A m n x
      | negSucc n =>
          have hb : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [hb, Int.mul_neg, ab_zsmul_neg_left, ab_zsmul_neg_left, ab_zsmul_neg_right]
          rw [show Int.ofNat m * Int.ofNat (n + 1) = Int.ofNat (m * (n + 1)) from rfl]
          rw [ab_zsmul_ofNat, ab_zsmul_ofNat, ab_zsmul_ofNat, ab_nsmul_mul]
  | negSucc m =>
      cases b with
      | ofNat n =>
          have ha : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
          rw [ha, Int.neg_mul, ab_zsmul_neg_left, ab_zsmul_neg_left]
          rw [show Int.ofNat (m + 1) * Int.ofNat n = Int.ofNat ((m + 1) * n) from rfl]
          rw [ab_zsmul_ofNat, ab_zsmul_ofNat, ab_zsmul_ofNat, ab_nsmul_mul]
      | negSucc n =>
          have ha : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
          have hb : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
          rw [ha, hb, Int.neg_mul_neg, ab_zsmul_neg_left, ab_zsmul_neg_left, ab_zsmul_neg_right, ab_neg_neg]
          rw [show Int.ofNat (m + 1) * Int.ofNat (n + 1) = Int.ofNat ((m + 1) * (n + 1)) from rfl]
          rw [ab_zsmul_ofNat, ab_zsmul_ofNat, ab_zsmul_ofNat, ab_nsmul_mul]

private theorem ab_sumFin_zero (A : AbGroup) (m : Nat) :
    A.sumFin m (fun _ => A.zero) = A.zero := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [AbGroup.sumFin]; rw [ih, A.zero_add]

private theorem ab_sumFin_congr (A : AbGroup) (m : Nat) {f g : Fin m → A.G}
    (h : ∀ j : Fin m, f j = g j) : A.sumFin m f = A.sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [AbGroup.sumFin]
      rw [ih (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem ab_sumFin_add (A : AbGroup) (m : Nat) (f g : Fin m → A.G) :
    A.sumFin m (fun j => A.add (f j) (g j)) = A.add (A.sumFin m f) (A.sumFin m g) := by
  induction m with
  | zero => dsimp [AbGroup.sumFin]; rw [A.zero_add]
  | succ m ih =>
      dsimp [AbGroup.sumFin]
      rw [ih]
      calc A.add (A.add (A.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
               (A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
             (A.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
          = A.add (A.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
             (A.add (A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
               (A.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))) := A.add_assoc _ _ _
        _ = A.add (A.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
             (A.add (f ⟨m, Nat.lt_succ_self m⟩)
               (A.add (A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (g ⟨m, Nat.lt_succ_self m⟩))) := by
               congr 1; rw [← A.add_assoc, A.add_comm (A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩), A.add_assoc]
        _ = A.add (A.add (A.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩))
             (A.add (A.sumFin m (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (g ⟨m, Nat.lt_succ_self m⟩)) :=
               (A.add_assoc _ _ _).symm

private theorem ab_sumFin_neg (A : AbGroup) (m : Nat) (f : Fin m → A.G) :
    A.sumFin m (fun j => A.neg (f j)) = A.neg (A.sumFin m f) := by
  induction m with
  | zero => dsimp [AbGroup.sumFin]; rw [ab_neg_zero]
  | succ m ih => dsimp [AbGroup.sumFin]; rw [ih, ab_neg_add]

private theorem ab_sumFin_zsmul (A : AbGroup) (m : Nat) (k : Int) (f : Fin m → A.G) :
    A.zsmul k (A.sumFin m f) = A.sumFin m (fun j => A.zsmul k (f j)) := by
  induction m with
  | zero => exact ab_zsmul_zero_right A k
  | succ m ih =>
      dsimp [AbGroup.sumFin]
      rw [ab_zsmul_add_right, ih]

private theorem ab_sumFin_comm (A : AbGroup) (m n : Nat) (f : Fin m → Fin n → A.G) :
    A.sumFin m (fun i => A.sumFin n (fun j => f i j)) =
      A.sumFin n (fun j => A.sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp [AbGroup.sumFin]
      rw [ab_sumFin_zero]
  | succ m ih =>
      dsimp [AbGroup.sumFin]
      rw [ih, ← ab_sumFin_add]

private theorem ab_sumFin_zsmul_sumInt (A : AbGroup) (m : Nat) (c : Fin m → Int) (x : A.G) :
    A.sumFin m (fun j => A.zsmul (c j) x) = A.zsmul (sumInt m c) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [AbGroup.sumFin, sumInt]
      rw [ih, ab_zsmul_add_left]

private theorem ab_sumFin_single (A : AbGroup) (m : Nat) (k : Fin m) (x : A.G) :
    A.sumFin m (fun j => if j = k then x else A.zero) = x := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      dsimp [AbGroup.sumFin]
      by_cases hkm : k.1 = m
      · have hk : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
        subst hk
        have hzero : A.sumFin m (fun j : Fin m =>
            if (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
            then x else A.zero) = A.zero := by
          rw [ab_sumFin_congr A m (g := fun _ => A.zero)]
          · exact ab_sumFin_zero A m
          · intro j
            have hne : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
              intro heq
              have hval : j.1 = m := congrArg Fin.val heq
              have hlt := j.2
              omega
            simp [hne]
        rw [hzero, A.zero_add]
        simp
      · have hklt : k.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) hkm
        have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
          intro heq
          exact hkm (congrArg Fin.val heq).symm
        simp only [hne, ite_false, ab_add_zero]
        have hcongr : A.sumFin m (fun j : Fin m =>
            if (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) = k then x else A.zero) =
          A.sumFin m (fun j : Fin m => if j = ⟨k.1, hklt⟩ then x else A.zero) := by
          apply ab_sumFin_congr
          intro j
          by_cases hjk : j.1 = k.1
          · have h2 : j = ⟨k.1, hklt⟩ := Fin.ext hjk
            simp only [h2, ite_true]
          · have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) ≠ k := fun heq => hjk (congrArg Fin.val heq)
            have h2 : j ≠ ⟨k.1, hklt⟩ := fun heq => hjk (congrArg Fin.val heq)
            simp [h1, h2]
        rw [hcongr]
        exact ih ⟨k.1, hklt⟩

private theorem sumInt_zero (m : Nat) : sumInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [sumInt]; rw [ih]; rfl

private theorem sumInt_congr (m : Nat) {f g : Fin m → Int}
    (h : ∀ j : Fin m, f j = g j) : sumInt m f = sumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp [sumInt]
      rw [ih (fun j => h ⟨j.1, Nat.lt_succ_of_lt j.2⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem sumInt_add (m : Nat) (f g : Fin m → Int) :
    sumInt m (fun j => f j + g j) = sumInt m f + sumInt m g := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [sumInt]; rw [ih]; omega

private theorem sumInt_eq_zero (m : Nat) (f : Fin m → Int) (h : ∀ j : Fin m, f j = 0) :
    sumInt m f = 0 := by
  rw [sumInt_congr m (g := fun _ => 0) h]
  exact sumInt_zero m

private theorem sumInt_add_eq_of_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : a + b = c + d := by
  rw [h1, h2]

private theorem sumInt_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumInt (a + b) f =
      sumInt a (fun j => f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right a b)⟩) +
      sumInt b (fun j => f ⟨a + j.1, Nat.add_lt_add_left j.2 a⟩) := by
  induction b with
  | zero =>
      dsimp [sumInt]
      rw [Int.add_zero]
  | succ b ih =>
      dsimp [sumInt]
      rw [ih (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
      exact Int.add_assoc _ _ _

private theorem sumInt_single (m : Nat) (k : Nat) (hk : k < m) (v : Int) :
    sumInt m (fun j => if j.1 = k then v else 0) = v := by
  induction m with
  | zero => omega
  | succ m ih =>
      dsimp [sumInt]
      by_cases hkm : k = m
      · subst hkm
        have hz : sumInt k (fun j : Fin k => if j.1 = k then v else 0) = 0 := by
          rw [sumInt_congr k (g := fun _ => 0)]
          · exact sumInt_zero k
          · intro j
            have hne : j.1 ≠ k := Nat.ne_of_lt j.2
            simp [hne]
        rw [hz]
        simp
      · have hklt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
        have hne : m ≠ k := fun h => hkm h.symm
        simp only [hne, ite_false, Int.add_zero]
        exact ih hklt

private theorem sumInt_single_eq (m : Nat) (k : Nat) (hk : k < m) (v : Int) :
    sumInt m (fun j => if k = j.1 then v else 0) = v := by
  rw [sumInt_congr m (g := fun j => if j.1 = k then v else 0)]
  · exact sumInt_single m k hk v
  · intro j
    by_cases h : k = j.1
    · simp [h]
    · have h' : j.1 ≠ k := fun h0 => h h0.symm
      simp [h, h']

private theorem sumInt_mul_left (m : Nat) (c : Int) (f : Fin m → Int) :
    c * sumInt m f = sumInt m (fun j => c * f j) := by
  induction m with
  | zero => dsimp [sumInt]; omega
  | succ m ih => dsimp [sumInt]; rw [Int.mul_add, ih]

private theorem sumInt_mul_right (m : Nat) (f : Fin m → Int) (c : Int) :
    sumInt m f * c = sumInt m (fun j => f j * c) := by
  induction m with
  | zero => dsimp [sumInt]; omega
  | succ m ih => dsimp [sumInt]; rw [Int.add_mul, ih]

private theorem sumInt_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
      sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero => dsimp [sumInt]; rw [sumInt_zero]
  | succ m ih => dsimp [sumInt]; rw [ih, ← sumInt_add]

private theorem mu_neg (S : ShortExactZ2) (x : S.Theta.G) :
    S.mu (S.Theta.neg x) = S.mu x := by
  have h : S.mu (S.Theta.add (S.Theta.neg x) x) = false := by
    rw [S.Theta.add_left_neg, S.mu_zero]
  rw [S.mu_add] at h
  have hxor : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
  exact hxor _ _ h

private theorem mu_nsmul (S : ShortExactZ2) (n : Nat) (x : S.Theta.G) :
    S.mu (S.Theta.nsmul n x) = z2Group.nsmul n (S.mu x) := by
  induction n with
  | zero => exact S.mu_zero
  | succ n ih => dsimp [AbGroup.nsmul]; rw [S.mu_add, ih]; rfl

private theorem mu_zsmul (S : ShortExactZ2) (k : Int) (x : S.Theta.G) :
    S.mu (S.Theta.zsmul k x) = z2Group.zsmul k (S.mu x) := by
  cases k with
  | ofNat n => exact mu_nsmul S n x
  | negSucc n => dsimp [AbGroup.zsmul]; rw [mu_neg, mu_nsmul]; rfl

private theorem mu_sumFin (S : ShortExactZ2) (m : Nat) (f : Fin m → S.Theta.G) :
    S.mu (S.Theta.sumFin m f) = z2Group.sumFin m (fun j => S.mu (f j)) := by
  induction m with
  | zero => exact S.mu_zero
  | succ m ih => dsimp [AbGroup.sumFin]; rw [S.mu_add, ih]; rfl

private theorem mu_evalD (S : ShortExactZ2) (C : RawComplex) (n : Nat)
    (α : Fin (C.rank n) → S.Theta.G) (i : Fin (C.rank (n + 1))) :
    S.mu (evalD C S.Theta n α i) = evalD C z2Group n (fun j => S.mu (α j)) i := by
  dsimp [evalD]
  rw [mu_sumFin]
  apply ab_sumFin_congr
  intro j
  exact mu_zsmul S (C.d n i j) (α j)

private theorem mu_pullback (S : ShortExactZ2) {C D : RawComplex} (f : RawMap C D) (n : Nat)
    (α : Fin (C.rank n) → S.Theta.G) (i : Fin (D.rank n)) :
    S.mu (pullback f S.Theta n α i) = pullback f z2Group n (fun j => S.mu (α j)) i := by
  dsimp [pullback]
  rw [mu_sumFin]
  apply ab_sumFin_congr
  intro j
  exact mu_zsmul S (f n i j) (α j)

private theorem val_nsmul (S : ShortExactZ2) (n : Nat) (x : S.Kernel.G) :
    (S.Kernel.nsmul n x).1 = S.Theta.nsmul n x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change S.Theta.add (S.Kernel.nsmul n x).1 x.1 = S.Theta.add (S.Theta.nsmul n x.1) x.1
      rw [ih]

private theorem val_zsmul (S : ShortExactZ2) (k : Int) (x : S.Kernel.G) :
    (S.Kernel.zsmul k x).1 = S.Theta.zsmul k x.1 := by
  cases k with
  | ofNat n => exact val_nsmul S n x
  | negSucc n =>
      change S.Theta.neg (S.Kernel.nsmul (n + 1) x).1 = S.Theta.neg (S.Theta.nsmul (n + 1) x.1)
      rw [val_nsmul]

private theorem val_sumFin (S : ShortExactZ2) (m : Nat) (f : Fin m → S.Kernel.G) :
    (S.Kernel.sumFin m f).1 = S.Theta.sumFin m (fun j => (f j).1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change S.Theta.add (S.Kernel.sumFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1 (f ⟨m, Nat.lt_succ_self m⟩).1 =
        S.Theta.add (S.Theta.sumFin m (fun j => (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1)) (f ⟨m, Nat.lt_succ_self m⟩).1
      rw [ih]

private theorem val_evalD (S : ShortExactZ2) (C : RawComplex) (n : Nat)
    (α : Fin (C.rank n) → S.Kernel.G) (i : Fin (C.rank (n + 1))) :
    (evalD C S.Kernel n α i).1 = evalD C S.Theta n (fun j => (α j).1) i := by
  dsimp [evalD]
  rw [val_sumFin]
  apply ab_sumFin_congr
  intro j
  exact val_zsmul S (C.d n i j) (α j)

private theorem evalD_zero (C : RawComplex) (A : AbGroup) (n : Nat) :
    evalD C A n (fun _ => A.zero) = fun _ => A.zero := by
  funext i
  dsimp [evalD]
  rw [ab_sumFin_congr A (C.rank n) (g := fun _ => A.zero)]
  · exact ab_sumFin_zero A (C.rank n)
  · intro j
    exact ab_zsmul_zero_right A (C.d n i j)

private theorem evalD_add (C : RawComplex) (A : AbGroup) (n : Nat)
    (α β : Fin (C.rank n) → A.G) :
    evalD C A n (fun j => A.add (α j) (β j)) =
      fun i => A.add (evalD C A n α i) (evalD C A n β i) := by
  funext i
  dsimp [evalD]
  rw [← ab_sumFin_add]
  apply ab_sumFin_congr
  intro j
  exact ab_zsmul_add_right A (C.d n i j) (α j) (β j)

private theorem evalD_neg (C : RawComplex) (A : AbGroup) (n : Nat)
    (α : Fin (C.rank n) → A.G) :
    evalD C A n (fun j => A.neg (α j)) = fun i => A.neg (evalD C A n α i) := by
  funext i
  dsimp [evalD]
  rw [← ab_sumFin_neg]
  apply ab_sumFin_congr
  intro j
  exact ab_zsmul_neg_right A (C.d n i j) (α j)

private theorem evalD_evalD_zero {C : RawComplex} (hC : IsFreeComplex C) (A : AbGroup)
    (n : Nat) (α : Fin (C.rank n) → A.G) :
    evalD C A (n + 1) (evalD C A n α) = fun _ => A.zero := by
  funext i
  dsimp [evalD]
  have h1 : A.sumFin (C.rank (n + 1))
      (fun j => A.zsmul (C.d (n + 1) i j) (A.sumFin (C.rank n) (fun k => A.zsmul (C.d n j k) (α k)))) =
    A.sumFin (C.rank (n + 1))
      (fun j => A.sumFin (C.rank n) (fun k => A.zsmul (C.d (n + 1) i j * C.d n j k) (α k))) := by
    apply ab_sumFin_congr
    intro j
    rw [ab_sumFin_zsmul]
    apply ab_sumFin_congr
    intro k
    exact (ab_zsmul_mul A (C.d (n + 1) i j) (C.d n j k) (α k)).symm
  rw [h1, ab_sumFin_comm]
  rw [ab_sumFin_congr A (C.rank n) (g := fun _ => A.zero)]
  · exact ab_sumFin_zero A (C.rank n)
  · intro k
    rw [ab_sumFin_zsmul_sumInt, hC n i k]
    rfl

private theorem pullback_zero {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat) :
    pullback f A n (fun _ => A.zero) = fun _ => A.zero := by
  funext i
  dsimp [pullback]
  rw [ab_sumFin_congr A (C.rank n) (g := fun _ => A.zero)]
  · exact ab_sumFin_zero A (C.rank n)
  · intro j
    exact ab_zsmul_zero_right A (f n i j)

private theorem pullback_add {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (α β : Fin (C.rank n) → A.G) :
    pullback f A n (fun j => A.add (α j) (β j)) =
      fun i => A.add (pullback f A n α i) (pullback f A n β i) := by
  funext i
  dsimp [pullback]
  rw [← ab_sumFin_add]
  apply ab_sumFin_congr
  intro j
  exact ab_zsmul_add_right A (f n i j) (α j) (β j)

private theorem pullback_neg {C D : RawComplex} (f : RawMap C D) (A : AbGroup) (n : Nat)
    (α : Fin (C.rank n) → A.G) :
    pullback f A n (fun j => A.neg (α j)) = fun i => A.neg (pullback f A n α i) := by
  funext i
  dsimp [pullback]
  rw [← ab_sumFin_neg]
  apply ab_sumFin_congr
  intro j
  exact ab_zsmul_neg_right A (f n i j) (α j)

private theorem pullback_evalD {C D : RawComplex} {f : RawMap C D} (hf : IsCochainMap f)
    (A : AbGroup) (n : Nat) (α : Fin (C.rank n) → A.G) :
    pullback f A (n + 1) (evalD C A n α) = evalD D A n (pullback f A n α) := by
  funext i
  dsimp [pullback, evalD]
  have lhs : A.sumFin (C.rank (n + 1))
      (fun j => A.zsmul (f (n + 1) i j) (A.sumFin (C.rank n) (fun k => A.zsmul (C.d n j k) (α k)))) =
    A.sumFin (C.rank n)
      (fun k => A.zsmul (sumInt (C.rank (n + 1)) (fun j => f (n + 1) i j * C.d n j k)) (α k)) := by
    rw [ab_sumFin_congr A (C.rank (n + 1))
      (g := fun j => A.sumFin (C.rank n) (fun k => A.zsmul (f (n + 1) i j * C.d n j k) (α k)))]
    · rw [ab_sumFin_comm]
      apply ab_sumFin_congr
      intro k
      exact ab_sumFin_zsmul_sumInt A (C.rank (n + 1)) (fun j => f (n + 1) i j * C.d n j k) (α k)
    · intro j
      rw [ab_sumFin_zsmul]
      apply ab_sumFin_congr
      intro k
      exact (ab_zsmul_mul A (f (n + 1) i j) (C.d n j k) (α k)).symm
  have rhs : A.sumFin (D.rank n)
      (fun j => A.zsmul (D.d n i j) (A.sumFin (C.rank n) (fun k => A.zsmul (f n j k) (α k)))) =
    A.sumFin (C.rank n)
      (fun k => A.zsmul (sumInt (D.rank n) (fun j => D.d n i j * f n j k)) (α k)) := by
    rw [ab_sumFin_congr A (D.rank n)
      (g := fun j => A.sumFin (C.rank n) (fun k => A.zsmul (D.d n i j * f n j k) (α k)))]
    · rw [ab_sumFin_comm]
      apply ab_sumFin_congr
      intro k
      exact ab_sumFin_zsmul_sumInt A (D.rank n) (fun j => D.d n i j * f n j k) (α k)
    · intro j
      rw [ab_sumFin_zsmul]
      apply ab_sumFin_congr
      intro k
      exact (ab_zsmul_mul A (D.d n i j) (f n j k) (α k)).symm
  rw [lhs, rhs]
  apply ab_sumFin_congr
  intro k
  rw [hf n i k]

private theorem retraction_pullback_left_inv {C D : RawComplex}
    {p : RawMap C D} {s : RawMap D C} (hR : IsRetractionPair p s)
    (A : AbGroup) (n : Nat) (α : Fin (C.rank n) → A.G) :
    pullback s A n (pullback p A n α) = α := by
  funext i
  dsimp [pullback]
  have h1 : A.sumFin (D.rank n)
      (fun j => A.zsmul (s n i j) (A.sumFin (C.rank n) (fun k => A.zsmul (p n j k) (α k)))) =
    A.sumFin (C.rank n)
      (fun k => A.zsmul (sumInt (D.rank n) (fun j => s n i j * p n j k)) (α k)) := by
    rw [ab_sumFin_congr A (D.rank n)
      (g := fun j => A.sumFin (C.rank n) (fun k => A.zsmul (s n i j * p n j k) (α k)))]
    · rw [ab_sumFin_comm]
      apply ab_sumFin_congr
      intro k
      exact ab_sumFin_zsmul_sumInt A (D.rank n) (fun j => s n i j * p n j k) (α k)
    · intro j
      rw [ab_sumFin_zsmul]
      apply ab_sumFin_congr
      intro k
      exact (ab_zsmul_mul A (s n i j) (p n j k) (α k)).symm
  rw [h1]
  rw [ab_sumFin_congr A (C.rank n) (g := fun k => if k = i then α i else A.zero)]
  · exact ab_sumFin_single A (C.rank n) i (α i)
  · intro k
    rw [hR.2.2 n i k]
    by_cases hik : i = k
    · subst hik
      simp [ab_zsmul_one]
    · have hki : k ≠ i := fun h => hik h.symm
      simp [hik, hki]
      rfl

private theorem pullback_isCocycle {C D : RawComplex} {f : RawMap C D} (hf : IsCochainMap f)
    (A : AbGroup) (n : Nat) {α : Fin (C.rank n) → A.G} (hα : IsCocycle C A n α) :
    IsCocycle D A n (pullback f A n α) := by
  dsimp [IsCocycle] at hα ⊢
  rw [← pullback_evalD hf, hα, pullback_zero]

private theorem pullback_cohomologous {C D : RawComplex} {f : RawMap C D} (hf : IsCochainMap f)
    (A : AbGroup) (n : Nat) {α β : Fin (C.rank (n + 1)) → A.G}
    (h : Cohomologous C A (n + 1) α β) :
    Cohomologous D A (n + 1) (pullback f A (n + 1) α) (pullback f A (n + 1) β) := by
  rcases h with ⟨η, hη⟩
  refine ⟨pullback f A n η, ?_⟩
  rw [← pullback_evalD hf, hη, pullback_add, pullback_neg]

private theorem part1_splitting :
    (∀ S : ShortExactZ2, HasOrderTwoLift S ↔ Splits S) ∧
    ¬ HasOrderTwoLift intMod2SES ∧
    HasOrderTwoLift splitZ2SES := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · rintro ⟨x, hx, h2x⟩
      refine ⟨fun b => if b then x else S.Theta.zero, rfl, ?_, ?_⟩
      · intro a b
        cases a <;> cases b
        · simp [S.Theta.zero_add]
        · simp [S.Theta.zero_add]
        · simp [ab_add_zero]
        · simp [h2x]
      · intro a
        cases a
        · exact S.mu_zero
        · exact hx
    · rintro ⟨σ, h0, hadd, hmu⟩
      refine ⟨σ true, hmu true, ?_⟩
      rw [← hadd true true]
      exact h0
  · rintro ⟨x, hx, h2x⟩
    let y : Int := x
    have h2y : y + y = 0 := h2x
    have hy0 : y = 0 := by omega
    have hxy : intMod2SES.mu y = true := hx
    rw [hy0] at hxy
    cases hxy
  · exact ⟨(0, true), rfl, rfl⟩

private theorem cohomologyLiftsToTheta_iff_bocksteinVanishes
    (S : ShortExactZ2) (C : RawComplex) (α : Fin (C.rank 4) → Bool)
    (hC : IsFreeComplex C) (_hα : IsCocycle C z2Group 4 α) :
    CohomologyLiftsToTheta S C α ↔ BocksteinVanishes S C α := by
  constructor
  · rintro ⟨γ, hγ, ⟨β, hβ⟩⟩
    rcases S.mu_surj with ⟨x1, hx1⟩
    let βLift : Fin (C.rank 3) → S.Theta.G := fun j => Bool.rec S.Theta.zero x1 (β j)
    have hβLift : ∀ j, S.mu (βLift j) = β j := by
      intro j
      dsimp [βLift]
      cases β j
      · exact S.mu_zero
      · exact hx1
    let lift : Fin (C.rank 4) → S.Theta.G :=
      fun i => S.Theta.add (γ i) (evalD C S.Theta 3 βLift i)
    refine ⟨lift, ?_, fun _ => S.Kernel.zero, ?_⟩
    · intro i
      dsimp [lift]
      rw [S.mu_add, mu_evalD]
      have hfun : (fun j => S.mu (βLift j)) = β := funext hβLift
      rw [hfun]
      have hi := congrFun hβ i
      rw [hi]
      dsimp [z2Group]
      cases S.mu (γ i) <;> cases α i <;> rfl
    · dsimp [lift]
      rw [evalD_add, hγ, evalD_evalD_zero hC S.Theta 3 βLift]
      funext i
      rw [S.Theta.zero_add, evalD_zero]
      rfl
  · rintro ⟨lift, hlift, η, hη⟩
    let γ : Fin (C.rank 4) → S.Theta.G := fun i => S.Theta.add (lift i) (S.Theta.neg (η i).1)
    refine ⟨γ, ?_, fun _ => false, ?_⟩
    · dsimp [IsCocycle, γ]
      rw [evalD_add, evalD_neg, hη]
      funext i
      change S.Theta.add (evalD C S.Kernel 4 η i).1 (S.Theta.neg (evalD C S.Theta 4 (fun j => (η j).1) i)) = S.Theta.zero
      rw [val_evalD S C 4 η i, ab_add_right_neg]
    · change evalD C z2Group 3 (fun _ => z2Group.zero) = _
      rw [evalD_zero]
      funext i
      dsimp [γ, z2Group]
      rw [S.mu_add, hlift i, mu_neg, (η i).2]
      cases α i <;> rfl

private theorem retraction_reflects
    (S : ShortExactZ2) (C D : RawComplex) (p : RawMap C D) (s : RawMap D C)
    (α : Fin (C.rank 4) → Bool)
    (_hC : IsFreeComplex C) (_hD : IsFreeComplex D)
    (hR : IsRetractionPair p s) (_hα : IsCocycle C z2Group 4 α) :
    (Cohomologous D z2Group 4 (pullback p z2Group 4 α) (fun _ => false) ↔
      Cohomologous C z2Group 4 α (fun _ => false)) ∧
    (CohomologyLiftsToTheta S D (pullback p z2Group 4 α) ↔
      CohomologyLiftsToTheta S C α) := by
  let α' : Fin (C.rank 4) → z2Group.G := α
  constructor
  · constructor
    · intro h
      have h1 : Cohomologous C z2Group 4 (pullback s z2Group 4 (pullback p z2Group 4 α'))
          (pullback s z2Group 4 (fun _ => z2Group.zero)) :=
        pullback_cohomologous hR.2.1 z2Group 3 h
      rw [retraction_pullback_left_inv hR, pullback_zero] at h1
      exact h1
    · intro h
      have h1 : Cohomologous D z2Group 4 (pullback p z2Group 4 α')
          (pullback p z2Group 4 (fun _ => z2Group.zero)) :=
        pullback_cohomologous hR.1 z2Group 3 h
      rw [pullback_zero] at h1
      exact h1
  · constructor
    · rintro ⟨γ, hγ, hcoh⟩
      refine ⟨pullback s S.Theta 4 γ, pullback_isCocycle hR.2.1 S.Theta 4 hγ, ?_⟩
      let μγ : Fin (D.rank 4) → z2Group.G := fun j => S.mu (γ j)
      have h1 : Cohomologous C z2Group 4 (pullback s z2Group 4 μγ)
          (pullback s z2Group 4 (pullback p z2Group 4 α')) :=
        pullback_cohomologous hR.2.1 z2Group 3 hcoh
      rw [retraction_pullback_left_inv hR] at h1
      have hmu : (fun i => S.mu (pullback s S.Theta 4 γ i)) =
          pullback s z2Group 4 μγ := by
        funext i
        exact mu_pullback S s 4 γ i
      rw [hmu]
      exact h1
    · rintro ⟨γ, hγ, hcoh⟩
      refine ⟨pullback p S.Theta 4 γ, pullback_isCocycle hR.1 S.Theta 4 hγ, ?_⟩
      have h1 := pullback_cohomologous hR.1 z2Group 3 hcoh
      have hmu : (fun i => S.mu (pullback p S.Theta 4 γ i)) =
          pullback p z2Group 4 (fun j => S.mu (γ j)) := by
        funext i
        exact mu_pullback S p 4 γ i
      rw [hmu]
      exact h1

private theorem isRetractionPair_id (C : RawComplex) :
    IsRetractionPair (idRawMap C) (idRawMap C) := by
  have hid : IsCochainMap (idRawMap C) := by
    intro n i k
    have h1 : sumInt (C.rank (n + 1)) (fun j => idRawMap C (n + 1) i j * C.d n j k) = C.d n i k := by
      rw [sumInt_congr (C.rank (n + 1)) (g := fun j => if i.1 = j.1 then C.d n i k else 0)]
      · exact sumInt_single_eq (C.rank (n + 1)) i.1 i.2 (C.d n i k)
      · intro j
        dsimp [idRawMap]
        by_cases h : i = j
        · subst h; simp
        · have hv : i.1 ≠ j.1 := fun heq => h (Fin.ext heq)
          simp [h, hv]
    have h2 : sumInt (C.rank n) (fun j => C.d n i j * idRawMap C n j k) = C.d n i k := by
      rw [sumInt_congr (C.rank n) (g := fun j => if j.1 = k.1 then C.d n i k else 0)]
      · exact sumInt_single (C.rank n) k.1 k.2 (C.d n i k)
      · intro j
        dsimp [idRawMap]
        by_cases h : j = k
        · subst h; simp
        · have hv : j.1 ≠ k.1 := fun heq => h (Fin.ext heq)
          simp [h, hv]
    rw [h1, h2]
  refine ⟨hid, hid, ?_⟩
  intro n i k
  rw [sumInt_congr (C.rank n) (g := fun j => if j.1 = k.1 then (if i = k then 1 else 0) else 0)]
  · exact sumInt_single (C.rank n) k.1 k.2 (if i = k then 1 else 0)
  · intro j
    dsimp [idRawMap]
    by_cases hjk : j = k
    · subst hjk
      by_cases hij : i = j <;> simp [hij]
    · have hv : j.1 ≠ k.1 := fun heq => hjk (Fin.ext heq)
      simp [hjk, hv]

private theorem isCochainMap_comp {C D E : RawComplex}
    {g : RawMap D E} {f : RawMap C D} (hg : IsCochainMap g) (hf : IsCochainMap f) :
    IsCochainMap (compRawMap g f) := by
  intro n i k
  dsimp [compRawMap]
  calc sumInt (C.rank (n + 1))
        (fun j => sumInt (D.rank (n + 1)) (fun r => g (n + 1) i r * f (n + 1) r j) * C.d n j k)
      = sumInt (C.rank (n + 1))
          (fun j => sumInt (D.rank (n + 1)) (fun r => g (n + 1) i r * (f (n + 1) r j * C.d n j k))) := by
            apply sumInt_congr; intro j; rw [sumInt_mul_right]
            apply sumInt_congr; intro r; exact Int.mul_assoc _ _ _
    _ = sumInt (D.rank (n + 1))
          (fun r => sumInt (C.rank (n + 1)) (fun j => g (n + 1) i r * (f (n + 1) r j * C.d n j k))) := by
            exact sumInt_comm _ _ _
    _ = sumInt (D.rank (n + 1))
          (fun r => g (n + 1) i r * sumInt (D.rank n) (fun l => D.d n r l * f n l k)) := by
            apply sumInt_congr; intro r; rw [← sumInt_mul_left, hf n r k]
    _ = sumInt (D.rank (n + 1))
          (fun r => sumInt (D.rank n) (fun l => (g (n + 1) i r * D.d n r l) * f n l k)) := by
            apply sumInt_congr; intro r; rw [sumInt_mul_left]
            apply sumInt_congr; intro l; exact (Int.mul_assoc _ _ _).symm
    _ = sumInt (D.rank n)
          (fun l => sumInt (D.rank (n + 1)) (fun r => (g (n + 1) i r * D.d n r l) * f n l k)) := by
            exact sumInt_comm _ _ _
    _ = sumInt (D.rank n)
          (fun l => sumInt (E.rank n) (fun u => E.d n i u * g n u l) * f n l k) := by
            apply sumInt_congr; intro l; rw [← sumInt_mul_right, hg n i l]
    _ = sumInt (D.rank n)
          (fun l => sumInt (E.rank n) (fun u => E.d n i u * (g n u l * f n l k))) := by
            apply sumInt_congr; intro l; rw [sumInt_mul_right]
            apply sumInt_congr; intro u; exact Int.mul_assoc _ _ _
    _ = sumInt (E.rank n)
          (fun u => sumInt (D.rank n) (fun l => E.d n i u * (g n u l * f n l k))) := by
            exact sumInt_comm _ _ _
    _ = sumInt (E.rank n)
          (fun u => E.d n i u * sumInt (D.rank n) (fun l => g n u l * f n l k)) := by
            apply sumInt_congr; intro u; rw [← sumInt_mul_left]

private theorem isRetractionPair_comp {C D E : RawComplex}
    {p1 : RawMap C D} {s1 : RawMap D C}
    {p2 : RawMap D E} {s2 : RawMap E D}
    (h1 : IsRetractionPair p1 s1) (h2 : IsRetractionPair p2 s2) :
    IsRetractionPair (compRawMap p2 p1) (compRawMap s1 s2) := by
  refine ⟨isCochainMap_comp h2.1 h1.1, isCochainMap_comp h1.2.1 h2.2.1, ?_⟩
  intro n i k
  dsimp [compRawMap]
  calc sumInt (E.rank n)
        (fun j => sumInt (D.rank n) (fun r => s1 n i r * s2 n r j) *
                  sumInt (D.rank n) (fun l => p2 n j l * p1 n l k))
      = sumInt (E.rank n)
          (fun j => sumInt (D.rank n)
            (fun r => s1 n i r * (s2 n r j * sumInt (D.rank n) (fun l => p2 n j l * p1 n l k)))) := by
            apply sumInt_congr; intro j; rw [sumInt_mul_right]
            apply sumInt_congr; intro r; exact Int.mul_assoc _ _ _
    _ = sumInt (D.rank n)
          (fun r => s1 n i r * sumInt (E.rank n)
            (fun j => s2 n r j * sumInt (D.rank n) (fun l => p2 n j l * p1 n l k))) := by
            rw [sumInt_comm]
            apply sumInt_congr; intro r; rw [← sumInt_mul_left]
    _ = sumInt (D.rank n) (fun r => s1 n i r * p1 n r k) := by
            apply sumInt_congr; intro r
            congr 1
            calc sumInt (E.rank n)
                  (fun j => s2 n r j * sumInt (D.rank n) (fun l => p2 n j l * p1 n l k))
                = sumInt (E.rank n)
                    (fun j => sumInt (D.rank n) (fun l => (s2 n r j * p2 n j l) * p1 n l k)) := by
                      apply sumInt_congr; intro j; rw [sumInt_mul_left]
                      apply sumInt_congr; intro l; exact (Int.mul_assoc _ _ _).symm
              _ = sumInt (D.rank n)
                    (fun l => sumInt (E.rank n) (fun j => s2 n r j * p2 n j l) * p1 n l k) := by
                      rw [sumInt_comm]
                      apply sumInt_congr; intro l; rw [← sumInt_mul_right]
              _ = sumInt (D.rank n) (fun l => if r.1 = l.1 then p1 n r k else 0) := by
                      apply sumInt_congr; intro l
                      rw [h2.2.2 n r l]
                      by_cases hrl : r = l
                      · subst hrl; simp
                      · have hv : r.1 ≠ l.1 := fun heq => hrl (Fin.ext heq)
                        simp [hrl, hv]
              _ = p1 n r k := sumInt_single_eq (D.rank n) r.1 r.2 (p1 n r k)
    _ = if i = k then 1 else 0 := h1.2.2 n i k

private theorem isFreeComplex_tensorS1 {C : RawComplex} (hC : IsFreeComplex C) :
    IsFreeComplex (tensorS1 C) := by
  intro n i k
  cases n with
  | zero =>
      dsimp [tensorS1]
      rw [sumInt_split (C.rank 1) (C.rank 0)]
      refine (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_).trans rfl
      · by_cases hi : i.1 < C.rank 2
        · rw [sumInt_congr (C.rank 1) (g := fun j => C.d 1 ⟨i.1, hi⟩ j * C.d 0 j k)]
          · exact hC 0 ⟨i.1, hi⟩ k
          · intro j; simp [hi, j.2]
        · exact sumInt_eq_zero _ _ (fun j => by simp [hi, j.2])
      · exact sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hnot])
  | succ m =>
      dsimp [tensorS1]
      rw [sumInt_split (C.rank (m + 2)) (C.rank (m + 1))]
      refine (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_).trans rfl
      · by_cases hi : i.1 < C.rank (m + 3)
        · by_cases hk : k.1 < C.rank (m + 1)
          · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => C.d (m + 2) ⟨i.1, hi⟩ j * C.d (m + 1) j ⟨k.1, hk⟩)]
            · exact hC (m + 1) ⟨i.1, hi⟩ ⟨k.1, hk⟩
            · intro j; simp [hi, hk, j.2]
          · exact sumInt_eq_zero _ _ (fun j => by simp [hi, hk, j.2])
        · exact sumInt_eq_zero _ _ (fun j => by simp [hi, j.2])
      · by_cases hi : i.1 < C.rank (m + 3)
        · exact sumInt_eq_zero _ _ (fun j => by
            have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
            simp [hi, hnot])
        · by_cases hk : k.1 < C.rank (m + 1)
          · exact sumInt_eq_zero _ _ (fun j => by
              have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
              simp [hi, hk, hnot])
          · let i' : Fin (C.rank (m + 2)) :=
              ⟨i.1 - C.rank (m + 3), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
            let k' : Fin (C.rank m) :=
              ⟨k.1 - C.rank (m + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.2⟩
            rw [sumInt_congr (C.rank (m + 1)) (g := fun j => C.d (m + 1) i' j * C.d m j k')]
            · exact hC m i' k'
            · intro j
              have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
              simp only [hi, hk, hnot, dite_false]
              have hsub : C.rank (m + 2) + j.1 - C.rank (m + 2) = j.1 := Nat.add_sub_cancel_left _ _
              congr 1
              · congr 1; exact Fin.ext hsub
              · congr 1; exact Fin.ext hsub

private theorem isRetractionPair_s1 (C : RawComplex) :
    IsRetractionPair (s1ProjMat C) (s1SectMat C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i k
    cases n with
    | zero =>
        dsimp [s1ProjMat, tensorS1]
        by_cases hi : i.1 < C.rank 1
        · rw [sumInt_congr (C.rank 1) (g := fun j => if i.1 = j.1 then C.d 0 ⟨i.1, hi⟩ k else 0)]
          · rw [sumInt_single_eq (C.rank 1) i.1 hi (C.d 0 ⟨i.1, hi⟩ k)]
            rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 ⟨i.1, hi⟩ k else 0)]
            · exact (sumInt_single (C.rank 0) k.1 k.2 (C.d 0 ⟨i.1, hi⟩ k)).symm
            · intro j
              by_cases hjk : j.1 = k.1
              · have hjeq : j = k := Fin.ext hjk
                subst hjeq; simp [hi]
              · simp [hi, hjk]
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = ⟨i.1, hi⟩ := Fin.ext hij.symm
              subst hjeq; simp [hi]
            · simp [hi, hij]
        · rw [sumInt_eq_zero _ _ (fun j => by simp [hi])]
          exact (sumInt_eq_zero _ _ (fun j => by simp [hi])).symm
    | succ m =>
        dsimp [s1ProjMat, tensorS1]
        rw [sumInt_split (C.rank (m + 1)) (C.rank m)]
        refine Eq.trans ?_ (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
          simp [hnot]))).symm
        rw [Int.add_zero]
        by_cases hi : i.1 < C.rank (m + 2)
        · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i.1 = j.1 then C.d (m + 1) ⟨i.1, hi⟩ k else 0)]
          · rw [sumInt_single_eq (C.rank (m + 2)) i.1 hi (C.d (m + 1) ⟨i.1, hi⟩ k)]
            rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) ⟨i.1, hi⟩ k else 0)]
            · exact (sumInt_single (C.rank (m + 1)) k.1 k.2 (C.d (m + 1) ⟨i.1, hi⟩ k)).symm
            · intro j
              by_cases hjk : j.1 = k.1
              · have hjeq : j = k := Fin.ext hjk
                subst hjeq; simp [hi, j.2]
              · simp [hi, hjk, j.2]
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = ⟨i.1, hi⟩ := Fin.ext hij.symm
              subst hjeq; simp [hi]
            · simp [hi, hij]
        · rw [sumInt_eq_zero _ _ (fun j => by simp [hi])]
          exact (sumInt_eq_zero _ _ (fun j => by simp [hi, j.2])).symm
  · intro n i k
    cases n with
    | zero =>
        dsimp [s1SectMat, tensorS1]
        rw [sumInt_split (C.rank 1) (C.rank 0)]
        refine (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero]
        rw [sumInt_congr (C.rank 1) (g := fun j => if i.1 = j.1 then C.d 0 i k else 0)]
        · rw [sumInt_single_eq (C.rank 1) i.1 i.2 (C.d 0 i k)]
          rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 i k else 0)]
          · exact (sumInt_single (C.rank 0) k.1 k.2 (C.d 0 i k)).symm
          · intro j
            by_cases hjk : j.1 = k.1
            · have hjeq : j = k := Fin.ext hjk
              subst hjeq; simp
            · simp [hjk]
        · intro j
          by_cases hij : i.1 = j.1
          · have hjeq : j = i := Fin.ext hij.symm
            subst hjeq; simp [j.2]
          · simp [hij, j.2]
    | succ m =>
        dsimp [s1SectMat, tensorS1]
        rw [sumInt_split (C.rank (m + 2)) (C.rank (m + 1))]
        refine (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero]
        by_cases hk : k.1 < C.rank (m + 1)
        · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i.1 = j.1 then C.d (m + 1) i ⟨k.1, hk⟩ else 0)]
          · rw [sumInt_single_eq (C.rank (m + 2)) i.1 i.2 (C.d (m + 1) i ⟨k.1, hk⟩)]
            rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) i ⟨k.1, hk⟩ else 0)]
            · exact (sumInt_single (C.rank (m + 1)) k.1 hk (C.d (m + 1) i ⟨k.1, hk⟩)).symm
            · intro j
              by_cases hjk : j.1 = k.1
              · have hjeq : j = ⟨k.1, hk⟩ := Fin.ext hjk
                subst hjeq; simp [hk]
              · simp [hk, hjk]
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = i := Fin.ext hij.symm
              subst hjeq; simp [hk, j.2]
            · simp [hk, hij, j.2]
        · rw [sumInt_eq_zero _ _ (fun j => by simp [hk, j.2])]
          exact (sumInt_eq_zero _ _ (fun j => by simp [hk])).symm
  · intro n i k
    cases n with
    | zero =>
        dsimp [s1SectMat, s1ProjMat, tensorS1]
        rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then (if i = k then 1 else 0) else 0)]
        · exact sumInt_single (C.rank 0) k.1 k.2 (if i = k then 1 else 0)
        · intro j
          by_cases hjk : j.1 = k.1
          · have hjeq : j = k := Fin.ext hjk
            subst hjeq
            by_cases hik : i = j
            · subst hik; simp
            · have hv : i.1 ≠ j.1 := fun heq => hik (Fin.ext heq)
              simp [hik, hv]
          · simp [hjk]
    | succ m =>
        dsimp [s1SectMat, s1ProjMat, tensorS1]
        rw [sumInt_split (C.rank (m + 1)) (C.rank m)]
        refine (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero]
        rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then (if i = k then 1 else 0) else 0)]
        · exact sumInt_single (C.rank (m + 1)) k.1 k.2 (if i = k then 1 else 0)
        · intro j
          by_cases hjk : j.1 = k.1
          · have hjeq : j = k := Fin.ext hjk
            subst hjeq
            by_cases hik : i = j
            · subst hik; simp [i.2]
            · have hv : i.1 ≠ j.1 := fun heq => hik (Fin.ext heq)
              simp [hik, hv, j.2]
          · simp [hjk, j.2]

private theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := by
  dsimp [altSign]
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

private theorem isFreeComplex_tensorInterval1 {C : RawComplex} (hC : IsFreeComplex C) :
    IsFreeComplex (tensorInterval1 C) := by
  intro n i k
  cases n with
  | zero =>
      dsimp [tensorInterval1]
      rw [sumInt_split (C.rank 1 + C.rank 1) (C.rank 0), sumInt_split (C.rank 1) (C.rank 1)]
      by_cases hi0 : i.1 < C.rank 2
      · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_) (d := 0) ?_).trans rfl
        · by_cases hk0 : k.1 < C.rank 0
          · rw [sumInt_congr (C.rank 1) (g := fun j => C.d 1 ⟨i.1, hi0⟩ j * C.d 0 j ⟨k.1, hk0⟩)]
            · exact hC 0 ⟨i.1, hi0⟩ ⟨k.1, hk0⟩
            · intro j; simp [hi0, hk0, j.2]
          · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hk0, j.2])
        · exact sumInt_eq_zero _ _ (fun j => by
            have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
            simp [hi0, hnot])
        · exact sumInt_eq_zero _ _ (fun j => by
            have hnot : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
            simp [hi0, hnot])
      · by_cases hi1 : i.1 < C.rank 2 + C.rank 2
        · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_) (d := 0) ?_).trans rfl
          · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1, j.2])
          · by_cases hk0 : k.1 < C.rank 0
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot0 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
                have hlt1 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := Nat.add_lt_add_left j.2 _
                simp [hi0, hi1, hk0, hnot0, hlt1])
            · let i' : Fin (C.rank 2) :=
                ⟨i.1 - C.rank 2, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
              let k' : Fin (C.rank 0) :=
                ⟨k.1 - C.rank 0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) k.2⟩
              rw [sumInt_congr (C.rank 1) (g := fun j => C.d 1 i' j * C.d 0 j k')]
              · exact hC 0 i' k'
              · intro j
                have hnot0 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
                have hlt1 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := Nat.add_lt_add_left j.2 _
                simp only [hi0, hi1, hk0, hnot0, hlt1, dite_false, dite_true]
                have hsub : C.rank 1 + j.1 - C.rank 1 = j.1 := Nat.add_sub_cancel_left _ _
                congr 1
                · congr 1; exact Fin.ext hsub
                · congr 1; exact Fin.ext hsub
          · exact sumInt_eq_zero _ _ (fun j => by
              have hnot0 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
              have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
              simp [hi0, hi1, hnot0, hnot1])
        · let i' : Fin (C.rank 1) :=
            ⟨i.1 - (C.rank 2 + C.rank 2), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2⟩
          by_cases hk0 : k.1 < C.rank 0
          · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq
                (c := -altSign 1 * C.d 0 i' ⟨k.1, hk0⟩) (d := 0) ?_ ?_)
                (d := C.d 0 i' ⟨k.1, hk0⟩ * (-altSign 0)) ?_).trans ?_
            · rw [sumInt_congr (C.rank 1) (g := fun j => if i'.1 = j.1 then -altSign 1 * C.d 0 i' ⟨k.1, hk0⟩ else 0)]
              · exact sumInt_single_eq (C.rank 1) i'.1 i'.2 _
              · intro j
                simp only [hi0, hi1, hk0, j.2, dite_false, dite_true]
                by_cases hij : i'.1 = j.1
                · have hjeq : j = i' := Fin.ext hij.symm
                  subst hjeq; simp [i']
                · simp [i', hij]
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot0 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
                have hlt1 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := Nat.add_lt_add_left j.2 _
                simp [hk0, hnot0, hlt1])
            · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 i' ⟨k.1, hk0⟩ * (-altSign 0) else 0)]
              · exact sumInt_single (C.rank 0) k.1 hk0 _
              · intro j
                have hnot0 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
                have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
                have hsub : C.rank 1 + C.rank 1 + j.1 - (C.rank 1 + C.rank 1) = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hk0, hnot0, hnot1, hsub, dite_false, ite_true]
                by_cases hjk : j.1 = k.1
                · have hjeq : j = ⟨k.1, hk0⟩ := Fin.ext hjk
                  subst hjeq
                  simp only [ite_false, ite_true]; rfl
                · simp [hjk]
            · rw [Int.add_zero, altSign_succ 0]; dsimp [altSign]; omega
          · let k' : Fin (C.rank 0) :=
              ⟨k.1 - C.rank 0, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) k.2⟩
            refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq
                (c := 0) (d := altSign 1 * C.d 0 i' k') ?_ ?_)
                (d := C.d 0 i' k' * altSign 0) ?_).trans ?_
            · exact sumInt_eq_zero _ _ (fun j => by simp [hk0, j.2])
            · rw [sumInt_congr (C.rank 1) (g := fun j => if i'.1 = j.1 then altSign 1 * C.d 0 i' k' else 0)]
              · exact sumInt_single_eq (C.rank 1) i'.1 i'.2 _
              · intro j
                have hnot0 : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
                have hlt1 : C.rank 1 + j.1 < C.rank 1 + C.rank 1 := Nat.add_lt_add_left j.2 _
                have hsub : C.rank 1 + j.1 - C.rank 1 = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hk0, hnot0, hlt1, hsub, dite_false, dite_true]
                by_cases hij : i'.1 = j.1
                · have hjeq : j = i' := Fin.ext hij.symm
                  subst hjeq
                  simp only [i', ite_false, ite_true]; rfl
                · simp [i', hij]
            · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k'.1 then C.d 0 i' k' * altSign 0 else 0)]
              · exact sumInt_single (C.rank 0) k'.1 k'.2 _
              · intro j
                have hnot0 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
                have hnot1 : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1 + C.rank 1) := by omega
                have hsub : C.rank 1 + C.rank 1 + j.1 - (C.rank 1 + C.rank 1) = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hk0, hnot0, hnot1, hsub, dite_false, ite_false]
                by_cases hjk : j.1 = k'.1
                · have hjeq : j = k' := Fin.ext hjk
                  subst hjeq
                  simp only [k', ite_true]; rfl
                · simp [k', hjk]
            · rw [Int.zero_add, altSign_succ 0]; dsimp [altSign]; omega
  | succ m =>
      dsimp [tensorInterval1]
      rw [sumInt_split (C.rank (m + 2) + C.rank (m + 2)) (C.rank (m + 1)),
        sumInt_split (C.rank (m + 2)) (C.rank (m + 2))]
      by_cases hi0 : i.1 < C.rank (m + 3)
      · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_) (d := 0) ?_).trans rfl
        · by_cases hk0 : k.1 < C.rank (m + 1)
          · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => C.d (m + 2) ⟨i.1, hi0⟩ j * C.d (m + 1) j ⟨k.1, hk0⟩)]
            · exact hC (m + 1) ⟨i.1, hi0⟩ ⟨k.1, hk0⟩
            · intro j; simp [hi0, hk0, j.2]
          · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hk0, j.2])
        · exact sumInt_eq_zero _ _ (fun j => by
            have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
            simp [hi0, hnot])
        · exact sumInt_eq_zero _ _ (fun j => by
            have hnot : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
            simp [hi0, hnot])
      · by_cases hi1 : i.1 < C.rank (m + 3) + C.rank (m + 3)
        · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_) (d := 0) ?_).trans rfl
          · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1, j.2])
          · by_cases hk0 : k.1 < C.rank (m + 1)
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                simp [hi0, hi1, hk0, hnot0, hlt1])
            · by_cases hk1 : k.1 < C.rank (m + 1) + C.rank (m + 1)
              · let i' : Fin (C.rank (m + 3)) :=
                  ⟨i.1 - C.rank (m + 3), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
                let k' : Fin (C.rank (m + 1)) :=
                  ⟨k.1 - C.rank (m + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) hk1⟩
                rw [sumInt_congr (C.rank (m + 2)) (g := fun j => C.d (m + 2) i' j * C.d (m + 1) j k')]
                · exact hC (m + 1) i' k'
                · intro j
                  have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                  simp only [hi0, hi1, hk0, hk1, hnot0, hlt1, dite_false, dite_true]
                  have hsub : C.rank (m + 2) + j.1 - C.rank (m + 2) = j.1 := Nat.add_sub_cancel_left _ _
                  congr 1
                  · congr 1; exact Fin.ext hsub
                  · congr 1; exact Fin.ext hsub
              · exact sumInt_eq_zero _ _ (fun j => by
                  have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                  simp [hi0, hi1, hk0, hk1, hnot0, hlt1])
          · exact sumInt_eq_zero _ _ (fun j => by
              have hnot0 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
              have hnot1 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2)) := by omega
              simp [hi0, hi1, hnot0, hnot1])
        · let i' : Fin (C.rank (m + 2)) :=
            ⟨i.1 - (C.rank (m + 3) + C.rank (m + 3)), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2⟩
          by_cases hk0 : k.1 < C.rank (m + 1)
          · refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq
                (c := -altSign (m + 2) * C.d (m + 1) i' ⟨k.1, hk0⟩) (d := 0) ?_ ?_)
                (d := C.d (m + 1) i' ⟨k.1, hk0⟩ * (-altSign (m + 1))) ?_).trans ?_
            · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i'.1 = j.1 then -altSign (m + 2) * C.d (m + 1) i' ⟨k.1, hk0⟩ else 0)]
              · exact sumInt_single_eq (C.rank (m + 2)) i'.1 i'.2 _
              · intro j
                simp only [hi0, hi1, hk0, j.2, dite_false, dite_true]
                by_cases hij : i'.1 = j.1
                · have hjeq : j = i' := Fin.ext hij.symm
                  subst hjeq; simp [i']
                · simp [i', hij]
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                simp [hk0, hnot0, hlt1])
            · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) i' ⟨k.1, hk0⟩ * (-altSign (m + 1)) else 0)]
              · exact sumInt_single (C.rank (m + 1)) k.1 hk0 _
              · intro j
                have hnot0 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                have hnot1 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2)) := by omega
                have hsub : C.rank (m + 2) + C.rank (m + 2) + j.1 - (C.rank (m + 2) + C.rank (m + 2)) = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hk0, hnot0, hnot1, hsub, dite_false, ite_true]
                by_cases hjk : j.1 = k.1
                · have hjeq : j = ⟨k.1, hk0⟩ := Fin.ext hjk
                  subst hjeq
                  simp only [ite_false, ite_true]; rfl
                · simp [hjk]
            · rw [Int.add_zero, altSign_succ (m + 1)]; dsimp [altSign]; split <;> omega
          · by_cases hk1 : k.1 < C.rank (m + 1) + C.rank (m + 1)
            · let k' : Fin (C.rank (m + 1)) :=
                ⟨k.1 - C.rank (m + 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk0) hk1⟩
              refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq
                  (c := 0) (d := altSign (m + 2) * C.d (m + 1) i' k') ?_ ?_)
                  (d := C.d (m + 1) i' k' * altSign (m + 1)) ?_).trans ?_
              · exact sumInt_eq_zero _ _ (fun j => by simp [hk0, j.2])
              · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i'.1 = j.1 then altSign (m + 2) * C.d (m + 1) i' k' else 0)]
                · exact sumInt_single_eq (C.rank (m + 2)) i'.1 i'.2 _
                · intro j
                  have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                  have hsub : C.rank (m + 2) + j.1 - C.rank (m + 2) = j.1 := Nat.add_sub_cancel_left _ _
                  simp only [hi0, hi1, hk0, hk1, hnot0, hlt1, hsub, dite_false, dite_true]
                  by_cases hij : i'.1 = j.1
                  · have hjeq : j = i' := Fin.ext hij.symm
                    subst hjeq
                    simp only [i', ite_false, ite_true]; rfl
                  · simp [i', hij]
              · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k'.1 then C.d (m + 1) i' k' * altSign (m + 1) else 0)]
                · exact sumInt_single (C.rank (m + 1)) k'.1 k'.2 _
                · intro j
                  have hnot0 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hnot1 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2)) := by omega
                  have hsub : C.rank (m + 2) + C.rank (m + 2) + j.1 - (C.rank (m + 2) + C.rank (m + 2)) = j.1 := Nat.add_sub_cancel_left _ _
                  simp only [hi0, hi1, hk0, hk1, hnot0, hnot1, hsub, dite_false, ite_false, dite_true]
                  by_cases hjk : j.1 = k'.1
                  · have hjeq : j = k' := Fin.ext hjk
                    subst hjeq
                    simp only [k', ite_true]; rfl
                  · simp [k', hjk]
              · rw [Int.zero_add, altSign_succ (m + 1)]; dsimp [altSign]; split <;> omega
            · let k' : Fin (C.rank m) :=
                ⟨k.1 - (C.rank (m + 1) + C.rank (m + 1)), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk1) k.2⟩
              refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (c := 0) (d := 0) ?_ ?_) (d := 0) ?_).trans rfl
              · exact sumInt_eq_zero _ _ (fun j => by simp [hk0, j.2])
              · exact sumInt_eq_zero _ _ (fun j => by
                  have hnot0 : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hlt1 : C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2) := Nat.add_lt_add_left j.2 _
                  simp [hk0, hk1, hnot0, hlt1])
              · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => C.d (m + 1) i' j * C.d m j k')]
                · exact hC m i' k'
                · intro j
                  have hnot0 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
                  have hnot1 : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2) + C.rank (m + 2)) := by omega
                  have hsub : C.rank (m + 2) + C.rank (m + 2) + j.1 - (C.rank (m + 2) + C.rank (m + 2)) = j.1 := Nat.add_sub_cancel_left _ _
                  simp only [hi0, hi1, hk0, hk1, hnot0, hnot1, dite_false, ite_false]
                  congr 1
                  · congr 1; exact Fin.ext hsub
                  · congr 1; exact Fin.ext hsub

private theorem isRetractionPair_interval1 (C : RawComplex) :
    IsRetractionPair (int1ProjMat C) (int1SectMat C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n i k
    cases n with
    | zero =>
        dsimp [int1ProjMat, tensorInterval1]
        rw [sumInt_split (C.rank 0) (C.rank 0)]
        by_cases hi0 : i.1 < C.rank 1
        · rw [sumInt_congr (C.rank 1) (g := fun j => if i.1 = j.1 then C.d 0 ⟨i.1, hi0⟩ k else 0)]
          · rw [sumInt_single_eq (C.rank 1) i.1 hi0 (C.d 0 ⟨i.1, hi0⟩ k)]
            refine Eq.trans (Int.add_zero _).symm (sumInt_add_eq_of_eq (c := C.d 0 ⟨i.1, hi0⟩ k) (d := 0) ?_ ?_).symm
            · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 ⟨i.1, hi0⟩ k else 0)]
              · exact sumInt_single (C.rank 0) k.1 k.2 _
              · intro j
                by_cases hjk : j.1 = k.1
                · have hjeq : j = k := Fin.ext hjk
                  subst hjeq; simp [hi0, j.2]
                · simp [hi0, hjk, j.2]
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
                simp [hi0, hnot])
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = ⟨i.1, hi0⟩ := Fin.ext hij.symm
              subst hjeq; simp [hi0]
            · simp [hi0, hij]
        · by_cases hi1 : i.1 < C.rank 1 + C.rank 1
          · let i' : Fin (C.rank 1) :=
              ⟨i.1 - C.rank 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
            rw [sumInt_congr (C.rank 1) (g := fun j => if i'.1 = j.1 then C.d 0 i' k else 0)]
            · rw [sumInt_single_eq (C.rank 1) i'.1 i'.2 _]
              refine Eq.trans (Int.zero_add _).symm (sumInt_add_eq_of_eq (c := 0) (d := C.d 0 i' k) ?_ ?_).symm
              · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1, j.2])
              · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 i' k else 0)]
                · exact sumInt_single (C.rank 0) k.1 k.2 _
                · intro j
                  have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
                  have hsub : C.rank 0 + j.1 - C.rank 0 = j.1 := Nat.add_sub_cancel_left _ _
                  simp only [hi0, hi1, hnot, hsub, dite_false, dite_true, ite_false]
                  by_cases hjk : j.1 = k.1
                  · have hjeq : j = k := Fin.ext hjk
                    subst hjeq
                    simp only [ite_true, Int.mul_one]; rfl
                  · simp [hjk]
            · intro j
              simp only [hi0, hi1, ite_false, ite_true]
              by_cases hij : i'.1 = j.1
              · have hjeq : j = i' := Fin.ext hij.symm
                subst hjeq; simp [i']
              · simp [i', hij]
          · rw [sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1])]
            let i' : Fin (C.rank 0) :=
              ⟨i.1 - (C.rank 1 + C.rank 1), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2⟩
            refine Eq.trans ?_ (sumInt_add_eq_of_eq
                (c := if i'.1 = k.1 then -altSign 0 else 0)
                (d := if i'.1 = k.1 then altSign 0 else 0) ?_ ?_).symm
            · by_cases hik : i'.1 = k.1 <;> simp [hik] <;> omega
            · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then (if i'.1 = k.1 then -altSign 0 else 0) else 0)]
              · exact sumInt_single (C.rank 0) k.1 k.2 _
              · intro j
                simp only [hi0, hi1, j.2, dite_false, ite_true]
                by_cases hjk : j.1 = k.1
                · rw [hjk]; by_cases hik : i'.1 = k.1 <;> simp [i', hik]
                · simp [hjk]
            · rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then (if i'.1 = k.1 then altSign 0 else 0) else 0)]
              · exact sumInt_single (C.rank 0) k.1 k.2 _
              · intro j
                have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
                have hsub : C.rank 0 + j.1 - C.rank 0 = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hnot, hsub, dite_false, ite_false]
                by_cases hjk : j.1 = k.1
                · rw [hjk]; by_cases hik : i'.1 = k.1 <;> simp [i', hik]
                · simp [hjk]
    | succ m =>
        dsimp [int1ProjMat, tensorInterval1]
        rw [sumInt_split (C.rank (m + 1) + C.rank (m + 1)) (C.rank m),
          sumInt_split (C.rank (m + 1)) (C.rank (m + 1))]
        refine Eq.trans ?_ (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot0 : ¬ (C.rank (m + 1) + C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
          have hnot1 : ¬ (C.rank (m + 1) + C.rank (m + 1) + j.1 < C.rank (m + 1) + C.rank (m + 1)) := by omega
          simp [hnot0, hnot1]))).symm
        rw [Int.add_zero]
        by_cases hi0 : i.1 < C.rank (m + 2)
        · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i.1 = j.1 then C.d (m + 1) ⟨i.1, hi0⟩ k else 0)]
          · rw [sumInt_single_eq (C.rank (m + 2)) i.1 hi0 _]
            refine Eq.trans (Int.add_zero _).symm (sumInt_add_eq_of_eq (c := C.d (m + 1) ⟨i.1, hi0⟩ k) (d := 0) ?_ ?_).symm
            · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) ⟨i.1, hi0⟩ k else 0)]
              · exact sumInt_single (C.rank (m + 1)) k.1 k.2 _
              · intro j
                by_cases hjk : j.1 = k.1
                · have hjeq : j = k := Fin.ext hjk
                  subst hjeq; simp [hi0, j.2]
                · simp [hi0, hjk, j.2]
            · exact sumInt_eq_zero _ _ (fun j => by
                have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
                simp [hi0, hnot])
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = ⟨i.1, hi0⟩ := Fin.ext hij.symm
              subst hjeq; simp [hi0]
            · simp [hi0, hij]
        · by_cases hi1 : i.1 < C.rank (m + 2) + C.rank (m + 2)
          · let i' : Fin (C.rank (m + 2)) :=
              ⟨i.1 - C.rank (m + 2), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi0) hi1⟩
            rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i'.1 = j.1 then C.d (m + 1) i' k else 0)]
            · rw [sumInt_single_eq (C.rank (m + 2)) i'.1 i'.2 _]
              refine Eq.trans (Int.zero_add _).symm (sumInt_add_eq_of_eq (c := 0) (d := C.d (m + 1) i' k) ?_ ?_).symm
              · exact sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1, j.2])
              · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) i' k else 0)]
                · exact sumInt_single (C.rank (m + 1)) k.1 k.2 _
                · intro j
                  have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
                  have hlt1 : C.rank (m + 1) + j.1 < C.rank (m + 1) + C.rank (m + 1) := Nat.add_lt_add_left j.2 _
                  have hsub : C.rank (m + 1) + j.1 - C.rank (m + 1) = j.1 := Nat.add_sub_cancel_left _ _
                  simp only [hi0, hi1, hnot, hlt1, hsub, dite_false, dite_true, ite_false, ite_true]
                  by_cases hjk : j.1 = k.1
                  · have hjeq : j = k := Fin.ext hjk
                    subst hjeq
                    simp only [ite_true, Int.mul_one]; rfl
                  · simp [hjk]
            · intro j
              simp only [hi0, hi1, ite_false, ite_true]
              by_cases hij : i'.1 = j.1
              · have hjeq : j = i' := Fin.ext hij.symm
                subst hjeq; simp [i']
              · simp [i', hij]
          · rw [sumInt_eq_zero _ _ (fun j => by simp [hi0, hi1])]
            let i' : Fin (C.rank (m + 1)) :=
              ⟨i.1 - (C.rank (m + 2) + C.rank (m + 2)), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) i.2⟩
            refine Eq.trans ?_ (sumInt_add_eq_of_eq
                (c := if i'.1 = k.1 then -altSign (m + 1) else 0)
                (d := if i'.1 = k.1 then altSign (m + 1) else 0) ?_ ?_).symm
            · by_cases hik : i'.1 = k.1 <;> simp [hik] <;> omega
            · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then (if i'.1 = k.1 then -altSign (m + 1) else 0) else 0)]
              · exact sumInt_single (C.rank (m + 1)) k.1 k.2 _
              · intro j
                simp only [hi0, hi1, j.2, dite_false, ite_true]
                by_cases hjk : j.1 = k.1
                · rw [hjk]; by_cases hik : i'.1 = k.1 <;> simp [i', hik]
                · simp [hjk]
            · rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then (if i'.1 = k.1 then altSign (m + 1) else 0) else 0)]
              · exact sumInt_single (C.rank (m + 1)) k.1 k.2 _
              · intro j
                have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
                have hlt1 : C.rank (m + 1) + j.1 < C.rank (m + 1) + C.rank (m + 1) := Nat.add_lt_add_left j.2 _
                have hsub : C.rank (m + 1) + j.1 - C.rank (m + 1) = j.1 := Nat.add_sub_cancel_left _ _
                simp only [hi0, hi1, hnot, hlt1, hsub, dite_false, ite_false, dite_true, ite_true]
                by_cases hjk : j.1 = k.1
                · rw [hjk]; by_cases hik : i'.1 = k.1 <;> simp [i', hik]
                · simp [hjk]
  · intro n i k
    cases n with
    | zero =>
        dsimp [int1SectMat, tensorInterval1]
        rw [sumInt_split (C.rank 1 + C.rank 1) (C.rank 0), sumInt_split (C.rank 1) (C.rank 1)]
        refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hnot]))) (d := 0) (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank 1 + C.rank 1 + j.1 < C.rank 1) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero, Int.add_zero]
        by_cases hk0 : k.1 < C.rank 0
        · rw [sumInt_congr (C.rank 1) (g := fun j => if i.1 = j.1 then C.d 0 i ⟨k.1, hk0⟩ else 0)]
          · rw [sumInt_single_eq (C.rank 1) i.1 i.2 _]
            rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then C.d 0 i ⟨k.1, hk0⟩ else 0)]
            · exact (sumInt_single (C.rank 0) k.1 hk0 _).symm
            · intro j
              by_cases hjk : j.1 = k.1
              · have hjeq : j = ⟨k.1, hk0⟩ := Fin.ext hjk
                subst hjeq; simp [hk0]
              · simp [hk0, hjk]
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = i := Fin.ext hij.symm
              subst hjeq; simp [hk0, j.2]
            · simp [hk0, hij, j.2]
        · rw [sumInt_eq_zero _ _ (fun j => by simp [hk0, j.2])]
          exact (sumInt_eq_zero _ _ (fun j => by simp [hk0])).symm
    | succ m =>
        dsimp [int1SectMat, tensorInterval1]
        rw [sumInt_split (C.rank (m + 2) + C.rank (m + 2)) (C.rank (m + 1)),
          sumInt_split (C.rank (m + 2)) (C.rank (m + 2))]
        refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
          simp [hnot]))) (d := 0) (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 2) + C.rank (m + 2) + j.1 < C.rank (m + 2)) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero, Int.add_zero]
        by_cases hk0 : k.1 < C.rank (m + 1)
        · rw [sumInt_congr (C.rank (m + 2)) (g := fun j => if i.1 = j.1 then C.d (m + 1) i ⟨k.1, hk0⟩ else 0)]
          · rw [sumInt_single_eq (C.rank (m + 2)) i.1 i.2 _]
            rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then C.d (m + 1) i ⟨k.1, hk0⟩ else 0)]
            · exact (sumInt_single (C.rank (m + 1)) k.1 hk0 _).symm
            · intro j
              by_cases hjk : j.1 = k.1
              · have hjeq : j = ⟨k.1, hk0⟩ := Fin.ext hjk
                subst hjeq; simp [hk0]
              · simp [hk0, hjk]
          · intro j
            by_cases hij : i.1 = j.1
            · have hjeq : j = i := Fin.ext hij.symm
              subst hjeq; simp [hk0, j.2]
            · simp [hk0, hij, j.2]
        · rw [sumInt_eq_zero _ _ (fun j => by simp [hk0, j.2])]
          exact (sumInt_eq_zero _ _ (fun j => by simp [hk0])).symm
  · intro n i k
    cases n with
    | zero =>
        dsimp [int1SectMat, int1ProjMat, tensorInterval1]
        rw [sumInt_split (C.rank 0) (C.rank 0)]
        refine (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank 0 + j.1 < C.rank 0) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero]
        rw [sumInt_congr (C.rank 0) (g := fun j => if j.1 = k.1 then (if i = k then 1 else 0) else 0)]
        · exact sumInt_single (C.rank 0) k.1 k.2 _
        · intro j
          by_cases hjk : j.1 = k.1
          · have hjeq : j = k := Fin.ext hjk
            subst hjeq
            by_cases hik : i = j
            · subst hik; simp [i.2]
            · have hv : i.1 ≠ j.1 := fun heq => hik (Fin.ext heq)
              simp [hik, hv, j.2]
          · simp [hjk, j.2]
    | succ m =>
        dsimp [int1SectMat, int1ProjMat, tensorInterval1]
        rw [sumInt_split (C.rank (m + 1) + C.rank (m + 1)) (C.rank m),
          sumInt_split (C.rank (m + 1)) (C.rank (m + 1))]
        refine (sumInt_add_eq_of_eq (sumInt_add_eq_of_eq (d := 0) rfl (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
          simp [hnot]))) (d := 0) (sumInt_eq_zero _ _ (fun j => by
          have hnot : ¬ (C.rank (m + 1) + C.rank (m + 1) + j.1 < C.rank (m + 1)) := by omega
          simp [hnot]))).trans ?_
        rw [Int.add_zero, Int.add_zero]
        rw [sumInt_congr (C.rank (m + 1)) (g := fun j => if j.1 = k.1 then (if i = k then 1 else 0) else 0)]
        · exact sumInt_single (C.rank (m + 1)) k.1 k.2 _
        · intro j
          by_cases hjk : j.1 = k.1
          · have hjeq : j = k := Fin.ext hjk
            subst hjeq
            by_cases hik : i = j
            · subst hik; simp [i.2]
            · have hv : i.1 ≠ j.1 := fun heq => hik (Fin.ext heq)
              simp [hik, hv, j.2]
          · simp [hjk, j.2]

private theorem part3_products (C : RawComplex) (k : Nat) (hC : IsFreeComplex C) :
    IsFreeComplex (tensorTorus C k) ∧
    IsRetractionPair (torusProjMat C k) (torusSectMat C k) ∧
    IsFreeComplex (tensorInterval C k) ∧
    IsRetractionPair (intervalProjMat C k) (intervalSectMat C k) ∧
    IsFreeComplex (tensorEuclid C k) ∧
    IsRetractionPair (euclidProjMat C k) (euclidSectMat C k) := by
  induction k with
  | zero =>
      exact ⟨hC, isRetractionPair_id C, hC, isRetractionPair_id C, hC, isRetractionPair_id C⟩
  | succ k ih =>
      rcases ih with ⟨htC, htR, hiC, hiR, _, _⟩
      refine ⟨isFreeComplex_tensorS1 htC,
              isRetractionPair_comp htR (isRetractionPair_s1 (tensorTorus C k)),
              isFreeComplex_tensorInterval1 hiC,
              isRetractionPair_comp hiR (isRetractionPair_interval1 (tensorInterval C k)),
              hC, isRetractionPair_id C⟩

private theorem isFreeComplex_manolescu : IsFreeComplex manolescuComplex := by
  intro n i k
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      cases n with
      | zero => exact Fin.elim0 k
      | succ n =>
          cases n with
          | zero => exact Fin.elim0 k
          | succ n =>
              cases n with
              | zero => exact Fin.elim0 k
              | succ n => exact Fin.elim0 i

private theorem isCocycle_delta5 : IsCocycle manolescuComplex z2Group 4 delta5 := by
  funext i
  rfl

private theorem not_cohomologous_delta5_zero :
    ¬ Cohomologous manolescuComplex z2Group 4 delta5 (fun _ => false) := by
  rintro ⟨β, hβ⟩
  have h0 := congrFun hβ ⟨0, Nat.zero_lt_one⟩
  dsimp [evalD, manolescuComplex, AbGroup.sumFin, z2Group, delta5] at h0
  cases h0

private theorem manolescu_lifts_iff (S : ShortExactZ2) :
    CohomologyLiftsToTheta S manolescuComplex delta5 ↔ HasOrderTwoLift S := by
  constructor
  · rintro ⟨γ, hγ, ⟨β, hβ⟩⟩
    have h0 : false = xor (S.mu (γ ⟨0, Nat.zero_lt_one⟩)) true := congrFun hβ ⟨0, Nat.zero_lt_one⟩
    have hmu : S.mu (γ ⟨0, Nat.zero_lt_one⟩) = true := by
      cases hx : S.mu (γ ⟨0, Nat.zero_lt_one⟩)
      · rw [hx] at h0; cases h0
      · rfl
    have h2 : S.Theta.add S.Theta.zero (S.Theta.add (S.Theta.add S.Theta.zero (γ ⟨0, Nat.zero_lt_one⟩)) (γ ⟨0, Nat.zero_lt_one⟩)) = S.Theta.zero :=
      congrFun hγ ⟨0, Nat.zero_lt_one⟩
    rw [S.Theta.zero_add, S.Theta.zero_add] at h2
    exact ⟨γ ⟨0, Nat.zero_lt_one⟩, hmu, h2⟩
  · rintro ⟨x, hx, h2x⟩
    refine ⟨fun _ => x, ?_, fun j => Fin.elim0 j, ?_⟩
    · funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      change S.Theta.add S.Theta.zero (S.Theta.add (S.Theta.add S.Theta.zero x) x) = S.Theta.zero
      rw [S.Theta.zero_add, S.Theta.zero_add]
      exact h2x
    · funext i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi
      change false = xor (S.mu x) true
      rw [hx]
      rfl

private theorem isFreeComplex_e8 : IsFreeComplex e8Complex := by
  intro n i k
  exact sumInt_eq_zero (e8Complex.rank (n + 1)) _ (fun _ => rfl)

private theorem isCocycle_delta4 : IsCocycle e8Complex z2Group 4 delta4 := by
  funext i
  exact Fin.elim0 i

private theorem not_cohomologous_delta4_zero :
    ¬ Cohomologous e8Complex z2Group 4 delta4 (fun _ => false) := by
  rintro ⟨β, hβ⟩
  have h0 := congrFun hβ ⟨0, Nat.zero_lt_one⟩
  dsimp [evalD, e8Complex, AbGroup.sumFin, z2Group, delta4] at h0
  cases h0

private theorem e8_lifts (S : ShortExactZ2) :
    CohomologyLiftsToTheta S e8Complex delta4 := by
  rcases S.mu_surj with ⟨x1, hx1⟩
  refine ⟨fun _ => x1, ?_, fun j => Fin.elim0 j, ?_⟩
  · funext i
    exact Fin.elim0 i
  · funext i
    dsimp [evalD, e8Complex, AbGroup.sumFin, z2Group, delta4]
    rw [hx1]
    rfl

end OMA.P_mo_385189

theorem OMA.solution : type_of% @OMA.S_mo_385189.main := by
  open OMA.S_mo_385189 OMA.P_mo_385189 in
  refine ⟨part1_splitting, ⟨cohomologyLiftsToTheta_iff_bocksteinVanishes, retraction_reflects⟩,
    part3_products, ?_, ?_⟩
  · refine ⟨isFreeComplex_manolescu, isCocycle_delta5, not_cohomologous_delta5_zero,
      manolescu_lifts_iff, ?_⟩
    intro S k hno
    rcases part3_products manolescuComplex k isFreeComplex_manolescu with
      ⟨htC, htR, hiC, hiR, heC, heR⟩
    have hnotM : ¬ CohomologyLiftsToTheta S manolescuComplex delta5 :=
      fun h => hno ((manolescu_lifts_iff S).mp h)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hnotM ((retraction_reflects S manolescuComplex (tensorTorus manolescuComplex k)
        (torusProjMat manolescuComplex k) (torusSectMat manolescuComplex k) delta5
        isFreeComplex_manolescu htC htR isCocycle_delta5).2.mp h)
    · intro h
      exact hnotM ((retraction_reflects S manolescuComplex (tensorInterval manolescuComplex k)
        (intervalProjMat manolescuComplex k) (intervalSectMat manolescuComplex k) delta5
        isFreeComplex_manolescu hiC hiR isCocycle_delta5).2.mp h)
    · intro h
      exact hnotM ((retraction_reflects S manolescuComplex (tensorEuclid manolescuComplex k)
        (euclidProjMat manolescuComplex k) (euclidSectMat manolescuComplex k) delta5
        isFreeComplex_manolescu heC heR isCocycle_delta5).2.mp h)
  · refine ⟨isFreeComplex_e8, isCocycle_delta4, not_cohomologous_delta4_zero, ?_⟩
    intro S k hk
    rcases part3_products e8Complex k isFreeComplex_e8 with
      ⟨htC, htR, hiC, hiR, heC, heR⟩
    have htRef := retraction_reflects S e8Complex (tensorTorus e8Complex k)
      (torusProjMat e8Complex k) (torusSectMat e8Complex k) delta4
      isFreeComplex_e8 htC htR isCocycle_delta4
    have hiRef := retraction_reflects S e8Complex (tensorInterval e8Complex k)
      (intervalProjMat e8Complex k) (intervalSectMat e8Complex k) delta4
      isFreeComplex_e8 hiC hiR isCocycle_delta4
    have heRef := retraction_reflects S e8Complex (tensorEuclid e8Complex k)
      (euclidProjMat e8Complex k) (euclidSectMat e8Complex k) delta4
      isFreeComplex_e8 heC heR isCocycle_delta4
    exact ⟨by omega,
      fun h => not_cohomologous_delta4_zero (htRef.1.mp h), htRef.2.mpr (e8_lifts S),
      fun h => not_cohomologous_delta4_zero (hiRef.1.mp h), hiRef.2.mpr (e8_lifts S),
      fun h => not_cohomologous_delta4_zero (heRef.1.mp h), heRef.2.mpr (e8_lifts S)⟩
