import OMAStatements.S_mo_294820

/-!
# Proof of `mo-294820`: Smoothness of `M_X(0, H, 1)` on a K3 Surface

Complete constructive, choice-free (`[propext, Quot.sound]`) first-principles proof in pure
`Mathlib.Init`:
1. Constructive Gaussian elimination (`m < n -> exists nontrivial kernel`), non-degenerate pairing
   dimension equality (`n = m`), and Mukai trace-scalar duality (`dualTrace P e` surjective for
   `e != 0`, bijective with trivial kernel when `m = 1`);
2. Torsion-to-domain vanishing (`tr_loc = 0`), 2-term resolution supertrace vanishing
   (`superTr(I_r, I_r) = 0`), and explicit `F_2` simultaneous witness;
3. Picard rank 1 irreducibility of `v = (0, 1, 1)` and finite-dimensional Schur simplicity;
4. Vanishing of `ob(E)`, smoothness `dimM = d1`, and dimension `H^2 + 2 = 2g` for `M_X(0, H, 1)`.
-/

namespace OMA.S_mo_294820

/-! ### Section 1: Field Arithmetic & `finSum` Linearity -/

private theorem f_add_zero {K : Type} (F : FieldData K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg {K : Type} (F : FieldData K) (a : K) :
    F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_neg_zero {K : Type} (F : FieldData K) : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [f_add_zero] at h
  exact h


private theorem f_neg_add {K : Type} (F : FieldData K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have hsum : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) = F.zero := by
    calc F.add (F.add (F.neg a) (F.neg b)) (F.add a b)
        = F.add (F.neg a) (F.add (F.neg b) (F.add a b)) := F.add_assoc _ _ _
      _ = F.add (F.neg a) (F.add (F.neg b) (F.add b a)) := by rw [F.add_comm a b]
      _ = F.add (F.neg a) (F.add (F.add (F.neg b) b) a) := by rw [← F.add_assoc (F.neg b)]
      _ = F.add (F.neg a) a := by rw [F.add_left_neg, F.zero_add]
      _ = F.zero := F.add_left_neg a
  have h2 := congrArg (fun z => F.add z (F.neg (F.add a b))) hsum
  rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at h2
  exact h2.symm

private theorem f_right_distrib {K : Type} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_one {K : Type} (F : FieldData K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_mul_zero {K : Type} (F : FieldData K) (a : K) : F.mul a F.zero = F.zero := by
  have h : F.mul a (F.add F.zero F.zero) = F.add (F.mul a F.zero) (F.mul a F.zero) :=
    F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2.symm

private theorem f_zero_mul {K : Type} (F : FieldData K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_mul_neg_right {K : Type} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a (F.neg b)) (F.mul a b) = F.zero := by
    rw [← F.left_distrib, F.add_left_neg, f_mul_zero]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a b))) h
  rw [F.add_assoc, f_add_right_neg, f_add_zero, F.zero_add] at h2
  exact h2

private theorem f_mul_neg_left {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg_right, F.mul_comm]

private theorem f_inv_mul_cancel {K : Type} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem f_mul_eq_zero_right {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (h : F.mul a b = F.zero) : b = F.zero := by
  have h2 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h2
  exact h2

private theorem finSum_congr {K : Type} (F : FieldData K) :
    ∀ {n : Nat} {f g : Fin n → K}, (∀ i, f i = g i) → finSum F f = finSum F g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp only [finSum]
      rw [finSum_congr F (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero {K : Type} (F : FieldData K) :
    ∀ (n : Nat), finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by
      dsimp only [finSum]
      rw [finSum_zero F n, F.zero_add]

private theorem finSum_add {K : Type} (F : FieldData K) :
    ∀ {n : Nat} (f g : Fin n → K),
      finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                       (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
      calc F.add (F.add (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                        (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                 (F.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))
          = F.add (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                  (F.add (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (F.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))) :=
            F.add_assoc _ _ _
        _ = F.add (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                  (F.add (f ⟨n, Nat.lt_succ_self n⟩)
                         (F.add (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                                (g ⟨n, Nat.lt_succ_self n⟩))) := by
            rw [← F.add_assoc (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
                F.add_comm (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
                F.add_assoc]
        _ = F.add (F.add (finSum F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (f ⟨n, Nat.lt_succ_self n⟩))
                  (F.add (finSum F (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                         (g ⟨n, Nat.lt_succ_self n⟩)) :=
            (F.add_assoc _ _ _).symm

private theorem finSum_neg {K : Type} (F : FieldData K) :
    ∀ {n : Nat} (f : Fin n → K),
      F.neg (finSum F f) = finSum F (fun i => F.neg (f i))
  | 0, _ => f_neg_zero F
  | n + 1, f => by
      dsimp only [finSum]
      rw [f_neg_add, finSum_neg F (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_smul {K : Type} (F : FieldData K) (c : K) :
    ∀ {n : Nat} (f : Fin n → K),
      finSum F (fun i => F.mul c (f i)) = F.mul c (finSum F f)
  | 0, _ => (f_mul_zero F c).symm
  | n + 1, f => by
      dsimp only [finSum]
      rw [finSum_smul F c (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
          ← F.left_distrib]


/-! ### Section 2: Standard Basis, Skip Index Embedding, and Constructive Gaussian Elimination -/

private def stdBasis {K : Type} (F : FieldData K) (n : Nat) (j : Fin n) : Vec K n :=
  fun i => if i.val = j.val then F.one else F.zero

private theorem stdBasis_ne_zero {K : Type} (F : FieldData K) {n : Nat} (j : Fin n) :
    stdBasis F n j ≠ vecZero F n := by
  intro h
  have hj := congrFun h j
  dsimp only [stdBasis, vecZero] at hj
  rw [if_pos rfl] at hj
  exact F.zero_ne_one hj.symm

/-- Embedding `Fin n -> Fin (n + 1)` skipping index `p : Fin (n + 1)`. -/
private def skipFin {n : Nat} (p : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < p.val then ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

private theorem skipFin_ne {n : Nat} (p : Fin (n + 1)) (k : Fin n) : skipFin p k ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [skipFin] at hv
  by_cases hlt : k.val < p.val
  · rw [if_pos hlt] at hv; dsimp only at hv; omega
  · rw [if_neg hlt] at hv; dsimp only at hv; omega

private theorem skipFin_inj {n : Nat} (p : Fin (n + 1)) {k1 k2 : Fin n}
    (h : skipFin p k1 = skipFin p k2) : k1 = k2 := by
  have hv := congrArg Fin.val h
  dsimp only [skipFin] at hv
  by_cases h1 : k1.val < p.val <;> by_cases h2 : k2.val < p.val
  · rw [if_pos h1, if_pos h2] at hv; dsimp only at hv; exact Fin.ext hv
  · rw [if_pos h1, if_neg h2] at hv; dsimp only at hv; omega
  · rw [if_neg h1, if_pos h2] at hv; dsimp only at hv; omega
  · rw [if_neg h1, if_neg h2] at hv; dsimp only at hv; exact Fin.ext (by omega)

/-- Partial inverse of `skipFin p`: for `j ≠ p`, find `k : Fin n` with `skipFin p k = j`. -/
private def unskipFin {n : Nat} (p j : Fin (n + 1)) (hne : j ≠ p) : Fin n :=
  if h : j.val < p.val then ⟨j.val, by omega⟩
  else ⟨j.val - 1, by
    have hne_val : j.val ≠ p.val := fun heq => hne (Fin.ext heq)
    omega⟩

private theorem skipFin_unskipFin {n : Nat} (p j : Fin (n + 1)) (hne : j ≠ p) :
    skipFin p (unskipFin p j hne) = j := by
  have hne_val : j.val ≠ p.val := fun heq => hne (Fin.ext heq)
  by_cases h : j.val < p.val
  · have hu : unskipFin p j hne = ⟨j.val, by omega⟩ := by
      dsimp only [unskipFin]; rw [dif_pos h]
    rw [hu]
    apply Fin.ext
    dsimp only [skipFin]
    rw [if_pos h]
  · have hu : unskipFin p j hne = ⟨j.val - 1, by omega⟩ := by
      dsimp only [unskipFin]; rw [dif_neg h]
    rw [hu]
    apply Fin.ext
    dsimp only [skipFin]
    rw [if_neg (by omega)]
    dsimp only
    omega

private theorem unskipFin_skipFin {n : Nat} (p : Fin (n + 1)) (k : Fin n) :
    unskipFin p (skipFin p k) (skipFin_ne p k) = k :=
  skipFin_inj p (skipFin_unskipFin p (skipFin p k) (skipFin_ne p k))

/-- Splitting a `finSum` over `Fin (n + 1)` into the term at `p` plus the sum over `skipFin p`. -/
private theorem finSum_split_at {K : Type} (F : FieldData K) :
    ∀ {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → K),
      finSum F f = F.add (f p) (finSum F (fun k : Fin n => f (skipFin p k)))
  | 0, p, f => by
      dsimp only [finSum]
      have hp : p = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
      rw [hp, F.zero_add, f_add_zero]
  | n + 1, p, f => by
      have hL : finSum F f =
          F.add (finSum F (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := rfl
      by_cases hp : p.val = n + 1
      · have hp_eq : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hp
        rw [hL, hp_eq, F.add_comm]
        congr 1
        apply finSum_congr F
        intro k
        have hsk : skipFin ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k =
            ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
          apply Fin.ext
          dsimp only [skipFin]
          rw [if_pos k.isLt]
        rw [hsk]
      · have hp_lt : p.val < n + 1 := by omega
        let p' : Fin (n + 1) := ⟨p.val, hp_lt⟩
        have hstep := finSum_split_at F p'
          (fun i : Fin (n + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        have hR : finSum F (fun k : Fin (n + 1) => f (skipFin p k)) =
            F.add (finSum F (fun k : Fin n => f (skipFin p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)))
                  (f (skipFin p ⟨n, Nat.lt_succ_self n⟩)) := rfl
        rw [hL, hstep, F.add_assoc, hR]
        congr 1
        have hlast_sk : skipFin p ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
          apply Fin.ext
          dsimp only [skipFin]
          rw [if_neg (by omega)]
        rw [hlast_sk]
        congr 1
        apply finSum_congr F
        intro k
        have hsk : skipFin p ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ =
            ⟨(skipFin p' k).val, Nat.lt_succ_of_lt (skipFin p' k).isLt⟩ := by
          apply Fin.ext
          dsimp only [skipFin, p']
          by_cases h : k.val < p.val
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h]
        rw [hsk]

/-- Constructive search for a nonzero entry in `v : Fin n -> K`. -/
private def findNonzero {K : Type} (F : FieldData K) :
    {n : Nat} → (Fin n → K) → Option (Fin n)
  | 0, _ => none
  | n + 1, v =>
      if F.isZero (v ⟨n, Nat.lt_succ_self n⟩) = false then
        some ⟨n, Nat.lt_succ_self n⟩
      else
        match findNonzero F (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | some i => some ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        | none => none

private theorem findNonzero_some {K : Type} (F : FieldData K) :
    ∀ {n : Nat} {v : Fin n → K} {p : Fin n},
      findNonzero F v = some p → v p ≠ F.zero
  | 0, _, _, h => by cases h
  | n + 1, v, p, h => by
      dsimp only [findNonzero] at h
      by_cases hlast : F.isZero (v ⟨n, Nat.lt_succ_self n⟩) = false
      · rw [if_pos hlast] at h
        injection h with hp
        subst hp
        intro hz
        have ht := (F.isZero_iff (v ⟨n, Nat.lt_succ_self n⟩)).mpr hz
        rw [ht] at hlast
        cases hlast
      · rw [if_neg hlast] at h
        cases hrec : findNonzero F (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
        | none => rw [hrec] at h; cases h
        | some i =>
          rw [hrec] at h
          injection h with hp
          subst hp
          exact findNonzero_some F (v := fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hrec

private theorem findNonzero_none {K : Type} (F : FieldData K) :
    ∀ {n : Nat} {v : Fin n → K},
      findNonzero F v = none → ∀ i : Fin n, v i = F.zero
  | 0, _, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, v, h, i => by
      dsimp only [findNonzero] at h
      by_cases hlast : F.isZero (v ⟨n, Nat.lt_succ_self n⟩) = false
      · rw [if_pos hlast] at h; cases h
      · rw [if_neg hlast] at h
        have hlast_true : F.isZero (v ⟨n, Nat.lt_succ_self n⟩) = true := by
          cases hb : F.isZero (v ⟨n, Nat.lt_succ_self n⟩)
          · exact False.elim (hlast hb)
          · rfl
        have hlast_z : v ⟨n, Nat.lt_succ_self n⟩ = F.zero :=
          (F.isZero_iff _).mp hlast_true
        cases hrec : findNonzero F (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
        | some _ => rw [hrec] at h; cases h
        | none =>
          by_cases hi : i.val = n
          · have hi_eq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
            rw [hi_eq]; exact hlast_z
          · have hi_lt : i.val < n := by omega
            exact findNonzero_none F hrec ⟨i.val, hi_lt⟩

/-- Constructive Gaussian elimination: any `m x n` homogeneous system over `K` with `m < n`
    has a nonzero solution `x : Vec K n`. -/
private theorem part1a_homog_nontrivial {K : Type} (F : FieldData K) :
    ∀ {m n : Nat} (A : Mat K m n),
      m < n → ∃ x : Vec K n, x ≠ vecZero F n ∧ matVec F A x = vecZero F m
  | 0, n, A, hmn => by
      refine ⟨stdBasis F n ⟨0, hmn⟩, stdBasis_ne_zero F ⟨0, hmn⟩, ?_⟩
      funext i
      exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | m + 1, 0, _, hmn => False.elim (Nat.not_lt_zero (m + 1) hmn)
  | m + 1, n + 1, A, hmn => by
      let lastRow : Fin (n + 1) → K := A ⟨m, Nat.lt_succ_self m⟩
      cases hfind : findNonzero F lastRow with
      | none =>
        -- Last row is identically zero; solve the top `m` rows directly
        have hlast_zero : ∀ j : Fin (n + 1), A ⟨m, Nat.lt_succ_self m⟩ j = F.zero :=
          findNonzero_none F hfind
        let A' : Mat K m (n + 1) := fun i j => A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j
        rcases part1a_homog_nontrivial F A' (by omega) with ⟨x, hx_ne, hx_sol⟩
        refine ⟨x, hx_ne, ?_⟩
        funext i
        by_cases hi : i.val = m
        · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hi_eq]
          dsimp only [matVec, vecZero]
          rw [finSum_congr F (g := fun _ => F.zero) (fun j => by rw [hlast_zero j, f_zero_mul]),
              finSum_zero]
        · have hi_lt : i.val < m := by omega
          have hrow := congrFun hx_sol ⟨i.val, hi_lt⟩
          exact hrow
      | some p =>
        -- Pivot `c = A[m, p] != 0`; eliminate column `p` from top `m` rows
        have hc_ne : A ⟨m, Nat.lt_succ_self m⟩ p ≠ F.zero := findNonzero_some F hfind
        let c : K := A ⟨m, Nat.lt_succ_self m⟩ p
        let B : Mat K m n := fun i k =>
          let j := skipFin p k
          F.add (A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)
                (F.neg (F.mul (F.mul (A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ p) (F.inv c))
                              (A ⟨m, Nat.lt_succ_self m⟩ j)))
        rcases part1a_homog_nontrivial F B (by omega) with ⟨y, hy_ne, hy_sol⟩
        let S : K := finSum F (fun k : Fin n => F.mul (A ⟨m, Nat.lt_succ_self m⟩ (skipFin p k)) (y k))
        let xp : K := F.neg (F.mul (F.inv c) S)
        let x : Vec K (n + 1) := fun j =>
          if hjp : j = p then xp else y (unskipFin p j hjp)
        have hx_p : x p = xp := by dsimp only [x]; rw [dif_pos rfl]
        have hx_sk : ∀ k : Fin n, x (skipFin p k) = y k := by
          intro k
          dsimp only [x]
          rw [dif_neg (skipFin_ne p k), unskipFin_skipFin]
        have hx_ne : x ≠ vecZero F (n + 1) := by
          intro hxz
          apply hy_ne
          funext k
          have hk := congrFun hxz (skipFin p k)
          rw [hx_sk k] at hk
          exact hk
        refine ⟨x, hx_ne, ?_⟩
        funext i
        by_cases hi : i.val = m
        · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
          rw [hi_eq]
          dsimp only [matVec, vecZero]
          rw [finSum_split_at F p, hx_p]
          have hrest : finSum F (fun k : Fin n => F.mul (A ⟨m, Nat.lt_succ_self m⟩ (skipFin p k)) (x (skipFin p k))) = S :=
            finSum_congr F (fun k => by rw [hx_sk k])
          rw [hrest]
          dsimp only [xp]
          change F.add (F.mul c (F.neg (F.mul (F.inv c) S))) S = F.zero
          rw [f_mul_neg_right, ← F.mul_assoc, F.mul_inv_cancel c hc_ne, F.one_mul, F.add_left_neg]
        · have hi_lt : i.val < m := by omega
          let i' : Fin m := ⟨i.val, hi_lt⟩
          have hi_eq : i = ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ := Fin.ext rfl
          rw [hi_eq]
          dsimp only [matVec, vecZero]
          rw [finSum_split_at F p, hx_p]
          have hfirst : F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ p) xp =
              finSum F (fun k : Fin n =>
                F.neg (F.mul (F.mul (F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ p) (F.inv c))
                                    (A ⟨m, Nat.lt_succ_self m⟩ (skipFin p k)))
                             (y k))) := by
            dsimp only [xp, S]
            rw [f_mul_neg_right, ← F.mul_assoc, ← finSum_smul, finSum_neg]
            apply finSum_congr F
            intro k
            rw [← F.mul_assoc]
          have hrest : finSum F (fun k : Fin n =>
                F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ (skipFin p k)) (x (skipFin p k))) =
              finSum F (fun k : Fin n =>
                F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ (skipFin p k)) (y k)) :=
            finSum_congr F (fun k => by rw [hx_sk k])
          rw [hfirst, hrest, F.add_comm, ← finSum_add]
          have hB : finSum F (fun k : Fin n =>
                F.add (F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ (skipFin p k)) (y k))
                      (F.neg (F.mul (F.mul (F.mul (A ⟨i'.val, Nat.lt_succ_of_lt i'.isLt⟩ p) (F.inv c))
                                           (A ⟨m, Nat.lt_succ_self m⟩ (skipFin p k)))
                                    (y k)))) =
              matVec F B y i' := by
            dsimp only [matVec, B]
            apply finSum_congr F
            intro k
            rw [f_right_distrib, f_mul_neg_left]
          rw [hB]
          exact congrFun hy_sol i'

/-! ### Section 3: Non-Degenerate Pairing Dimension Equality & Mukai Trace-Scalar Duality -/

private theorem pairing_zero_left {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) (v : Vec K m) : P.eval (vecZero F n) v = F.zero := by
  have h : vecSmul F F.zero (vecZero F n) = vecZero F n := by
    funext i; dsimp only [vecSmul, vecZero]; exact f_zero_mul F F.zero
  rw [← h, P.smul_left, f_zero_mul]

private theorem pairing_zero_right {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) (u : Vec K n) : P.eval u (vecZero F m) = F.zero := by
  have h : vecSmul F F.zero (vecZero F m) = vecZero F m := by
    funext i; dsimp only [vecSmul, vecZero]; exact f_zero_mul F F.zero
  rw [← h, P.smul_right, f_zero_mul]

private def vecTrunc {K : Type} (F : FieldData K) {n : Nat} (u : Vec K n) (k : Nat) : Vec K n :=
  fun i => if i.val < k then u i else F.zero

private theorem vecTrunc_zero {K : Type} (F : FieldData K) {n : Nat} (u : Vec K n) :
    vecTrunc F u 0 = vecZero F n := by
  funext i; dsimp only [vecTrunc, vecZero]; rw [if_neg (Nat.not_lt_zero i.val)]

private theorem vecTrunc_all {K : Type} (F : FieldData K) {n : Nat} (u : Vec K n) :
    vecTrunc F u n = u := by
  funext i; dsimp only [vecTrunc]; rw [if_pos i.isLt]

private theorem vecTrunc_succ {K : Type} (F : FieldData K) {n : Nat} (u : Vec K n)
    (k : Nat) (hk : k < n) :
    vecTrunc F u (k + 1) =
      vecAdd F (vecTrunc F u k) (vecSmul F (u ⟨k, hk⟩) (stdBasis F n ⟨k, hk⟩)) := by
  funext i
  dsimp only [vecTrunc, vecAdd, vecSmul, stdBasis]
  by_cases hik : i.val < k
  · rw [if_pos (by omega), if_pos hik, if_neg (by omega), f_mul_zero, f_add_zero]
  · by_cases heq : i.val = k
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
      rw [if_pos (by omega), if_neg hik, if_pos heq, f_mul_one, F.zero_add, hi_eq]
    · rw [if_neg (by omega), if_neg hik, if_neg heq, f_mul_zero, F.zero_add]

private theorem pairing_expand_left {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) (u : Vec K n) (v : Vec K m) :
    P.eval u v = finSum F (fun j : Fin n => F.mul (u j) (P.eval (stdBasis F n j) v)) := by
  have haux : ∀ k (hk : k ≤ n),
      P.eval (vecTrunc F u k) v =
        finSum F (fun j : Fin k => F.mul (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
                                         (P.eval (stdBasis F n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) v)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [vecTrunc_zero, pairing_zero_left]; rfl
    | succ k ih =>
      intro hk
      rw [vecTrunc_succ F u k (by omega), P.add_left, P.smul_left, ih (by omega)]
      rfl
  have h := haux n (Nat.le_refl n)
  rw [vecTrunc_all F u] at h
  exact h

private theorem pairing_expand_right {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) (u : Vec K n) (v : Vec K m) :
    P.eval u v = finSum F (fun i : Fin m => F.mul (v i) (P.eval u (stdBasis F m i))) := by
  have haux : ∀ k (hk : k ≤ m),
      P.eval u (vecTrunc F v k) =
        finSum F (fun i : Fin k => F.mul (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
                                         (P.eval u (stdBasis F m ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [vecTrunc_zero, pairing_zero_right]; rfl
    | succ k ih =>
      intro hk
      rw [vecTrunc_succ F v k (by omega), P.add_right, P.smul_right, ih (by omega)]
      rfl
  have h := haux m (Nat.le_refl m)
  rw [vecTrunc_all F v] at h
  exact h

private theorem part1b_pairing_dim_eq {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) : n = m := by
  by_cases h1 : m < n
  · let A : Mat K m n := fun i j => P.eval (stdBasis F n j) (stdBasis F m i)
    rcases part1a_homog_nontrivial F A h1 with ⟨u, hu_ne, hu_sol⟩
    have hu_zero : u = vecZero F n := P.nondeg_left u (fun v => by
      rw [pairing_expand_right P u v]
      rw [finSum_congr F (g := fun _ => F.zero) (fun i => by
        have hi : P.eval u (stdBasis F m i) = F.zero := by
          rw [pairing_expand_left P u (stdBasis F m i)]
          have hrow := congrFun hu_sol i
          dsimp only [matVec, vecZero, A] at hrow
          rw [finSum_congr F (fun j => F.mul_comm (u j) _)]
          exact hrow
        rw [hi, f_mul_zero]), finSum_zero])
    exact False.elim (hu_ne hu_zero)
  · by_cases h2 : n < m
    · let B : Mat K n m := fun i j => P.eval (stdBasis F n i) (stdBasis F m j)
      rcases part1a_homog_nontrivial F B h2 with ⟨v, hv_ne, hv_sol⟩
      have hv_zero : v = vecZero F m := P.nondeg_right v (fun u => by
        rw [pairing_expand_left P u v]
        rw [finSum_congr F (g := fun _ => F.zero) (fun i => by
          have hi : P.eval (stdBasis F n i) v = F.zero := by
            rw [pairing_expand_right P (stdBasis F n i) v]
            have hrow := congrFun hv_sol i
            dsimp only [matVec, vecZero, B] at hrow
            rw [finSum_congr F (fun j => F.mul_comm (v j) _)]
            exact hrow
          rw [hi, f_mul_zero]), finSum_zero])
      exact False.elim (hv_ne hv_zero)
    · omega

private theorem part1c_dualTrace_surj {K : Type} {F : FieldData K} {n m : Nat}
    (P : NondegPairing F n m) (e : Vec K m) (he : e ≠ vecZero F m) :
    ∀ c : K, ∃ u : Vec K n, dualTrace P e u = c := by
  let vals : Fin n → K := fun j => P.eval (stdBasis F n j) e
  cases hfind : findNonzero F vals with
  | none =>
    have hall : ∀ u : Vec K n, P.eval u e = F.zero := fun u => by
      rw [pairing_expand_left P u e]
      rw [finSum_congr F (g := fun _ => F.zero) (fun j => by
        have hj : P.eval (stdBasis F n j) e = F.zero := findNonzero_none F hfind j
        rw [hj, f_mul_zero]), finSum_zero]
    exact False.elim (he (P.nondeg_right e hall))
  | some j0 =>
    have ha_ne : P.eval (stdBasis F n j0) e ≠ F.zero := findNonzero_some F hfind
    intro c
    refine ⟨vecSmul F (F.mul c (F.inv (P.eval (stdBasis F n j0) e))) (stdBasis F n j0), ?_⟩
    dsimp only [dualTrace]
    rw [P.smul_left, F.mul_assoc, f_inv_mul_cancel F ha_ne, f_mul_one]

private theorem part1d_dualTrace_bij_1d {K : Type} {F : FieldData K} {n : Nat}
    (P : NondegPairing F n 1) (e : Vec K 1) (he : e ≠ vecZero F 1) :
    (∀ u : Vec K n, dualTrace P e u = F.zero → u = vecZero F n) ∧
    (∀ c : K, ∃ u : Vec K n, dualTrace P e u = c) := by
  refine ⟨?_, part1c_dualTrace_surj P e he⟩
  have he0 : e ⟨0, Nat.lt_succ_self 0⟩ ≠ F.zero := by
    intro hz
    apply he
    funext i
    have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hi]; exact hz
  intro u hu
  apply P.nondeg_left
  intro v
  have hv_eq : v = vecSmul F (F.mul (v ⟨0, Nat.lt_succ_self 0⟩) (F.inv (e ⟨0, Nat.lt_succ_self 0⟩))) e := by
    funext i
    have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hi]
    dsimp only [vecSmul]
    rw [F.mul_assoc, f_inv_mul_cancel F he0, f_mul_one]
  rw [hv_eq, P.smul_right]
  dsimp only [dualTrace] at hu
  rw [hu, f_mul_zero]

/-! ### Section 4: Part 2 — Local Torsion Trace vs. Resolution Supertrace & `F_2` Witness -/

private theorem part2a_torsion_hom_zero {R M : Type} (D : DomainData R) (MM : RModData D M)
    (φ : RModHom MM (selfRMod D)) (f : R) (hf : f ≠ D.zero)
    (htors : ∀ x : M, MM.smul f x = MM.zero) : ∀ x : M, φ.toFun x = D.zero := by
  have hphi0 : φ.toFun MM.zero = D.zero := by
    have h := φ.map_smul D.zero MM.zero
    rw [MM.smul_zero_scalar] at h
    dsimp only [selfRMod] at h
    rw [D.zero_mul] at h
    exact h
  intro x
  have h1 := φ.map_smul f x
  rw [htors x, hphi0] at h1
  dsimp only [selfRMod] at h1
  rcases D.no_zero_div f (φ.toFun x) h1.symm with hf0 | hfx0
  · exact False.elim (hf hf0)
  · exact hfx0

private theorem part2b_superTr_id {K : Type} (F : FieldData K) (r : Nat) :
    superTr F (matId F r) (matId F r) = F.zero := by
  dsimp only [superTr]
  exact f_add_right_neg F (matTr F (matId F r))

private def F2 : FieldData Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  isZero := not
  zero_ne_one := by decide
  isZero_iff := fun a => by cases a <;> decide
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> decide
  add_comm := fun a b => by cases a <;> cases b <;> decide
  zero_add := fun a => by cases a <;> decide
  add_left_neg := fun a => by cases a <;> decide
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> decide
  mul_comm := fun a b => by cases a <;> cases b <;> decide
  one_mul := fun a => by cases a <;> decide
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> decide
  mul_inv_cancel := fun a ha => by cases a <;> simp at ha ⊢

private def F2Pairing : NondegPairing F2 1 1 where
  eval u v := F2.mul (u ⟨0, Nat.lt_succ_self 0⟩) (v ⟨0, Nat.lt_succ_self 0⟩)
  add_left u1 u2 v := by
    dsimp only [vecAdd]
    exact f_right_distrib F2 (u1 ⟨0, Nat.lt_succ_self 0⟩) (u2 ⟨0, Nat.lt_succ_self 0⟩) (v ⟨0, Nat.lt_succ_self 0⟩)
  smul_left c u v := by
    dsimp only [vecSmul]
    exact F2.mul_assoc c (u ⟨0, Nat.lt_succ_self 0⟩) (v ⟨0, Nat.lt_succ_self 0⟩)
  add_right u v1 v2 := by
    dsimp only [vecAdd]
    exact F2.left_distrib (u ⟨0, Nat.lt_succ_self 0⟩) (v1 ⟨0, Nat.lt_succ_self 0⟩) (v2 ⟨0, Nat.lt_succ_self 0⟩)
  smul_right c u v := by
    dsimp only [vecSmul]
    rw [← F2.mul_assoc, F2.mul_comm (u ⟨0, Nat.lt_succ_self 0⟩) c, F2.mul_assoc]
  nondeg_left u h := by
    funext i
    have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hi]
    have h1 := h (fun _ => true)
    dsimp only [F2] at h1
    cases hu : u ⟨0, Nat.lt_succ_self 0⟩
    · rfl
    · rw [hu] at h1; cases h1
  nondeg_right v h := by
    funext i
    have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    rw [hi]
    have h1 := h (fun _ => true)
    dsimp only [F2] at h1
    cases hv : v ⟨0, Nat.lt_succ_self 0⟩
    · rfl
    · rw [hv] at h1; cases h1

private theorem part2c_simultaneous_witness :
    ∃ (K : Type) (F : FieldData K) (P : NondegPairing F 1 1) (e : Vec K 1),
      (∀ r : Nat, superTr F (matId F r) (matId F r) = F.zero) ∧
      (∀ u : Vec K 1, dualTrace P e u = F.zero → u = vecZero F 1) ∧
      (∀ c : K, ∃ u : Vec K 1, dualTrace P e u = c) := by
  let e : Vec Bool 1 := fun _ => true
  have he : e ≠ vecZero F2 1 := by
    intro h
    have h0 := congrFun h ⟨0, Nat.lt_succ_self 0⟩
    cases h0
  have hbij := part1d_dualTrace_bij_1d F2Pairing e he
  exact ⟨Bool, F2, F2Pairing, e, part2b_superTr_id F2, hbij.1, hbij.2⟩

/-! ### Section 5: Part 3 — Picard Rank 1 Irreducibility & Finite-Dimensional Schur Lemma -/

private theorem part3a_pure1D_irreducible (vF vQ : MukaiVec)
    (hF : IsPure1D vF) (hQ : IsPure1D vQ) : mukaiAdd vF vQ ≠ ⟨0, 1, 1⟩ := by
  intro heq
  have hdeg := congrArg MukaiVec.degH heq
  dsimp only [mukaiAdd] at hdeg
  have := hF.2
  have := hQ.2
  omega

private theorem part3b_schur_simplicity {K : Type} {F : FieldData K} {d : Nat} (A : FinAlg F d)
    (hdiv : ∀ x : Vec K d, x ≠ vecZero F d → ∃ y : Vec K d, A.mul y x = A.one)
    (heig : ∀ x : Vec K d, ∃ lam : K,
      ¬ ∃ y : Vec K d, A.mul y (vecAdd F x (vecSmul F (F.neg lam) A.one)) = A.one) :
    (∀ x : Vec K d, ∃ lam : K, x = vecSmul F lam A.one) ∧ d = 1 := by
  have hspan : ∀ x : Vec K d, ∃ lam : K, x = vecSmul F lam A.one := by
    intro x
    rcases heig x with ⟨lam, hno⟩
    refine ⟨lam, ?_⟩
    have hdiff_zero : vecAdd F x (vecSmul F (F.neg lam) A.one) = vecZero F d := by
      -- Constructively prove equality coordinate-by-coordinate via `F.isZero`
      funext i
      cases hbi : F.isZero (vecAdd F x (vecSmul F (F.neg lam) A.one) i) with
      | true => exact (F.isZero_iff _).mp hbi
      | false =>
        have hne : vecAdd F x (vecSmul F (F.neg lam) A.one) ≠ vecZero F d := by
          intro hz
          have hzi := congrFun hz i
          have ht := (F.isZero_iff _).mpr hzi
          rw [ht] at hbi
          cases hbi
        exact False.elim (hno (hdiv _ hne))
    funext i
    have hi := congrFun hdiff_zero i
    dsimp only [vecAdd, vecSmul, vecZero] at hi ⊢
    rw [f_mul_neg_left] at hi
    have h2 := congrArg (fun z => F.add z (F.mul lam (A.one i))) hi
    rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h2
    exact h2
  refine ⟨hspan, ?_⟩
  cases d with
  | zero =>
    have h1 : A.one = vecZero F 0 := by
      funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    exact False.elim (A.one_ne_zero h1)
  | succ k =>
    cases k with
    | zero => rfl
    | succ k' =>
      rcases hspan (stdBasis F (k' + 2) ⟨0, by omega⟩) with ⟨lam0, h0⟩
      rcases hspan (stdBasis F (k' + 2) ⟨1, by omega⟩) with ⟨lam1, h1⟩
      have h00 := congrFun h0 ⟨0, by omega⟩
      have h01 := congrFun h0 ⟨1, by omega⟩
      have h11 := congrFun h1 ⟨1, by omega⟩
      dsimp only [stdBasis, vecSmul] at h00 h01 h11
      rw [if_pos rfl] at h00 h11
      rw [if_neg (by omega)] at h01
      have hlam0_ne : lam0 ≠ F.zero := by
        intro hz
        rw [hz, f_zero_mul] at h00
        exact F.zero_ne_one h00.symm
      have hone1_zero : A.one ⟨1, by omega⟩ = F.zero :=
        f_mul_eq_zero_right F hlam0_ne h01.symm
      rw [hone1_zero, f_mul_zero] at h11
      exact False.elim (F.zero_ne_one h11.symm)

/-! ### Section 6: Part 4 — Smoothness & Dimension of `M_X(0, H, 1)` -/

private theorem part4_smoothness {K : Type} {F : FieldData K} {H2 : Int}
    (D : K3DeformationData F H2 ⟨0, 1, 1⟩) (hH2 : 0 < H2) (hsimple : D.d0 = 1) :
    D.d2 = 1 ∧
    (∀ u : Vec K D.d2, dualTrace D.serre D.idE u = F.zero → u = vecZero F D.d2) ∧
    (∀ c : K, ∃ u : Vec K D.d2, dualTrace D.serre D.idE u = c) ∧
    D.ob = vecZero F D.d2 ∧
    (D.d1 : Int) = H2 + 2 ∧
    D.dimM = D.d1 ∧
    (∀ g : Int, H2 = 2 * g - 2 → (D.dimM : Int) = 2 * g) := by
  have hd2_eq : D.d2 = 1 := (part1b_pairing_dim_eq D.serre).trans hsimple
  -- Transport `D.serre` and `D.idE` across `hsimple : D.d0 = 1`
  have hbij :
      (∀ u : Vec K D.d2, dualTrace D.serre D.idE u = F.zero → u = vecZero F D.d2) ∧
      (∀ c : K, ∃ u : Vec K D.d2, dualTrace D.serre D.idE u = c) := by
    have hgen : ∀ {m : Nat} (hm : m = 1) (P : NondegPairing F D.d2 m) (e : Vec K m),
        e ≠ vecZero F m →
        (∀ u : Vec K D.d2, dualTrace P e u = F.zero → u = vecZero F D.d2) ∧
        (∀ c : K, ∃ u : Vec K D.d2, dualTrace P e u = c) := by
      intro m hm P e he
      subst hm
      exact part1d_dualTrace_bij_1d P e he
    exact hgen hsimple D.serre D.idE D.idE_ne_zero
  have hob_zero : D.ob = vecZero F D.d2 := hbij.1 D.ob D.ob_traceless
  have hmp : mukaiPairing H2 ⟨0, 1, 1⟩ ⟨0, 1, 1⟩ = H2 := by
    dsimp only [mukaiPairing]
    omega
  have hd1_eq : (D.d1 : Int) = H2 + 2 := by
    have hhrr := D.hrr
    rw [hsimple, hd2_eq, hmp] at hhrr
    omega
  have hdimM_ge : D.d1 ≤ D.dimM := D.dimM_ge_smooth hbij.1
  have hdimM_eq : D.dimM = D.d1 := Nat.le_antisymm D.dimM_le_tangent hdimM_ge
  refine ⟨hd2_eq, hbij.1, hbij.2, hob_zero, hd1_eq, hdimM_eq, fun g hg => ?_⟩
  have hH2_pos := hH2
  omega

/-! ### Final Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_294820.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro K F m n A hmn
    exact part1a_homog_nontrivial F A hmn
  · intro K F n m P
    exact part1b_pairing_dim_eq P
  · intro K F n m P e he
    exact part1c_dualTrace_surj P e he
  · intro K F n P e he
    exact part1d_dualTrace_bij_1d P e he
  · intro R M D MM φ f hf htors
    exact part2a_torsion_hom_zero D MM φ f hf htors
  · intro K F r
    exact part2b_superTr_id F r
  · exact part2c_simultaneous_witness
  · intro vF vQ hF hQ
    exact part3a_pure1D_irreducible vF vQ hF hQ
  · intro K F d A hdiv heig
    exact part3b_schur_simplicity A hdiv heig
  · intro K F H2 D hH2 hsimple
    exact part4_smoothness D hH2 hsimple

end OMA.S_mo_294820

theorem OMA.solution : type_of% @OMA.S_mo_294820.main :=
  OMA.S_mo_294820.main_proof
