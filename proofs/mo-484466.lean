import OMAStatements.S_mo_484466

namespace OMA.P_mo_484466

open OMA.S_mo_484466

-- Finite sum helper lemmas
private lemma finSum_congr (m : Nat) (f g : Nat → Int) (h : ∀ j, j < m → f j = g j) :
    finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private lemma finSum_add (m : Nat) (f g : Nat → Int) :
    finSum m (fun j => f j + g j) = finSum m f + finSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold finSum
    dsimp only
    rw [ih]
    omega

private lemma finSum_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    c * finSum m f = finSum m (fun j => c * f j) := by
  induction m with
  | zero => exact Int.mul_zero c
  | succ m ih =>
    unfold finSum
    rw [Int.mul_add, ih]

private lemma finSum_mul_right (m : Nat) (f : Nat → Int) (c : Int) :
    finSum m f * c = finSum m (fun j => f j * c) := by
  induction m with
  | zero => exact Int.zero_mul c
  | succ m ih =>
    unfold finSum
    rw [Int.add_mul, ih]

private lemma finSum_succ_shift (m : Nat) (f : Nat → Int) :
    finSum (m + 1) f = f 0 + finSum m (fun j => f (j + 1)) := by
  induction m with
  | zero =>
    change 0 + f 0 = f 0 + 0
    omega
  | succ m ih =>
    change finSum (m + 1) f + f (m + 1) = f 0 + (finSum m (fun j => f (j + 1)) + f (m + 1))
    rw [ih]
    omega

private lemma finSum_rev (k : Nat) (f : Nat → Int) :
    finSum (k + 1) (fun j => f (k - j)) = finSum (k + 1) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change finSum (k + 1) (fun j => f (k + 1 - j)) + f (k + 1 - (k + 1)) = finSum (k + 2) f
    have hsub0 : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
    rw [hsub0, finSum_succ_shift (k + 1) f]
    have hshift : finSum (k + 1) (fun j => f (k + 1 - j)) =
        finSum (k + 1) (fun j => f ((k - j) + 1)) := by
      apply finSum_congr
      intro j hj
      have hle : j ≤ k := Nat.le_of_lt_succ hj
      have heq : k + 1 - j = (k - j) + 1 := by omega
      rw [heq]
    rw [hshift, ih (fun j => f (j + 1))]
    omega

private lemma finSum_triangle_swap (k : Nat) (F : Nat → Nat → Int) :
    finSum (k + 1) (fun p => finSum (p + 1) (fun i => F i (p - i))) =
    finSum (k + 1) (fun i => finSum (k - i + 1) (fun j => F i j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change finSum (k + 1) (fun p => finSum (p + 1) (fun i => F i (p - i))) +
      finSum (k + 2) (fun i => F i (k + 1 - i)) =
      finSum (k + 1) (fun i => finSum (k + 1 - i + 1) (fun j => F i j)) +
        finSum (k + 1 - (k + 1) + 1) (fun j => F (k + 1) j)
    rw [ih]
    have h2 : finSum (k + 2) (fun i => F i (k + 1 - i)) =
        finSum (k + 1) (fun i => F i (k + 1 - i)) + F (k + 1) (k + 1 - (k + 1)) := rfl
    rw [h2, Nat.sub_self (k + 1)]
    have hlast : finSum 1 (fun j => F (k + 1) j) = F (k + 1) 0 := by
      unfold finSum
      exact Int.zero_add _
    rw [hlast, ← Int.add_assoc, ← finSum_add]
    congr 1
    apply finSum_congr
    intro i hi
    have hle : i ≤ k := Nat.le_of_lt_succ hi
    have heq : k + 1 - i = k - i + 1 := by omega
    rw [heq]
    rfl

-- Truncated polynomial ring laws for truncMul
private lemma truncMul_comm {n : Nat} (u v : CohVec n) :
    truncMul u v = truncMul v u := by
  funext k
  unfold truncMul
  rw [← finSum_rev k.val]
  apply finSum_congr
  intro j hj
  have hle : j ≤ k.val := Nat.le_of_lt_succ hj
  have hle' : k.val - j ≤ k.val := Nat.sub_le k.val j
  rw [dif_pos hle', dif_pos hle]
  have hsub : k.val - (k.val - j) = j := by omega
  have hfin : (⟨k.val - (k.val - j), Nat.lt_of_le_of_lt (Nat.sub_le k.val (k.val - j)) k.isLt⟩ : Fin (n + 1)) =
      ⟨j, Nat.lt_of_le_of_lt hle k.isLt⟩ := Fin.ext hsub
  rw [hfin, Int.mul_comm]

private lemma truncMul_one_left {n : Nat} (u : CohVec n) :
    truncMul (vecOne n) u = u := by
  funext k
  unfold truncMul
  rw [finSum_succ_shift]
  have h0 : (if hj : 0 ≤ k.val then
      vecOne n ⟨0, Nat.lt_of_le_of_lt hj k.isLt⟩ *
        u ⟨k.val - 0, Nat.lt_of_le_of_lt (Nat.sub_le k.val 0) k.isLt⟩
      else 0) = u k := by
    rw [dif_pos (Nat.zero_le k.val)]
    have h1 : vecOne n ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩ = 1 := rfl
    have hfin : (⟨k.val - 0, Nat.lt_of_le_of_lt (Nat.sub_le k.val 0) k.isLt⟩ : Fin (n + 1)) = k :=
      Fin.ext (Nat.sub_zero k.val)
    rw [h1, hfin, Int.one_mul]
  have hrest : finSum k.val (fun j =>
      if hj : j + 1 ≤ k.val then
        vecOne n ⟨j + 1, Nat.lt_of_le_of_lt hj k.isLt⟩ *
          u ⟨k.val - (j + 1), Nat.lt_of_le_of_lt (Nat.sub_le k.val (j + 1)) k.isLt⟩
      else 0) = 0 := by
    have hzero : finSum k.val (fun _ => (0 : Int)) = 0 := by
      induction k.val with
      | zero => rfl
      | succ m ih =>
        unfold finSum
        rw [ih]
        rfl
    rw [← hzero]
    apply finSum_congr
    intro j hj
    have hle : j + 1 ≤ k.val := Nat.succ_le_of_lt hj
    rw [dif_pos hle]
    have hv : vecOne n ⟨j + 1, Nat.lt_of_le_of_lt hle k.isLt⟩ = 0 := by
      unfold vecOne
      simp
    rw [hv, Int.zero_mul]
  rw [h0, hrest, Int.add_zero]

private lemma truncMul_add_right {n : Nat} (u v w : CohVec n) :
    truncMul u (vecAdd v w) = vecAdd (truncMul u v) (truncMul u w) := by
  funext k
  unfold truncMul vecAdd
  rw [← finSum_add]
  apply finSum_congr
  intro j hj
  have hle : j ≤ k.val := Nat.le_of_lt_succ hj
  rw [dif_pos hle, dif_pos hle, dif_pos hle]
  exact Int.mul_add _ _ _

private lemma truncMul_assoc {n : Nat} (u v w : CohVec n) :
    truncMul (truncMul u v) w = truncMul u (truncMul v w) := by
  funext k
  let F : Nat → Nat → Int := fun i j =>
    if hi : i ≤ k.val then
      if hj : j ≤ k.val - i then
        u ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ *
          v ⟨j, Nat.lt_of_le_of_lt (by omega) k.isLt⟩ *
          w ⟨k.val - i - j, Nat.lt_of_le_of_lt (by omega) k.isLt⟩
      else 0
    else 0
  have hL : truncMul (truncMul u v) w k =
      finSum (k.val + 1) (fun p => finSum (p + 1) (fun i => F i (p - i))) := by
    unfold truncMul
    apply finSum_congr
    intro p hp
    have hpk : p ≤ k.val := Nat.le_of_lt_succ hp
    rw [dif_pos hpk, finSum_mul_right]
    apply finSum_congr
    intro i hi
    have hip : i ≤ p := Nat.le_of_lt_succ hi
    have hik : i ≤ k.val := Nat.le_trans hip hpk
    have hsub : p - i ≤ k.val - i := by omega
    rw [dif_pos hip]
    dsimp only [F]
    rw [dif_pos hik, dif_pos hsub]
    have hkp : k.val - p = k.val - i - (p - i) := by omega
    have hfin : (⟨k.val - p, Nat.lt_of_le_of_lt (Nat.sub_le k.val p) k.isLt⟩ : Fin (n + 1)) =
        ⟨k.val - i - (p - i), Nat.lt_of_le_of_lt (by omega) k.isLt⟩ := Fin.ext hkp
    rw [hfin]
  have hR : truncMul u (truncMul v w) k =
      finSum (k.val + 1) (fun i => finSum (k.val - i + 1) (fun j => F i j)) := by
    unfold truncMul
    apply finSum_congr
    intro i hi
    have hik : i ≤ k.val := Nat.le_of_lt_succ hi
    rw [dif_pos hik, finSum_mul_left]
    apply finSum_congr
    intro j hj
    have hji : j ≤ k.val - i := Nat.le_of_lt_succ hj
    rw [dif_pos hji]
    dsimp only [F]
    rw [dif_pos hik, dif_pos hji]
    rw [Int.mul_assoc]
  rw [hL, hR]
  exact finSum_triangle_swap k.val F

-- Part 1: Kawasaki embedding & ring laws
private lemma kawasaki_embed_mul {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) = truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  unfold kawasakiEmbed kawasakiMul truncMul
  rw [finSum_mul_left]
  apply finSum_congr
  intro j hj
  have hle : j ≤ k.val := Nat.le_of_lt_succ hj
  rw [dif_pos hle, dif_pos hle]
  have hsum : j + (k.val - j) = k.val := Nat.add_sub_of_le hle
  have hle_n : j + (k.val - j) ≤ n := by rw [hsum]; exact Nat.le_of_lt_succ k.isLt
  have hdvd : L.scale k.val ∣ L.scale j * L.scale (k.val - j) := by
    have h0 := L.scale_dvd j (k.val - j) hle_n
    rw [hsum] at h0
    exact h0
  have hnat : L.scale k.val * ((L.scale j * L.scale (k.val - j)) / L.scale k.val) =
      L.scale j * L.scale (k.val - j) := Nat.mul_div_cancel' hdvd
  have hint : Int.ofNat (L.scale k.val) *
      Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val) =
      Int.ofNat (L.scale j) * Int.ofNat (L.scale (k.val - j)) := by
    change Int.ofNat (L.scale k.val * ((L.scale j * L.scale (k.val - j)) / L.scale k.val)) =
      Int.ofNat (L.scale j * L.scale (k.val - j))
    exact congrArg Int.ofNat hnat
  let a : Int := u ⟨j, Nat.lt_of_le_of_lt hle k.isLt⟩
  let b : Int := v ⟨k.val - j, Nat.lt_of_le_of_lt (Nat.sub_le k.val j) k.isLt⟩
  change Int.ofNat (L.scale k.val) *
      (Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val) * a * b) =
    (Int.ofNat (L.scale j) * a) * (Int.ofNat (L.scale (k.val - j)) * b)
  calc
    Int.ofNat (L.scale k.val) *
        (Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val) * a * b)
      = (Int.ofNat (L.scale k.val) *
          Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val)) * (a * b) := by
        rw [Int.mul_assoc (Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val)) a b,
          ← Int.mul_assoc]
    _ = (Int.ofNat (L.scale j) * Int.ofNat (L.scale (k.val - j))) * (a * b) := by
        rw [hint]
    _ = (Int.ofNat (L.scale j) * a) * (Int.ofNat (L.scale (k.val - j)) * b) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat (L.scale (k.val - j))),
          Int.mul_comm (Int.ofNat (L.scale (k.val - j))) a, Int.mul_assoc, ← Int.mul_assoc]

private lemma kawasaki_embed_inj {n : Nat} (L : KawasakiScale n) {u v : CohVec n}
    (h : kawasakiEmbed L u = kawasakiEmbed L v) : u = v := by
  funext k
  have hk : Int.ofNat (L.scale k.val) * u k = Int.ofNat (L.scale k.val) * v k :=
    congrFun h k
  have hpos : 0 < L.scale k.val := L.scale_pos k.val (Nat.le_of_lt_succ k.isLt)
  have hne : Int.ofNat (L.scale k.val) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hpos)
  exact Int.eq_of_mul_eq_mul_left hne hk

private lemma kawasaki_embed_one {n : Nat} (L : KawasakiScale n) :
    kawasakiEmbed L (vecOne n) = vecOne n := by
  funext k
  unfold kawasakiEmbed vecOne
  by_cases h0 : k.val = 0
  · rw [if_pos h0, h0, L.scale_zero]
    rfl
  · rw [if_neg h0, Int.mul_zero]

private lemma kawasaki_embed_add {n : Nat} (L : KawasakiScale n) (u v : CohVec n) :
    kawasakiEmbed L (vecAdd u v) = vecAdd (kawasakiEmbed L u) (kawasakiEmbed L v) := by
  funext k
  unfold kawasakiEmbed vecAdd
  exact Int.mul_add _ _ _

private lemma kawasaki_ring_laws (n : Nat) (L : KawasakiScale n) (u v w : CohVec n) :
    kawasakiEmbed L (kawasakiMul L u v) = truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) ∧
    (kawasakiEmbed L u = kawasakiEmbed L v → u = v) ∧
    kawasakiMul L (kawasakiMul L u v) w = kawasakiMul L u (kawasakiMul L v w) ∧
    kawasakiMul L u v = kawasakiMul L v u ∧
    kawasakiMul L (vecOne n) u = u ∧
    kawasakiMul L u (vecAdd v w) = vecAdd (kawasakiMul L u v) (kawasakiMul L u w) := by
  refine ⟨kawasaki_embed_mul L u v, kawasaki_embed_inj L, ?_, ?_, ?_, ?_⟩
  · apply kawasaki_embed_inj L
    rw [kawasaki_embed_mul, kawasaki_embed_mul, kawasaki_embed_mul, kawasaki_embed_mul,
      truncMul_assoc]
  · apply kawasaki_embed_inj L
    rw [kawasaki_embed_mul, kawasaki_embed_mul, truncMul_comm]
  · apply kawasaki_embed_inj L
    rw [kawasaki_embed_mul, kawasaki_embed_one, truncMul_one_left]
  · apply kawasaki_embed_inj L
    rw [kawasaki_embed_mul, kawasaki_embed_add, kawasaki_embed_add,
      kawasaki_embed_mul, kawasaki_embed_mul, truncMul_add_right]

-- Part 2: Grothendieck-Chern companion relation
private lemma iterShift_basis (n : Nat) (c : Fin (n + 1) → Int) :
    ∀ k : Nat, (hk : k < n + 1) → iterShift c k (vecOne n) = vecBasis n ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    funext i
    unfold iterShift vecOne vecBasis
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hk⟩ := Fin.ext h0
      rw [if_pos h0, if_pos hi]
    · have hi : i ≠ ⟨0, hk⟩ := fun h => h0 (congrArg Fin.val h)
      rw [if_neg h0, if_neg hi]
  | succ m ih =>
    intro hk
    have hm : m < n + 1 := Nat.lt_of_succ_lt hk
    unfold iterShift
    rw [ih hm]
    funext i
    unfold chernShift vecBasis
    have hne_n : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
      intro h
      have hv : n = m := congrArg Fin.val h
      omega
    by_cases h0 : i.val = 0
    · rw [dif_pos h0, if_neg hne_n, Int.mul_zero]
      have hne_s : i ≠ ⟨m + 1, hk⟩ := by
        intro h
        have hv : i.val = m + 1 := congrArg Fin.val h
        omega
      rw [if_neg hne_s]
    · rw [dif_neg h0, if_neg hne_n, Int.mul_zero, Int.sub_zero]
      by_cases hi : i = ⟨m + 1, hk⟩
      · have hpred : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) i.isLt⟩ : Fin (n + 1)) =
            ⟨m, hm⟩ := by
          apply Fin.ext
          have hv : i.val = m + 1 := congrArg Fin.val hi
          dsimp only
          omega
        rw [if_pos hpred, if_pos hi]
      · have hpred : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) i.isLt⟩ : Fin (n + 1)) ≠
            ⟨m, hm⟩ := by
          intro h
          have hv : i.val - 1 = m := congrArg Fin.val h
          exact hi (Fin.ext (by dsimp only; omega))
        rw [if_neg hpred, if_neg hi]

private lemma chern_relation (n : Nat) (c : Fin (n + 1) → Int) :
    (∀ k : Fin (n + 1), iterShift c k.val (vecOne n) = vecBasis n k) ∧
    (∀ i : Fin (n + 1), iterShift c (n + 1) (vecOne n) i + c i = 0) := by
  constructor
  · intro k
    exact iterShift_basis n c k.val k.isLt
  · intro i
    unfold iterShift
    rw [iterShift_basis n c n (Nat.lt_succ_self n)]
    unfold chernShift vecBasis
    rw [if_pos rfl, Int.mul_one]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]
      omega
    · rw [dif_neg h0]
      have hne : (⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.zero_lt_one) i.isLt⟩ : Fin (n + 1)) ≠
          ⟨n, Nat.lt_succ_self n⟩ := by
        intro h
        have hv : i.val - 1 = n := congrArg Fin.val h
        have hlt : i.val < n + 1 := i.isLt
        omega
      rw [if_neg hne]
      omega

-- Part 3 & 4: Explicit weighted projective planes P(1, a, b) and P(1, 2, 3)
private def scaleP1ab (a b : Nat) (ha : 0 < a) (hb : 0 < b) : KawasakiScale 2 where
  scale := fun k => if k = 0 then 1 else a * b
  scale_zero := rfl
  scale_pos := by
    intro k _
    by_cases h0 : k = 0
    · rw [if_pos h0]; exact Nat.zero_lt_one
    · rw [if_neg h0]; exact Nat.mul_pos ha hb
  scale_dvd := by
    intro j k _
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk; exact Nat.dvd_refl 1
      · simp [hk]
    · by_cases hk : k = 0
      · subst hk; simp [hj]
      · have hjk : j + k ≠ 0 := by omega
        simp only [if_neg hjk, if_neg hj, if_neg hk]
        exact Nat.dvd_mul_right (a * b) (a * b)

private lemma finSum_three (f : Nat → Int) : finSum 3 f = f 0 + f 1 + f 2 := by
  change 0 + f 0 + f 1 + f 2 = f 0 + f 1 + f 2
  rw [Int.zero_add]

private lemma kawasaki_P1ab (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∃ L : KawasakiScale 2,
      L.scale 1 = a * b ∧ L.scale 2 = a * b ∧
      kawasakiMul L (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ =
        Int.ofNat (a * b) := by
  refine ⟨scaleP1ab a b ha hb, rfl, rfl, ?_⟩
  unfold kawasakiMul
  rw [finSum_three]
  dsimp only [vecBasis, scaleP1ab]
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hdiv : (a * b * (a * b)) / (a * b) = a * b := Nat.mul_div_cancel (a * b) hpos
  simp only [Nat.zero_le, Nat.le_refl, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
    Fin.mk.injEq, ↓reduceIte, Int.mul_zero, Int.mul_one, Int.zero_add,
    Int.add_zero, show (1 : Nat) ≤ 2 by omega, show (2 : Nat) - 1 = 1 by rfl,
    show (0 : Nat) ≠ 1 by omega, show (2 : Nat) ≠ 1 by omega,
    show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega]
  rw [hdiv]

private lemma kawasaki_P123_obstruction :
    ∃ L : KawasakiScale 2,
      kawasakiMul L (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ = 6 ∧
      (∀ u v : CohVec 2, u ⟨0, by omega⟩ = 0 → v ⟨0, by omega⟩ = 0 →
        ∃ m : Int, kawasakiMul L u v ⟨2, by omega⟩ = 6 * m) ∧
      truncMul (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ = 1 := by
  refine ⟨scaleP1ab 2 3 (by omega) (by omega), rfl, ?_, rfl⟩
  intro u v hu hv
  refine ⟨u ⟨1, by omega⟩ * v ⟨1, by omega⟩, ?_⟩
  unfold kawasakiMul
  rw [finSum_three]
  dsimp only [scaleP1ab]
  simp only [Nat.zero_le, Nat.le_refl, ↓reduceDIte, Nat.sub_zero, Nat.sub_self,
    show (1 : Nat) ≤ 2 by omega, show (2 : Nat) - 1 = 1 by rfl]
  rw [hu, hv, Int.mul_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
  change 6 * u ⟨1, by omega⟩ * v ⟨1, by omega⟩ = 6 * (u ⟨1, by omega⟩ * v ⟨1, by omega⟩)
  exact Int.mul_assoc _ _ _

end OMA.P_mo_484466

theorem OMA.solution : type_of% @OMA.S_mo_484466.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_484466.kawasaki_ring_laws
  · exact OMA.P_mo_484466.chern_relation
  · exact OMA.P_mo_484466.kawasaki_P1ab
  · exact OMA.P_mo_484466.kawasaki_P123_obstruction
