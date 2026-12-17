import OMAStatements.S_mo_304437

open OMA.S_mo_304437

private lemma sumRange_congr {m : Nat} {f g : Nat → Int}
    (h : ∀ i, i < m → f i = g i) : sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private lemma sumRange_zero {m : Nat} {f : Nat → Int}
    (h : ∀ i, i < m → f i = 0) : sumRange m f = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumRange
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), Int.add_zero]

private lemma sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun i => f i + g i) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change sumRange m (fun i => f i + g i) + (f m + g m) = (sumRange m f + f m) + (sumRange m g + g m)
    rw [ih]
    omega

private lemma sumRange_mul_left (m : Nat) (a : Int) (f : Nat → Int) :
    a * sumRange m f = sumRange m (fun i => a * f i) := by
  induction m with
  | zero => exact Int.mul_zero a
  | succ m ih =>
    unfold sumRange
    rw [Int.mul_add, ih]

private lemma sumRange_mul_right (m : Nat) (a : Int) (f : Nat → Int) :
    sumRange m f * a = sumRange m (fun i => f i * a) := by
  induction m with
  | zero => exact Int.zero_mul a
  | succ m ih =>
    unfold sumRange
    rw [Int.add_mul, ih]

private lemma sumRange_succ_head (m : Nat) (f : Nat → Int) :
    sumRange (m + 1) f = f 0 + sumRange m (fun i => f (i + 1)) := by
  induction m with
  | zero =>
    simp only [sumRange, Int.zero_add, Int.add_zero]
  | succ m ih =>
    change sumRange (m + 1) f + f (m + 1) = f 0 + (sumRange m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]
    omega

private lemma sumRange_rev (m : Nat) (f : Nat → Int) :
    sumRange m (fun i => f (m - 1 - i)) = sumRange m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ_head]
    have h1 : sumRange m (fun i => f (m + 1 - 1 - (i + 1))) = sumRange m (fun i => f (m - 1 - i)) := by
      apply sumRange_congr
      intro i hi
      have heq : m + 1 - 1 - (i + 1) = m - 1 - i := by omega
      rw [heq]
    rw [h1, ih]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    change f m + sumRange m f = sumRange m f + f m
    exact Int.add_comm _ _

private lemma sumBelow_eq_sumRange (m : Nat) (f : Nat → Int) :
    sumBelow m (fun j _ => f j) = sumRange m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumBelow sumRange
    rw [ih]

private lemma sumRange_swap_tri (k : Nat) (F : Nat → Nat → Nat → Int) :
    sumRange (k + 1) (fun r => sumRange (r + 1) (fun i => F i (r - i) (k - r))) =
    sumRange (k + 1) (fun i => sumRange (k - i + 1) (fun j => F i j (k - i - j))) := by
  induction k generalizing F with
  | zero =>
    simp only [sumRange, Int.zero_add, Nat.sub_self]
  | succ k ih =>
    change sumRange (k + 1) (fun r => sumRange (r + 1) (fun i => F i (r - i) (k + 1 - r))) +
      sumRange (k + 2) (fun i => F i (k + 1 - i) (k + 1 - (k + 1))) =
      sumRange (k + 1) (fun i => sumRange (k + 1 - i + 1) (fun j => F i j (k + 1 - i - j))) +
      sumRange (k + 1 - (k + 1) + 1) (fun j => F (k + 1) j (k + 1 - (k + 1) - j))
    have hL1 : sumRange (k + 1) (fun r => sumRange (r + 1) (fun i => F i (r - i) (k + 1 - r))) =
        sumRange (k + 1) (fun i => sumRange (k - i + 1) (fun j => F i j (k - i - j + 1))) := by
      have hsub : sumRange (k + 1) (fun r => sumRange (r + 1) (fun i => F i (r - i) (k + 1 - r))) =
          sumRange (k + 1) (fun r => sumRange (r + 1) (fun i => F i (r - i) (k - r + 1))) := by
        apply sumRange_congr
        intro r hr
        have hkr : k + 1 - r = k - r + 1 := by omega
        rw [hkr]
      rw [hsub]
      exact ih (fun i j l => F i j (l + 1))
    have hR1 : sumRange (k + 1) (fun i => sumRange (k + 1 - i + 1) (fun j => F i j (k + 1 - i - j))) =
        sumRange (k + 1) (fun i => sumRange (k - i + 1) (fun j => F i j (k - i - j + 1))) +
        sumRange (k + 1) (fun i => F i (k + 1 - i) 0) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro i hi
      have hlen : k + 1 - i + 1 = (k - i + 1) + 1 := by omega
      rw [hlen]
      change sumRange (k - i + 1) (fun j => F i j (k + 1 - i - j)) +
        F i (k - i + 1) (k + 1 - i - (k - i + 1)) =
        sumRange (k - i + 1) (fun j => F i j (k - i - j + 1)) + F i (k + 1 - i) 0
      have hpart : sumRange (k - i + 1) (fun j => F i j (k + 1 - i - j)) =
          sumRange (k - i + 1) (fun j => F i j (k - i - j + 1)) := by
        apply sumRange_congr
        intro j hj
        have hidx : k + 1 - i - j = k - i - j + 1 := by omega
        rw [hidx]
      have hlast1 : k - i + 1 = k + 1 - i := by omega
      have hlast2 : k + 1 - i - (k - i + 1) = 0 := by omega
      rw [hpart, hlast2, hlast1]
    have hL2 : sumRange (k + 2) (fun i => F i (k + 1 - i) (k + 1 - (k + 1))) =
        sumRange (k + 1) (fun i => F i (k + 1 - i) 0) + F (k + 1) 0 0 := by
      change sumRange (k + 1) (fun i => F i (k + 1 - i) (k + 1 - (k + 1))) +
        F (k + 1) (k + 1 - (k + 1)) (k + 1 - (k + 1)) = _
      simp only [Nat.sub_self]
    have hR2 : sumRange (k + 1 - (k + 1) + 1) (fun j => F (k + 1) j (k + 1 - (k + 1) - j)) =
        F (k + 1) 0 0 := by
      simp only [Nat.sub_self, sumRange, Int.zero_add]
    rw [hL1, hL2, hR1, hR2]
    omega

private lemma coeffOrZero_of_le {n : Nat} (f : ChowPn n) {i : Nat} (hi : i ≤ n) :
    coeffOrZero f i = f ⟨i, Nat.lt_succ_of_le hi⟩ := by
  unfold coeffOrZero
  exact dif_pos hi

private lemma chowMul_comm {n : Nat} (f g : ChowPn n) : chowMul f g = chowMul g f := by
  funext k
  unfold chowMul
  rw [← sumRange_rev (k.val + 1) (fun i => coeffOrZero f i * coeffOrZero g (k.val - i))]
  apply sumRange_congr
  intro i hi
  have h1 : k.val + 1 - 1 - i = k.val - i := by omega
  have h2 : k.val - (k.val - i) = i := by omega
  rw [h1, h2]
  exact Int.mul_comm _ _

private lemma chowMul_assoc {n : Nat} (f g h : ChowPn n) :
    chowMul (chowMul f g) h = chowMul f (chowMul g h) := by
  funext k
  change sumRange (k.val + 1) (fun r => coeffOrZero (chowMul f g) r * coeffOrZero h (k.val - r)) =
    sumRange (k.val + 1) (fun i => coeffOrZero f i * coeffOrZero (chowMul g h) (k.val - i))
  have hL : sumRange (k.val + 1) (fun r => coeffOrZero (chowMul f g) r * coeffOrZero h (k.val - r)) =
      sumRange (k.val + 1) (fun r => sumRange (r + 1)
        (fun i => coeffOrZero f i * coeffOrZero g (r - i) * coeffOrZero h (k.val - r))) := by
    apply sumRange_congr
    intro r hr
    have hrn : r ≤ n := by have := k.isLt; omega
    rw [coeffOrZero_of_le (chowMul f g) hrn]
    unfold chowMul
    rw [sumRange_mul_right]
  have hR : sumRange (k.val + 1) (fun i => coeffOrZero f i * coeffOrZero (chowMul g h) (k.val - i)) =
      sumRange (k.val + 1) (fun i => sumRange (k.val - i + 1)
        (fun j => coeffOrZero f i * (coeffOrZero g j * coeffOrZero h (k.val - i - j)))) := by
    apply sumRange_congr
    intro i hi
    have hkn : k.val - i ≤ n := by have := k.isLt; omega
    rw [coeffOrZero_of_le (chowMul g h) hkn]
    unfold chowMul
    rw [sumRange_mul_left]
  rw [hL, hR]
  have hswap := sumRange_swap_tri k.val
    (fun i j l => coeffOrZero f i * coeffOrZero g j * coeffOrZero h l)
  rw [hswap]
  apply sumRange_congr
  intro i _
  apply sumRange_congr
  intro j _
  exact Int.mul_assoc _ _ _

private lemma chowMul_one {n : Nat} (f : ChowPn n) : chowMul f (chowOne n) = f := by
  funext k
  unfold chowMul
  change sumRange k.val (fun i => coeffOrZero f i * coeffOrZero (chowOne n) (k.val - i)) +
    coeffOrZero f k.val * coeffOrZero (chowOne n) (k.val - k.val) = f k
  have hzero : sumRange k.val (fun i => coeffOrZero f i * coeffOrZero (chowOne n) (k.val - i)) = 0 := by
    apply sumRange_zero
    intro i hi
    have hne : k.val - i ≠ 0 := by omega
    have hle : k.val - i ≤ n := by have := k.isLt; omega
    rw [coeffOrZero_of_le (chowOne n) hle]
    unfold chowOne
    simp only [hne, ↓reduceIte, Int.mul_zero]
  rw [hzero, Int.zero_add]
  have hkn : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have h0n : 0 ≤ n := Nat.zero_le n
  rw [Nat.sub_self, coeffOrZero_of_le f hkn, coeffOrZero_of_le (chowOne n) h0n]
  unfold chowOne
  simp only [↓reduceIte, Int.mul_one]

private lemma chowMul_isUnit {n : Nat} {f g : ChowPn n}
    (hf : IsUnitChern f) (hg : IsUnitChern g) : IsUnitChern (chowMul f g) := by
  change sumRange 1 (fun i => coeffOrZero f i * coeffOrZero g (0 - i)) = 1
  simp only [sumRange, Int.zero_add, Nat.sub_self]
  have h0n : 0 ≤ n := Nat.zero_le n
  rw [coeffOrZero_of_le f h0n, coeffOrZero_of_le g h0n]
  unfold IsUnitChern at hf hg
  rw [hf, hg]
  rfl

private lemma chowInv_isUnit {n : Nat} (c : ChowPn n) : IsUnitChern (chowInv n c) := by
  unfold IsUnitChern chowInv
  rw [chowInvCoeff.eq_1]

private lemma chowMul_chowInv {n : Nat} {c : ChowPn n} (hc : IsUnitChern c) :
    chowMul c (chowInv n c) = chowOne n := by
  funext k
  cases hk : k.val with
  | zero =>
    have hk0 : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk
    subst hk0
    exact chowMul_isUnit hc (chowInv_isUnit c)
  | succ m =>
    unfold chowMul
    rw [hk, sumRange_succ_head]
    have h0n : 0 ≤ n := Nat.zero_le n
    have hmn : m + 1 ≤ n := by have := k.isLt; omega
    rw [Nat.sub_zero, coeffOrZero_of_le c h0n, coeffOrZero_of_le (chowInv n c) hmn]
    unfold IsUnitChern at hc
    rw [hc, Int.one_mul]
    have hinv_m : chowInv n c ⟨m + 1, Nat.lt_succ_of_le hmn⟩ =
        -(sumRange (m + 1) (fun j => coeffOrZero c (m + 1 - j) * chowInvCoeff n c j)) := by
      change chowInvCoeff n c (m + 1) = _
      rw [chowInvCoeff.eq_2, sumBelow_eq_sumRange]
    have hrev : sumRange (m + 1) (fun i => coeffOrZero c (i + 1) * coeffOrZero (chowInv n c) (m + 1 - (i + 1))) =
        sumRange (m + 1) (fun j => coeffOrZero c (m + 1 - j) * chowInvCoeff n c j) := by
      rw [← sumRange_rev (m + 1) (fun j => coeffOrZero c (m + 1 - j) * chowInvCoeff n c j)]
      apply sumRange_congr
      intro i hi
      have h1 : m + 1 - (m + 1 - 1 - i) = i + 1 := by omega
      have h2 : m + 1 - (i + 1) = m + 1 - 1 - i := by omega
      have h3 : m + 1 - 1 - i ≤ n := by have := k.isLt; omega
      rw [h1, h2, coeffOrZero_of_le (chowInv n c) h3]
      rfl
    rw [hinv_m, hrev]
    unfold chowOne
    rw [hk]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    omega

private lemma chowInv_unique {n : Nat} {c d : ChowPn n}
    (hc : IsUnitChern c) (hd : chowMul c d = chowOne n) : d = chowInv n c := by
  have h1 : d = chowMul d (chowOne n) := (chowMul_one d).symm
  rw [h1, ← chowMul_chowInv hc, ← chowMul_assoc, chowMul_comm d c, hd,
    chowMul_comm (chowOne n), chowMul_one]

private lemma part1 (n : Nat) :
    (∀ f g : ChowPn n, chowMul f g = chowMul g f) ∧
    (∀ f g h : ChowPn n, chowMul (chowMul f g) h = chowMul f (chowMul g h)) ∧
    (∀ f : ChowPn n, chowMul f (chowOne n) = f) ∧
    (∀ f g : ChowPn n, IsUnitChern f → IsUnitChern g → IsUnitChern (chowMul f g)) ∧
    (∀ c : ChowPn n, IsUnitChern c →
      IsUnitChern (chowInv n c) ∧
      chowMul c (chowInv n c) = chowOne n ∧
      (∀ d : ChowPn n, chowMul c d = chowOne n → d = chowInv n c)) := by
  refine ⟨chowMul_comm, chowMul_assoc, chowMul_one, fun f g hf hg => chowMul_isUnit hf hg, ?_⟩
  intro c hc
  exact ⟨chowInv_isUnit c, chowMul_chowInv hc, fun d hd => chowInv_unique hc hd⟩

private lemma chowInv_one (n : Nat) : chowInv n (chowOne n) = chowOne n := by
  have h1 : IsUnitChern (chowOne n) := by unfold IsUnitChern chowOne; rfl
  exact (chowInv_unique h1 (chowMul_one (chowOne n))).symm

private lemma hasRes_eq_altChern {n : Nat} {Shv : Type}
    {Exact : Shv → Shv → Shv → Prop} {LocFree : Shv → Prop}
    {c : Shv → ChowPn n}
    (hunit : ∀ F, IsUnitChern (c F))
    (hwhit : ∀ A B C, Exact A B C → c B = chowMul (c A) (c C))
    {F : Shv} {res : List Shv} (hres : HasRes Exact LocFree F res) :
    c F = altChern c res := by
  induction hres with
  | single _ =>
    simp only [altChern, chowInv_one, chowMul_one]
  | @step F K E rest _ hex _ ih =>
    simp only [altChern]
    rw [← ih]
    have hE := hwhit K E F hex
    have hKinv := chowMul_chowInv (hunit K)
    calc
      c F = chowMul (c F) (chowOne n) := (chowMul_one (c F)).symm
      _ = chowMul (c F) (chowMul (c K) (chowInv n (c K))) := by rw [hKinv]
      _ = chowMul (chowMul (c K) (c F)) (chowInv n (c K)) := by
        rw [← chowMul_assoc, chowMul_comm (c F) (c K)]
      _ = chowMul (c E) (chowInv n (c K)) := by rw [← hE]

private lemma altChern_congr_of_hasRes {n : Nat} {Shv : Type}
    {Exact : Shv → Shv → Shv → Prop} {LocFree : Shv → Prop}
    {c1 c2 : Shv → ChowPn n}
    (hagree : ∀ E, LocFree E → c1 E = c2 E)
    {F : Shv} {res : List Shv} (hres : HasRes Exact LocFree F res) :
    altChern c1 res = altChern c2 res := by
  induction hres with
  | single hE =>
    simp only [altChern, hagree _ hE]
  | step hE _ _ ih =>
    simp only [altChern, hagree _ hE, ih]

private lemma part2 (n : Nat) (Shv : Type)
    (Exact : Shv → Shv → Shv → Prop) (LocFree : Shv → Prop) :
    (∀ (c : Shv → ChowPn n),
      (∀ F, IsUnitChern (c F)) →
      (∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) →
      ∀ F res, HasRes Exact LocFree F res → c F = altChern c res) ∧
    (∀ (c1 c2 : Shv → ChowPn n),
      (∀ F, IsUnitChern (c1 F)) →
      (∀ F, IsUnitChern (c2 F)) →
      (∀ A B C, Exact A B C → c1 B = chowMul (c1 A) (c1 C)) →
      (∀ A B C, Exact A B C → c2 B = chowMul (c2 A) (c2 C)) →
      (∀ E, LocFree E → c1 E = c2 E) →
      ∀ F res, HasRes Exact LocFree F res → c1 F = c2 F) ∧
    (∀ (c : Shv → ChowPn n),
      (∀ F, IsUnitChern (c F)) →
      (∀ A B C, Exact A B C → c B = chowMul (c A) (c C)) →
      ∀ F res1 res2, HasRes Exact LocFree F res1 → HasRes Exact LocFree F res2 →
        altChern c res1 = altChern c res2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hu hw F res hres
    exact hasRes_eq_altChern hu hw hres
  · intro c1 c2 hu1 hu2 hw1 hw2 hagree F res hres
    rw [hasRes_eq_altChern hu1 hw1 hres, hasRes_eq_altChern hu2 hw2 hres]
    exact altChern_congr_of_hasRes hagree hres
  · intro c hu hw F res1 res2 hres1 hres2
    rw [← hasRes_eq_altChern hu hw hres1, ← hasRes_eq_altChern hu hw hres2]

private lemma isLineSum_eq_prodLine {n : Nat} {Shv : Type}
    {Exact : Shv → Shv → Shv → Prop} {line : Int → Shv}
    {c : Shv → ChowPn n}
    (hwhit : ∀ A B C, Exact A B C → c B = chowMul (c A) (c C))
    (hline : ∀ d : Int, c (line d) = chowLine n d)
    {E : Shv} {ds : List Int} (hsum : IsLineSum Exact line E ds) :
    c E = prodLine n ds := by
  induction hsum with
  | single d =>
    simp only [prodLine, hline d, chowMul_one]
  | @cons A B d ds hex _ ih =>
    simp only [prodLine]
    rw [hwhit _ _ _ hex, hline d, ih]

private lemma part3 (n : Nat) (Shv : Type)
    (Exact : Shv → Shv → Shv → Prop) (line : Int → Shv)
    (c : Shv → ChowPn n)
    (hu : ∀ F, IsUnitChern (c F))
    (hw : ∀ A B C, Exact A B C → c B = chowMul (c A) (c C))
    (hline : ∀ d : Int, c (line d) = chowLine n d) :
    (∀ E ds, IsLineSum Exact line E ds → c E = prodLine n ds) ∧
    (∀ (c' : Shv → ChowPn n),
      (∀ F, IsUnitChern (c' F)) →
      (∀ A B C, Exact A B C → c' B = chowMul (c' A) (c' C)) →
      (∀ d : Int, c' (line d) = chowLine n d) →
      ∀ F res, HasRes Exact (fun E => ∃ ds, IsLineSum Exact line E ds) F res →
        c F = c' F) := by
  refine ⟨fun E ds hsum => isLineSum_eq_prodLine hw hline hsum, ?_⟩
  intro c' hu' hw' hline' F res hres
  have hagree : ∀ E, (∃ ds, IsLineSum Exact line E ds) → c E = c' E := by
    rintro E ⟨ds, hds⟩
    rw [isLineSum_eq_prodLine hw hline hds, isLineSum_eq_prodLine hw' hline' hds]
  rw [hasRes_eq_altChern hu hw hres, hasRes_eq_altChern hu' hw' hres]
  exact altChern_congr_of_hasRes hagree hres

private def cILClosed (n : Nat) : ChowPn n :=
  fun k => if k.val = 0 then 1 else if k.val = 1 then 0 else ((2 ^ (k.val - 2) : Nat) : Int)

private lemma coeff_chowLine_zero {n : Nat} (d : Int) :
    coeffOrZero (chowLine n d) 0 = 1 := by
  rw [coeffOrZero_of_le (chowLine n d) (Nat.zero_le n)]
  rfl

private lemma coeff_chowLine_one {n : Nat} (d : Int) (h1 : 1 ≤ n) :
    coeffOrZero (chowLine n d) 1 = d := by
  rw [coeffOrZero_of_le (chowLine n d) h1]
  unfold chowLine
  simp only [Nat.one_ne_zero, ↓reduceIte]

private lemma coeff_chowLine_ge2 {n : Nat} (d : Int) {i : Nat} (hi : 2 ≤ i) :
    coeffOrZero (chowLine n d) i = 0 := by
  unfold coeffOrZero
  split
  · unfold chowLine
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]
  · rfl

private lemma chowMul_chowLine_apply {n : Nat} (d : Int) (f : ChowPn n) (k : Fin (n + 1)) :
    chowMul (chowLine n d) f k =
      if k.val = 0 then f ⟨0, Nat.zero_lt_succ n⟩
      else f k + d * coeffOrZero f (k.val - 1) := by
  cases hk : k.val with
  | zero =>
    have hk0 : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk
    subst hk0
    change sumRange 1 (fun i => coeffOrZero (chowLine n d) i * coeffOrZero f (0 - i)) =
      if 0 = 0 then f ⟨0, Nat.zero_lt_succ n⟩ else _
    simp only [sumRange, Int.zero_add, Nat.sub_self, ↓reduceIte]
    rw [coeff_chowLine_zero, Int.one_mul, coeffOrZero_of_le f (Nat.zero_le n)]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold chowMul
    rw [hk, sumRange_succ_head]
    have hmn : m + 1 ≤ n := by have := k.isLt; omega
    have h1n : 1 ≤ n := by omega
    rw [Nat.sub_zero, coeff_chowLine_zero, Int.one_mul, coeffOrZero_of_le f hmn]
    have hfk : f ⟨m + 1, Nat.lt_succ_of_le hmn⟩ = f k := congrArg f (Fin.ext hk.symm)
    rw [hfk]
    cases m with
    | zero =>
      simp only [sumRange, Int.zero_add, Nat.sub_self]
      rw [coeff_chowLine_one d h1n]
    | succ m' =>
      rw [sumRange_succ_head]
      have hrest : sumRange (m' + 1)
          (fun i => coeffOrZero (chowLine n d) (i + 1 + 1) * coeffOrZero f (m' + 1 + 1 - (i + 1 + 1))) = 0 := by
        apply sumRange_zero
        intro i _
        rw [coeff_chowLine_ge2 d (by omega), Int.zero_mul]
      rw [hrest, Int.add_zero]
      have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
      rw [hsub, coeff_chowLine_one d h1n]

private lemma chowMul_neg2_cILClosed (n : Nat) :
    chowMul (chowLine n (-2)) (cILClosed n) = chowMul (chowLine n (-1)) (chowLine n (-1)) := by
  funext k
  rw [chowMul_chowLine_apply (-2) (cILClosed n) k, chowMul_chowLine_apply (-1) (chowLine n (-1)) k]
  cases hk : k.val with
  | zero =>
    unfold cILClosed chowLine
    simp only [↓reduceIte]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hmn : m ≤ n := by have := k.isLt; omega
    rw [coeffOrZero_of_le (cILClosed n) hmn, coeffOrZero_of_le (chowLine n (-1)) hmn]
    cases m with
    | zero =>
      unfold cILClosed chowLine
      simp only [hk, ↓reduceIte]
      decide
    | succ m' =>
      cases m' with
      | zero =>
        unfold cILClosed chowLine
        simp only [hk]
        decide
      | succ m'' =>
        unfold cILClosed chowLine
        have hne0 : m'' + 3 ≠ 0 := by omega
        have hne1 : m'' + 3 ≠ 1 := by omega
        have hne0' : m'' + 2 ≠ 0 := by omega
        have hne1' : m'' + 2 ≠ 1 := by omega
        simp only [hk, hne0, hne1, hne0', hne1', ↓reduceIte, Int.mul_zero, Int.add_zero]
        have hsub1 : m'' + 3 - 2 = m'' + 1 := by omega
        have hsub2 : m'' + 1 + 1 - 2 = m'' := by omega
        rw [hsub1, hsub2, Nat.pow_succ, Int.natCast_mul]
        omega

private lemma part4 (n : Nat) :
    let cIL := chowMul (chowMul (chowLine n (-1)) (chowLine n (-1)))
      (chowInv n (chowLine n (-2)))
    ∀ k : Fin (n + 1),
      (k.val = 0 → cIL k = 1) ∧
      (k.val = 1 → cIL k = 0) ∧
      (2 ≤ k.val → cIL k = ((2 ^ (k.val - 2) : Nat) : Int)) := by
  intro cIL k
  have hu2 : IsUnitChern (chowLine n (-2)) := by
    unfold IsUnitChern chowLine
    rfl
  have hcIL : cIL = cILClosed n := by
    show chowMul (chowMul (chowLine n (-1)) (chowLine n (-1)))
      (chowInv n (chowLine n (-2))) = cILClosed n
    rw [← chowMul_neg2_cILClosed n, chowMul_comm (chowLine n (-2)) (cILClosed n),
      chowMul_assoc, chowMul_chowInv hu2, chowMul_one]
  rw [hcIL]
  unfold cILClosed
  refine ⟨?_, ?_, ?_⟩
  · intro h0; simp only [h0, ↓reduceIte]
  · intro h1; simp only [h1, Nat.one_ne_zero, ↓reduceIte]
  · intro h2
    have hne0 : k.val ≠ 0 := by omega
    have hne1 : k.val ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte]

theorem OMA.solution : type_of% @OMA.S_mo_304437.main :=
  ⟨part1, part2, part3, part4⟩
