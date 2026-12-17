import OMAStatements.S_mo_103984

open OMA.S_mo_103984

private lemma g_mul_left_cancel {G : Type} [Group G] (a b c : G) (h : a * b = a * c) : b = c := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := congrArg (a⁻¹ * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at h1
  exact h1

private lemma g_mul_inv_cancel {G : Type} [Group G] (a : G) : a * a⁻¹ = 1 := by
  apply g_mul_left_cancel a⁻¹
  rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one]

private lemma g_mul_right_cancel {G : Type} [Group G] (a b c : G) (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * c⁻¹ = (b * c) * c⁻¹ := congrArg (· * c⁻¹) h
  rw [mul_assoc, mul_assoc, g_mul_inv_cancel, mul_one, mul_one] at h1
  exact h1

private lemma g_inv_inv {G : Type} [Group G] (a : G) : a⁻¹⁻¹ = a := by
  apply g_mul_left_cancel a⁻¹
  rw [g_mul_inv_cancel, inv_mul_cancel]

private lemma g_mul_inv_rev {G : Type} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply g_mul_left_cancel (a * b)
  rw [g_mul_inv_cancel, mul_assoc, ← mul_assoc b b⁻¹ a⁻¹, g_mul_inv_cancel, one_mul, g_mul_inv_cancel]

private lemma g_inv_one {G : Type} [Group G] : (1 : G)⁻¹ = 1 := by
  rw [← mul_one (1 : G)⁻¹, inv_mul_cancel]

private lemma g_inv_mul_cancel_left {G : Type} [Group G] (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul_cancel, one_mul]

private lemma g_mul_inv_cancel_left {G : Type} [Group G] (a b : G) : a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, g_mul_inv_cancel, one_mul]

private lemma μ_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) : D.μ 1 = 1 := by
  have h := D.μ_mul D.one_mem D.one_mem
  rw [mul_one] at h
  exact g_mul_left_cancel (D.μ 1) (D.μ 1) 1 (by rw [mul_one]; exact h.symm)

private lemma μ_inv {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) {a : G} (ha : D.K a) : D.μ a⁻¹ = (D.μ a)⁻¹ := by
  have h := D.μ_mul (D.inv_mem ha) ha
  rw [inv_mul_cancel, μ_one D] at h
  exact g_mul_right_cancel (D.μ a⁻¹) (D.μ a)⁻¹ (D.μ a) (by rw [inv_mul_cancel]; exact h.symm)

private lemma prodFin_congr {A : Type} [CommGroup A] {n : Nat} {f g : Fin n → A}
    (h : ∀ i : Fin n, f i = g i) : prodFin n f = prodFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prodFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private lemma prodFin_succ {A : Type} [CommGroup A] (n : Nat) (f : Fin (n + 1) → A) :
    prodFin (n + 1) f = prodFin n (fun i => f i.castSucc) * f (Fin.last n) := rfl

private lemma prodFin_one {A : Type} [CommGroup A] (n : Nat) :
    prodFin n (fun _ => (1 : A)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prodFin
    rw [ih, mul_one]

private lemma prodFin_mul {A : Type} [CommGroup A] {n : Nat} (f g : Fin n → A) :
    prodFin n (fun i => f i * g i) = prodFin n f * prodFin n g := by
  induction n with
  | zero =>
    unfold prodFin
    rw [mul_one]
  | succ n ih =>
    unfold prodFin
    dsimp only
    rw [ih]
    have h1 : prodFin n (fun i => f i.castSucc) * prodFin n (fun i => g i.castSucc) *
        (f (Fin.last n) * g (Fin.last n)) =
        prodFin n (fun i => f i.castSucc) * f (Fin.last n) *
        (prodFin n (fun i => g i.castSucc) * g (Fin.last n)) := by
      rw [mul_assoc (prodFin n (fun i => f i.castSucc)),
        ← mul_assoc (prodFin n (fun i => g i.castSucc)) (f (Fin.last n)),
        mul_comm (prodFin n (fun i => g i.castSucc)) (f (Fin.last n)),
        mul_assoc (f (Fin.last n)), ← mul_assoc]
    exact h1

private def skipIdx {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private lemma skipIdx_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) : skipIdx k i ≠ k := by
  intro heq
  have hv : (skipIdx k i).val = k.val := congrArg Fin.val heq
  unfold skipIdx at hv
  split at hv <;> dsimp only at hv <;> omega

private lemma skipIdx_inj {n : Nat} (k : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx k i = skipIdx k j) : i = j := by
  have hv : (skipIdx k i).val = (skipIdx k j).val := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> split at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

private lemma skipIdx_surj {n : Nat} (k x : Fin (n + 1)) (hx : x ≠ k) :
    ∃ i : Fin n, skipIdx k i = x := by
  have hne : x.val ≠ k.val := fun hv => hx (Fin.ext hv)
  by_cases hlt : x.val < k.val
  · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
    unfold skipIdx
    simp only [hlt, ↓reduceDIte]
  · refine ⟨⟨x.val - 1, by omega⟩, Fin.ext ?_⟩
    unfold skipIdx
    have hnot : ¬ (x.val - 1 < k.val) := by omega
    simp only [hnot, ↓reduceDIte]
    omega

private lemma prodFin_extract {A : Type} [CommGroup A] :
    ∀ (n : Nat) (f : Fin (n + 1) → A) (k : Fin (n + 1)),
      prodFin (n + 1) f = prodFin n (fun i => f (skipIdx k i)) * f k
  | 0, f, k => by
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    rw [hk, prodFin_succ]
    rfl
  | n + 1, f, k => by
    by_cases hlast : k.val = n + 1
    · have hk : k = Fin.last (n + 1) := Fin.ext hlast
      rw [hk, prodFin_succ]
      congr 1
      apply prodFin_congr
      intro i
      congr 1
      apply Fin.ext
      unfold skipIdx
      have hi : i.val < (Fin.last (n + 1)).val := by simp only [Fin.val_last]; omega
      simp only [hi, ↓reduceDIte, Fin.val_castSucc]
    · let k' : Fin (n + 1) := ⟨k.val, by omega⟩
      have hk : k = k'.castSucc := Fin.ext rfl
      rw [prodFin_succ (n + 1) f, prodFin_extract n (fun i => f i.castSucc) k']
      rw [mul_assoc, mul_comm (f k'.castSucc) (f (Fin.last (n + 1))), ← mul_assoc, ← hk]
      congr 1
      rw [prodFin_succ n (fun i => f (skipIdx k i))]
      congr 1
      · apply prodFin_congr
        intro i
        congr 1
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc]
        by_cases hlt : i.val < k.val
        · have hlt' : i.val < k'.val := hlt
          simp only [hlt, hlt', ↓reduceDIte]
        · have hlt' : ¬ (i.val < k'.val) := hlt
          simp only [hlt, hlt', ↓reduceDIte]
      · congr 1
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_last]
        have hnot : ¬ (n < k.val) := by omega
        simp only [hnot, ↓reduceDIte]

private lemma prodFin_perm {A : Type} [CommGroup A] :
    ∀ (n : Nat) (f : Fin n → A) (π : Fin n → Fin n),
      (∀ i j, π i = π j → i = j) → (∀ j, ∃ i, π i = j) →
      prodFin n (fun i => f (π i)) = prodFin n f
  | 0, _, _, _, _ => rfl
  | n + 1, f, π, hinj, hsurj => by
    rcases hsurj (Fin.last n) with ⟨k, hk⟩
    have hlt : ∀ i : Fin n, (π (skipIdx k i)).val < n := by
      intro i
      have hne : π (skipIdx k i) ≠ Fin.last n := by
        intro heq
        exact skipIdx_ne k i (hinj _ _ (heq.trans hk.symm))
      have hv : (π (skipIdx k i)).val ≠ n := fun hv => hne (Fin.ext hv)
      have hbd := (π (skipIdx k i)).isLt
      omega
    let π' : Fin n → Fin n := fun i => ⟨(π (skipIdx k i)).val, hlt i⟩
    have hinj' : ∀ i j, π' i = π' j → i = j := by
      intro i j hij
      have hv : (π' i).val = (π' j).val := congrArg Fin.val hij
      exact skipIdx_inj k (hinj _ _ (Fin.ext hv))
    have hsurj' : ∀ j : Fin n, ∃ i : Fin n, π' i = j := by
      intro j
      rcases hsurj j.castSucc with ⟨x, hx⟩
      have hxk : x ≠ k := by
        intro heq
        rw [heq] at hx
        have h1 : (Fin.last n).val = j.castSucc.val := congrArg Fin.val (hk.symm.trans hx)
        simp only [Fin.val_last, Fin.val_castSucc] at h1
        omega
      rcases skipIdx_surj k x hxk with ⟨i, hi⟩
      refine ⟨i, Fin.ext ?_⟩
      change (π (skipIdx k i)).val = j.val
      rw [hi, hx]
      rfl
    rw [prodFin_extract n (fun i => f (π i)) k, hk, prodFin_succ n f]
    congr 1
    have hcongr : prodFin n (fun i => f (π (skipIdx k i))) =
        prodFin n (fun i => f (π' i).castSucc) := by
      apply prodFin_congr
      intro i
      congr 1
    rw [hcongr]
    exact prodFin_perm n (fun i => f i.castSucc) π' hinj' hsurj'

private lemma act_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (i : Fin n) : D.act 1 i = i := by
  have h := D.act_spec 1 i
  rw [mul_one] at h
  exact (D.coset_unique i (D.act 1 i) h).symm

private lemma act_mul {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) (i : Fin n) :
    D.act (g * h) i = D.act h (D.act g i) := by
  have h1 := D.act_spec g i
  have h2 := D.act_spec h (D.act g i)
  have h3 := D.mul_mem h1 h2
  have heq : D.T i * g * (D.T (D.act g i))⁻¹ * (D.T (D.act g i) * h * (D.T (D.act h (D.act g i)))⁻¹) =
      D.T i * (g * h) * (D.T (D.act h (D.act g i)))⁻¹ := by
    simp only [mul_assoc, g_inv_mul_cancel_left]
  rw [heq] at h3
  have h4 := D.act_spec (g * h) i
  have h5 := D.mul_mem (D.inv_mem h3) h4
  have heq2 : (D.T i * (g * h) * (D.T (D.act h (D.act g i)))⁻¹)⁻¹ *
      (D.T i * (g * h) * (D.T (D.act (g * h) i))⁻¹) =
      D.T (D.act h (D.act g i)) * (D.T (D.act (g * h) i))⁻¹ := by
    rw [g_mul_inv_rev, g_inv_inv, mul_assoc (D.T (D.act h (D.act g i))),
      ← mul_assoc (D.T i * (g * h))⁻¹ (D.T i * (g * h)),
      inv_mul_cancel, one_mul]
  rw [heq2] at h5
  exact (D.coset_unique (D.act h (D.act g i)) (D.act (g * h) i) h5).symm

private lemma act_bij {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) : IsMonomialMat (inducedMonomial D g) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi : D.act g⁻¹ (D.act g i) = i := by
      rw [← act_mul D g g⁻¹ i, g_mul_inv_cancel, act_one]
    have hj : D.act g⁻¹ (D.act g j) = j := by
      rw [← act_mul D g g⁻¹ j, g_mul_inv_cancel, act_one]
    rw [← hi, ← hj]
    exact congrArg (D.act g⁻¹) hij
  · intro j
    refine ⟨D.act g⁻¹ j, ?_⟩
    change D.act g (D.act g⁻¹ j) = j
    rw [← act_mul D g⁻¹ g j, inv_mul_cancel, act_one]

private lemma inducedMonomial_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) : inducedMonomial D 1 = monomialOne := by
  unfold inducedMonomial monomialOne
  congr 1
  · funext i
    exact act_one D i
  · funext i
    unfold cocycle
    rw [act_one D i, mul_one, g_mul_inv_cancel, μ_one D]

private lemma inducedMonomial_mul {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) :
    inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h) := by
  unfold inducedMonomial monomialMul
  congr 1
  · funext i
    exact act_mul D g h i
  · funext i
    unfold cocycle
    rw [← D.μ_mul (D.act_spec g i) (D.act_spec h (D.act g i))]
    congr 1
    rw [act_mul D g h i]
    simp only [mul_assoc, g_inv_mul_cancel_left]

private lemma monomialDet_mul {A : Type} [CommGroup A] {n : Nat}
    (M N : MonomialMat A n) (hM : IsMonomialMat M) :
    monomialDet (monomialMul M N) = monomialDet M * monomialDet N := by
  unfold monomialDet monomialMul
  dsimp only
  rw [prodFin_mul, prodFin_perm n N.diag M.perm hM.1 hM.2]

private lemma part4 (G A : Type) [Group G] [CommGroup A] (n : Nat)
    (D1 D2 : TransferData G A n) :
    (∃ M : MonomialMat A n, IsMonomialMat M ∧
      ∀ g, monomialMul M (inducedMonomial D1 g) = monomialMul (inducedMonomial D2 g) M) ↔
    (∃ x : G, (∀ k, D2.K k ↔ D1.K (x * k * x⁻¹)) ∧
      (∀ k, D2.K k → D2.μ k = D1.μ (x * k * x⁻¹))) := by
  constructor
  · rintro ⟨M, hM, hconj⟩
    rcases D2.coset_cover 1 with ⟨i0, hi0⟩
    rw [one_mul] at hi0
    have hT2 : D2.K (D2.T i0) := by
      have h := D2.inv_mem hi0
      rw [g_inv_inv] at h
      exact h
    let j0 := M.perm i0
    refine ⟨D1.T j0, ?_, ?_⟩
    · intro k
      have hperm : ∀ g i, D1.act g (M.perm i) = M.perm (D2.act g i) := by
        intro g i
        exact congrFun (congrArg MonomialMat.perm (hconj g)) i
      have hiff2 : D2.K k ↔ D2.act k i0 = i0 := by
        constructor
        · intro hk
          have h1 := D2.act_spec k i0
          have h2 := D2.mul_mem (D2.inv_mem (D2.mul_mem hT2 hk)) h1
          have heq : (D2.T i0 * k)⁻¹ * (D2.T i0 * k * (D2.T (D2.act k i0))⁻¹) =
              (D2.T (D2.act k i0))⁻¹ := by
            rw [← mul_assoc, inv_mul_cancel, one_mul]
          rw [heq] at h2
          have h3 := D2.mul_mem hT2 h2
          exact (D2.coset_unique i0 (D2.act k i0) h3).symm
        · intro hfix
          have h1 := D2.act_spec k i0
          rw [hfix] at h1
          have h2 := D2.mul_mem (D2.inv_mem hT2) (D2.mul_mem h1 hT2)
          have heq : (D2.T i0)⁻¹ * (D2.T i0 * k * (D2.T i0)⁻¹ * D2.T i0) = k := by
            rw [mul_assoc (D2.T i0 * k), inv_mul_cancel, mul_one, ← mul_assoc, inv_mul_cancel, one_mul]
          rw [heq] at h2
          exact h2
      have hiff1 : D1.K (D1.T j0 * k * (D1.T j0)⁻¹) ↔ D1.act k j0 = j0 := by
        constructor
        · intro hk
          have h1 := D1.act_spec k j0
          have h2 := D1.mul_mem (D1.inv_mem hk) h1
          have heq : (D1.T j0 * k * (D1.T j0)⁻¹)⁻¹ * (D1.T j0 * k * (D1.T (D1.act k j0))⁻¹) =
              D1.T j0 * (D1.T (D1.act k j0))⁻¹ := by
            rw [g_mul_inv_rev, g_inv_inv, mul_assoc (D1.T j0),
              ← mul_assoc (D1.T j0 * k)⁻¹ (D1.T j0 * k), inv_mul_cancel, one_mul]
          rw [heq] at h2
          exact (D1.coset_unique j0 (D1.act k j0) h2).symm
        · intro hfix
          have h1 := D1.act_spec k j0
          rw [hfix] at h1
          exact h1
      rw [hiff2, hiff1]
      constructor
      · intro hfix
        change D1.act k (M.perm i0) = M.perm i0
        rw [hperm k i0, hfix]
      · intro hfix
        apply hM.1
        rw [← hperm k i0]
        exact hfix
    · intro k hk
      have hperm : ∀ g i, D1.act g (M.perm i) = M.perm (D2.act g i) := by
        intro g i
        exact congrFun (congrArg MonomialMat.perm (hconj g)) i
      have hdiag : ∀ g i, M.diag i * D1.μ (cocycle D1 (M.perm i) g) =
          D2.μ (cocycle D2 i g) * M.diag (D2.act g i) := by
        intro g i
        exact congrFun (congrArg MonomialMat.diag (hconj g)) i
      have hfix2 : D2.act k i0 = i0 := by
        have h1 := D2.act_spec k i0
        have h2 := D2.mul_mem (D2.inv_mem (D2.mul_mem hT2 hk)) h1
        have heq : (D2.T i0 * k)⁻¹ * (D2.T i0 * k * (D2.T (D2.act k i0))⁻¹) =
            (D2.T (D2.act k i0))⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
        rw [heq] at h2
        exact (D2.coset_unique i0 (D2.act k i0) (D2.mul_mem hT2 h2)).symm
      have hfix1 : D1.act k j0 = j0 := by
        change D1.act k (M.perm i0) = M.perm i0
        rw [hperm k i0, hfix2]
      have hd := hdiag k i0
      rw [hfix2] at hd
      rw [mul_comm (D2.μ (cocycle D2 i0 k)) (M.diag i0)] at hd
      have heq_μ : D1.μ (cocycle D1 j0 k) = D2.μ (cocycle D2 i0 k) :=
        g_mul_left_cancel (M.diag i0) _ _ hd
      unfold cocycle at heq_μ
      rw [hfix1, hfix2] at heq_μ
      have hμ2 : D2.μ (D2.T i0 * k * (D2.T i0)⁻¹) = D2.μ k := by
        rw [D2.μ_mul (D2.mul_mem hT2 hk) (D2.inv_mem hT2),
          D2.μ_mul hT2 hk, μ_inv D2 hT2,
          mul_comm (D2.μ (D2.T i0)) (D2.μ k), mul_assoc, g_mul_inv_cancel, mul_one]
      rw [hμ2] at heq_μ
      exact heq_μ.symm
  · rintro ⟨x, hK, hμ⟩
    have hcov : ∀ i : Fin n, ∃ j : Fin n, D1.K (x * D2.T i * (D1.T j)⁻¹) :=
      fun i => D1.coset_cover (x * D2.T i)
    let π : Fin n → Fin n := fun i => Classical.choose (hcov i)
    have hπ : ∀ i : Fin n, D1.K (x * D2.T i * (D1.T (π i))⁻¹) :=
      fun i => Classical.choose_spec (hcov i)
    let M : MonomialMat A n := {
      perm := π
      diag := fun i => D1.μ (x * D2.T i * (D1.T (π i))⁻¹)
    }
    have hM : IsMonomialMat M := by
      refine ⟨?_, ?_⟩
      · intro i i' heq
        change π i = π i' at heq
        have h1 := hπ i
        have h2 := hπ i'
        rw [heq] at h1
        have h3 := D1.mul_mem h1 (D1.inv_mem h2)
        have hcalc : x * D2.T i * (D1.T (π i'))⁻¹ * (x * D2.T i' * (D1.T (π i'))⁻¹)⁻¹ =
            x * (D2.T i * (D2.T i')⁻¹) * x⁻¹ := by
          rw [g_mul_inv_rev, g_mul_inv_rev, g_inv_inv,
            ← mul_assoc (x * D2.T i * (D1.T (π i'))⁻¹) (D1.T (π i')),
            mul_assoc (x * D2.T i) (D1.T (π i'))⁻¹ (D1.T (π i')),
            inv_mul_cancel, mul_one, ← mul_assoc, mul_assoc x (D2.T i) (D2.T i')⁻¹]
        rw [hcalc] at h3
        exact D2.coset_unique i i' ((hK _).mpr h3)
      · intro j
        rcases D2.coset_cover (x⁻¹ * D1.T j) with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        have h1 := (hK _).mp hi
        have hcalc : x * (x⁻¹ * D1.T j * (D2.T i)⁻¹) * x⁻¹ =
            (x * D2.T i * (D1.T j)⁻¹)⁻¹ := by
          simp only [g_mul_inv_rev, g_inv_inv, mul_assoc, g_mul_inv_cancel_left]
        rw [hcalc] at h1
        have h2 := D1.inv_mem h1
        rw [g_inv_inv] at h2
        have h3 := D1.mul_mem (D1.inv_mem (hπ i)) h2
        have hcalc2 : (x * D2.T i * (D1.T (π i))⁻¹)⁻¹ * (x * D2.T i * (D1.T j)⁻¹) =
            D1.T (π i) * (D1.T j)⁻¹ := by
          rw [g_mul_inv_rev, g_inv_inv, mul_assoc (D1.T (π i)),
            ← mul_assoc (x * D2.T i)⁻¹ (x * D2.T i), inv_mul_cancel, one_mul]
        rw [hcalc2] at h3
        exact D1.coset_unique (π i) j h3
    refine ⟨M, hM, ?_⟩
    intro g
    have hperm_eq : ∀ i : Fin n, D1.act g (π i) = π (D2.act g i) := by
      intro i
      have hk2 := D2.act_spec g i
      have hk1 : D1.K (x * (D2.T i * g * (D2.T (D2.act g i))⁻¹) * x⁻¹) := (hK _).mp hk2
      have hprod := D1.mul_mem (D1.inv_mem (hπ i)) (D1.mul_mem hk1 (hπ (D2.act g i)))
      have hcalc : (x * D2.T i * (D1.T (π i))⁻¹)⁻¹ *
          (x * (D2.T i * g * (D2.T (D2.act g i))⁻¹) * x⁻¹ *
            (x * D2.T (D2.act g i) * (D1.T (π (D2.act g i)))⁻¹)) =
          D1.T (π i) * g * (D1.T (π (D2.act g i)))⁻¹ := by
        simp only [g_mul_inv_rev, g_inv_inv, mul_assoc, g_inv_mul_cancel_left]
      rw [hcalc] at hprod
      have hspec := D1.act_spec g (π i)
      have hdiff := D1.mul_mem (D1.inv_mem hspec) hprod
      have hcalc2 : (D1.T (π i) * g * (D1.T (D1.act g (π i)))⁻¹)⁻¹ *
          (D1.T (π i) * g * (D1.T (π (D2.act g i)))⁻¹) =
          D1.T (D1.act g (π i)) * (D1.T (π (D2.act g i)))⁻¹ := by
        rw [g_mul_inv_rev, g_inv_inv, mul_assoc (D1.T (D1.act g (π i))),
          ← mul_assoc (D1.T (π i) * g)⁻¹ (D1.T (π i) * g), inv_mul_cancel, one_mul]
      rw [hcalc2] at hdiff
      exact D1.coset_unique (D1.act g (π i)) (π (D2.act g i)) hdiff
    unfold monomialMul inducedMonomial
    dsimp only [M]
    congr 1
    · funext i
      exact hperm_eq i
    · funext i
      have hk2 : D2.K (cocycle D2 i g) := D2.act_spec g i
      have hk1 : D1.K (x * cocycle D2 i g * x⁻¹) := (hK _).mp hk2
      have hc1 : D1.K (cocycle D1 (π i) g) := D1.act_spec g (π i)
      rw [hμ _ hk2, ← D1.μ_mul (hπ i) hc1,
        ← D1.μ_mul hk1 (hπ (D2.act g i))]
      congr 1
      unfold cocycle
      rw [hperm_eq i]
      simp only [mul_assoc, g_inv_mul_cancel_left]

private lemma part1 (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n) :
    (∀ g, IsMonomialMat (inducedMonomial D g)) ∧
    inducedMonomial D 1 = monomialOne ∧
    (∀ g h, inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h)) ∧
    (∀ M N : MonomialMat A n, IsMonomialMat M →
      monomialDet (monomialMul M N) = monomialDet M * monomialDet N) ∧
    (∀ g, monomialDet (inducedMonomial D g) = transfer D g) ∧
    (∀ g h, transfer D (g * h) = transfer D g * transfer D h) ∧
    (∀ g h, transfer D (g * h * g⁻¹ * h⁻¹) = 1) ∧
    (∀ D' : TransferData G A n,
      (∀ k, D.K k ↔ D'.K k) → (∀ k, D.K k → D.μ k = D'.μ k) →
      (∃ M : MonomialMat A n, IsMonomialMat M ∧
        ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial D' g) M) ∧
      (∀ g, transfer D g = transfer D' g)) := by
  have htr_mul : ∀ g h, transfer D (g * h) = transfer D g * transfer D h := by
    intro g h
    change monomialDet (inducedMonomial D (g * h)) =
      monomialDet (inducedMonomial D g) * monomialDet (inducedMonomial D h)
    rw [inducedMonomial_mul, monomialDet_mul _ _ (act_bij D g)]
  have htr_one : transfer D 1 = 1 := by
    change monomialDet (inducedMonomial D 1) = 1
    rw [inducedMonomial_one]
    exact prodFin_one n
  have htr_inv : ∀ g, transfer D g⁻¹ = (transfer D g)⁻¹ := by
    intro g
    have h := htr_mul g⁻¹ g
    rw [inv_mul_cancel, htr_one] at h
    exact g_mul_right_cancel _ _ (transfer D g) (by rw [inv_mul_cancel]; exact h.symm)
  refine ⟨act_bij D, inducedMonomial_one D, inducedMonomial_mul D,
    fun M N hM => monomialDet_mul M N hM, fun _ => rfl, htr_mul, ?_, ?_⟩
  · intro g h
    rw [htr_mul, htr_mul, htr_mul, htr_inv, htr_inv,
      mul_assoc (transfer D g) (transfer D h) (transfer D g)⁻¹,
      mul_comm (transfer D h) (transfer D g)⁻¹,
      ← mul_assoc (transfer D g) (transfer D g)⁻¹ (transfer D h),
      g_mul_inv_cancel, one_mul, g_mul_inv_cancel]
  · intro D' hK hμ
    have hconj : ∃ M : MonomialMat A n, IsMonomialMat M ∧
        ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial D' g) M := by
      refine (part4 G A n D D').mpr ⟨1, ?_, ?_⟩
      · intro k
        rw [one_mul, g_inv_one, mul_one]
        exact (hK k).symm
      · intro k hk
        rw [one_mul, g_inv_one, mul_one]
        exact (hμ k ((hK k).mpr hk)).symm
    refine ⟨hconj, ?_⟩
    rcases hconj with ⟨M, hM, hMeq⟩
    intro g
    have hd := congrArg monomialDet (hMeq g)
    rw [monomialDet_mul M (inducedMonomial D g) hM,
      monomialDet_mul (inducedMonomial D' g) M (act_bij D' g),
      mul_comm (monomialDet (inducedMonomial D' g)) (monomialDet M)] at hd
    exact g_mul_left_cancel (monomialDet M) _ _ hd

private def z4TransferData : TransferData Z4 Z2 2 where
  K x := x = .z0 ∨ x = .z2
  one_mem := Or.inl rfl
  mul_mem := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  inv_mem := by
    rintro a (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  μ
    | .z2 => .t
    | _ => .e
  μ_mul := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> rfl
  T i := if i.val = 0 then .z0 else .z1
  act g i :=
    match g with
    | .z0 => i
    | .z2 => i
    | .z1 => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    | .z3 => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  act_spec := by
    intro g i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
    | 1, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
  coset_unique := by
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 0, _, 1, _ => rcases hij with h | h <;> cases h
    | 1, _, 0, _ => rcases hij with h | h <;> cases h
  coset_cover := by
    intro g
    cases g with
    | z0 => exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
    | z1 => exact ⟨⟨1, by omega⟩, Or.inl rfl⟩
    | z2 => exact ⟨⟨0, by omega⟩, Or.inr rfl⟩
    | z3 => exact ⟨⟨1, by omega⟩, Or.inr rfl⟩

private lemma part2 :
    (∀ (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n) (g : G),
      (inducedMonomial D g = monomialOne ↔ CoreGL D g) ∧
      (CoreGL D g → transfer D g = 1)) ∧
    (∃ (D : TransferData Z4 Z2 2) (g : Z4),
      transfer D g = 1 ∧ ¬ CoreGL D g) := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ n D g
    have hker : inducedMonomial D g = monomialOne ↔ CoreGL D g := by
      constructor
      · intro hEq x
        have hperm : ∀ i, D.act g i = i := fun i => congrFun (congrArg MonomialMat.perm hEq) i
        have hdiag : ∀ i, D.μ (cocycle D i g) = 1 :=
          fun i => congrFun (congrArg MonomialMat.diag hEq) i
        rcases D.coset_cover x with ⟨i, hi⟩
        have hci : D.K (cocycle D i g) := D.act_spec g i
        have hcalc : x * g * x⁻¹ = (x * (D.T i)⁻¹) * cocycle D i g * (x * (D.T i)⁻¹)⁻¹ := by
          unfold cocycle
          rw [hperm i]
          simp only [g_mul_inv_rev, g_inv_inv, mul_assoc, g_inv_mul_cancel_left]
        rw [hcalc]
        refine ⟨D.mul_mem (D.mul_mem hi hci) (D.inv_mem hi), ?_⟩
        rw [D.μ_mul (D.mul_mem hi hci) (D.inv_mem hi),
          D.μ_mul hi hci, hdiag i, mul_one, μ_inv D hi, g_mul_inv_cancel]
      · intro hcore
        have hperm : ∀ i, D.act g i = i := by
          intro i
          have h1 := (hcore (D.T i)).1
          have h2 := D.act_spec g i
          have h3 := D.mul_mem (D.inv_mem h1) h2
          have heq : (D.T i * g * (D.T i)⁻¹)⁻¹ * (D.T i * g * (D.T (D.act g i))⁻¹) =
              D.T i * (D.T (D.act g i))⁻¹ := by
            rw [g_mul_inv_rev, g_inv_inv, mul_assoc (D.T i),
              ← mul_assoc (D.T i * g)⁻¹ (D.T i * g), inv_mul_cancel, one_mul]
          rw [heq] at h3
          exact (D.coset_unique i (D.act g i) h3).symm
        unfold inducedMonomial monomialOne
        congr 1
        · funext i
          exact hperm i
        · funext i
          unfold cocycle
          rw [hperm i]
          exact (hcore (D.T i)).2
    refine ⟨hker, ?_⟩
    intro hcore
    have hEq := hker.mpr hcore
    change monomialDet (inducedMonomial D g) = 1
    rw [hEq]
    exact prodFin_one n
  · refine ⟨z4TransferData, .z2, rfl, ?_⟩
    intro hcore
    have h0 := (hcore .z0).2
    cases h0

private def v4Transfer1 : TransferData V4 Z2 2 where
  K x := x = .e ∨ x = .a
  one_mem := Or.inl rfl
  mul_mem := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  inv_mem := by
    rintro x (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  μ
    | .a => .t
    | _ => .e
  μ_mul := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> rfl
  T i := if i.val = 0 then .e else .b
  act g i :=
    match g with
    | .e => i
    | .a => i
    | .b => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    | .ab => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  act_spec := by
    intro g i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
    | 1, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
  coset_unique := by
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 0, _, 1, _ => rcases hij with h | h <;> cases h
    | 1, _, 0, _ => rcases hij with h | h <;> cases h
  coset_cover := by
    intro g
    cases g with
    | e => exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
    | a => exact ⟨⟨0, by omega⟩, Or.inr rfl⟩
    | b => exact ⟨⟨1, by omega⟩, Or.inl rfl⟩
    | ab => exact ⟨⟨1, by omega⟩, Or.inr rfl⟩

private def v4Transfer2 : TransferData V4 Z2 2 where
  K x := x = .e ∨ x = .b
  one_mem := Or.inl rfl
  mul_mem := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  inv_mem := by
    rintro x (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  μ
    | .b => .t
    | _ => .e
  μ_mul := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> rfl
  T i := if i.val = 0 then .e else .a
  act g i :=
    match g with
    | .e => i
    | .b => i
    | .a => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    | .ab => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  act_spec := by
    intro g i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
    | 1, _ => cases g <;> first | exact Or.inl rfl | exact Or.inr rfl
  coset_unique := by
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    match iv, hiv, jv, hjv with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 0, _, 1, _ => rcases hij with h | h <;> cases h
    | 1, _, 0, _ => rcases hij with h | h <;> cases h
  coset_cover := by
    intro g
    cases g with
    | e => exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
    | b => exact ⟨⟨0, by omega⟩, Or.inr rfl⟩
    | a => exact ⟨⟨1, by omega⟩, Or.inl rfl⟩
    | ab => exact ⟨⟨1, by omega⟩, Or.inr rfl⟩

private lemma f2z2_mul_add_left (x y z : Bool × Bool) :
    f2z2Mul x (f2z2Add y z) = f2z2Add (f2z2Mul x y) (f2z2Mul x z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2_mul_add_right (x y z : Bool × Bool) :
    f2z2Mul (f2z2Add x y) z = f2z2Add (f2z2Mul x z) (f2z2Mul y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2_add_assoc (x y z : Bool × Bool) :
    f2z2Add (f2z2Add x y) z = f2z2Add x (f2z2Add y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2_add_comm (x y : Bool × Bool) : f2z2Add x y = f2z2Add y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

private lemma f2z2_mul_assoc (x y z : Bool × Bool) :
    f2z2Mul (f2z2Mul x y) z = f2z2Mul x (f2z2Mul y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2_mul_comm (x y : Bool × Bool) : f2z2Mul x y = f2z2Mul y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

private lemma f2z2_add_zero (x : Bool × Bool) : f2z2Add x f2z2Zero = x := by
  rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

private lemma f2z2_zero_add (x : Bool × Bool) : f2z2Add f2z2Zero x = x := by
  rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

private lemma f2z2_mul_one (x : Bool × Bool) : f2z2Mul x f2z2One = x := by
  rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

private lemma f2z2_mul_zero (x : Bool × Bool) : f2z2Mul x f2z2Zero = f2z2Zero := by
  rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

private lemma f2z2_zero_mul (x : Bool × Bool) : f2z2Mul f2z2Zero x = f2z2Zero := by
  rcases x with ⟨x1, x2⟩; cases x1 <;> cases x2 <;> rfl

private lemma mat2Mul_assoc (A B C : Mat2) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  unfold mat2Mul
  rw [f2z2_mul_add_right, f2z2_mul_add_right, f2z2_mul_add_left, f2z2_mul_add_left,
    f2z2_mul_assoc, f2z2_mul_assoc, f2z2_mul_assoc, f2z2_mul_assoc,
    f2z2_add_assoc, f2z2_add_assoc,
    ← f2z2_add_assoc (f2z2Mul (A i ⟨1, by omega⟩) _),
    f2z2_add_comm (f2z2Mul (A i ⟨1, by omega⟩) (f2z2Mul (B ⟨1, by omega⟩ ⟨0, by omega⟩) (C ⟨0, by omega⟩ j))),
    f2z2_add_assoc]

private lemma mat2Mul_one_right (A : Mat2) : mat2Mul A mat2One = A := by
  funext i j
  unfold mat2Mul mat2One
  rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ =>
    simp only [↓reduceIte, Fin.mk.injEq, Nat.one_ne_zero]
    rw [f2z2_mul_one, f2z2_mul_zero, f2z2_add_zero]
  | 1, _ =>
    simp only [↓reduceIte, Fin.mk.injEq, Nat.zero_ne_one]
    rw [f2z2_mul_zero, f2z2_mul_one, f2z2_zero_add]

private lemma part3 :
    ∃ (D1 D2 : TransferData V4 Z2 2),
      (∀ g, transfer D1 g = transfer D2 g) ∧
      (¬ ∃ P Q : Mat2, mat2Mul P Q = mat2One ∧ mat2Mul Q P = mat2One ∧
        ∀ g, mat2Mul P (monomialToMat2 (inducedMonomial D1 g)) =
             mat2Mul (monomialToMat2 (inducedMonomial D2 g)) P) := by
  refine ⟨v4Transfer1, v4Transfer2, ?_, ?_⟩
  · intro g
    cases g <;> rfl
  · rintro ⟨P, Q, hPQ, _, hconj⟩
    have ha := hconj .a
    have hM1 : monomialToMat2 (inducedMonomial v4Transfer1 .a) =
        fun i j => if i = j then (false, true) else f2z2Zero := by
      funext i j
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      match iv, hiv, jv, hjv with
      | 0, _, 0, _ => rfl
      | 0, _, 1, _ => rfl
      | 1, _, 0, _ => rfl
      | 1, _, 1, _ => rfl
    have hcomm : mat2Mul P (monomialToMat2 (inducedMonomial v4Transfer1 .a)) =
        mat2Mul (monomialToMat2 (inducedMonomial v4Transfer1 .a)) P := by
      rw [hM1]
      funext i j
      unfold mat2Mul
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      match iv, hiv, jv, hjv with
      | 0, _, 0, _ =>
        simp only [↓reduceIte, Fin.mk.injEq, Nat.one_ne_zero, Nat.zero_ne_one]
        rw [f2z2_mul_zero, f2z2_zero_mul, f2z2_add_zero, f2z2_add_zero, f2z2_mul_comm]
      | 0, _, 1, _ =>
        simp only [↓reduceIte, Fin.mk.injEq, Nat.zero_ne_one]
        rw [f2z2_mul_zero, f2z2_zero_mul, f2z2_zero_add, f2z2_add_zero, f2z2_mul_comm]
      | 1, _, 0, _ =>
        simp only [↓reduceIte, Fin.mk.injEq, Nat.one_ne_zero]
        rw [f2z2_mul_zero, f2z2_zero_mul, f2z2_add_zero, f2z2_zero_add, f2z2_mul_comm]
      | 1, _, 1, _ =>
        simp only [↓reduceIte, Fin.mk.injEq, Nat.zero_ne_one, Nat.one_ne_zero]
        rw [f2z2_mul_zero, f2z2_zero_mul, f2z2_zero_add, f2z2_zero_add, f2z2_mul_comm]
    rw [hcomm] at ha
    have hmul := congrArg (fun M => mat2Mul M Q) ha
    rw [mat2Mul_assoc, mat2Mul_assoc, hPQ, mat2Mul_one_right, mat2Mul_one_right] at hmul
    have h00 := congrFun (congrFun hmul ⟨0, by omega⟩) ⟨0, by omega⟩
    cases h00

theorem OMA.solution : type_of% @OMA.S_mo_103984.main :=
  ⟨part1, part2, part3, part4⟩
