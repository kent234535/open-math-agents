import OMAStatements.S_mo_290977

open OMA.S_mo_290977

private lemma r_sub_self {R : Type*} [Ring R] (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma r_sub_zero {R : Type*} [Ring R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma r_neg_sub {R : Type*} [Ring R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_rev, neg_neg]

private lemma fin_castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

private lemma fin_castSucc_inj {m : Nat} {i j : Fin m} (h : i.castSucc = j.castSucc) : i = j :=
  Fin.ext (by simpa only [Fin.val_castSucc] using congrArg Fin.val h)

private lemma finSum_zero {R : Type*} [Ring R] :
    ∀ {m : Nat} {f : Fin m → R}, (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
    unfold finSum
    rw [finSum_zero (fun i => hf i.castSucc), hf (Fin.last _), zero_add]

private lemma finSum_congr {R : Type*} [Ring R] :
    ∀ {m : Nat} {f g : Fin m → R}, (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    unfold finSum
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last _)]

private lemma finSum_add {R : Type*} [Ring R] :
    ∀ {m : Nat} (f g : Fin m → R), finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero 0).symm
  | _ + 1, f, g => by
    unfold finSum
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, ← add_assoc (finSum (fun i => g i.castSucc)),
      add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last _)),
      add_assoc (f (Fin.last _)), ← add_assoc]

private lemma finSum_neg {R : Type*} [Ring R] :
    ∀ {m : Nat} (f : Fin m → R), finSum (fun i => -(f i)) = -(finSum f)
  | 0, _ => neg_zero.symm
  | _ + 1, f => by
    unfold finSum
    rw [finSum_neg (fun i => f i.castSucc), neg_add_rev, add_comm]

private lemma finSum_mul_left {R : Type*} [Ring R] :
    ∀ {m : Nat} (a : R) (f : Fin m → R), finSum (fun i => a * f i) = a * finSum f
  | 0, a, _ => (mul_zero a).symm
  | _ + 1, a, f => by
    unfold finSum
    rw [finSum_mul_left a (fun i => f i.castSucc), mul_add]

private lemma finSum_const {R : Type*} [Ring R] :
    ∀ {m : Nat} (r : R), finSum (fun _ : Fin m => r) = (m : R) * r
  | 0, r => by
    unfold finSum
    rw [Nat.cast_zero, zero_mul]
  | m + 1, r => by
    unfold finSum
    rw [finSum_const r, Nat.cast_succ, add_mul, one_mul]

private lemma finSum_single {R : Type*} [Ring R] :
    ∀ {m : Nat} (k : Fin m) (f : Fin m → R), (∀ i, i ≠ k → f i = 0) → finSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, h => by
    unfold finSum
    revert h
    refine Fin.lastCases ?_ ?_ k
    · intro h
      have h0 : finSum (fun i : Fin m => f i.castSucc) = 0 :=
        finSum_zero (fun i => h i.castSucc (fin_castSucc_ne_last i))
      rw [h0, zero_add]
    · intro k' h
      have hlast : f (Fin.last m) = 0 := h (Fin.last m) (fin_castSucc_ne_last k').symm
      rw [hlast, add_zero]
      exact finSum_single k' (fun i => f i.castSucc)
        (fun i hi => h i.castSucc (fun heq => hi (fin_castSucc_inj heq)))

private lemma finSum_swap {R : Type*} [Ring R] :
    ∀ {m n : Nat} (f : Fin m → Fin n → R),
      finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, _, _ => by
    symm
    exact finSum_zero (fun _ => rfl)
  | _ + 1, _, f => by
    change finSum (fun i => finSum (fun j => f i.castSucc j)) + finSum (fun j => f (Fin.last _) j) =
      finSum (fun j => finSum (fun i => f i.castSucc j) + f (Fin.last _) j)
    rw [finSum_swap (fun i j => f i.castSucc j), ← finSum_add]

private lemma finSum_cons {R : Type*} [Ring R] :
    ∀ {m : Nat} (f : Fin (m + 1) → R),
      finSum f = f ⟨0, Nat.zero_lt_succ m⟩ + finSum (fun i : Fin m => f i.succ)
  | 0, f => by
    unfold finSum finSum
    rw [zero_add, add_zero]
    rfl
  | m + 1, f => by
    change finSum (fun i : Fin (m + 1) => f i.castSucc) + f (Fin.last (m + 1)) =
      f ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
      (finSum (fun i : Fin m => f i.castSucc.succ) + f (Fin.last m).succ)
    rw [finSum_cons (fun i : Fin (m + 1) => f i.castSucc), add_assoc]
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc =
        ⟨0, Nat.zero_lt_succ (m + 1)⟩ := Fin.ext rfl
    have hlast : Fin.last (m + 1) = (Fin.last m).succ := Fin.ext rfl
    rw [h0, hlast]
    exact congrArg (fun z => f ⟨0, Nat.zero_lt_succ (m + 1)⟩ + (z + f (Fin.last m).succ))
      (finSum_congr (fun i => congrArg f (Fin.ext rfl)))

private lemma finSum_smul {n : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (g : Fin n) :
    ∀ {m : Nat} (f : Fin m → R), act.smul g (finSum f) = finSum (fun i => act.smul g (f i))
  | 0, _ => act.smul_zero g
  | _ + 1, f => by
    unfold finSum
    rw [act.smul_add, finSum_smul act g (fun i => f i.castSucc)]

private lemma finSum_transpose {R : Type*} [Ring R] {m : Nat} (a b : Fin m) (f : Fin m → R) :
    finSum (fun i => f (if i = a then b else if i = b then a else i)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr
    intro i
    by_cases hi : i = a <;> simp [hi]
  · have hdecomp : ∀ i : Fin m,
        f (if i = a then b else if i = b then a else i) =
        (f i + if i = a then f b - f a else 0) + if i = b then f a - f b else 0 := by
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [ite_true, if_neg hab, add_zero, sub_eq_add_neg, add_comm (f b) (-f i),
          ← add_assoc, add_neg_cancel, zero_add]
      · by_cases hib : i = b
        · subst hib
          simp only [if_neg hia, ite_true, add_zero, sub_eq_add_neg, add_comm (f a) (-f i),
            ← add_assoc, add_neg_cancel, zero_add]
        · simp [hia, hib]
    rw [finSum_congr hdecomp, finSum_add, finSum_add]
    have ha : finSum (fun i : Fin m => if i = a then f b - f a else 0) = f b - f a := by
      rw [finSum_single a]
      · simp
      · intro i hi; simp [hi]
    have hb : finSum (fun i : Fin m => if i = b then f a - f b else 0) = f a - f b := by
      rw [finSum_single b]
      · simp
      · intro i hi; simp [hi]
    rw [ha, hb, add_assoc, sub_eq_add_neg, sub_eq_add_neg, add_assoc (f b),
      ← add_assoc (-f a), neg_add_cancel, zero_add, add_neg_cancel, add_zero]

private lemma finSum_bijective {R : Type*} [Ring R] :
    ∀ {m : Nat} (σ τ : Fin m → Fin m),
      (∀ i, σ (τ i) = i) → (∀ i, τ (σ i) = i) →
      ∀ (f : Fin m → R), finSum (fun i => f (σ i)) = finSum f
  | 0, _, _, _, _, _ => rfl
  | m + 1, σ, τ, hστ, hτσ, f => by
    let a : Fin (m + 1) := τ (Fin.last m)
    let sw : Fin (m + 1) → Fin (m + 1) :=
      fun i => if i = a then Fin.last m else if i = Fin.last m then a else i
    have hsw_inv : ∀ i, sw (sw i) = i := by
      intro i
      by_cases hia : i = a
      · subst hia
        by_cases hal : a = Fin.last m <;> simp [sw, hal]
      · by_cases hil : i = Fin.last m
        · subst hil; simp [sw, hia]
        · simp [sw, hia, hil]
    have htr := finSum_transpose a (Fin.last m) (fun i => f (σ i))
    rw [← htr]
    let σ' : Fin (m + 1) → Fin (m + 1) := fun i => σ (sw i)
    let τ' : Fin (m + 1) → Fin (m + 1) := fun i => sw (τ i)
    have hσ'last : σ' (Fin.last m) = Fin.last m := by
      have hswlast : sw (Fin.last m) = a := by
        by_cases hal : Fin.last m = a
        · simp [sw, hal]
        · simp [sw, hal]
      change σ (sw (Fin.last m)) = Fin.last m
      rw [hswlast]
      exact hστ (Fin.last m)
    have hσ'τ' : ∀ i, σ' (τ' i) = i := fun i => by
      change σ (sw (sw (τ i))) = i
      rw [hsw_inv, hστ]
    have hτ'σ' : ∀ i, τ' (σ' i) = i := fun i => by
      change sw (τ (σ (sw i))) = i
      rw [hτσ, hsw_inv]
    have hσ'lt : ∀ i : Fin m, (σ' i.castSucc).val < m := by
      intro i
      have hne : σ' i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 : τ' (σ' i.castSucc) = τ' (Fin.last m) := congrArg τ' heq
        rw [hτ'σ', ← hσ'last, hτ'σ'] at h1
        exact fin_castSucc_ne_last i h1
      have hlt := (σ' i.castSucc).isLt
      have hval : (σ' i.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    have hτ'lt : ∀ i : Fin m, (τ' i.castSucc).val < m := by
      intro i
      have hne : τ' i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 : σ' (τ' i.castSucc) = σ' (Fin.last m) := congrArg σ' heq
        rw [hσ'τ', hσ'last] at h1
        exact fin_castSucc_ne_last i h1
      have hlt := (τ' i.castSucc).isLt
      have hval : (τ' i.castSucc).val ≠ m := fun hv => hne (Fin.ext hv)
      omega
    let σ0 : Fin m → Fin m := fun i => ⟨(σ' i.castSucc).val, hσ'lt i⟩
    let τ0 : Fin m → Fin m := fun i => ⟨(τ' i.castSucc).val, hτ'lt i⟩
    have hσ0cast : ∀ i : Fin m, (σ0 i).castSucc = σ' i.castSucc := fun _ => Fin.ext rfl
    have hτ0cast : ∀ i : Fin m, (τ0 i).castSucc = τ' i.castSucc := fun _ => Fin.ext rfl
    have hσ0τ0 : ∀ i : Fin m, σ0 (τ0 i) = i := fun i => by
      apply fin_castSucc_inj
      rw [hσ0cast, hτ0cast, hσ'τ']
    have hτ0σ0 : ∀ i : Fin m, τ0 (σ0 i) = i := fun i => by
      apply fin_castSucc_inj
      rw [hτ0cast, hσ0cast, hτ'σ']
    change finSum (fun i : Fin m => f (σ' i.castSucc)) + f (σ' (Fin.last m)) =
      finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m)
    rw [hσ'last]
    congr 1
    have heq : (fun i : Fin m => f (σ' i.castSucc)) = fun i => f (σ0 i).castSucc := by
      funext i; rw [hσ0cast]
    rw [heq]
    exact finSum_bijective σ0 τ0 hσ0τ0 hτ0σ0 (fun i => f i.castSucc)

private lemma group_mul_right_inv {n : Nat} (G : FinGroup n) (g : Fin n) :
    G.mul g (G.inv g) = G.one := by
  have h1 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) (G.mul g (G.inv g))) =
      G.mul (G.inv (G.inv g)) (G.inv g) := by
    rw [← G.mul_assoc (G.inv g), G.mul_left_inv, G.one_mul]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h1
  exact h1

private lemma group_mul_one {n : Nat} (G : FinGroup n) (g : Fin n) :
    G.mul g G.one = g := by
  rw [← G.mul_left_inv g, ← G.mul_assoc, group_mul_right_inv, G.one_mul]

private def skipIdx {m : Nat} (j : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < j.val then i.castSucc else i.succ

private lemma finSum_skipIdx {R : Type*} [Ring R] :
    ∀ {m : Nat} (u : Fin (m + 1)) (g : Fin (m + 1) → R),
      g u = 0 → finSum (fun i : Fin m => g (skipIdx u i)) = finSum g
  | 0, u, g, hu => by
    unfold finSum finSum
    have hu0 : u = Fin.last 0 := Fin.ext (by omega)
    rw [← hu0, hu, zero_add]
  | m + 1, u, g, hu => by
    revert hu
    refine Fin.lastCases ?_ ?_ u
    · intro hu
      change finSum (fun i : Fin (m + 1) => g (skipIdx (Fin.last (m + 1)) i)) =
        finSum (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1))
      rw [hu, add_zero]
      apply finSum_congr
      intro i
      have hlt : i.val < (Fin.last (m + 1)).val := i.isLt
      simp only [skipIdx, if_pos hlt]
    · intro u' hu
      change finSum (fun i : Fin m => g (skipIdx u'.castSucc i.castSucc)) +
        g (skipIdx u'.castSucc (Fin.last m)) =
        finSum (fun i : Fin (m + 1) => g i.castSucc) + g (Fin.last (m + 1))
      have hlast : skipIdx u'.castSucc (Fin.last m) = Fin.last (m + 1) := by
        have hnot : ¬ ((Fin.last m).val < u'.castSucc.val) := by
          have := u'.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
        simp only [skipIdx, if_neg hnot]
        exact Fin.ext rfl
      rw [hlast]
      congr 1
      have hcongr : ∀ i : Fin m, skipIdx u'.castSucc i.castSucc = (skipIdx u' i).castSucc := by
        intro i
        by_cases hlt : i.val < u'.val
        · have hlt' : i.castSucc.val < u'.castSucc.val := hlt
          simp only [skipIdx, if_pos hlt, if_pos hlt']
        · have hlt' : ¬ (i.castSucc.val < u'.castSucc.val) := hlt
          simp only [skipIdx, if_neg hlt, if_neg hlt']
          exact Fin.ext rfl
      rw [finSum_congr (fun i => by rw [hcongr i])]
      exact finSum_skipIdx u' (fun i => g i.castSucc) hu

private lemma finSum_antisym {R : Type*} [Ring R] :
    ∀ {m : Nat} (G : Fin m → Fin m → R),
      (∀ i, G i i = 0) → (∀ i j, G i j + G j i = 0) →
      finSum (fun i => finSum (fun j => G i j)) = 0
  | 0, _, _, _ => rfl
  | m + 1, G, hdiag, hanti => by
    change finSum (fun i : Fin m => finSum (fun j : Fin m => G i.castSucc j.castSucc) +
        G i.castSucc (Fin.last m)) +
      (finSum (fun j : Fin m => G (Fin.last m) j.castSucc) + G (Fin.last m) (Fin.last m)) = 0
    rw [finSum_add, finSum_antisym (fun i j => G i.castSucc j.castSucc)
      (fun i => hdiag i.castSucc) (fun i j => hanti i.castSucc j.castSucc),
      hdiag (Fin.last m), zero_add, add_zero, ← finSum_add]
    exact finSum_zero (fun i => hanti i.castSucc (Fin.last m))

private lemma diff_equiv {n k : Nat} {R : Type*} [Ring R] {G : FinGroup n}
    (act : GAction G R) (f : HomogCochain n k R) (hf : IsEquiv act f) :
    IsEquiv act (diff f) := by
  intro g x
  unfold diff altFinSum
  rw [finSum_smul]
  apply finSum_congr
  intro j
  have hface : face j (fun i => G.mul g (x i)) = fun i => G.mul g (face j x i) := by
    funext i
    unfold face
    rfl
  by_cases hj : j.val % 2 = 0
  · simp only [if_pos hj, hface]
    exact hf g (face j x)
  · simp only [if_neg hj, hface, act.smul_neg]
    exact congrArg Neg.neg (hf g (face j x))

private def omit2 {n k : Nat} (u v : Fin (k + 3)) (x : Fin (k + 3) → Fin n) :
    Fin (k + 1) → Fin n :=
  if h : u.val < v.val then
    face ⟨u.val, by omega⟩ (face v x)
  else if h2 : v.val < u.val then
    face ⟨v.val, by omega⟩ (face u x)
  else
    fun _ => x u

private lemma face_face_eq_omit2 {n k : Nat} (j : Fin (k + 3)) (i : Fin (k + 2))
    (x : Fin (k + 3) → Fin n) :
    face i (face j x) = omit2 j (skipIdx j i) x := by
  funext t
  unfold face omit2 skipIdx
  by_cases hij : i.val < j.val
  · have hnot : ¬ (j.val < i.castSucc.val) := by simp only [Fin.val_castSucc]; omega
    have hlt : i.castSucc.val < j.val := by simp only [Fin.val_castSucc]; omega
    simp only [if_pos hij, dif_neg hnot, dif_pos hlt]
    rfl
  · have hlt : j.val < i.succ.val := by simp only [Fin.val_succ]; omega
    simp only [if_neg hij, dif_pos hlt]
    congr 1
    apply Fin.ext
    by_cases htj : t.val < j.val
    · have hti : t.val < i.val := by omega
      have hti' : t.castSucc.val < i.succ.val := by simp only [Fin.val_castSucc, Fin.val_succ]; omega
      have htj' : t.castSucc.val < j.val := by simp only [Fin.val_castSucc]; omega
      simp only [if_pos hti, if_pos htj, if_pos hti', if_pos htj']
    · by_cases hti : t.val < i.val
      · have hti' : t.succ.val < i.succ.val := by simp only [Fin.val_succ]; omega
        have htj' : ¬ (t.castSucc.val < j.val) := by simp only [Fin.val_castSucc]; omega
        simp only [if_pos hti, if_neg htj, if_pos hti', if_neg htj']
        simp only [Fin.val_succ, Fin.val_castSucc]
      · have hti' : ¬ (t.succ.val < i.succ.val) := by simp only [Fin.val_succ]; omega
        have htj' : ¬ (t.succ.val < j.val) := by simp only [Fin.val_succ]; omega
        simp only [if_neg hti, if_neg htj, if_neg hti', if_neg htj']

private lemma diff_diff {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) :
    diff (diff f) = fun _ => 0 := by
  funext x
  unfold diff altFinSum
  let G : Fin (k + 3) → Fin (k + 3) → R := fun u v =>
    if u = v then 0
    else if u.val < v.val then
      if (u.val + v.val) % 2 = 0 then -(f (omit2 u v x)) else f (omit2 u v x)
    else
      if (u.val + v.val) % 2 = 0 then f (omit2 u v x) else -(f (omit2 u v x))
  have hdiag : ∀ u, G u u = 0 := fun u => by simp [G]
  have homit_symm : ∀ u v : Fin (k + 3), u ≠ v → omit2 u v x = omit2 v u x := by
    intro u v huv
    unfold omit2
    have hval : u.val ≠ v.val := fun hv => huv (Fin.ext hv)
    by_cases hlt : u.val < v.val
    · have hnot : ¬ (v.val < u.val) := by omega
      simp only [dif_pos hlt, dif_neg hnot]
    · have hgt : v.val < u.val := by omega
      simp only [dif_neg hlt, dif_pos hgt]
  have hanti : ∀ u v, G u v + G v u = 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [G]
    · have hval : u.val ≠ v.val := fun hv => huv (Fin.ext hv)
      have hvu : v ≠ u := Ne.symm huv
      have hcomm : v.val + u.val = u.val + v.val := Nat.add_comm _ _
      by_cases hlt : u.val < v.val
      · have hnot : ¬ (v.val < u.val) := by omega
        simp only [G, if_neg huv, if_neg hvu, if_pos hlt, if_neg hnot, hcomm, homit_symm u v huv]
        by_cases hpar : (u.val + v.val) % 2 = 0
        · simp only [if_pos hpar, neg_add_cancel]
        · simp only [if_neg hpar, add_neg_cancel]
      · have hgt : v.val < u.val := by omega
        simp only [G, if_neg huv, if_neg hvu, if_neg hlt, if_pos hgt, hcomm, homit_symm u v huv]
        by_cases hpar : (u.val + v.val) % 2 = 0
        · simp only [if_pos hpar, add_neg_cancel]
        · simp only [if_neg hpar, neg_add_cancel]
  have hmatch : finSum (fun j : Fin (k + 3) =>
      if j.val % 2 = 0 then
        finSum (fun i : Fin (k + 2) => if i.val % 2 = 0 then f (face i (face j x)) else -(f (face i (face j x))))
      else
        -(finSum (fun i : Fin (k + 2) => if i.val % 2 = 0 then f (face i (face j x)) else -(f (face i (face j x)))))) =
      finSum (fun u : Fin (k + 3) => finSum (fun v : Fin (k + 3) => G u v)) := by
    apply finSum_congr
    intro j
    rw [← finSum_skipIdx j (G j) (hdiag j)]
    by_cases hj : j.val % 2 = 0
    · simp only [if_pos hj]
      apply finSum_congr
      intro i
      rw [face_face_eq_omit2 j i x]
      by_cases hij : i.val < j.val
      · have hne : j ≠ skipIdx j i := by
          intro h; have hv := congrArg Fin.val h; simp only [skipIdx, if_pos hij, Fin.val_castSucc] at hv; omega
        have hnot : ¬ (j.val < (skipIdx j i).val) := by
          simp only [skipIdx, if_pos hij, Fin.val_castSucc]; omega
        have hsum : (j.val + (skipIdx j i).val) % 2 = i.val % 2 := by
          simp only [skipIdx, if_pos hij, Fin.val_castSucc]; omega
        simp only [G, if_neg hne, if_neg hnot, hsum]
      · have hne : j ≠ skipIdx j i := by
          intro h; have hv := congrArg Fin.val h; simp only [skipIdx, if_neg hij, Fin.val_succ] at hv; omega
        have hlt : j.val < (skipIdx j i).val := by
          simp only [skipIdx, if_neg hij, Fin.val_succ]; omega
        have hsum : ((j.val + (skipIdx j i).val) % 2 = 0) ↔ (i.val % 2 ≠ 0) := by
          simp only [skipIdx, if_neg hij, Fin.val_succ]; omega
        by_cases hi : i.val % 2 = 0
        · have hnot0 : ¬ ((j.val + (skipIdx j i).val) % 2 = 0) := by rw [hsum]; exact fun h => h hi
          simp only [G, if_neg hne, if_pos hlt, if_pos hi, if_neg hnot0]
        · have h0 : (j.val + (skipIdx j i).val) % 2 = 0 := hsum.mpr hi
          simp only [G, if_neg hne, if_pos hlt, if_neg hi, if_pos h0]
    · simp only [if_neg hj, ← finSum_neg]
      apply finSum_congr
      intro i
      rw [face_face_eq_omit2 j i x]
      by_cases hij : i.val < j.val
      · have hne : j ≠ skipIdx j i := by
          intro h; have hv := congrArg Fin.val h; simp only [skipIdx, if_pos hij, Fin.val_castSucc] at hv; omega
        have hnot : ¬ (j.val < (skipIdx j i).val) := by
          simp only [skipIdx, if_pos hij, Fin.val_castSucc]; omega
        have hsum : ((j.val + (skipIdx j i).val) % 2 = 0) ↔ (i.val % 2 ≠ 0) := by
          simp only [skipIdx, if_pos hij, Fin.val_castSucc]; omega
        by_cases hi : i.val % 2 = 0
        · have hnot0 : ¬ ((j.val + (skipIdx j i).val) % 2 = 0) := by rw [hsum]; exact fun h => h hi
          simp only [G, if_neg hne, if_neg hnot, if_pos hi, if_neg hnot0]
        · have h0 : (j.val + (skipIdx j i).val) % 2 = 0 := hsum.mpr hi
          simp only [G, if_neg hne, if_neg hnot, if_neg hi, if_pos h0, neg_neg]
      · have hne : j ≠ skipIdx j i := by
          intro h; have hv := congrArg Fin.val h; simp only [skipIdx, if_neg hij, Fin.val_succ] at hv; omega
        have hlt : j.val < (skipIdx j i).val := by
          simp only [skipIdx, if_neg hij, Fin.val_succ]; omega
        have hsum : (j.val + (skipIdx j i).val) % 2 = i.val % 2 := by
          simp only [skipIdx, if_neg hij, Fin.val_succ]; omega
        by_cases hi : i.val % 2 = 0
        · simp only [G, if_neg hne, if_pos hlt, if_pos hi, hsum]
        · simp only [G, if_neg hne, if_pos hlt, if_neg hi, hsum, neg_neg]
  rw [hmatch]
  exact finSum_antisym G hdiag hanti

private lemma diff_zero_eval {n : Nat} {R : Type*} [Ring R] (f : HomogCochain n 0 R)
    (x : Fin 2 → Fin n) :
    diff f x = f (fun _ => x ⟨1, by omega⟩) - f (fun _ => x ⟨0, by omega⟩) := by
  unfold diff altFinSum finSum finSum finSum
  simp only [zero_add, Fin.val_castSucc, Fin.val_last]
  have hf0 : face ⟨0, by omega⟩ x = fun _ => x ⟨1, by omega⟩ := by
    funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst this; rfl
  have hf1 : face ⟨1, by omega⟩ x = fun _ => x ⟨0, by omega⟩ := by
    funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst this; rfl
  change (if (0 : Nat) % 2 = 0 then f (face ⟨0, by omega⟩ x) else -(f (face ⟨0, by omega⟩ x))) +
    (if (1 : Nat) % 2 = 0 then f (face ⟨1, by omega⟩ x) else -(f (face ⟨1, by omega⟩ x))) = _
  simp only [hf0, hf1, sub_eq_add_neg]
  rfl

private lemma part1 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R) :
    (∀ (k : Nat) (f : HomogCochain n k R),
      (IsEquiv act f → IsEquiv act (diff f)) ∧
      diff (diff f) = fun _ => 0) ∧
    (∀ f : HomogCochain n 0 R,
      (IsEquiv act f ∧ diff f = fun _ => 0) ↔
        ∃ r : R, (∀ g, act.smul g r = r) ∧ f = fun _ => r) ∧
    (∀ invN : R, invN * (n : R) = 1 → (∀ g, act.smul g invN = invN) →
      ∀ r : R,
        (∀ g, act.smul g (reynolds act invN r) = reynolds act invN r) ∧
        ((∀ g, act.smul g r = r) → reynolds act invN r = r)) := by
  refine ⟨fun _ f => ⟨diff_equiv act f, diff_diff f⟩, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨heq, hdiff⟩
      refine ⟨f (fun _ => G.one), ?_, ?_⟩
      · intro g
        have h1 : diff f (fun i => if i.val = 0 then G.one else g) = 0 :=
          congrFun hdiff _
        rw [diff_zero_eval] at h1
        change f (fun _ => g) - f (fun _ => G.one) = 0 at h1
        have hsub : f (fun _ => g) = f (fun _ => G.one) := by
          have hadd := congrArg (· + f (fun _ => G.one)) h1
          rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at hadd
          exact hadd
        have hge : f (fun _ => g) = act.smul g (f (fun _ => G.one)) := by
          have := heq g (fun _ => G.one)
          have hmul : (fun _ : Fin 1 => G.mul g G.one) = fun _ => g := by
            funext _; exact group_mul_one G g
          rwa [hmul] at this
        rw [← hge, hsub]
      · funext x
        have h1 : diff f (fun i => if i.val = 0 then G.one else x ⟨0, by omega⟩) = 0 :=
          congrFun hdiff _
        rw [diff_zero_eval] at h1
        change f (fun _ => x ⟨0, by omega⟩) - f (fun _ => G.one) = 0 at h1
        have hx : (fun _ : Fin 1 => x ⟨0, by omega⟩) = x := by
          funext i; have : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst this; rfl
        rw [hx] at h1
        have hadd := congrArg (· + f (fun _ => G.one)) h1
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at hadd
        exact hadd
    · rintro ⟨r, hinv, rfl⟩
      refine ⟨fun g _ => (hinv g).symm, ?_⟩
      funext x
      rw [diff_zero_eval, r_sub_self]
  · intro invN hinvN hinvEq r
    constructor
    · intro g
      unfold reynolds
      rw [act.smul_ring_mul, hinvEq g, finSum_smul]
      congr 1
      have hcongr : (fun h : Fin n => act.smul g (act.smul h r)) =
          fun h : Fin n => act.smul (G.mul g h) r := by
        funext h; exact (act.smul_mul g h r).symm
      rw [hcongr]
      exact finSum_bijective (fun h => G.mul g h) (fun h => G.mul (G.inv g) h)
        (fun h => by rw [← G.mul_assoc, group_mul_right_inv, G.one_mul])
        (fun h => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
        (fun h => act.smul h r)
    · intro hr
      unfold reynolds
      rw [finSum_congr (fun g => hr g), finSum_const, ← mul_assoc, hinvN, one_mul]

private lemma part2 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (invN : R) (hinvN : invN * (n : R) = 1) (hinvEq : ∀ g, act.smul g invN = invN)
    (k : Nat) (f : HomogCochain n (k + 1) R)
    (hfeq : IsEquiv act f) (hfdiff : diff f = fun _ => 0) :
    ∃ h : HomogCochain n k R, IsEquiv act h ∧ diff h = f := by
  let h : HomogCochain n k R := fun x => invN * finSum (fun g : Fin n => f (Fin.cases g x))
  refine ⟨h, ?_, ?_⟩
  · intro a x
    change invN * finSum (fun g : Fin n => f (Fin.cases g (fun i => G.mul a (x i)))) =
      act.smul a (invN * finSum (fun g : Fin n => f (Fin.cases g x)))
    rw [act.smul_ring_mul, hinvEq a, finSum_smul]
    congr 1
    rw [← finSum_bijective (fun g => G.mul a g) (fun g => G.mul (G.inv a) g)
      (fun g => by rw [← G.mul_assoc, group_mul_right_inv, G.one_mul])
      (fun g => by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul])
      (fun g => f (Fin.cases g (fun i => G.mul a (x i))))]
    apply finSum_congr
    intro g
    have hcases : Fin.cases (G.mul a g) (fun i => G.mul a (x i)) =
        fun i => G.mul a (Fin.cases g x i) := by
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hcases, hfeq]
  · funext x
    have hstep : ∀ g : Fin n,
        f x = altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x))) := by
      intro g
      have h0 : diff f (Fin.cases g x) = 0 := congrFun hfdiff (Fin.cases g x)
      unfold diff altFinSum at h0
      rw [finSum_cons] at h0
      have hface0 : face ⟨0, Nat.zero_lt_succ (k + 2)⟩ (Fin.cases g x) = x := by
        funext i
        unfold face
        have hnot : ¬ (i.val < 0) := Nat.not_lt_zero i.val
        simp only [if_neg hnot]
        rfl
      have hfaceS : ∀ j : Fin (k + 2),
          face j.succ (Fin.cases g x) = Fin.cases g (face j x) := by
        intro j
        funext i
        refine Fin.cases ?_ ?_ i
        · unfold face
          change Fin.cases g x (if (0 : Nat) < j.succ.val then (0 : Fin (k + 2)).castSucc else (0 : Fin (k + 2)).succ) = g
          have hlt0 : (0 : Nat) < j.succ.val := by simp only [Fin.val_succ]; omega
          rw [if_pos hlt0]
          rfl
        · intro i'
          unfold face
          by_cases hlt : i'.val < j.val
          · have hlt' : i'.succ.val < j.succ.val := Nat.succ_lt_succ hlt
            rw [if_pos hlt']
            change Fin.cases g x i'.succ.castSucc = x (if i'.val < j.val then i'.castSucc else i'.succ)
            rw [if_pos hlt]
            rfl
          · have hlt' : ¬ (i'.succ.val < j.succ.val) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
            rw [if_neg hlt']
            change Fin.cases g x i'.succ.succ = x (if i'.val < j.val then i'.castSucc else i'.succ)
            rw [if_neg hlt]
            rfl
      have hneg : finSum (fun j : Fin (k + 2) =>
          if j.succ.val % 2 = 0 then f (face j.succ (Fin.cases g x))
          else -(f (face j.succ (Fin.cases g x)))) =
          -(altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x)))) := by
        unfold altFinSum
        rw [← finSum_neg]
        apply finSum_congr
        intro j
        rw [hfaceS j]
        by_cases hj : j.val % 2 = 0
        · have hjs : ¬ (j.succ.val % 2 = 0) := by simp only [Fin.val_succ]; omega
          simp only [if_pos hj, if_neg hjs]
        · have hjs : j.succ.val % 2 = 0 := by simp only [Fin.val_succ]; omega
          simp only [if_neg hj, if_pos hjs, neg_neg]
      simp only [hface0, hneg] at h0
      change f x + -(altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x)))) = 0 at h0
      have hadd := congrArg (· + altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x)))) h0
      rw [add_assoc, neg_add_cancel, add_zero, zero_add] at hadd
      exact hadd
    have hsum : f x = invN * finSum (fun g : Fin n =>
        altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x)))) := by
      have h1 : finSum (fun _ : Fin n => f x) =
          finSum (fun g : Fin n => altFinSum (fun j : Fin (k + 2) => f (Fin.cases g (face j x)))) :=
        finSum_congr hstep
      rw [← h1, finSum_const, ← mul_assoc, hinvN, one_mul]
    rw [hsum]
    unfold diff altFinSum
    rw [finSum_swap, ← finSum_mul_left]
    apply finSum_congr
    intro j
    by_cases hj : j.val % 2 = 0
    · simp only [if_pos hj, h]
    · simp only [if_neg hj, h, finSum_neg, mul_neg]


private lemma diff_one_of_sub {n : Nat} {R : Type*} [Ring R] (f : Fin n → R)
    (x : Fin (1 + 1 + 1) → Fin n) :
    diff (fun y : Fin (1 + 1) → Fin n => f (y ⟨1, by omega⟩) - f (y ⟨0, by omega⟩)) x = 0 := by
  unfold diff altFinSum finSum finSum finSum finSum
  simp only [zero_add]
  have h00 : face ⟨0, by omega⟩ x ⟨0, by omega⟩ = x ⟨1, by omega⟩ := rfl
  have h01 : face ⟨0, by omega⟩ x ⟨1, by omega⟩ = x ⟨2, by omega⟩ := rfl
  have h10 : face ⟨1, by omega⟩ x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
  have h11 : face ⟨1, by omega⟩ x ⟨1, by omega⟩ = x ⟨2, by omega⟩ := rfl
  have h20 : face ⟨2, by omega⟩ x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := rfl
  have h21 : face ⟨2, by omega⟩ x ⟨1, by omega⟩ = x ⟨1, by omega⟩ := rfl
  change ((f (face ⟨0, by omega⟩ x ⟨1, by omega⟩) - f (face ⟨0, by omega⟩ x ⟨0, by omega⟩)) +
    -(f (face ⟨1, by omega⟩ x ⟨1, by omega⟩) - f (face ⟨1, by omega⟩ x ⟨0, by omega⟩))) +
    (f (face ⟨2, by omega⟩ x ⟨1, by omega⟩) - f (face ⟨2, by omega⟩ x ⟨0, by omega⟩)) = 0
  rw [h00, h01, h10, h11, h20, h21]
  let a0 := f (x ⟨0, by omega⟩)
  let a1 := f (x ⟨1, by omega⟩)
  let a2 := f (x ⟨2, by omega⟩)
  change ((a2 - a1) + -(a2 - a0)) + (a1 - a0) = 0
  rw [r_neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    add_comm a0 (-a2), add_comm a2 (-a1), add_assoc (-a1) a2 (-a2 + a0),
    ← add_assoc a2 (-a2) a0, add_neg_cancel, zero_add,
    add_assoc (-a1) a0 (a1 + -a0), add_comm a1 (-a0),
    ← add_assoc a0 (-a0) a1, add_neg_cancel, zero_add, neg_add_cancel]

private lemma part3 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (I : R → Prop) (_hI0 : I 0) (hIadd : ∀ a b, I a → I b → I (a + b))
    (hIneg : ∀ a, I a → I (-a)) (hIsmul : ∀ g a, I a → I (act.smul g a))
    (r : R) (hr : ∀ g, I (act.smul g r - r)) :
    IsEquiv act (connectingCocycle act r) ∧
    diff (connectingCocycle act r) = (fun _ => 0) ∧
    (∀ x, I (connectingCocycle act r x)) ∧
    ((∃ r' : R, I (r' - r) ∧ ∀ g, act.smul g r' = r') ↔
      ∃ b : HomogCochain n 0 R,
        IsEquiv act b ∧ (∀ x, I (b x)) ∧ diff b = connectingCocycle act r) := by
  have heq : IsEquiv act (connectingCocycle act r) := by
    intro g x
    unfold connectingCocycle
    rw [act.smul_mul, act.smul_mul, sub_eq_add_neg, sub_eq_add_neg, act.smul_add, act.smul_neg]
  have hdiff : diff (connectingCocycle act r) = fun _ => 0 := by
    funext x
    exact diff_one_of_sub (fun g => act.smul g r) x
  have hmem : ∀ x, I (connectingCocycle act r x) := by
    intro x
    unfold connectingCocycle
    have hdecomp : act.smul (x ⟨1, by omega⟩) r - act.smul (x ⟨0, by omega⟩) r =
        (act.smul (x ⟨1, by omega⟩) r - r) + -(act.smul (x ⟨0, by omega⟩) r - r) := by
      rw [r_neg_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-r), neg_add_cancel, zero_add]
    rw [hdecomp]
    exact hIadd _ _ (hr _) (hIneg _ (hr _))
  refine ⟨heq, hdiff, hmem, ?_⟩
  constructor
  · rintro ⟨r', hr'mem, hr'inv⟩
    let b : HomogCochain n 0 R := fun x => act.smul (x ⟨0, by omega⟩) r - r'
    refine ⟨b, ?_, ?_, ?_⟩
    · intro g x
      change act.smul (G.mul g (x ⟨0, by omega⟩)) r - r' =
        act.smul g (act.smul (x ⟨0, by omega⟩) r - r')
      rw [act.smul_mul, sub_eq_add_neg, sub_eq_add_neg, act.smul_add, act.smul_neg, hr'inv g]
    · intro x
      have hrewrite : b x = act.smul (x ⟨0, by omega⟩) (-(r' - r)) := by
        change act.smul (x ⟨0, by omega⟩) r - r' = _
        rw [r_neg_sub, sub_eq_add_neg, sub_eq_add_neg, act.smul_add, act.smul_neg, hr'inv]
      rw [hrewrite]
      exact hIsmul _ _ (hIneg _ hr'mem)
    · funext x
      rw [diff_zero_eval]
      unfold b connectingCocycle
      rw [sub_eq_add_neg, sub_eq_add_neg, r_neg_sub, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-r'), neg_add_cancel, zero_add]
  · rintro ⟨b, hbeq, hbmem, hbdiff⟩
    let r' : R := r - b (fun _ => G.one)
    refine ⟨r', ?_, ?_⟩
    · have hsub : r' - r = -(b (fun _ => G.one)) := by
        unfold r'
        rw [sub_eq_add_neg, sub_eq_add_neg, add_comm r (-b (fun _ => G.one)),
          add_assoc, add_neg_cancel, add_zero]
      rw [hsub]
      exact hIneg _ (hbmem _)
    · intro g
      have h1 := congrFun hbdiff (fun i => if i.val = 0 then G.one else g)
      rw [diff_zero_eval] at h1
      unfold connectingCocycle at h1
      change b (fun _ => g) - b (fun _ => G.one) = act.smul g r - act.smul G.one r at h1
      rw [act.smul_one] at h1
      have hbg : b (fun _ => g) = act.smul g (b (fun _ => G.one)) := by
        have := hbeq g (fun _ => G.one)
        have hmul : (fun _ : Fin 1 => G.mul g G.one) = fun _ => g := by
          funext _; exact group_mul_one G g
        rwa [hmul] at this
      rw [hbg] at h1
      unfold r'
      rw [sub_eq_add_neg, act.smul_add, act.smul_neg, ← sub_eq_add_neg]
      have h2 := congrArg (fun z => z + (r - act.smul g (b (fun _ => G.one)))) h1
      have hL : (act.smul g (b (fun _ => G.one)) - b (fun _ => G.one)) +
          (r - act.smul g (b (fun _ => G.one))) = r - b (fun _ => G.one) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_comm (act.smul g (b (fun _ => G.one))) (-b (fun _ => G.one)),
          add_assoc, add_comm r (-act.smul g (b (fun _ => G.one))),
          ← add_assoc (act.smul g (b (fun _ => G.one))), add_neg_cancel, zero_add, add_comm]
      have hR : (act.smul g r - r) + (r - act.smul g (b (fun _ => G.one))) =
          act.smul g r - act.smul g (b (fun _ => G.one)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          add_assoc, ← add_assoc (-r) r, neg_add_cancel, zero_add]
      rw [hL, hR] at h2
      rw [← sub_eq_add_neg]
      exact h2.symm

private lemma nat_cast_mul {R : Type*} [Ring R] (a b : Nat) :
    ((a * b : Nat) : R) = (a : R) * (b : R) := by
  induction b with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, mul_zero]
  | succ k ih => rw [Nat.mul_succ, Nat.cast_add, ih, Nat.cast_succ, mul_add, mul_one]

private lemma cast_mod_eq {R : Type*} [Ring R] {p : Nat} (hp : (p : R) = 0) (a : Nat) :
    ((a % p : Nat) : R) = (a : R) := by
  have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
  have hcast : ((p * (a / p) + a % p : Nat) : R) = (a : R) := congrArg Nat.cast hdiv
  rw [Nat.cast_add, nat_cast_mul, hp, zero_mul, zero_add] at hcast
  exact hcast

private lemma part4 (p : Nat) (hp : 2 ≤ p) {R : Type*} [Ring R]
    (hpR : (p : R) = 0) (h10 : (1 : R) ≠ 0) :
    let G := cyclicGroup p hp
    let act := trivialAction G R
    ∃ c : HomogCochain p 1 R,
      IsEquiv act c ∧ diff c = (fun _ => 0) ∧
      ∀ b : HomogCochain p 0 R, IsEquiv act b → diff b ≠ c := by
  let G := cyclicGroup p hp
  let act := trivialAction G R
  let c : HomogCochain p 1 R :=
    fun x => ((x ⟨1, by omega⟩).val : R) - ((x ⟨0, by omega⟩).val : R)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro g x
    change (((g.val + (x ⟨1, by omega⟩).val) % p : Nat) : R) -
        (((g.val + (x ⟨0, by omega⟩).val) % p : Nat) : R) =
      ((x ⟨1, by omega⟩).val : R) - ((x ⟨0, by omega⟩).val : R)
    rw [cast_mod_eq hpR, cast_mod_eq hpR, Nat.cast_add, Nat.cast_add,
      sub_eq_add_neg, sub_eq_add_neg, neg_add_rev]
    let gg : R := (g.val : R)
    let a0 : R := ((x ⟨0, by omega⟩).val : R)
    let a1 : R := ((x ⟨1, by omega⟩).val : R)
    change (gg + a1) + (-a0 + -gg) = a1 + -a0
    rw [add_comm gg a1, add_comm (-a0) (-gg), add_assoc a1 gg (-gg + -a0),
      ← add_assoc gg (-gg) (-a0), add_neg_cancel, zero_add]
  · funext x
    exact diff_one_of_sub (fun g : Fin p => (g.val : R)) x
  · intro b hbeq hbd
    let x01 : Fin 2 → Fin p := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hval := congrFun hbd x01
    rw [diff_zero_eval] at hval
    have hb1 : b (fun _ => ⟨1, by omega⟩) = b (fun _ => G.one) := by
      have := hbeq ⟨1, by omega⟩ (fun _ => G.one)
      have hmul : (fun _ : Fin 1 => G.mul ⟨1, by omega⟩ G.one) = fun _ => ⟨1, by omega⟩ := by
        funext _; exact group_mul_one G ⟨1, by omega⟩
      rwa [hmul] at this
    have hx0 : x01 ⟨0, by omega⟩ = G.one := rfl
    have hx1 : x01 ⟨1, by omega⟩ = ⟨1, by omega⟩ := rfl
    rw [hx0, hx1, hb1, r_sub_self] at hval
    have hc01 : c x01 = (1 : R) := by
      unfold c
      rw [hx0, hx1]
      change ((1 : Nat) : R) - ((0 : Nat) : R) = (1 : R)
      rw [Nat.cast_one, Nat.cast_zero, r_sub_zero]
    rw [hc01] at hval
    exact h10 hval.symm

theorem OMA.solution : type_of% @OMA.S_mo_290977.main :=
  ⟨part1, part2, part3, part4⟩
