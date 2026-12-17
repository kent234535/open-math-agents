import OMAStatements.S_mo_506901

open OMA.S_mo_506901

private lemma sumFinInt_sub (m : Nat) (f g : Fin m → Int) :
    sumFinInt m (fun i => f i - g i) = sumFinInt m f - sumFinInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFinInt
    dsimp only
    rw [ih]
    omega

private lemma sumFinInt_add (m : Nat) (f g : Fin m → Int) :
    sumFinInt m (fun i => f i + g i) = sumFinInt m f + sumFinInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFinInt
    dsimp only
    rw [ih]
    omega

private lemma sumFinInt_const (m : Nat) (c : Int) :
    sumFinInt m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero =>
    unfold sumFinInt
    simp only [Int.ofNat_zero, Int.zero_mul]
  | succ m ih =>
    unfold sumFinInt
    dsimp only
    rw [ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

private lemma sumFinInt_mul_left (m : Nat) (c : Int) (f : Fin m → Int) :
    sumFinInt m (fun i => c * f i) = c * sumFinInt m f := by
  induction m with
  | zero =>
    unfold sumFinInt
    rw [Int.mul_zero]
  | succ m ih =>
    unfold sumFinInt
    dsimp only
    rw [ih, Int.mul_add]

private lemma sumFinInt_nonneg (m : Nat) (f : Fin m → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt m f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    unfold sumFinInt
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

private lemma sumFinInt_zero (m : Nat) : sumFinInt m (fun _ => 0) = 0 := by
  rw [sumFinInt_const, Int.mul_zero]

private lemma sumFinInt_single (m : Nat) (r : Fin m) (c : Int) :
    sumFinInt m (fun j => if j = r then c else 0) = c := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold sumFinInt
    dsimp only
    if hlast : r.val = m then
      have hr : r = Fin.last m := Fin.ext hlast
      subst hr
      have hcast : ∀ i : Fin m, (if i.castSucc = Fin.last m then c else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        simp only [hne, ↓reduceIte]
      have hz : sumFinInt m (fun i => if i.castSucc = Fin.last m then c else 0) = 0 := by
        have hcongr : (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = fun _ => 0 :=
          funext hcast
        rw [hcongr, sumFinInt_zero]
      rw [hz]
      simp only [↓reduceIte, Int.zero_add]
    else
      let r' : Fin m := ⟨r.val, by omega⟩
      have hr : r = r'.castSucc := Fin.ext rfl
      have hne_last : Fin.last m ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      simp only [hne_last, ↓reduceIte, Int.add_zero]
      have hcongr : (fun i : Fin m => if i.castSucc = r then c else 0) =
          (fun i : Fin m => if i = r' then c else 0) := by
        funext i
        rw [hr]
        if hi : i = r' then
          rw [hi]
          simp only [↓reduceIte]
        else
          have hne : i.castSucc ≠ r'.castSucc := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          simp only [hi, hne, ↓reduceIte]
      rw [hcongr]
      exact ih r'

private lemma sumFinNat_zero (m : Nat) : sumFinNat m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFinNat
    rw [ih]
    rfl

private lemma sumFinNat_dec_at (m : Nat) (e : Fin m → Nat) (r : Fin m) (hr : e r ≠ 0) :
    sumFinNat m (fun j => if j = r then e r - 1 else e j) + 1 = sumFinNat m e := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold sumFinNat
    dsimp only
    if hlast : r.val = m then
      have heq : r = Fin.last m := Fin.ext hlast
      subst heq
      have hcast : (fun i : Fin m => if i.castSucc = Fin.last m then e (Fin.last m) - 1 else e i.castSucc) =
          (fun i : Fin m => e i.castSucc) := by
        funext i
        have hne : i.castSucc ≠ Fin.last m := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          omega
        simp only [hne, ↓reduceIte]
      rw [hcast]
      simp only [↓reduceIte]
      omega
    else
      let r' : Fin m := ⟨r.val, by omega⟩
      have heq : r = r'.castSucc := Fin.ext rfl
      have hne_last : Fin.last m ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      simp only [hne_last, ↓reduceIte]
      have hcongr : (fun i : Fin m => if i.castSucc = r then e r - 1 else e i.castSucc) =
          (fun i : Fin m => if i = r' then e r'.castSucc - 1 else e i.castSucc) := by
        funext i
        rw [heq]
        if hi : i = r' then
          rw [hi]; simp only [↓reduceIte]
        else
          have hne : i.castSucc ≠ r'.castSucc := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          simp only [hi, hne, ↓reduceIte]
      rw [hcongr]
      have hsub := ih (fun i => e i.castSucc) r' (by rw [← heq]; exact hr)
      omega

private lemma r_add_left_cancel {R : Type} [CommRing R] (a b c : R) (h : a + b = a + c) : b = c := by
  have h1 := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

private lemma r_mul_zero {R : Type} [CommRing R] (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact r_add_left_cancel (a * 0) (a * 0) 0 h

private lemma r_mul_neg {R : Type} [CommRing R] (a b : R) : a * (-b) = -(a * b) := by
  apply r_add_left_cancel (a * b)
  rw [← left_distrib, add_neg_cancel, r_mul_zero, add_neg_cancel]

private lemma r_neg_mul {R : Type} [CommRing R] (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, r_mul_neg, mul_comm]

private lemma r_neg_neg {R : Type} [CommRing R] (a : R) : -(-a) = a := by
  apply r_add_left_cancel (-a)
  rw [add_neg_cancel, neg_add_cancel]

private lemma r_neg_zero {R : Type} [CommRing R] : -(0 : R) = 0 := by
  apply r_add_left_cancel (0 : R)
  rw [add_neg_cancel, add_zero]

private lemma r_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  apply r_add_left_cancel (a + b)
  rw [add_neg_cancel, add_assoc a b (-a + -b), ← add_assoc b (-a) (-b),
    add_comm b (-a), add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel]

private lemma sumFinR_zero {R : Type} [CommRing R] (m : Nat) :
    sumFinR m (fun _ => (0 : R)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFinR
    rw [ih, add_zero]

private lemma sumFinR_congr {R : Type} [CommRing R] {m : Nat} {f g : Fin m → R}
    (h : ∀ i, f i = g i) : sumFinR m f = sumFinR m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFinR
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private lemma sumFinR_neg {R : Type} [CommRing R] (m : Nat) (f : Fin m → R) :
    sumFinR m (fun i => -f i) = -sumFinR m f := by
  induction m with
  | zero =>
    unfold sumFinR
    exact r_neg_zero.symm
  | succ m ih =>
    unfold sumFinR
    dsimp only
    rw [ih, r_neg_add]

private lemma sumFinR_single {R : Type} [CommRing R] (m : Nat) (r : Fin m) (c : R) :
    sumFinR m (fun j => if j = r then c else 0) = c := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold sumFinR
    dsimp only
    if hlast : r.val = m then
      have hr : r = Fin.last m := Fin.ext hlast
      subst hr
      have hcast : sumFinR m (fun i => if i.castSucc = Fin.last m then c else 0) = 0 := by
        rw [sumFinR_congr (g := fun _ => 0)]
        · exact sumFinR_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp only [hne, ↓reduceIte]
      rw [hcast]
      simp only [↓reduceIte, zero_add]
    else
      let r' : Fin m := ⟨r.val, by omega⟩
      have hr : r = r'.castSucc := Fin.ext rfl
      have hne_last : Fin.last m ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      simp only [hne_last, ↓reduceIte, add_zero]
      have hcongr : sumFinR m (fun i => if i.castSucc = r then c else 0) =
          sumFinR m (fun i => if i = r' then c else 0) := by
        apply sumFinR_congr
        intro i
        rw [hr]
        if hi : i = r' then
          rw [hi]; simp only [↓reduceIte]
        else
          have hne : i.castSucc ≠ r'.castSucc := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          simp only [hi, hne, ↓reduceIte]
      rw [hcongr]
      exact ih r'

private lemma sumFinR_erase_add {R : Type} [CommRing R] (m : Nat) (r : Fin m) (f : Fin m → R) :
    sumFinR m (fun j => if j = r then 0 else f j) + f r = sumFinR m f := by
  induction m with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    unfold sumFinR
    dsimp only
    if hlast : r.val = m then
      have hr : r = Fin.last m := Fin.ext hlast
      subst hr
      simp only [↓reduceIte, add_zero]
      congr 1
      apply sumFinR_congr
      intro i
      have hne : i.castSucc ≠ Fin.last m := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      simp only [hne, ↓reduceIte]
    else
      let r' : Fin m := ⟨r.val, by omega⟩
      have hr : r = r'.castSucc := Fin.ext rfl
      have hne_last : Fin.last m ≠ r := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last] at hv
        omega
      simp only [hne_last, ↓reduceIte]
      rw [add_assoc, add_comm (f (Fin.last m)) (f r), ← add_assoc]
      congr 1
      have hcongr : sumFinR m (fun i => if i.castSucc = r then 0 else f i.castSucc) =
          sumFinR m (fun i => if i = r' then 0 else f i.castSucc) := by
        apply sumFinR_congr
        intro i
        rw [hr]
        if hi : i = r' then
          rw [hi]; simp only [↓reduceIte]
        else
          have hne : i.castSucc ≠ r'.castSucc := fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          simp only [hi, hne, ↓reduceIte]
      rw [hcongr, hr]
      exact ih r' (fun i => f i.castSucc)

private lemma part1 (d : Nat) (lam mu : Int) (r s t : Fin (d + 1)) :
    sumFinInt (d + 1) (lineBundleCocycle d lam r s) = 0 ∧
    lineBundleCocycle d lam r r = (fun _ => 0) ∧
    laurentMul (lineBundleCocycle d lam r s) (lineBundleCocycle d lam s t) =
      lineBundleCocycle d lam r t ∧
    laurentInv (lineBundleCocycle d lam r s) = lineBundleCocycle d lam s r ∧
    laurentMul (lineBundleCocycle d lam r s) (lineBundleCocycle d mu r s) =
      lineBundleCocycle d (lam + mu) r s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold lineBundleCocycle
    rw [sumFinInt_sub, sumFinInt_single, sumFinInt_single]
    omega
  · funext j
    unfold lineBundleCocycle
    omega
  · funext j
    unfold laurentMul lineBundleCocycle
    omega
  · funext j
    unfold laurentInv lineBundleCocycle
    omega
  · funext j
    unfold laurentMul lineBundleCocycle
    split <;> split <;> omega

private lemma ite_unit_eq {P : Prop} [Decidable P] (h : ¬ P) {T : Type}
    (x y : if P then T else Unit) : x = y := by
  revert x y
  rw [if_neg h]
  intro x y
  cases x; cases y; rfl

private lemma part2 :
    (∀ (R : Type) [CommRing R] (d : Nat)
        (φ : GradedHom (gradedPow (weightRep R 0) (d + 1)) (weightRep R 1))
        (w : Int) (v : (gradedPow (weightRep R 0) (d + 1)).space w),
      φ.map w v = (weightRep R 1).zero w) ∧
    (∀ (R : Type) [CommRing R] (d : Nat) (m : Int) (f : Fin (d + 1) → MultiPoly R d),
      (∀ r, IsHomog (m - 1) (f r)) → IsHomog m (eulerMap f)) ∧
    (∀ (R : Type) [CommRing R] (d : Nat), (1 : R) ≠ 0 →
      ∃ f : Fin (d + 1) → MultiPoly R d,
        (∀ r, IsHomog 0 (f r)) ∧ eulerMap f ≠ (fun _ => 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ d φ w v
    if hw : w = 1 then
      have hv : v = (gradedPow (weightRep R 0) (d + 1)).zero w := by
        funext i
        have hne : ¬ (w = 0) := by omega
        exact ite_unit_eq hne (v i) ((weightRep R 0).zero w)
      rw [hv, φ.map_zero w]
    else
      exact ite_unit_eq hw (φ.map w v) ((weightRep R 1).zero w)
  · intro R _ d m f hf e hne
    unfold eulerMap
    rw [sumFinR_congr (g := fun _ => 0)]
    · exact sumFinR_zero (d + 1)
    · intro r
      unfold mulVar
      if her : e r = 0 then
        simp only [her, ↓reduceIte]
      else
        simp only [her, ↓reduceIte]
        apply hf r
        have hdec := sumFinNat_dec_at (d + 1) e r her
        omega
  · intro R _ d h10
    let r0 : Fin (d + 1) := ⟨0, by omega⟩
    let f : Fin (d + 1) → MultiPoly R d := fun r => if r = r0 then polyOne d else (fun _ => 0)
    refine ⟨f, ?_, ?_⟩
    · intro r e hne
      dsimp only [f]
      if hr : r = r0 then
        simp only [hr, ↓reduceIte]
        unfold polyOne
        have hnat : sumFinNat (d + 1) e ≠ 0 := by omega
        simp only [hnat, ↓reduceIte]
      else
        simp only [hr, ↓reduceIte]
    · intro hzero
      let e0 : Fin (d + 1) → Nat := fun j => if j = r0 then 1 else 0
      have heval := congrFun hzero e0
      have hcalc : eulerMap f e0 = 1 := by
        unfold eulerMap
        have hcongr : sumFinR (d + 1) (fun r => mulVar r (f r) e0) =
            sumFinR (d + 1) (fun r => if r = r0 then (1 : R) else 0) := by
          apply sumFinR_congr
          intro r
          dsimp only [f]
          if hr : r = r0 then
            subst hr
            simp only [↓reduceIte]
            unfold mulVar polyOne
            have he0r : e0 r0 = 1 := by dsimp only [e0]; simp only [↓reduceIte]
            have hne0 : e0 r0 ≠ 0 := by omega
            simp only [hne0, ↓reduceIte]
            have hdec : (fun j : Fin (d + 1) => if j = r0 then e0 r0 - 1 else e0 j) = fun _ => 0 := by
              funext j
              dsimp only [e0]
              if hj : j = r0 then
                simp only [hj, ↓reduceIte]
              else
                simp only [hj, ↓reduceIte]
            rw [hdec, sumFinNat_zero]
            simp only [↓reduceIte]
          else
            simp only [hr, ↓reduceIte]
            unfold mulVar
            split <;> rfl
        rw [hcongr, sumFinR_single]
      rw [hcalc] at heval
      exact h10 heval

private lemma part3 :
    (∀ (R : Type) [CommRing R] (d : Nat), (1 : R) ≠ 0 →
      ¬ ∃ f : Fin (d + 1) → MultiPoly R d, eulerMap f = polyOne d) ∧
    (∀ (A : Type) [CommRing A] (d : Nat) (u : Fin (d + 1) → A) (r : Fin (d + 1)),
      u r = 1 →
      (∀ c : A, chartEuler u (chartSection r c) = c) ∧
      (∀ j : Fin (d + 1), j ≠ r → chartEuler u (cotangentBasis u r j) = 0) ∧
      (∀ a : Fin (d + 1) → A, chartEuler u a = 0 →
        ∀ k : Fin (d + 1), a k =
          sumFinR (d + 1) (fun j => if j = r then 0 else a j * cotangentBasis u r j k))) ∧
    (∀ (A : Type) [CommRing A] (d : Nat) (u v : Fin (d + 1) → A) (r s : Fin (d + 1)),
      r ≠ s → u r = 1 → v s = 1 → u s * v r = 1 → (∀ k, v k = u k * v r) →
      (∀ j : Fin (d + 1), j ≠ r → j ≠ s →
        vecScale (u s) (cotangentBasis u r j) =
          vecSub (vecScale (u s) (cotangentBasis v s j))
                 (vecScale (u s * u j) (cotangentBasis v s r))) ∧
      (vecScale (u s) (cotangentBasis u r s) =
        vecScale (-(u s * u s)) (cotangentBasis v s r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ d h10
    rintro ⟨f, hf⟩
    have h0 := congrFun hf (fun _ => 0)
    have hlhs : eulerMap f (fun _ => 0) = 0 := by
      unfold eulerMap
      rw [sumFinR_congr (g := fun _ => 0)]
      · exact sumFinR_zero (d + 1)
      · intro r
        unfold mulVar
        simp only [↓reduceIte]
    have hrhs : polyOne (R := R) d (fun _ => 0) = 1 := by
      unfold polyOne
      rw [sumFinNat_zero]
      simp only [↓reduceIte]
    rw [hlhs, hrhs] at h0
    exact h10 h0.symm
  · intro A _ d u r hur
    refine ⟨?_, ?_, ?_⟩
    · intro c
      unfold chartEuler chartSection
      have hcongr : sumFinR (d + 1) (fun j => u j * (if j = r then c else 0)) =
          sumFinR (d + 1) (fun j => if j = r then c else 0) := by
        apply sumFinR_congr
        intro j
        if hj : j = r then
          subst hj
          simp only [↓reduceIte, hur, one_mul]
        else
          simp only [hj, ↓reduceIte, r_mul_zero]
      rw [hcongr, sumFinR_single]
    · intro j hjr
      unfold chartEuler cotangentBasis
      rw [← sumFinR_erase_add (d + 1) r]
      simp only [hjr.symm, ↓reduceIte, hur, one_mul]
      have hcongr : sumFinR (d + 1) (fun k => if k = r then 0 else u k * (if k = j then 1 else if k = r then -u j else 0)) =
          sumFinR (d + 1) (fun k => if k = j then u j else 0) := by
        apply sumFinR_congr
        intro k
        if hkr : k = r then
          subst hkr
          simp only [↓reduceIte, hjr.symm]
        else
          simp only [hkr, ↓reduceIte]
          if hkj : k = j then
            subst hkj
            simp only [↓reduceIte, mul_one]
          else
            simp only [hkj, ↓reduceIte, r_mul_zero]
      rw [hcongr, sumFinR_single, add_neg_cancel]
    · intro a ha k
      if hkr : k = r then
        subst hkr
        have hsum : sumFinR (d + 1) (fun j => if j = k then 0 else u j * a j) + a k = 0 := by
          have h1 := sumFinR_erase_add (d + 1) k (fun j => u j * a j)
          rw [hur, one_mul] at h1
          exact h1.trans ha
        have hneg : a k = -sumFinR (d + 1) (fun j => if j = k then 0 else u j * a j) := by
          apply r_add_left_cancel (sumFinR (d + 1) (fun j => if j = k then 0 else u j * a j))
          rw [add_neg_cancel]
          exact hsum
        rw [hneg, ← sumFinR_neg]
        apply sumFinR_congr
        intro j
        if hjk : j = k then
          simp only [hjk, ↓reduceIte, r_neg_zero]
        else
          unfold cotangentBasis
          have hkj : k ≠ j := fun h => hjk h.symm
          simp only [hjk, hkj, ↓reduceIte, r_mul_neg, mul_comm (u j) (a j)]
      else
        have hcongr : sumFinR (d + 1) (fun j => if j = r then 0 else a j * cotangentBasis u r j k) =
            sumFinR (d + 1) (fun j => if j = k then a k else 0) := by
          apply sumFinR_congr
          intro j
          if hjr : j = r then
            subst hjr
            have hne : j ≠ k := fun h => hkr h.symm
            simp only [↓reduceIte, hne]
          else
            simp only [hjr, ↓reduceIte]
            unfold cotangentBasis
            if hjk : j = k then
              subst hjk
              simp only [↓reduceIte, mul_one]
            else
              have hkj : k ≠ j := fun h => hjk h.symm
              simp only [hjk, hkj, hkr, ↓reduceIte, r_mul_zero]
        rw [hcongr, sumFinR_single]
  · intro A _ d u v r s hrs _ _ husvr hvu
    refine ⟨?_, ?_⟩
    · intro j hjr hjs
      funext k
      unfold vecScale vecSub cotangentBasis
      if hkj : k = j then
        rw [hkj]
        simp only [↓reduceIte, hjr, hjs, mul_one, r_mul_zero, sub_eq_add_neg, r_neg_zero, add_zero]
      else if hkr : k = r then
        rw [hkr]
        have hrj : r ≠ j := fun h => hkj (hkr.trans h)
        simp only [hrj, ↓reduceIte, hrs, r_mul_zero, mul_one, sub_eq_add_neg, zero_add, r_mul_neg]
      else if hks : k = s then
        rw [hks]
        have hsj : s ≠ j := fun h => hkj (hks.trans h)
        have hsr : s ≠ r := fun h => hrs h.symm
        have hcancel : -(u s * v j) + u s * u j * v r = 0 := by
          rw [hvu j, mul_assoc (u s) (u j) (v r), neg_add_cancel]
        simp only [hsj, hsr, ↓reduceIte, r_mul_zero, sub_eq_add_neg, r_mul_neg, r_neg_neg]
        exact hcancel.symm
      else
        simp only [hkj, hkr, hks, ↓reduceIte, r_mul_zero, sub_eq_add_neg, r_neg_zero, add_zero]
    · funext k
      unfold vecScale cotangentBasis
      if hks : k = s then
        rw [hks]
        have hsr : s ≠ r := fun h => hrs h.symm
        simp only [↓reduceIte, hsr, mul_one, r_mul_neg, r_neg_mul, r_neg_neg,
          mul_assoc (u s) (u s) (v r), husvr]
      else if hkr : k = r then
        rw [hkr]
        simp only [hrs, ↓reduceIte, r_mul_neg, mul_one]
      else
        simp only [hks, hkr, ↓reduceIte, r_mul_zero]

private lemma cauchy_schwarz_int (d : Nat) (a : Fin d → Int) :
    sumFinInt d a * sumFinInt d a ≤ (d : Int) * sumFinInt d (fun i => a i * a i) := by
  induction d with
  | zero =>
    unfold sumFinInt
    simp only [Int.ofNat_zero, Int.zero_mul, Int.le_refl]
  | succ d ih =>
    unfold sumFinInt
    dsimp only
    let S := sumFinInt d (fun i => a i.castSucc)
    let Q := sumFinInt d (fun i => a i.castSucc * a i.castSucc)
    let x := a (Fin.last d)
    have hih : S * S ≤ (d : Int) * Q := ih (fun i => a i.castSucc)
    have hsq : 0 ≤ sumFinInt d (fun i => (a i.castSucc - x) * (a i.castSucc - x)) := by
      apply sumFinInt_nonneg
      intro i
      have hcases : 0 ≤ a i.castSucc - x ∨ a i.castSucc - x ≤ 0 := by omega
      rcases hcases with hpos | hneg
      · have h := Int.mul_le_mul_of_nonneg_left hpos hpos
        rw [Int.mul_zero] at h
        exact h
      · have hpos : 0 ≤ -(a i.castSucc - x) := by omega
        have h := Int.mul_le_mul_of_nonneg_left hpos hpos
        rw [Int.mul_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
        exact h
    have hexp : sumFinInt d (fun i => (a i.castSucc - x) * (a i.castSucc - x)) =
        Q - 2 * (x * S) + (d : Int) * (x * x) := by
      have hpt : (fun i : Fin d => (a i.castSucc - x) * (a i.castSucc - x)) =
          (fun i : Fin d => (a i.castSucc * a i.castSucc - (2 * x) * a i.castSucc) + x * x) := by
        funext i
        simp only [Int.sub_mul, Int.mul_sub]
        have hcomm : a i.castSucc * x = x * a i.castSucc := Int.mul_comm _ _
        have h2 : (2 * x) * a i.castSucc = x * a i.castSucc + x * a i.castSucc := by
          have h11 : (2 : Int) = 1 + 1 := rfl
          rw [h11, Int.add_mul, Int.one_mul, Int.add_mul]
        rw [hcomm, h2]
        omega
      rw [hpt, sumFinInt_add, sumFinInt_sub, sumFinInt_mul_left, sumFinInt_const, Int.mul_assoc]
    have h2 : 0 ≤ Q - 2 * (x * S) + (d : Int) * (x * x) := by
      rw [← hexp]
      exact hsq
    have hlhs : (S + x) * (S + x) = S * S + 2 * (x * S) + x * x := by
      simp only [Int.add_mul, Int.mul_add]
      have hcomm : S * x = x * S := Int.mul_comm _ _
      rw [hcomm]
      omega
    have hrhs : ((d + 1 : Nat) : Int) * (Q + x * x) =
        (d : Int) * Q + Q + (d : Int) * (x * x) + x * x := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
      omega
    change (S + x) * (S + x) ≤ ((d + 1 : Nat) : Int) * (Q + x * x)
    rw [hlhs, hrhs]
    omega

private lemma part4 :
    (∀ (d : Nat), 2 ≤ d →
      ¬ ∃ a : Fin d → Int,
        sumFinInt d a = -((d : Int) + 1) ∧
        twiceElemSym2 d a = (d : Int) * ((d : Int) + 1)) ∧
    (∃ a : Fin 1 → Int, sumFinInt 1 a = -((1 : Int) + 1)) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rintro ⟨a, hsum, hsym2⟩
    unfold twiceElemSym2 at hsym2
    have hcs := cauchy_schwarz_int d a
    rw [hsum] at hsym2 hcs
    have hsq : (-((d : Int) + 1)) * (-((d : Int) + 1)) = ((d : Int) + 1) * ((d : Int) + 1) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [hsq] at hsym2 hcs
    have hQ : sumFinInt d (fun i => a i * a i) = (d : Int) + 1 := by
      have hexp : ((d : Int) + 1) * ((d : Int) + 1) = (d : Int) * ((d : Int) + 1) + ((d : Int) + 1) := by
        rw [Int.add_mul, Int.one_mul]
      omega
    rw [hQ] at hcs
    have hexp : ((d : Int) + 1) * ((d : Int) + 1) = (d : Int) * ((d : Int) + 1) + ((d : Int) + 1) := by
      rw [Int.add_mul, Int.one_mul]
    omega
  · refine ⟨fun _ => -2, ?_⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_506901.main :=
  ⟨part1, part2, part3, part4⟩
