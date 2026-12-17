import OMAStatements.S_mo_266702

open OMA.S_mo_266702

private lemma field_inv_mul_cancel {L : Type*} [Field L] {a : L} (ha : a ≠ 0) :
    a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel₀ ha]

private lemma field_mul_left_cancel {L : Type*} [Field L] {a x y : L} (ha : a ≠ 0)
    (h : a * x = a * y) : x = y := by
  calc
    x = 1 * x := (one_mul x).symm
    _ = (a⁻¹ * a) * x := by rw [field_inv_mul_cancel ha]
    _ = a⁻¹ * (a * x) := by rw [mul_assoc]
    _ = a⁻¹ * (a * y) := by rw [h]
    _ = (a⁻¹ * a) * y := by rw [← mul_assoc]
    _ = 1 * y := by rw [field_inv_mul_cancel ha]
    _ = y := one_mul y

private lemma frob_zero {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) : φ 0 = 0 := by
  have h : φ 0 + φ 0 = φ 0 + 0 := by
    rw [← hadd, add_zero, add_zero]
  exact add_left_cancel h

private lemma frob_neg {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (x : L) : φ (-x) = -φ x := by
  have h : φ x + φ (-x) = φ x + (-φ x) := by
    rw [← hadd, add_neg_cancel, add_neg_cancel, frob_zero φ hadd]
  exact add_left_cancel h

private lemma frob_sub {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (x y : L) : φ (x - y) = φ x - φ y := by
  rw [sub_eq_add_neg, hadd, frob_neg φ hadd, ← sub_eq_add_neg]

private lemma frob_one {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w) : φ 1 = 1 := by
  have hmul1 : φ 1 * φ 1 = φ 1 := by rw [← hmul, mul_one]
  by_cases h0 : φ 1 = 0
  · exfalso
    have h1 : (1 : L) = 0 := by rw [← hinv 1, h0, frob_zero φ hadd]
    rcases hnontriv with ⟨w, hw⟩
    have hw0 : w = 0 := by rw [← one_mul w, h1, zero_mul]
    have hfw0 : φ w = 0 := by rw [← one_mul (φ w), h1, zero_mul]
    exact hw (hfw0.trans hw0.symm)
  · have h : φ 1 * φ 1 = φ 1 * 1 := by rw [hmul1, mul_one]
    exact field_mul_left_cancel h0 h

private lemma frob_ne_zero {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hinv : ∀ x, φ (φ x) = x) {x : L} (hx : x ≠ 0) : φ x ≠ 0 := by
  intro h
  exact hx (by rw [← hinv x, h, frob_zero φ hadd])

private lemma frob_inv {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w) {x : L} (hx : x ≠ 0) : φ x⁻¹ = (φ x)⁻¹ := by
  have hfx : φ x ≠ 0 := frob_ne_zero φ hadd hinv hx
  have h : φ x * φ x⁻¹ = φ x * (φ x)⁻¹ := by
    rw [← hmul, mul_inv_cancel₀ hx, mul_inv_cancel₀ hfx, frob_one φ hadd hmul hinv hnontriv]
  exact field_mul_left_cancel hfx h

private lemma hilbert90_mul {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w)
    {a : L} (hnorm : a * φ a = 1) :
    ∃ u : L, u ≠ 0 ∧ a * φ u = u := by
  by_cases ha1 : a + 1 = 0
  · rcases hnontriv with ⟨w, hw⟩
    have ha_neg : a = -1 := by
      have h := congrArg (· + (-1 : L)) ha1
      simpa [add_assoc] using h
    refine ⟨w - φ w, ?_, ?_⟩
    · intro h0
      have h : w = φ w := by
        have h' := congrArg (· + φ w) h0
        simpa [sub_eq_add_neg, add_assoc] using h'
      exact hw h.symm
    · rw [ha_neg, frob_sub φ hadd, hinv, mul_sub, neg_one_mul, neg_one_mul, sub_eq_add_neg,
        neg_neg, add_comm, ← sub_eq_add_neg]
  · refine ⟨1 + a, ?_, ?_⟩
    · rw [add_comm]
      exact ha1
    · rw [hadd, frob_one φ hadd hmul hinv hnontriv, mul_add, mul_one, hnorm, add_comm]

private lemma hilbert90_add {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w)
    {c : L} (htr0 : c + φ c = 0) :
    ∃ v : L, v - φ v = c := by
  have hfc : φ c = -c := by
    have h := congrArg ((-c) + ·) htr0
    simpa [add_assoc] using h
  rcases hnontriv with ⟨w, hw⟩
  by_cases htr : w + φ w = 0
  · have h2 : (1 : L) + 1 ≠ 0 := by
      intro h20
      have hww : w + w = 0 := by
        calc
          w + w = (1 + 1) * w := by rw [add_mul, one_mul]
          _ = 0 := by rw [h20, zero_mul]
      have hfw : φ w = w := add_left_cancel (htr.trans hww.symm)
      exact hw hfw
    refine ⟨c * ((1 : L) + 1)⁻¹, ?_⟩
    have hf2 : φ ((1 : L) + 1) = 1 + 1 := by
      rw [hadd, frob_one φ hadd hmul hinv ⟨w, hw⟩]
    rw [hmul, hfc, frob_inv φ hadd hmul hinv ⟨w, hw⟩ h2, hf2]
    rw [sub_eq_add_neg, neg_mul, neg_neg, ← add_mul]
    calc
      (c + c) * ((1 : L) + 1)⁻¹ = (c * (1 + 1)) * ((1 : L) + 1)⁻¹ := by
        rw [mul_add, mul_one]
      _ = c * ((1 + 1) * ((1 : L) + 1)⁻¹) := by rw [mul_assoc]
      _ = c := by rw [mul_inv_cancel₀ h2, mul_one]
  · let t : L := w + φ w
    have hft : φ t = t := by
      change φ (w + φ w) = w + φ w
      rw [hadd, hinv, add_comm]
    refine ⟨w * c * t⁻¹, ?_⟩
    rw [hmul, hmul, hfc, frob_inv φ hadd hmul hinv ⟨w, hw⟩ htr, hft]
    rw [sub_eq_add_neg, mul_neg, neg_mul, neg_neg, ← add_mul, ← add_mul]
    have ht : w + φ w = t := rfl
    rw [ht, mul_comm t c, mul_assoc, mul_inv_cancel₀ htr, mul_one]

private lemma galois_descent_1d {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w)
    (a b : L)
    (hF2 : ∀ x, a * φ (a * φ x + b) + b = x) :
    (a * φ a = 1 ∧ a * φ b + b = 0) ∧
    (∃ u v : L, u ≠ 0 ∧
      (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
      ∃ ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x},
        Function.Injective ψ ∧ Function.Surjective ψ) := by
  have hb_cocycle : a * φ b + b = 0 := by
    have h0 := hF2 0
    rw [frob_zero φ hadd, mul_zero, zero_add] at h0
    exact h0
  have ha_cocycle : a * φ a = 1 := by
    have h1 := hF2 1
    rw [frob_one φ hadd hmul hinv hnontriv, mul_one, hadd, mul_add, add_assoc, hb_cocycle,
      add_zero] at h1
    exact h1
  rcases hilbert90_mul φ hadd hmul hinv hnontriv ha_cocycle with ⟨u, hu0, hu_eq⟩
  have hfu0 : φ u ≠ 0 := frob_ne_zero φ hadd hinv hu0
  have ha_from_u : a = u * (φ u)⁻¹ := by
    calc
      a = a * (φ u * (φ u)⁻¹) := by rw [mul_inv_cancel₀ hfu0, mul_one]
      _ = (a * φ u) * (φ u)⁻¹ := by rw [← mul_assoc]
      _ = u * (φ u)⁻¹ := by rw [hu_eq]
  have hc_tr : u⁻¹ * b + φ (u⁻¹ * b) = 0 := by
    have hmul_u : u * (u⁻¹ * b + φ (u⁻¹ * b)) = 0 := by
      rw [hmul, frob_inv φ hadd hmul hinv hnontriv hu0, mul_add]
      rw [← mul_assoc u u⁻¹ b, mul_inv_cancel₀ hu0, one_mul]
      rw [← mul_assoc u (φ u)⁻¹ (φ b), ← ha_from_u, add_comm, hb_cocycle]
    have h : u * (u⁻¹ * b + φ (u⁻¹ * b)) = u * 0 := by rw [hmul_u, mul_zero]
    exact field_mul_left_cancel hu0 h
  rcases hilbert90_add φ hadd hmul hinv hnontriv hc_tr with ⟨v, hv⟩
  have huv : u * φ v + b = u * v := by
    have h1 := congrArg (u * ·) hv
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at h1
    have h2 := congrArg (u * φ v + ·) h1
    rw [add_comm (u * φ v) (u * v - u * φ v), sub_eq_add_neg, add_assoc, neg_add_cancel,
      add_zero] at h2
    exact h2.symm
  have hconj : ∀ y : L, u * φ y + u * v = a * φ (u * y + u * v) + b := by
    intro y
    rw [hadd, hmul, hmul, mul_add, ← mul_assoc a (φ u) (φ y), ← mul_assoc a (φ u) (φ v), hu_eq]
    rw [add_assoc, huv]
  refine ⟨⟨ha_cocycle, hb_cocycle⟩, ⟨u, v, hu0, hconj, ?_⟩⟩
  refine ⟨fun y => ⟨u * y.1 + u * v, ?_⟩, ?_, ?_⟩
  · rw [← hconj y.1, y.2]
  · intro y₁ y₂ hEq
    apply Subtype.ext
    have hval : u * y₁.1 + u * v = u * y₂.1 + u * v := congrArg Subtype.val hEq
    exact field_mul_left_cancel hu0 (add_right_cancel hval)
  · intro x
    let y : L := u⁻¹ * x.1 - v
    have hxy : u * y + u * v = x.1 := by
      dsimp only [y]
      rw [mul_sub, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, ← mul_assoc,
        mul_inv_cancel₀ hu0, one_mul]
    have hy : φ y = y := by
      have h1 : u * φ y + u * v = u * y + u * v := by
        rw [hconj y, hxy, x.2]
      exact field_mul_left_cancel hu0 (add_right_cancel h1)
    refine ⟨⟨y, hy⟩, ?_⟩
    exact Subtype.ext hxy

private def snocVec {α : Type*} {n : ℕ} (x' : Fin n → α) (t : α) (i : Fin (n + 1)) : α :=
  if h : i.val < n then x' ⟨i.val, h⟩ else t

private lemma snocVec_castSucc {α : Type*} {n : ℕ} (x' : Fin n → α) (t : α) (i : Fin n) :
    snocVec x' t i.castSucc = x' i := by
  unfold snocVec
  simp [Fin.castSucc]

private lemma snocVec_last {α : Type*} {n : ℕ} (x' : Fin n → α) (t : α) :
    snocVec x' t (Fin.last n) = t := by
  unfold snocVec
  simp [Fin.last]

private lemma snocVec_eta {α : Type*} {n : ℕ} (x : Fin (n + 1) → α) :
    snocVec (fun i : Fin n => x i.castSucc) (x (Fin.last n)) = x := by
  funext i
  unfold snocVec
  by_cases h : i.val < n
  · simp [h, Fin.castSucc]
  · have hi : i = Fin.last n := by
      apply Fin.ext
      have hlt := i.isLt
      change i.val = n
      omega
    simp [hi]

private lemma galois_descent_tri {L : Type*} [Field L] (φ : L → L)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y)
    (hinv : ∀ x, φ (φ x) = x)
    (hnontriv : ∃ w : L, φ w ≠ w) :
    ∀ (n : ℕ) (a : Fin n → L) (f : (i : Fin n) → (Fin n → L) → L),
      (∀ (i : Fin n) (x y : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y) →
      (∀ x : Fin n → L, triFrob φ a f (triFrob φ a f x) = x) →
      ∃ Ψ : (Fin n → {y : L // φ y = y}) → {x : Fin n → L // triFrob φ a f x = x},
        Function.Injective Ψ ∧ Function.Surjective Ψ := by
  intro n
  induction n with
  | zero =>
    intro a f _ _
    refine ⟨fun _ => ⟨Fin.elim0, funext (fun i => Fin.elim0 i)⟩, ?_, ?_⟩
    · intro y₁ y₂ _
      exact funext (fun i => Fin.elim0 i)
    · intro x
      refine ⟨Fin.elim0, Subtype.ext (funext (fun i => Fin.elim0 i))⟩
  | succ n ih =>
    intro a f htri hF2
    let a' : Fin n → L := fun i => a i.castSucc
    let f' : (i : Fin n) → (Fin n → L) → L := fun i x' => f i.castSucc (snocVec x' 0)
    have htri_init : ∀ (x : Fin (n + 1) → L) (i : Fin n),
        triFrob φ a f x i.castSucc = triFrob φ a' f' (fun j => x j.castSucc) i := by
      intro x i
      unfold triFrob
      dsimp only [a', f']
      congr 1
      apply htri i.castSucc x (snocVec (fun j => x j.castSucc) 0)
      intro j hj
      have hj_lt : j.val < n := Nat.lt_trans hj i.isLt
      unfold snocVec
      simp [hj_lt, Fin.castSucc]
    have htri' : ∀ (i : Fin n) (x' y' : Fin n → L),
        (∀ j : Fin n, j.val < i.val → x' j = y' j) → f' i x' = f' i y' := by
      intro i x' y' hxy
      apply htri i.castSucc
      intro j hj
      have hj_lt : j.val < n := Nat.lt_trans hj i.isLt
      unfold snocVec
      simp [hj_lt]
      exact hxy ⟨j.val, hj_lt⟩ hj
    have hF2' : ∀ x' : Fin n → L, triFrob φ a' f' (triFrob φ a' f' x') = x' := by
      intro x'
      funext i
      have hstep1 : (fun j : Fin n => triFrob φ a f (snocVec x' 0) j.castSucc) =
          triFrob φ a' f' x' := by
        funext j
        rw [htri_init]
        congr 1
        funext k
        exact snocVec_castSucc x' 0 k
      have hstep2 := congrFun (hF2 (snocVec x' 0)) i.castSucc
      rw [htri_init, hstep1, snocVec_castSucc] at hstep2
      exact hstep2
    rcases ih a' f' htri' hF2' with ⟨Ψ', hΨ'_inj, hΨ'_surj⟩
    have hfiber : ∀ x' : {x' : Fin n → L // triFrob φ a' f' x' = x'},
        ∃ ψ : {y : L // φ y = y} → {t : L // a (Fin.last n) * φ t + f (Fin.last n) (snocVec x'.1 0) = t},
          Function.Injective ψ ∧ Function.Surjective ψ := by
      intro x'
      have hF2_last : ∀ t : L,
          a (Fin.last n) * φ (a (Fin.last n) * φ t + f (Fin.last n) (snocVec x'.1 0)) +
            f (Fin.last n) (snocVec x'.1 0) = t := by
        intro t
        have hf_eq : ∀ s : L, f (Fin.last n) (snocVec x'.1 s) = f (Fin.last n) (snocVec x'.1 0) := by
          intro s
          apply htri (Fin.last n)
          intro j hj
          have hj_lt : j.val < n := hj
          unfold snocVec
          simp [hj_lt]
        have h1 : triFrob φ a f (snocVec x'.1 t) =
            snocVec x'.1 (a (Fin.last n) * φ t + f (Fin.last n) (snocVec x'.1 0)) := by
          funext i
          by_cases hi : i.val < n
          · let j : Fin n := ⟨i.val, hi⟩
            have hij : i = j.castSucc := rfl
            rw [hij, htri_init, snocVec_castSucc]
            have hprefix : (fun k : Fin n => snocVec x'.1 t k.castSucc) = x'.1 := by
              funext k
              exact snocVec_castSucc x'.1 t k
            rw [hprefix]
            exact congrFun x'.2 j
          · have hlast : i = Fin.last n := by
              apply Fin.ext
              have hlt := i.isLt
              change i.val = n
              omega
            rw [hlast, snocVec_last]
            unfold triFrob
            rw [snocVec_last, hf_eq t]
        have h2 := congrFun (hF2 (snocVec x'.1 t)) (Fin.last n)
        rw [h1, snocVec_last] at h2
        unfold triFrob at h2
        rw [snocVec_last, hf_eq (a (Fin.last n) * φ t + f (Fin.last n) (snocVec x'.1 0))] at h2
        exact h2
      have h1d := galois_descent_1d φ hadd hmul hinv hnontriv
        (a (Fin.last n)) (f (Fin.last n) (snocVec x'.1 0)) hF2_last
      rcases h1d.2 with ⟨_, _, _, _, ψ, hψ⟩
      exact ⟨ψ, hψ⟩
    let ψ_fib : (x' : {x' : Fin n → L // triFrob φ a' f' x' = x'}) →
        {y : L // φ y = y} → {t : L // a (Fin.last n) * φ t + f (Fin.last n) (snocVec x'.1 0) = t} :=
      fun x' => Classical.choose (hfiber x')
    have hψ_fib : ∀ x', Function.Injective (ψ_fib x') ∧ Function.Surjective (ψ_fib x') :=
      fun x' => Classical.choose_spec (hfiber x')
    refine ⟨fun y =>
      let x' := Ψ' (fun i : Fin n => y i.castSucc)
      let t := ψ_fib x' (y (Fin.last n))
      ⟨snocVec x'.1 t.1, ?_⟩, ?_, ?_⟩
    · funext i
      by_cases hi : i.val < n
      · let j : Fin n := ⟨i.val, hi⟩
        have hij : i = j.castSucc := rfl
        rw [hij, htri_init, snocVec_castSucc]
        have hprefix : (fun k : Fin n => snocVec (Ψ' (fun m => y m.castSucc)).1
            (ψ_fib (Ψ' (fun m => y m.castSucc)) (y (Fin.last n))).1 k.castSucc) =
            (Ψ' (fun m => y m.castSucc)).1 := by
          funext k
          exact snocVec_castSucc _ _ k
        rw [hprefix]
        exact congrFun (Ψ' (fun m => y m.castSucc)).2 j
      · have hlast : i = Fin.last n := by
          apply Fin.ext
          have hlt := i.isLt
          change i.val = n
          omega
        rw [hlast, snocVec_last]
        unfold triFrob
        rw [snocVec_last]
        have hf_last : f (Fin.last n) (snocVec (Ψ' (fun m => y m.castSucc)).1
            (ψ_fib (Ψ' (fun m => y m.castSucc)) (y (Fin.last n))).1) =
            f (Fin.last n) (snocVec (Ψ' (fun m => y m.castSucc)).1 0) := by
          apply htri (Fin.last n)
          intro j hj
          have hj_lt : j.val < n := hj
          unfold snocVec
          simp [hj_lt]
        rw [hf_last]
        exact (ψ_fib (Ψ' (fun m => y m.castSucc)) (y (Fin.last n))).2
    · intro y₁ y₂ hEq
      have hval := congrArg Subtype.val hEq
      have hx'_eq : Ψ' (fun i : Fin n => y₁ i.castSucc) = Ψ' (fun i : Fin n => y₂ i.castSucc) := by
        apply Subtype.ext
        funext i
        have hi := congrFun hval i.castSucc
        simpa [snocVec_castSucc] using hi
      have hy'_eq : (fun i : Fin n => y₁ i.castSucc) = (fun i : Fin n => y₂ i.castSucc) :=
        hΨ'_inj hx'_eq
      have ht_val : (ψ_fib (Ψ' (fun i => y₁ i.castSucc)) (y₁ (Fin.last n))).1 =
          (ψ_fib (Ψ' (fun i => y₂ i.castSucc)) (y₂ (Fin.last n))).1 := by
        have hlast := congrFun hval (Fin.last n)
        simpa [snocVec_last] using hlast
      have hy_last : y₁ (Fin.last n) = y₂ (Fin.last n) := by
        have ht_eq : ψ_fib (Ψ' (fun i => y₁ i.castSucc)) (y₁ (Fin.last n)) =
            ψ_fib (Ψ' (fun i => y₁ i.castSucc)) (y₂ (Fin.last n)) := by
          apply Subtype.ext
          rw [ht_val, hy'_eq]
        exact (hψ_fib (Ψ' (fun i => y₁ i.castSucc))).1 ht_eq
      funext i
      by_cases hi : i.val < n
      · exact congrFun hy'_eq ⟨i.val, hi⟩
      · have hlast : i = Fin.last n := by
          apply Fin.ext
          have hlt := i.isLt
          change i.val = n
          omega
        rw [hlast]
        exact hy_last
    · intro x
      have hx'_fix : triFrob φ a' f' (fun i : Fin n => x.1 i.castSucc) = fun i : Fin n => x.1 i.castSucc := by
        funext i
        rw [← htri_init x.1 i]
        exact congrFun x.2 i.castSucc
      let x' : {x' : Fin n → L // triFrob φ a' f' x' = x'} := ⟨fun i => x.1 i.castSucc, hx'_fix⟩
      rcases hΨ'_surj x' with ⟨y', hy'⟩
      have ht_fix : a (Fin.last n) * φ (x.1 (Fin.last n)) + f (Fin.last n) (snocVec x'.1 0) =
          x.1 (Fin.last n) := by
        have hlast := congrFun x.2 (Fin.last n)
        unfold triFrob at hlast
        have hf_last : f (Fin.last n) x.1 = f (Fin.last n) (snocVec x'.1 0) := by
          apply htri (Fin.last n)
          intro j hj
          have hj_lt : j.val < n := hj
          unfold snocVec
          simp [hj_lt, x', Fin.castSucc]
        rw [hf_last] at hlast
        exact hlast
      rcases (hψ_fib x').2 ⟨x.1 (Fin.last n), ht_fix⟩ with ⟨y_last, hy_last⟩
      refine ⟨snocVec y' y_last, Subtype.ext ?_⟩
      have hprefix : (fun i : Fin n => snocVec y' y_last i.castSucc) = y' := by
        funext i
        exact snocVec_castSucc y' y_last i
      have hlast_y : snocVec y' y_last (Fin.last n) = y_last := snocVec_last y' y_last
      have hval_last : (ψ_fib (Ψ' (fun i => snocVec y' y_last i.castSucc))
          (snocVec y' y_last (Fin.last n))).1 = x.1 (Fin.last n) := by
        rw [hprefix, hlast_y, hy', hy_last]
      change snocVec (Ψ' (fun i => snocVec y' y_last i.castSucc)).1
        (ψ_fib (Ψ' (fun i => snocVec y' y_last i.castSucc))
          (snocVec y' y_last (Fin.last n))).1 = x.1
      rw [hval_last, hprefix, hy']
      exact snocVec_eta x.1

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private def f4WitnessMap (p : Fin 2 × Fin 2) :
    {q : Fin 4 × Fin 4 // f4F1 q.1 = q.1 ∧ f4F2 q.1 q.2 = q.2} :=
  match p with
  | (0, 0) => ⟨(1, 1), by decide⟩
  | (0, 1) => ⟨(1, 3), by decide⟩
  | (1, 0) => ⟨(2, 1), by decide⟩
  | (1, 1) => ⟨(2, 3), by decide⟩

private lemma f4WitnessMap_bijective :
    Function.Injective f4WitnessMap ∧ Function.Surjective f4WitnessMap := by
  constructor
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hval := congrArg Subtype.val h
    rcases fin2_cases a₁ with rfl | rfl <;>
    rcases fin2_cases b₁ with rfl | rfl <;>
    rcases fin2_cases a₂ with rfl | rfl <;>
    rcases fin2_cases b₂ with rfl | rfl <;>
    first | rfl | (simp [f4WitnessMap] at hval)
  · intro ⟨⟨x, y⟩, hxy⟩
    rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨(0, 0), rfl⟩
      | exact ⟨(0, 1), rfl⟩
      | exact ⟨(1, 0), rfl⟩
      | exact ⟨(1, 1), rfl⟩
      | (exfalso; revert hxy; decide)

private lemma f4_non_affine (c d : Fin 4) :
    ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c x) d := by
  by_cases h0 : f4NonLin 0 = f4Add (f4Mul c 0) d
  · by_cases h1 : f4NonLin 1 = f4Add (f4Mul c 1) d
    · refine ⟨2, ?_⟩
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
      · revert h0 h1; decide
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private lemma f4_non_frob_affine (c d : Fin 4) :
    ∃ x : Fin 4, f4NonLin x ≠ f4Add (f4Mul c (f4Frob x)) d := by
  by_cases h0 : f4NonLin 0 = f4Add (f4Mul c (f4Frob 0)) d
  · by_cases h1 : f4NonLin 1 = f4Add (f4Mul c (f4Frob 1)) d
    · refine ⟨2, ?_⟩
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases d with rfl | rfl | rfl | rfl <;>
      · revert h0 h1; decide
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private lemma f4_invol (x y : Fin 4) :
    f4F1 (f4F1 x) = x ∧ f4F2 (f4F1 x) (f4F2 x y) = y := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases y with rfl | rfl | rfl | rfl <;>
  exact ⟨rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_266702.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ φ hadd hmul hinv hnontriv a b hF2
    exact galois_descent_1d φ hadd hmul hinv hnontriv a b hF2
  · intro L _ φ hadd hmul hinv hnontriv n a f htri hF2
    exact galois_descent_tri φ hadd hmul hinv hnontriv n a f htri hF2
  · refine ⟨by decide, by decide, by decide, f4_non_affine, f4_non_frob_affine, f4_invol,
      ⟨0, 0, Or.inl (by decide)⟩, ⟨f4WitnessMap, f4WitnessMap_bijective⟩⟩
