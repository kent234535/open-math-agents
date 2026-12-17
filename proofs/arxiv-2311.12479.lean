import OMAStatements.S_arxiv_2311_12479

open OMA.S_arxiv_2311_12479

private theorem sumFin_zero : ∀ {N : Nat}, sumFin (fun _ : Fin N => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [sumFin, sumFin_zero]; rfl

private theorem sumFin_congr :
    ∀ {N : Nat} {f g : Fin N → Int}, (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumFin]
    rw [h 0, sumFin_congr (fun i => h i.succ)]

private theorem sumFin_add :
    ∀ {N : Nat} (f g : Fin N → Int), sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem sumFin_mul_left :
    ∀ {N : Nat} (c : Int) (f : Fin N → Int), sumFin (fun i => c * f i) = c * sumFin f
  | 0, c, _ => by simp [sumFin]
  | _ + 1, c, f => by
    simp only [sumFin]
    rw [sumFin_mul_left c (fun i => f i.succ), Int.mul_add]

private theorem sumFin_mul_right :
    ∀ {N : Nat} (f : Fin N → Int) (c : Int), sumFin (fun i => f i * c) = sumFin f * c
  | 0, _, c => by simp [sumFin]
  | _ + 1, f, c => by
    simp only [sumFin]
    rw [sumFin_mul_right (fun i => f i.succ) c, Int.add_mul]

private theorem sumFin_swap :
    ∀ {M N : Nat} (f : Fin M → Fin N → Int),
      sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j))
  | 0, _, _ => by simp only [sumFin, sumFin_zero]
  | _ + 1, _, f => by
    simp only [sumFin]
    rw [sumFin_swap (fun i j => f i.succ j), ← sumFin_add]

private theorem sumFin_single :
    ∀ {N : Nat} (a : Fin N) (v : Int),
      sumFin (fun k => if k = a then v else 0) = v
  | 0, a, _ => Fin.elim0 a
  | n + 1, a, v => by
    cases a using Fin.cases with
    | zero =>
      simp only [sumFin, ite_true]
      have htail : sumFin (fun i : Fin n => if i.succ = 0 then v else 0) = 0 := by
        have hc : ∀ i : Fin n, (if i.succ = 0 then v else 0) = 0 := fun i => by
          simp [Fin.succ_ne_zero]
        rw [sumFin_congr hc, sumFin_zero]
      rw [htail]
      omega
    | succ k =>
      simp only [sumFin, (Fin.succ_ne_zero k).symm, ite_false]
      have htail : sumFin (fun i => if i.succ = k.succ then v else 0) =
          sumFin (fun i => if i = k then v else 0) :=
        sumFin_congr (fun i => by
          by_cases hik : i = k
          · subst hik; simp
          · have hne : i.succ ≠ k.succ := fun h => hik (Fin.succ_inj.mp h)
            simp [hik, hne])
      rw [htail, sumFin_single k v]
      omega

private theorem matMul_assoc {N : Nat} (A B C : SMat N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : sumFin (fun k => sumFin (fun l => A i l * B l k) * C k j) =
      sumFin (fun k => sumFin (fun l => A i l * (B l k * C k j))) := by
    refine sumFin_congr (fun k => ?_)
    rw [← sumFin_mul_right]
    exact sumFin_congr (fun l => Int.mul_assoc _ _ _)
  rw [h1, sumFin_swap]
  refine sumFin_congr (fun l => ?_)
  rw [sumFin_mul_left]

private theorem matMul_add_left {N : Nat} (A B C : SMat N) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← sumFin_add]
  exact sumFin_congr (fun k => Int.add_mul _ _ _)

private theorem matMul_add_right {N : Nat} (A B C : SMat N) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← sumFin_add]
  exact sumFin_congr (fun k => Int.mul_add _ _ _)

private theorem matMul_scale_left {N : Nat} (c : Int) (A B : SMat N) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← sumFin_mul_left]
  exact sumFin_congr (fun k => Int.mul_assoc _ _ _)

private theorem matMul_scale_right {N : Nat} (c : Int) (A B : SMat N) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← sumFin_mul_left]
  refine sumFin_congr (fun k => ?_)
  rw [← Int.mul_assoc, Int.mul_comm (A i k) c, Int.mul_assoc]

private theorem matTrans_mul {N : Nat} (A B : SMat N) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  exact sumFin_congr (fun k => Int.mul_comm _ _)

private theorem superBracket_axioms (N : Nat) (p q r : Bool) (A B C : SMat N) :
    superBracket q p B A = matScale (-superSign p q) (superBracket p q A B) ∧
    matAdd
      (matAdd
        (matScale (superSign p r) (superBracket p (xor q r) A (superBracket q r B C)))
        (matScale (superSign q p) (superBracket q (xor r p) B (superBracket r p C A))))
      (matScale (superSign r q) (superBracket r (xor p q) C (superBracket p q A B))) =
      matZero := by
  constructor
  · funext i j
    cases p <;> cases q <;> (simp [superBracket, matAdd, matScale, superSign]; omega)
  · funext i j
    simp only [superBracket, matMul_add_left, matMul_add_right, matMul_scale_left,
      matMul_scale_right, matMul_assoc, matAdd, matScale, matZero]
    cases p <;> cases q <;> cases r <;> (simp [superSign]; omega)

private theorem superSign_xor_left (p q s : Bool) :
    superSign p (xor q s) = superSign p q * superSign p s := by
  cases p <;> cases q <;> cases s <;> decide

private theorem superSign_mul_cancel (p q s : Bool) :
    (-(superSign p q * superSign p s)) * (-(superSign q s)) =
      superSign p q * superSign (xor p q) s := by
  cases p <;> cases q <;> cases s <;> decide

private theorem osp_mul_step {n m : Nat} {p q : Bool} {X Y : SMat (ospDim n m)}
    (hX : IsOsp n m p X) (hY : IsOsp n m q Y) (i j : Fin (ospDim n m)) :
    matMul (matTrans (matMul X Y)) (ospForm n m) i j =
      superSign p q * superSign (xor p q) (ospParity n m i) *
        matMul (ospForm n m) (matMul Y X) i j := by
  rw [matTrans_mul, matMul_assoc]
  change sumFin (fun l => Y l i * matMul (matTrans X) (ospForm n m) l j) = _
  have hterm1 : ∀ l, Y l i * matMul (matTrans X) (ospForm n m) l j =
      (-(superSign p q * superSign p (ospParity n m i))) *
        (Y l i * matMul (ospForm n m) X l j) := by
    intro l
    have hXl : matMul (matTrans X) (ospForm n m) l j =
        -(superSign p (ospParity n m l) * matMul (ospForm n m) X l j) := by
      have h := hX.2 l j
      omega
    by_cases hpar : xor (ospParity n m l) (ospParity n m i) = q
    · have hpl : ospParity n m l = xor q (ospParity n m i) := by
        cases h1 : ospParity n m l <;> cases h2 : ospParity n m i <;>
          cases q <;> simp_all
      rw [hXl, hpl, superSign_xor_left]
      rw [Int.mul_neg, Int.neg_mul, ← Int.mul_assoc,
        Int.mul_comm (Y l i) (superSign p q * superSign p (ospParity n m i)),
        Int.mul_assoc]
    · have hY0 : Y l i = 0 := hY.1 l i hpar
      rw [hY0]
      simp
  rw [sumFin_congr hterm1, sumFin_mul_left]
  have hmid : sumFin (fun l => Y l i * matMul (ospForm n m) X l j) =
      matMul (matMul (matTrans Y) (ospForm n m)) X i j := by
    rw [matMul_assoc]
    rfl
  rw [hmid]
  change (-(superSign p q * superSign p (ospParity n m i))) *
      sumFin (fun r => matMul (matTrans Y) (ospForm n m) i r * X r j) = _
  have hterm2 : ∀ r, matMul (matTrans Y) (ospForm n m) i r * X r j =
      (-(superSign q (ospParity n m i))) * (matMul (ospForm n m) Y i r * X r j) := by
    intro r
    have hYr : matMul (matTrans Y) (ospForm n m) i r =
        -(superSign q (ospParity n m i) * matMul (ospForm n m) Y i r) := by
      have h := hY.2 i r
      omega
    rw [hYr, Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  rw [sumFin_congr hterm2, sumFin_mul_left, ← Int.mul_assoc, superSign_mul_cancel]
  have hright : sumFin (fun r => matMul (ospForm n m) Y i r * X r j) =
      matMul (ospForm n m) (matMul Y X) i j := by
    rw [← matMul_assoc]
    rfl
  rw [hright]

private theorem isOsp_closed (n m : Nat) (p q : Bool) (X Y : SMat (ospDim n m))
    (hX : IsOsp n m p X) (hY : IsOsp n m q Y) :
    IsOsp n m (xor p q) (superBracket p q X Y) := by
  constructor
  · intro i j hne
    simp only [superBracket, matAdd, matScale, matMul]
    have hXY : ∀ k, X i k * Y k j = 0 := by
      intro k
      by_cases h1 : xor (ospParity n m i) (ospParity n m k) = p
      · have h2 : xor (ospParity n m k) (ospParity n m j) ≠ q := by
          intro h2
          apply hne
          cases hpi : ospParity n m i <;> cases hpk : ospParity n m k <;>
            cases hpj : ospParity n m j <;> cases p <;> cases q <;> simp_all
        rw [hY.1 k j h2, Int.mul_zero]
      · rw [hX.1 i k h1, Int.zero_mul]
    have hYX : ∀ k, Y i k * X k j = 0 := by
      intro k
      by_cases h1 : xor (ospParity n m i) (ospParity n m k) = q
      · have h2 : xor (ospParity n m k) (ospParity n m j) ≠ p := by
          intro h2
          apply hne
          cases hpi : ospParity n m i <;> cases hpk : ospParity n m k <;>
            cases hpj : ospParity n m j <;> cases p <;> cases q <;> simp_all
        rw [hX.1 k j h2, Int.mul_zero]
      · rw [hY.1 i k h1, Int.zero_mul]
    rw [sumFin_congr hXY, sumFin_zero, sumFin_congr hYX, sumFin_zero]
    simp
  · intro i j
    have hL : matMul (matTrans (superBracket p q X Y)) (ospForm n m) i j =
        matMul (matTrans (matMul X Y)) (ospForm n m) i j +
          (-superSign p q) * matMul (matTrans (matMul Y X)) (ospForm n m) i j := by
      simp only [superBracket, matTrans, matAdd, matScale, matMul]
      rw [← sumFin_mul_left, ← sumFin_add]
      refine sumFin_congr (fun k => ?_)
      rw [Int.add_mul, Int.mul_assoc]
    have hR : matMul (ospForm n m) (superBracket p q X Y) i j =
        matMul (ospForm n m) (matMul X Y) i j +
          (-superSign p q) * matMul (ospForm n m) (matMul Y X) i j := by
      simp only [superBracket, matAdd, matScale, matMul]
      rw [← sumFin_mul_left, ← sumFin_add]
      refine sumFin_congr (fun k => ?_)
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (ospForm n m i k) (-superSign p q),
        Int.mul_assoc]
    rw [hL, hR, osp_mul_step hX hY i j, osp_mul_step hY hX i j]
    cases p <;> cases q <;> cases ospParity n m i <;> (simp [superSign]; omega)

private theorem ospCartan_laws (n m : Nat) (h₁ h₂ : Fin n → Int) (d₁ d₂ : Fin m → Int) :
    IsOsp n m false (ospCartan n m h₁ d₁) ∧
    superBracket false false (ospCartan n m h₁ d₁) (ospCartan n m h₂ d₂) = matZero := by
  have hdiag : ∀ (h : Fin n → Int) (d : Fin m → Int) (i j : Fin (ospDim n m)),
      i ≠ j → ospCartan n m h d i j = 0 := by
    intro h d i j hij
    simp [ospCartan, hij]
  constructor
  · constructor
    · intro i j hne
      apply hdiag
      intro heq
      subst heq
      apply hne
      cases ospParity n m i <;> rfl
    · intro i j
      have h1 : matMul (matTrans (ospCartan n m h₁ d₁)) (ospForm n m) i j =
          ospCartan n m h₁ d₁ i i * ospForm n m i j := by
        simp only [matMul, matTrans]
        have hcongr : ∀ k, ospCartan n m h₁ d₁ k i * ospForm n m k j =
            if k = i then ospCartan n m h₁ d₁ i i * ospForm n m i j else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki; simp
          · simp [hki, hdiag h₁ d₁ k i hki]
        rw [sumFin_congr hcongr, sumFin_single]
      have h2 : matMul (ospForm n m) (ospCartan n m h₁ d₁) i j =
          ospForm n m i j * ospCartan n m h₁ d₁ j j := by
        simp only [matMul]
        have hcongr : ∀ k, ospForm n m i k * ospCartan n m h₁ d₁ k j =
            if k = j then ospForm n m i j * ospCartan n m h₁ d₁ j j else 0 := by
          intro k
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj, hdiag h₁ d₁ k j hkj]
        rw [sumFin_congr hcongr, sumFin_single]
      have hsgn : superSign false (ospParity n m i) = 1 := rfl
      rw [h1, h2, hsgn, Int.one_mul, Int.mul_comm (ospForm n m i j), ← Int.add_mul]
      have hkill : ospCartan n m h₁ d₁ i i + ospCartan n m h₁ d₁ j j = 0 ∨
          ospForm n m i j = 0 := by
        simp only [ospForm]
        by_cases heven : i.val < 2 * n + 1 ∧ j.val < 2 * n + 1
        · by_cases hsum : i.val + j.val = 2 * n
          · left
            by_cases hi1 : i.val < n
            · have hj1 : ¬ j.val < n := by omega
              have hj2 : ¬ j.val = n := by omega
              have hj3 : j.val < 2 * n + 1 := heven.2
              simp only [ospCartan, ite_true, hi1, hj1, hj2, hj3, dite_true, dite_false]
              have hidx : (⟨i.val, hi1⟩ : Fin n) = ⟨2 * n - j.val, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx]; omega
            · by_cases hi2 : i.val = n
              · have hj2 : j.val = n := by omega
                simp only [ospCartan, ite_true, hi2, hj2, Nat.lt_irrefl, dite_false, dite_true]
                rfl
              · have hi3 : i.val < 2 * n + 1 := heven.1
                have hj1 : j.val < n := by omega
                simp only [ospCartan, ite_true, hi1, hi2, hi3, hj1, dite_true, dite_false]
                have hidx : (⟨2 * n - i.val, by omega⟩ : Fin n) = ⟨j.val, hj1⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx]; omega
          · right; simp [heven, hsum]
        · by_cases hodd : 2 * n + 1 ≤ i.val ∧ 2 * n + 1 ≤ j.val
          · by_cases hjm : j.val = i.val + m
            · left
              have hi1 : ¬ i.val < n := by omega
              have hi2 : ¬ i.val = n := by omega
              have hi3 : ¬ i.val < 2 * n + 1 := by omega
              have hi4 : i.val < 2 * n + 1 + m := by
                have hjlt := j.isLt; unfold ospDim at hjlt; omega
              have hj1 : ¬ j.val < n := by omega
              have hj2 : ¬ j.val = n := by omega
              have hj3 : ¬ j.val < 2 * n + 1 := by omega
              have hj4 : ¬ j.val < 2 * n + 1 + m := by omega
              simp only [ospCartan, ite_true, hi1, hi2, hi3, hi4, hj1, hj2, hj3, hj4,
                dite_true, dite_false]
              have hidx : (⟨i.val - (2 * n + 1), by omega⟩ : Fin m) =
                  ⟨j.val - (2 * n + 1 + m), by have := j.isLt; unfold ospDim at this; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx]; omega
            · by_cases him : i.val = j.val + m
              · left
                have hi1 : ¬ i.val < n := by omega
                have hi2 : ¬ i.val = n := by omega
                have hi3 : ¬ i.val < 2 * n + 1 := by omega
                have hi4 : ¬ i.val < 2 * n + 1 + m := by omega
                have hj1 : ¬ j.val < n := by omega
                have hj2 : ¬ j.val = n := by omega
                have hj3 : ¬ j.val < 2 * n + 1 := by omega
                have hj4 : j.val < 2 * n + 1 + m := by
                  have hilt := i.isLt; unfold ospDim at hilt; omega
                simp only [ospCartan, ite_true, hi1, hi2, hi3, hi4, hj1, hj2, hj3, hj4,
                  dite_true, dite_false]
                have hidx : (⟨i.val - (2 * n + 1 + m), by have := i.isLt; unfold ospDim at this; omega⟩ : Fin m) =
                    ⟨j.val - (2 * n + 1), by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx]; omega
              · right; simp [heven, hodd, hjm, him]
          · right; simp [heven, hodd]
      rcases hkill with h0 | h0
      · rw [h0, Int.zero_mul]
      · rw [h0, Int.mul_zero]
  · funext i j
    simp only [superBracket, matAdd, matScale, superSign, matZero, matMul]
    have h12 : sumFin (fun k => ospCartan n m h₁ d₁ i k * ospCartan n m h₂ d₂ k j) =
        if i = j then ospCartan n m h₁ d₁ i i * ospCartan n m h₂ d₂ i i else 0 := by
      have hc : ∀ k, ospCartan n m h₁ d₁ i k * ospCartan n m h₂ d₂ k j =
          if k = i then (if i = j then ospCartan n m h₁ d₁ i i * ospCartan n m h₂ d₂ i i else 0)
          else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          by_cases hij : k = j
          · subst hij; simp
          · simp [hij, hdiag h₂ d₂ k j hij]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hki, hdiag h₁ d₁ i k hik]
      rw [sumFin_congr hc, sumFin_single]
    have h21 : sumFin (fun k => ospCartan n m h₂ d₂ i k * ospCartan n m h₁ d₁ k j) =
        if i = j then ospCartan n m h₂ d₂ i i * ospCartan n m h₁ d₁ i i else 0 := by
      have hc : ∀ k, ospCartan n m h₂ d₂ i k * ospCartan n m h₁ d₁ k j =
          if k = i then (if i = j then ospCartan n m h₂ d₂ i i * ospCartan n m h₁ d₁ i i else 0)
          else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          by_cases hij : k = j
          · subst hij; simp
          · simp [hij, hdiag h₁ d₁ k j hij]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hki, hdiag h₂ d₂ i k hik]
      rw [sumFin_congr hc, sumFin_single]
    rw [h12, h21]
    have hff : superSign false false = 1 := rfl
    change (if i = j then ospCartan n m h₁ d₁ i i * ospCartan n m h₂ d₂ i i else 0) +
      (-superSign false false) *
        (if i = j then ospCartan n m h₂ d₂ i i * ospCartan n m h₁ d₁ i i else 0) = 0
    rw [hff]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      rw [Int.mul_comm (ospCartan n m h₂ d₂ j j)]
      omega
    · simp [hij]

private theorem oddRoot_isotropic (n m : Nat) (a : Fin n) (c : Fin m) :
    ospPairing n m (oddRoot n m a c) (oddRoot n m a c) = 0 := by
  simp only [ospPairing, oddRoot]
  have h1c : ∀ i, (if i = a then (-1 : Int) else 0) * (if i = a then -1 else 0) =
      if i = a then 1 else 0 := fun i => by by_cases h : i = a <;> simp [h]
  have h2c : ∀ j, (if j = c then (1 : Int) else 0) * (if j = c then 1 else 0) =
      if j = c then 1 else 0 := fun j => by by_cases h : j = c <;> simp [h]
  rw [sumFin_congr h1c, sumFin_single, sumFin_congr h2c, sumFin_single]
  omega

private theorem ospPairing_add_left {n m : Nat} (u v w : Weight n m) :
    ospPairing n m (wAdd u v) w = ospPairing n m u w + ospPairing n m v w := by
  simp only [ospPairing, wAdd]
  have h1 : sumFin (fun a => (u.1 a + v.1 a) * w.1 a) =
      sumFin (fun a => u.1 a * w.1 a) + sumFin (fun a => v.1 a * w.1 a) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun a => Int.add_mul _ _ _)
  have h2 : sumFin (fun c => (u.2 c + v.2 c) * w.2 c) =
      sumFin (fun c => u.2 c * w.2 c) + sumFin (fun c => v.2 c * w.2 c) := by
    rw [← sumFin_add]
    exact sumFin_congr (fun c => Int.add_mul _ _ _)
  omega

private theorem ospPairing_neg_right {n m : Nat} (u v : Weight n m) :
    ospPairing n m u (wNeg v) = -ospPairing n m u v := by
  simp only [ospPairing, wNeg]
  have h1 : sumFin (fun a => u.1 a * -v.1 a) = -sumFin (fun a => u.1 a * v.1 a) := by
    have hc : ∀ a, u.1 a * -v.1 a = (-1) * (u.1 a * v.1 a) := fun a => by
      rw [Int.mul_neg, Int.neg_mul, Int.one_mul]
    rw [sumFin_congr hc, sumFin_mul_left]
    omega
  have h2 : sumFin (fun c => u.2 c * -v.2 c) = -sumFin (fun c => u.2 c * v.2 c) := by
    have hc : ∀ c, u.2 c * -v.2 c = (-1) * (u.2 c * v.2 c) := fun c => by
      rw [Int.mul_neg, Int.neg_mul, Int.one_mul]
    rw [sumFin_congr hc, sumFin_mul_left]
    omega
  omega

private theorem oddReflect_laws (n m : Nat) (α w : Weight n m)
    (hiso : ospPairing n m α α = 0) :
    ospPairing n m (oddReflect n m α w) α = ospPairing n m w α ∧
    oddReflect n m (wNeg α) (oddReflect n m α w) = w := by
  simp only [oddReflect]
  by_cases h0 : ospPairing n m w α = 0
  · refine ⟨by simp [h0], ?_⟩
    simp [h0, ospPairing_neg_right]
  · simp only [h0, ite_false]
    have hpair : ospPairing n m (wAdd w α) α = ospPairing n m w α := by
      rw [ospPairing_add_left, hiso]
      omega
    have hneg : ospPairing n m (wAdd w α) (wNeg α) ≠ 0 := by
      rw [ospPairing_neg_right, hpair]
      omega
    refine ⟨hpair, ?_⟩
    simp only [hneg, ite_false]
    apply Prod.ext <;> funext i <;> simp only [wAdd, wNeg] <;> omega

private theorem b1m_oddReflect_law (m : Nat) (c : Fin m) (w : Weight 1 m) :
    let z0 : Fin 1 := ⟨0, by decide⟩
    let α := oddRoot 1 m z0 c
    ospPairing 1 m w α = -(w.1 z0 + w.2 c) ∧
    (oddReflect 1 m α w).1 z0 + (oddReflect 1 m α w).2 c = w.1 z0 + w.2 c ∧
    (w.1 z0 + w.2 c = 0 ↔ oddReflect 1 m α w = w) := by
  dsimp only
  have hpair : ospPairing 1 m w (oddRoot 1 m ⟨0, by decide⟩ c) =
      -(w.1 ⟨0, by decide⟩ + w.2 c) := by
    simp only [ospPairing, oddRoot, sumFin]
    have h2c : ∀ j, w.2 j * (if j = c then (1 : Int) else 0) =
        if j = c then w.2 c else 0 := fun j => by
      by_cases hj : j = c
      · subst hj; simp
      · simp [hj]
    rw [sumFin_congr h2c, sumFin_single]
    have h0eq : ((0 : Fin 1) = ⟨0, by decide⟩) := rfl
    simp only [h0eq, ite_true]
    omega
  refine ⟨hpair, ?_, ?_⟩
  · simp only [oddReflect, hpair]
    by_cases hsum : -(w.1 ⟨0, by decide⟩ + w.2 c) = 0
    · simp only [hsum, ite_true]
    · simp only [hsum, ite_false, wAdd, oddRoot, ite_true]
      omega
  · simp only [oddReflect, hpair]
    constructor
    · intro h0
      have hn : -(w.1 ⟨0, by decide⟩ + w.2 c) = 0 := by omega
      simp only [hn, ite_true]
    · intro heq
      by_cases hsum : -(w.1 ⟨0, by decide⟩ + w.2 c) = 0
      · omega
      · simp only [hsum, ite_false] at heq
        have h1 := congrFun (congrArg Prod.fst heq) ⟨0, by decide⟩
        simp only [wAdd, oddRoot, ite_true] at h1
        omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_12479.main :=
  ⟨superBracket_axioms, isOsp_closed, ospCartan_laws,
    oddRoot_isotropic, oddReflect_laws, b1m_oddReflect_law⟩
