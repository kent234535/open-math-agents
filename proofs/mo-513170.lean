import OMAStatements.S_mo_513170

namespace OMA.S_mo_513170

/-! ### Section 1: Finite Sums, Double-Sum Bijection, Lagrange & First Isomorphism Theorem -/

private def sumFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨_, Nat.lt_succ_self _⟩

private theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega

private theorem sumFin_zero {n : Nat} (f : Fin n → Nat) (h : ∀ i, f i = 0) :
    sumFin f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _), h _]

private theorem sumFin_const (n c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => dsimp [sumFin]; rw [Nat.zero_mul]
  | succ m ih =>
    dsimp [sumFin]
    rw [ih, Nat.add_mul, Nat.one_mul]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => dsimp [sumFin]; rw [Nat.zero_mul]
  | succ m ih =>
    dsimp [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Nat.add_mul]

private theorem sumFin_swap {m n : Nat} (M : Fin m → Fin n → Nat) :
    sumFin (fun i => sumFin (fun j => M i j)) = sumFin (fun j => sumFin (fun i => M i j)) := by
  induction m with
  | zero =>
    dsimp [sumFin]
    symm
    exact sumFin_zero _ (fun _ => rfl)
  | succ r ih =>
    dsimp [sumFin]
    rw [ih (fun i j => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumFin_add]

private theorem sumFin_single {n : Nat} (a : Fin n) (c : Nat) :
    sumFin (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    dsimp [sumFin]
    by_cases ham : a.val = m
    · have haeq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = a := Fin.ext ham.symm
      have h0 : sumFin (fun i : Fin m => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) = 0 := by
        apply sumFin_zero; intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
          fun h => Nat.ne_of_lt i.isLt ((congrArg Fin.val h).trans ham)
        rw [if_neg hne]
      rw [h0, Nat.zero_add, if_pos haeq]
    · have halt : a.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ham
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a :=
        fun h => ham (congrArg Fin.val h).symm
      have hsub : sumFin (fun i : Fin m => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = a then c else 0) =
                  sumFin (fun i : Fin m => if i = ⟨a.val, halt⟩ then c else 0) := by
        apply sumFin_congr; intro i
        by_cases hia : i = ⟨a.val, halt⟩
        · subst hia
          have heq : (⟨a.val, Nat.lt_succ_of_lt halt⟩ : Fin (m + 1)) = a := Fin.ext rfl
          rw [if_pos heq, if_pos rfl]
        · have hne' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hia (Fin.ext (show i.val = a.val from congrArg Fin.val h))
          rw [if_neg hne', if_neg hia]
      rw [hsub, ih ⟨a.val, halt⟩, if_neg hne, Nat.add_zero]

private theorem countFin_eq_sumFin {n : Nat} (P : Fin n → Bool) :
    countFin P = sumFin (fun i => if P i = true then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [countFin, sumFin]
    rw [ih (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem countFin_exists_of_pos {n : Nat} {P : Fin n → Bool} (hpos : 0 < countFin P) :
    ∃ i : Fin n, P i = true := by
  induction n with
  | zero => dsimp [countFin] at hpos; omega
  | succ m ih =>
    dsimp [countFin] at hpos
    by_cases hm : P ⟨m, Nat.lt_succ_self m⟩ = true
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hm⟩
    · have hlt : 0 < countFin (fun i : Fin m => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        rw [if_neg hm] at hpos; omega
      rcases ih hlt with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

private theorem countFin_bij {m n : Nat} (P : Fin m → Bool) (Q : Fin n → Bool)
    (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hfg : ∀ i, P i = true → Q (f i) = true ∧ g (f i) = i)
    (hgf : ∀ j, Q j = true → P (g j) = true ∧ f (g j) = j) :
    countFin P = countFin Q := by
  let M : Fin m → Fin n → Nat := fun i j => if P i = true ∧ f i = j then 1 else 0
  have hrow : sumFin (fun i => sumFin (fun j => M i j)) = countFin P := by
    rw [countFin_eq_sumFin]
    apply sumFin_congr; intro i
    by_cases hi : P i = true
    · rw [if_pos hi]
      have hm : sumFin (fun j => M i j) = sumFin (fun j => if j = f i then 1 else 0) := by
        apply sumFin_congr; intro j
        dsimp [M]
        by_cases hj : j = f i
        · subst hj; rw [if_pos ⟨hi, rfl⟩, if_pos rfl]
        · rw [if_neg (fun h => hj h.2.symm), if_neg hj]
      rw [hm, sumFin_single]
    · rw [if_neg hi]
      apply sumFin_zero; intro j
      dsimp [M]
      rw [if_neg (fun h => hi h.1)]
  have hcol : sumFin (fun j => sumFin (fun i => M i j)) = countFin Q := by
    rw [countFin_eq_sumFin]
    apply sumFin_congr; intro j
    by_cases hj : Q j = true
    · rw [if_pos hj]
      have ⟨hpg, hfgj⟩ := hgf j hj
      have hm : sumFin (fun i => M i j) = sumFin (fun i => if i = g j then 1 else 0) := by
        apply sumFin_congr; intro i
        dsimp [M]
        by_cases hi : i = g j
        · subst hi; rw [if_pos ⟨hpg, hfgj⟩, if_pos rfl]
        · rw [if_neg (fun h => hi (by have := (hfg i h.1).2; rw [h.2] at this; exact this.symm)),
              if_neg hi]
      rw [hm, sumFin_single]
    · rw [if_neg hj]
      apply sumFin_zero; intro i
      dsimp [M]
      rw [if_neg (fun h => hj (by rw [← h.2]; exact (hfg i h.1).1))]
  rw [← hrow, ← hcol]
  exact sumFin_swap M

/-! ### Group Basics on `FinGroup` -/

private theorem finGroup_mul_right_inv {n : Nat} (G : FinGroup n) (x : Fin n) :
    G.mul x (G.inv x) = G.one := by
  have h1 : G.mul (G.inv (G.inv x)) (G.mul (G.inv x) x) = G.mul (G.inv (G.inv x)) G.one :=
    congrArg (G.mul (G.inv (G.inv x))) (G.mul_left_inv x)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  have h2 := G.mul_left_inv (G.inv x)
  rwa [← h1] at h2

private theorem finGroup_mul_left_cancel {n : Nat} (G : FinGroup n) {a x y : Fin n}
    (h : G.mul a x = G.mul a y) : x = y := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem finHom_map_one {m n : Nat} {G : FinGroup m} {H : FinGroup n}
    (φ : FinHom G H) : φ.toFun G.one = H.one := by
  have h := φ.map_mul G.one G.one
  rw [G.one_mul] at h
  have h2 : H.mul (φ.toFun G.one) H.one = H.mul (φ.toFun G.one) (φ.toFun G.one) := by
    rw [H.mul_one]; exact h
  exact (finGroup_mul_left_cancel H h2).symm

private theorem finHom_map_inv {m n : Nat} {G : FinGroup m} {H : FinGroup n}
    (φ : FinHom G H) (x : Fin m) : φ.toFun (G.inv x) = H.inv (φ.toFun x) := by
  have h : H.mul (φ.toFun x) (φ.toFun (G.inv x)) = H.mul (φ.toFun x) (H.inv (φ.toFun x)) := by
    rw [← φ.map_mul, finGroup_mul_right_inv, finHom_map_one, finGroup_mul_right_inv]
  exact finGroup_mul_left_cancel H h

private theorem fiber_card_eq_kerCard {m n : Nat} {G : FinGroup m} {H : FinGroup n}
    (φ : FinHom G H) (x₀ : Fin m) :
    countFin (fun x => decide (φ.toFun x = φ.toFun x₀)) = kerCard φ := by
  dsimp [kerCard]
  apply countFin_bij _ _ (fun x => G.mul (G.inv x₀) x) (fun k => G.mul x₀ k)
  · intro x hx
    have heq : φ.toFun x = φ.toFun x₀ := of_decide_eq_true hx
    refine ⟨?_, ?_⟩
    · apply decide_eq_true
      rw [φ.map_mul, finHom_map_inv, heq, H.mul_left_inv]
    · rw [← G.mul_assoc, finGroup_mul_right_inv, G.one_mul]
  · intro k hk
    have heq : φ.toFun k = H.one := of_decide_eq_true hk
    refine ⟨?_, ?_⟩
    · apply decide_eq_true
      rw [φ.map_mul, heq, H.mul_one]
    · rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

private theorem first_iso_card {m n : Nat} {G : FinGroup m} {H : FinGroup n}
    (φ : FinHom G H) : imCard φ * kerCard φ = m := by
  let M : Fin m → Fin n → Nat := fun x y => if φ.toFun x = y then 1 else 0
  have hrow : sumFin (fun x => sumFin (fun y => M x y)) = m := by
    have h1 : sumFin (fun x => sumFin (fun y => M x y)) = sumFin (fun _ : Fin m => 1) := by
      apply sumFin_congr; intro x
      have h2 : sumFin (fun y => M x y) = sumFin (fun y => if y = φ.toFun x then 1 else 0) := by
        apply sumFin_congr; intro y
        dsimp [M]
        by_cases hy : y = φ.toFun x
        · subst hy; rw [if_pos rfl]
        · rw [if_neg (Ne.symm hy), if_neg hy]
      rw [h2, sumFin_single]
    rw [h1, sumFin_const, Nat.mul_one]
  have hcol : sumFin (fun y => sumFin (fun x => M x y)) = imCard φ * kerCard φ := by
    dsimp [imCard]
    rw [countFin_eq_sumFin, ← sumFin_mul_right]
    apply sumFin_congr; intro y
    by_cases hy : ∃ x : Fin m, φ.toFun x = y
    · rcases hy with ⟨x₀, rfl⟩
      have hd : @decide (∃ x : Fin m, φ.toFun x = φ.toFun x₀) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨x₀, rfl⟩
      rw [if_pos hd, Nat.one_mul]
      have hfib := fiber_card_eq_kerCard φ x₀
      rw [countFin_eq_sumFin] at hfib
      rw [← hfib]
      apply sumFin_congr; intro x
      dsimp [M]
      by_cases hx : φ.toFun x = φ.toFun x₀
      · rw [if_pos hx, if_pos (decide_eq_true hx)]
      · rw [if_neg hx, if_neg (by rw [decide_eq_false hx]; decide)]
    · have hd : @decide (∃ x : Fin m, φ.toFun x = y) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hy
      rw [if_neg (by rw [hd]; decide), Nat.zero_mul]
      apply sumFin_zero; intro x
      dsimp [M]
      rw [if_neg (fun h => hy ⟨x, h⟩)]
  calc imCard φ * kerCard φ
      = sumFin (fun y => sumFin (fun x => M x y)) := hcol.symm
    _ = sumFin (fun x => sumFin (fun y => M x y)) := (sumFin_swap M).symm
    _ = m := hrow

/-- Lagrange's theorem for any subgroup predicate `K : Fin n → Bool` of `G : FinGroup n`. -/
private theorem lagrange_subgroup {n : Nat} (G : FinGroup n) (K : Fin n → Bool)
    (h1 : K G.one = true)
    (hmul : ∀ x y, K x = true → K y = true → K (G.mul x y) = true)
    (hinv : ∀ x, K x = true → K (G.inv x) = true) :
    countFin K ∣ n := by
  have hKpos : 0 < countFin K := by
    have h0 : 0 < sumFin (fun x => if K x = true then 1 else 0) := by
      have hle : sumFin (fun x => if x = G.one then 1 else 0) ≤
                 sumFin (fun x => if K x = true then 1 else 0) := by
        have hstep : ∀ {r : Nat} (f g : Fin r → Nat), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g := by
          intro r f g hle
          induction r with
          | zero => exact Nat.le_refl 0
          | succ s ih =>
            dsimp [sumFin]
            exact Nat.add_le_add (ih _ _ (fun i => hle _)) (hle _)
        apply hstep; intro x
        by_cases hx : x = G.one
        · subst hx; rw [if_pos rfl, if_pos h1]; exact Nat.le_refl 1
        · rw [if_neg hx]; omega
      rw [sumFin_single] at hle
      omega
    rwa [countFin_eq_sumFin]
  have hcoset : ∀ h₀ : Fin n, countFin (fun x => K (G.mul (G.inv h₀) x)) = countFin K := by
    intro h₀
    apply countFin_bij _ _ (fun x => G.mul (G.inv h₀) x) (fun k => G.mul h₀ k)
    · intro x hx
      exact ⟨hx, by rw [← G.mul_assoc, finGroup_mul_right_inv, G.one_mul]⟩
    · intro k hk
      exact ⟨by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]; exact hk,
             by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]⟩
  have hgen : ∀ (c : Nat) (rem : Fin n → Bool),
      countFin rem = c →
      (∀ x y, K y = true → rem (G.mul x y) = rem x) →
      countFin K ∣ c := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro rem hcard hclosed
      by_cases hc0 : c = 0
      · subst hc0; exact ⟨0, rfl⟩
      · have hpos : 0 < countFin rem := by omega
        rcases countFin_exists_of_pos hpos with ⟨h₀, hh₀⟩
        let C : Fin n → Bool := fun x => K (G.mul (G.inv h₀) x)
        let rem' : Fin n → Bool := fun x => rem x && !C x
        have hsub : ∀ x, C x = true → rem x = true := by
          intro x hCx
          have h := hclosed h₀ (G.mul (G.inv h₀) x) hCx
          rw [← G.mul_assoc, finGroup_mul_right_inv, G.one_mul] at h
          rw [h, hh₀]
        have hclosed' : ∀ x y, K y = true → rem' (G.mul x y) = rem' x := by
          intro x y hKy
          dsimp [rem', C]
          rw [hclosed x y hKy]
          have hCeq : K (G.mul (G.inv h₀) (G.mul x y)) = K (G.mul (G.inv h₀) x) := by
            rw [← G.mul_assoc]
            cases hKx : K (G.mul (G.inv h₀) x)
            · cases hKxy : K (G.mul (G.mul (G.inv h₀) x) y)
              · rfl
              · have := hmul _ _ hKxy (hinv y hKy)
                rw [G.mul_assoc, finGroup_mul_right_inv, G.mul_one] at this
                rw [this] at hKx; cases hKx
            · exact hmul _ _ hKx hKy
          rw [hCeq]
        have hsum : countFin rem = countFin rem' + countFin C := by
          rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
          apply sumFin_congr; intro x
          dsimp [rem']
          have hbool : ∀ (a b : Bool), (b = true → a = true) →
              (if a = true then 1 else 0) =
                (if (a && !b) = true then 1 else 0) + (if b = true then 1 else 0) := by
            intro a b h; cases a <;> cases b
            · rfl
            · cases h rfl
            · rfl
            · rfl
          exact hbool (rem x) (C x) (hsub x)
        have hCcard : countFin C = countFin K := hcoset h₀
        rw [hCcard, hcard] at hsum
        have hlt : countFin rem' < c := by omega
        rcases ih (countFin rem') hlt rem' rfl hclosed' with ⟨q, hq⟩
        exact ⟨q + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
  have htrue : countFin (fun _ : Fin n => true) = n := by
    rw [countFin_eq_sumFin]
    have h := sumFin_const n 1
    rw [Nat.mul_one] at h
    exact h
  exact hgen n (fun _ => true) htrue (fun _ _ _ => rfl)

private theorem imCard_dvd_target {m n : Nat} {G : FinGroup m} {H : FinGroup n}
    (φ : FinHom G H) : imCard φ ∣ n := by
  dsimp [imCard]
  let K : Fin n → Bool := fun y => @decide (∃ x : Fin m, φ.toFun x = y) (Classical.propDecidable _)
  apply lagrange_subgroup H K
  · exact @decide_eq_true _ (Classical.propDecidable _) ⟨G.one, finHom_map_one φ⟩
  · intro x y hx hy
    rcases @of_decide_eq_true _ (Classical.propDecidable _) hx with ⟨a, rfl⟩
    rcases @of_decide_eq_true _ (Classical.propDecidable _) hy with ⟨b, rfl⟩
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨G.mul a b, φ.map_mul a b⟩
  · intro x hx
    rcases @of_decide_eq_true _ (Classical.propDecidable _) hx with ⟨a, rfl⟩
    exact @decide_eq_true _ (Classical.propDecidable _) ⟨G.inv a, finHom_map_inv φ a⟩

private theorem part1_ray_class_index :
    ∀ {wK rOrd clOrd phiF : Nat} (S : RayClassSetup wK rOrd clOrd phiF),
      (∀ {aOrd : Nat} {A : FinGroup aOrd} (χ : FinHom S.Cl A),
        IsAdmissibleTwist S χ ↔
          ∀ y : Fin clOrd, (∃ a : Fin phiF, (iotaMap S).toFun a = y) → χ.toFun y = A.one) ∧
      imCard (iotaMap S) * kerCard (iotaMap S) = phiF ∧
      kerCard (iotaMap S) ∣ wK ∧
      phiF ≤ wK * imCard (iotaMap S) ∧
      imCard (iotaMap S) ≤ phiF ∧
      imCard (iotaMap S) ∣ clOrd ∧
      (clOrd / imCard (iotaMap S)) * phiF = clOrd * kerCard (iotaMap S) := by
  intro wK rOrd clOrd phiF S
  have hchar : ∀ {aOrd : Nat} {A : FinGroup aOrd} (χ : FinHom S.Cl A),
      IsAdmissibleTwist S χ ↔
        ∀ y : Fin clOrd, (∃ a : Fin phiF, (iotaMap S).toFun a = y) → χ.toFun y = A.one := by
    intro aOrd A χ
    constructor
    · rintro h y ⟨a, rfl⟩; exact h a
    · intro h a; exact h ((iotaMap S).toFun a) ⟨a, rfl⟩
  have hiso : imCard (iotaMap S) * kerCard (iotaMap S) = phiF := first_iso_card (iotaMap S)
  have hker_dvd : kerCard (iotaMap S) ∣ wK := by
    let KU : Fin wK → Bool :=
      fun u => @decide (∃ a : Fin phiF, S.j.toFun a = S.uMap.toFun u) (Classical.propDecidable _)
    have hKU_dvd : countFin KU ∣ wK := by
      apply lagrange_subgroup S.U KU
      · exact @decide_eq_true _ (Classical.propDecidable _)
          ⟨S.Z.one, by rw [finHom_map_one, finHom_map_one]⟩
      · intro x y hx hy
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hx with ⟨a, ha⟩
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hy with ⟨b, hb⟩
        exact @decide_eq_true _ (Classical.propDecidable _)
          ⟨S.Z.mul a b, by rw [S.j.map_mul, S.uMap.map_mul, ha, hb]⟩
      · intro x hx
        rcases @of_decide_eq_true _ (Classical.propDecidable _) hx with ⟨a, ha⟩
        exact @decide_eq_true _ (Classical.propDecidable _)
          ⟨S.Z.inv a, by rw [finHom_map_inv, finHom_map_inv, ha]⟩
    let M : Fin wK → Fin phiF → Nat := fun u a => if S.uMap.toFun u = S.j.toFun a then 1 else 0
    have hrow : sumFin (fun u => sumFin (fun a => M u a)) = countFin KU := by
      rw [countFin_eq_sumFin]
      apply sumFin_congr; intro u
      by_cases hu : ∃ a : Fin phiF, S.j.toFun a = S.uMap.toFun u
      · rcases hu with ⟨a₀, ha₀⟩
        have hku : KU u = true := @decide_eq_true _ (Classical.propDecidable _) ⟨a₀, ha₀⟩
        rw [if_pos hku]
        have hm : sumFin (fun a => M u a) = sumFin (fun a => if a = a₀ then 1 else 0) := by
          apply sumFin_congr; intro a
          dsimp [M]
          by_cases ha : a = a₀
          · subst ha; rw [if_pos ha₀.symm, if_pos rfl]
          · rw [if_neg (fun h => ha (S.j_inj a a₀ (h.symm.trans ha₀.symm))), if_neg ha]
        rw [hm, sumFin_single]
      · have hku : KU u = false := @decide_eq_false _ (Classical.propDecidable _) hu
        rw [if_neg (by rw [hku]; decide)]
        apply sumFin_zero; intro a
        dsimp [M]
        rw [if_neg (fun h => hu ⟨a, h.symm⟩)]
    have hcol : sumFin (fun a => sumFin (fun u => M u a)) = kerCard (iotaMap S) * kerCard S.uMap := by
      dsimp [kerCard]
      rw [countFin_eq_sumFin, ← sumFin_mul_right]
      apply sumFin_congr; intro a
      by_cases ha : (iotaMap S).toFun a = S.Cl.one
      · rw [if_pos (decide_eq_true ha), Nat.one_mul]
        have hpi : S.pi.toFun (S.j.toFun a) = S.Cl.one := ha
        rcases (S.exact_pi (S.j.toFun a)).mp hpi with ⟨u₀, hu₀⟩
        have hfib := fiber_card_eq_kerCard S.uMap u₀
        dsimp [kerCard] at hfib
        rw [countFin_eq_sumFin] at hfib
        rw [← hfib]
        apply sumFin_congr; intro u
        dsimp [M]
        rw [hu₀]
        by_cases hu : S.uMap.toFun u = S.j.toFun a
        · rw [if_pos hu, if_pos (decide_eq_true hu)]
        · rw [if_neg hu, if_neg (by rw [decide_eq_false hu]; decide)]
      · rw [if_neg (by rw [decide_eq_false ha]; decide), Nat.zero_mul]
        apply sumFin_zero; intro u
        dsimp [M]
        rw [if_neg (fun h => ha ((S.exact_pi (S.j.toFun a)).mpr ⟨u, h⟩))]
    have hprod : kerCard (iotaMap S) * kerCard S.uMap = countFin KU := by
      rw [← hcol, ← hrow]
      exact (sumFin_swap M).symm
    rcases hKU_dvd with ⟨t, ht⟩
    refine ⟨kerCard S.uMap * t, ?_⟩
    calc wK = countFin KU * t := ht
      _ = (kerCard (iotaMap S) * kerCard S.uMap) * t := congrArg (· * t) hprod.symm
      _ = kerCard (iotaMap S) * (kerCard S.uMap * t) := Nat.mul_assoc _ _ _
  have hker_pos : 1 ≤ kerCard (iotaMap S) := by
    have h0 : 0 < countFin (fun x : Fin phiF => decide ((iotaMap S).toFun x = S.Cl.one)) := by
      rw [countFin_eq_sumFin]
      have hle : sumFin (fun x : Fin phiF => if x = S.Z.one then 1 else 0) ≤
                 sumFin (fun x : Fin phiF => if decide ((iotaMap S).toFun x = S.Cl.one) = true then 1 else 0) := by
        have hstep : ∀ {r : Nat} (f g : Fin r → Nat), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g := by
          intro r f g hle
          induction r with
          | zero => exact Nat.le_refl 0
          | succ s ih =>
            dsimp [sumFin]
            exact Nat.add_le_add (ih _ _ (fun i => hle _)) (hle _)
        apply hstep; intro x
        by_cases hx : x = S.Z.one
        · subst hx
          rw [if_pos rfl, if_pos (decide_eq_true (finHom_map_one (iotaMap S)))]; exact Nat.le_refl 1
        · rw [if_neg hx]; omega
      rw [sumFin_single] at hle
      omega
    exact h0
  have hker_le_wK : kerCard (iotaMap S) ≤ wK := by
    rcases hker_dvd with ⟨t, ht⟩
    have hwK_pos : 0 < wK := Nat.lt_of_le_of_lt (Nat.zero_le _) S.U.one.isLt
    have ht_pos : 1 ≤ t := by
      cases t with
      | zero => rw [Nat.mul_zero] at ht; omega
      | succ _ => omega
    have hle := Nat.mul_le_mul_left (kerCard (iotaMap S)) ht_pos
    rw [Nat.mul_one] at hle
    omega
  have hphi_le : phiF ≤ wK * imCard (iotaMap S) :=
    calc phiF = imCard (iotaMap S) * kerCard (iotaMap S) := hiso.symm
      _ = kerCard (iotaMap S) * imCard (iotaMap S) := Nat.mul_comm _ _
      _ ≤ wK * imCard (iotaMap S) := Nat.mul_le_mul_right _ hker_le_wK
  have him_le : imCard (iotaMap S) ≤ phiF :=
    calc imCard (iotaMap S) = imCard (iotaMap S) * 1 := (Nat.mul_one _).symm
      _ ≤ imCard (iotaMap S) * kerCard (iotaMap S) := Nat.mul_le_mul_left _ hker_pos
      _ = phiF := hiso
  have him_dvd : imCard (iotaMap S) ∣ clOrd := imCard_dvd_target (iotaMap S)
  have hquot : (clOrd / imCard (iotaMap S)) * phiF = clOrd * kerCard (iotaMap S) := by
    rcases him_dvd with ⟨q, hq⟩
    have him_pos : 0 < imCard (iotaMap S) := by
      cases him : imCard (iotaMap S) with
      | zero =>
        rw [him, Nat.zero_mul] at hq
        have hcl : 0 < clOrd := Nat.lt_of_le_of_lt (Nat.zero_le _) S.Cl.one.isLt
        omega
      | succ _ => omega
    have hdiv : clOrd / imCard (iotaMap S) = q :=
      calc clOrd / imCard (iotaMap S) = (imCard (iotaMap S) * q) / imCard (iotaMap S) :=
            congrArg (· / imCard (iotaMap S)) hq
        _ = q := Nat.mul_div_cancel_left q him_pos
    calc (clOrd / imCard (iotaMap S)) * phiF
        = q * phiF := congrArg (· * phiF) hdiv
      _ = q * (imCard (iotaMap S) * kerCard (iotaMap S)) := congrArg (q * ·) hiso.symm
      _ = (imCard (iotaMap S) * q) * kerCard (iotaMap S) := by
            rw [← Nat.mul_assoc, Nat.mul_comm q (imCard (iotaMap S))]
      _ = clOrd * kerCard (iotaMap S) := congrArg (· * kerCard (iotaMap S)) hq.symm
  exact ⟨hchar, hiso, hker_dvd, hphi_le, him_le, him_dvd, hquot⟩

/-! ### Section 2: Bézout, Euler Totient Multiplicativity, Prime Powers & Universal Lower Bound -/

private theorem bezout_nat (a b : Nat) :
    ∃ u v : Int, (a : Int) * u + (b : Int) * v = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      rw [Nat.gcd_zero_right, Int.mul_one, Int.mul_zero, Int.add_zero]
    · have hb_pos : 0 < b := by omega
      have hlt : a % b < b := Nat.mod_lt a hb_pos
      rcases ih (a % b) hlt b with ⟨u, v, huv⟩
      have hgcd : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd] at huv
      refine ⟨v, u - ((a / b : Nat) : Int) * v, ?_⟩
      have hdiv : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
      rw [Int.mul_sub, ← Int.mul_assoc (b : Int) ((a / b : Nat) : Int) v]
      have h1 : (a : Int) * v - (b : Int) * ((a / b : Nat) : Int) * v = ((a % b : Nat) : Int) * v := by
        rw [← Int.sub_mul]
        have : (a : Int) - (b : Int) * ((a / b : Nat) : Int) = ((a % b : Nat) : Int) := by omega
        rw [this]
      omega

private theorem euclid_prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd := Nat.gcd_dvd_left p a
      rcases hp.2 (Nat.gcd p a) hd with h1 | hp'
      · exact h1
      · exfalso; apply hpa; rw [← hp']; exact Nat.gcd_dvd_right p a
    rcases bezout_nat p a with ⟨u, v, huv⟩
    rw [hcop] at huv
    rcases hdvd with ⟨k, hk⟩
    have hbi : (b : Int) = (p : Int) * (u * (b : Int) + v * (k : Int)) := by
      have h2 : (a : Int) * (v * (b : Int)) = (p : Int) * (v * (k : Int)) := by
        have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
        rw [Int.mul_left_comm (a : Int) v (b : Int), hab, Int.mul_left_comm v (p : Int) (k : Int)]
      calc (b : Int)
          = ((p : Int) * u + (a : Int) * v) * (b : Int) := by rw [huv]; exact (Int.one_mul _).symm
        _ = (p : Int) * (u * (b : Int)) + (a : Int) * (v * (b : Int)) := by
              rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
        _ = (p : Int) * (u * (b : Int)) + (p : Int) * (v * (k : Int)) := by rw [h2]
        _ = (p : Int) * (u * (b : Int) + v * (k : Int)) := by rw [← Int.mul_add]
    exact Int.ofNat_dvd.mp ⟨_, hbi⟩

private theorem gcd_mul_eq_one_iff {x a b : Nat} :
    Nat.gcd x (a * b) = 1 ↔ Nat.gcd x a = 1 ∧ Nat.gcd x b = 1 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_one_of_dvd_one
      rw [← h]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left x a) (Nat.dvd_trans (Nat.gcd_dvd_right x a) (Nat.dvd_mul_right a b))
    · apply Nat.eq_one_of_dvd_one
      rw [← h]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left x b) (Nat.dvd_trans (Nat.gcd_dvd_right x b) (Nat.dvd_mul_left b a))
  · rintro ⟨ha, hb⟩
    rcases bezout_nat x a with ⟨ua, va, h1⟩
    rcases bezout_nat x b with ⟨ub, vb, h2⟩
    rw [ha] at h1; rw [hb] at h2
    have hmul : (1 : Int) = ((x : Int) * ua + (a : Int) * va) * ((x : Int) * ub + (b : Int) * vb) := by
      rw [h1, h2]; rfl
    let d := Nat.gcd x (a * b)
    have hdx : (d : Int) ∣ (x : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left x (a * b))
    have hdab : (d : Int) ∣ (a : Int) * (b : Int) := by
      rw [← Int.natCast_mul]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right x (a * b))
    rcases hdx with ⟨qx, hqx⟩
    rcases hdab with ⟨qab, hqab⟩
    have hd1 : (d : Int) ∣ (1 : Int) := by
      refine ⟨qx * ua * ((x : Int) * ub + (b : Int) * vb) +
              (a : Int) * va * (qx * ub) +
              qab * (va * vb), ?_⟩
      rw [hmul, Int.add_mul, Int.mul_add ((a : Int) * va)]
      have t1 : (x : Int) * ua * ((x : Int) * ub + (b : Int) * vb) =
          (d : Int) * (qx * ua * ((x : Int) * ub + (b : Int) * vb)) := by
        rw [hqx, Int.mul_assoc (d : Int) qx ua, Int.mul_assoc (d : Int) (qx * ua)]
      have t2 : (a : Int) * va * ((x : Int) * ub) = (d : Int) * ((a : Int) * va * (qx * ub)) := by
        rw [hqx, Int.mul_assoc (d : Int) qx, Int.mul_left_comm ((a : Int) * va) (d : Int)]
      have t3 : (a : Int) * va * ((b : Int) * vb) = (d : Int) * (qab * (va * vb)) := by
        have hswap : (a : Int) * va * ((b : Int) * vb) = ((a : Int) * (b : Int)) * (va * vb) := by
          rw [Int.mul_assoc, Int.mul_left_comm va (b : Int), ← Int.mul_assoc]
        rw [hswap, hqab, Int.mul_assoc]
      rw [t1, t2, t3, ← Int.mul_add, ← Int.mul_add, Int.add_assoc]
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)

private theorem gcd_mod_eq {x m : Nat} : Nat.gcd (x % m) m = Nat.gcd x m := by
  rw [← Nat.gcd_rec, Nat.gcd_comm]

private theorem totient_mul_coprime {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.gcd a b = 1) :
    totient (a * b) = totient a * totient b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  rcases bezout_nat a b with ⟨u, v, hbez⟩
  rw [hcop] at hbez
  let f : Fin (a * b) → Fin (a * b) := fun x =>
    ⟨(x.val % a) * b + (x.val % b), by
      have h1 : x.val % a < a := Nat.mod_lt _ ha
      have h2 : x.val % b < b := Nat.mod_lt _ hb
      have h3 : (x.val % a + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega⟩
  let g : Fin (a * b) → Fin (a * b) := fun y =>
    let r : Nat := y.val / b
    let s : Nat := y.val % b
    let z : Int := ((r : Int) * ((b : Int) * v) + (s : Int) * ((a : Int) * u)) % ((a * b : Nat) : Int)
    ⟨z.toNat, by
      have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
      have hzlt : z < ((a * b : Nat) : Int) := Int.emod_lt_of_pos _ (by omega)
      omega⟩
  let P : Fin (a * b) → Bool := fun x => decide (Nat.gcd x.val (a * b) = 1)
  let Q : Fin (a * b) → Bool := fun y =>
    decide (Nat.gcd (y.val / b) a = 1) && decide (Nat.gcd (y.val % b) b = 1)
  have hbij : countFin P = countFin Q := by
    apply countFin_bij P Q f g
    · intro x hx
      have hgcd : Nat.gcd x.val (a * b) = 1 := of_decide_eq_true hx
      rcases gcd_mul_eq_one_iff.mp hgcd with ⟨hxa, hxb⟩
      have hdiv : (f x).val / b = x.val % a := by
        dsimp [f]
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (Nat.mod_lt _ hb), Nat.add_zero]
      have hmod : (f x).val % b = x.val % b := by
        dsimp [f]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hb)]
      refine ⟨?_, ?_⟩
      · dsimp [Q]
        have h1 : decide (Nat.gcd ((f x).val / b) a = 1) = true :=
          decide_eq_true (by rw [hdiv, gcd_mod_eq]; exact hxa)
        have h2 : decide (Nat.gcd ((f x).val % b) b = 1) = true :=
          decide_eq_true (by rw [hmod, gcd_mod_eq]; exact hxb)
        rw [h1, h2]; rfl
      · apply Fin.ext
        change (((((f x).val / b : Nat) : Int) * ((b : Int) * v) +
            (((f x).val % b : Nat) : Int) * ((a : Int) * u)) % ((a * b : Nat) : Int)).toNat = x.val
        rw [hdiv, hmod]
        have hdiff_a : (a : Int) ∣ (((x.val % a : Nat) : Int) * ((b : Int) * v) +
            ((x.val % b : Nat) : Int) * ((a : Int) * u) - (x.val : Int)) := by
          have hbv : (b : Int) * v = 1 - (a : Int) * u := by omega
          rw [hbv]
          have hxm : (a : Int) ∣ ((x.val % a : Nat) : Int) - (x.val : Int) := by
            refine ⟨-((x.val / a : Nat) : Int), ?_⟩
            have hi : (a : Int) * ((x.val / a : Nat) : Int) + ((x.val % a : Nat) : Int) = (x.val : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
            rw [Int.mul_neg]; omega
          rcases hxm with ⟨qa, hqa⟩
          refine ⟨qa - ((x.val % a : Nat) : Int) * u + ((x.val % b : Nat) : Int) * u, ?_⟩
          rw [Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_sub,
              Int.mul_left_comm (a : Int) ((x.val % a : Nat) : Int) u,
              Int.mul_left_comm (a : Int) ((x.val % b : Nat) : Int) u]
          omega
        have hdiff_b : (b : Int) ∣ (((x.val % a : Nat) : Int) * ((b : Int) * v) +
            ((x.val % b : Nat) : Int) * ((a : Int) * u) - (x.val : Int)) := by
          have hau : (a : Int) * u = 1 - (b : Int) * v := by omega
          rw [hau]
          have hxm : (b : Int) ∣ ((x.val % b : Nat) : Int) - (x.val : Int) := by
            refine ⟨-((x.val / b : Nat) : Int), ?_⟩
            have hi : (b : Int) * ((x.val / b : Nat) : Int) + ((x.val % b : Nat) : Int) = (x.val : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add, Nat.div_add_mod]
            rw [Int.mul_neg]; omega
          rcases hxm with ⟨qb, hqb⟩
          refine ⟨qb + ((x.val % a : Nat) : Int) * v - ((x.val % b : Nat) : Int) * v, ?_⟩
          rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_add,
              Int.mul_left_comm (b : Int) ((x.val % a : Nat) : Int) v,
              Int.mul_left_comm (b : Int) ((x.val % b : Nat) : Int) v]
          omega
        let D := ((x.val % a : Nat) : Int) * ((b : Int) * v) +
                 ((x.val % b : Nat) : Int) * ((a : Int) * u) - (x.val : Int)
        have hdiff_ab : ((a * b : Nat) : Int) ∣ D := by
          rcases hdiff_a with ⟨ka, hka⟩
          rcases hdiff_b with ⟨kb, hkb⟩
          refine ⟨kb * u + ka * v, ?_⟩
          have hka' : D = (a : Int) * ka := hka
          have hkb' : D = (b : Int) * kb := hkb
          have h1 : D = D * ((a : Int) * u + (b : Int) * v) := by rw [hbez]; exact (Int.mul_one D).symm
          have t1 : D * ((a : Int) * u) = ((a * b : Nat) : Int) * (kb * u) := by
            rw [hkb', Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm kb (a : Int) u, ← Int.mul_assoc,
                Int.mul_comm (b : Int) (a : Int), Int.mul_assoc]
          have t2 : D * ((b : Int) * v) = ((a * b : Nat) : Int) * (ka * v) := by
            rw [hka', Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm ka (b : Int) v, ← Int.mul_assoc,
                Int.mul_assoc]
          calc D = D * ((a : Int) * u + (b : Int) * v) := h1
            _ = D * ((a : Int) * u) + D * ((b : Int) * v) := Int.mul_add _ _ _
            _ = ((a * b : Nat) : Int) * (kb * u) + ((a * b : Nat) : Int) * (ka * v) := by rw [t1, t2]
            _ = ((a * b : Nat) : Int) * (kb * u + ka * v) := (Int.mul_add _ _ _).symm
        rcases hdiff_ab with ⟨kab, hkab⟩
        have hkab' : ((x.val % a : Nat) : Int) * ((b : Int) * v) +
            ((x.val % b : Nat) : Int) * ((a : Int) * u) - (x.val : Int) = ((a * b : Nat) : Int) * kab := hkab
        have hsum : ((x.val % a : Nat) : Int) * ((b : Int) * v) +
            ((x.val % b : Nat) : Int) * ((a : Int) * u) = (x.val : Int) + ((a * b : Nat) : Int) * kab := by
          omega
        rw [hsum, Int.add_mul_emod_self_left]
        have hxlt : (x.val : Int) < ((a * b : Nat) : Int) := by omega
        rw [Int.emod_eq_of_lt (by omega) hxlt]
        omega
    · intro y hy
      dsimp [Q] at hy
      have hr : Nat.gcd (y.val / b) a = 1 := by
        cases h1 : decide (Nat.gcd (y.val / b) a = 1)
        · rw [h1] at hy; cases hy
        · exact of_decide_eq_true h1
      have hs : Nat.gcd (y.val % b) b = 1 := by
        cases h1 : decide (Nat.gcd (y.val / b) a = 1)
        · rw [h1] at hy; cases hy
        · rw [h1] at hy; exact of_decide_eq_true hy
      have hr_lt : y.val / b < a :=
        Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ y.isLt)
      have hs_lt : y.val % b < b := Nat.mod_lt _ hb
      have hga : (g y).val % a = y.val / b := by
        dsimp [g]
        let Z := ((y.val / b : Nat) : Int) * ((b : Int) * v) + ((y.val % b : Nat) : Int) * ((a : Int) * u)
        let z := Z % ((a * b : Nat) : Int)
        have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
        have hza : (a : Int) ∣ (z - ((y.val / b : Nat) : Int)) := by
          have h1 : ((a * b : Nat) : Int) ∣ (Z - z) := by
            refine ⟨Z / ((a * b : Nat) : Int), ?_⟩
            have := Int.mul_ediv_add_emod Z ((a * b : Nat) : Int)
            omega
          have h1a : (a : Int) ∣ (Z - z) := by
            rcases h1 with ⟨k, hk⟩
            refine ⟨(b : Int) * k, ?_⟩
            rw [Int.natCast_mul, Int.mul_assoc] at hk; exact hk
          have h2a : (a : Int) ∣ (Z - ((y.val / b : Nat) : Int)) := by
            refine ⟨((y.val % b : Nat) : Int) * u - ((y.val / b : Nat) : Int) * u, ?_⟩
            change ((y.val / b : Nat) : Int) * ((b : Int) * v) +
                ((y.val % b : Nat) : Int) * ((a : Int) * u) - ((y.val / b : Nat) : Int) =
                (a : Int) * (((y.val % b : Nat) : Int) * u - ((y.val / b : Nat) : Int) * u)
            have hbv : (b : Int) * v = 1 - (a : Int) * u := by omega
            rw [hbv, Int.mul_sub, Int.mul_one, Int.mul_sub,
                Int.mul_left_comm (a : Int) ((y.val % b : Nat) : Int) u,
                Int.mul_left_comm (a : Int) ((y.val / b : Nat) : Int) u]
            omega
          rcases h1a with ⟨k1, hk1⟩
          rcases h2a with ⟨k2, hk2⟩
          exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
        rcases hza with ⟨k, hk⟩
        have hzeq : (z.toNat : Int) = ((y.val / b : Nat) : Int) + (a : Int) * k := by omega
        have hmod : (z.toNat : Int) % (a : Int) = ((y.val / b : Nat) : Int) := by
          rw [hzeq, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr_lt)]
        have hmod_nat : z.toNat % a = y.val / b := by
          have hcast : ((z.toNat % a : Nat) : Int) = ((y.val / b : Nat) : Int) := by
            rw [Int.natCast_emod, hmod]
          exact Int.ofNat.inj hcast
        exact hmod_nat
      have hgb : (g y).val % b = y.val % b := by
        dsimp [g]
        let Z := ((y.val / b : Nat) : Int) * ((b : Int) * v) + ((y.val % b : Nat) : Int) * ((a : Int) * u)
        let z := Z % ((a * b : Nat) : Int)
        have hz0 : 0 ≤ z := Int.emod_nonneg _ (by omega)
        have hzb : (b : Int) ∣ (z - ((y.val % b : Nat) : Int)) := by
          have h1 : ((a * b : Nat) : Int) ∣ (Z - z) := by
            refine ⟨Z / ((a * b : Nat) : Int), ?_⟩
            have := Int.mul_ediv_add_emod Z ((a * b : Nat) : Int)
            omega
          have h1b : (b : Int) ∣ (Z - z) := by
            rcases h1 with ⟨k, hk⟩
            refine ⟨(a : Int) * k, ?_⟩
            rw [Int.natCast_mul, Int.mul_comm (a : Int) (b : Int), Int.mul_assoc] at hk; exact hk
          have h2b : (b : Int) ∣ (Z - ((y.val % b : Nat) : Int)) := by
            refine ⟨((y.val / b : Nat) : Int) * v - ((y.val % b : Nat) : Int) * v, ?_⟩
            change ((y.val / b : Nat) : Int) * ((b : Int) * v) +
                ((y.val % b : Nat) : Int) * ((a : Int) * u) - ((y.val % b : Nat) : Int) =
                (b : Int) * (((y.val / b : Nat) : Int) * v - ((y.val % b : Nat) : Int) * v)
            have hau : (a : Int) * u = 1 - (b : Int) * v := by omega
            rw [hau, Int.mul_sub, Int.mul_one, Int.mul_sub,
                Int.mul_left_comm (b : Int) ((y.val / b : Nat) : Int) v,
                Int.mul_left_comm (b : Int) ((y.val % b : Nat) : Int) v]
            omega
          rcases h1b with ⟨k1, hk1⟩
          rcases h2b with ⟨k2, hk2⟩
          exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
        rcases hzb with ⟨k, hk⟩
        have hzeq : (z.toNat : Int) = ((y.val % b : Nat) : Int) + (b : Int) * k := by omega
        have hmod : (z.toNat : Int) % (b : Int) = ((y.val % b : Nat) : Int) := by
          rw [hzeq, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hs_lt)]
        have hmod_nat : z.toNat % b = y.val % b := by
          have hcast : ((z.toNat % b : Nat) : Int) = ((y.val % b : Nat) : Int) := by
            rw [Int.natCast_emod, hmod]
          exact Int.ofNat.inj hcast
        exact hmod_nat
      refine ⟨?_, ?_⟩
      · dsimp [P]
        apply decide_eq_true
        rw [gcd_mul_eq_one_iff]
        exact ⟨by rw [← gcd_mod_eq, hga]; exact hr, by rw [← gcd_mod_eq, hgb]; exact hs⟩
      · apply Fin.ext
        dsimp [f]
        rw [hga, hgb]
        have := Nat.div_add_mod y.val b
        rw [Nat.mul_comm] at this
        exact this
  have hQ : countFin Q = totient a * totient b := by
    dsimp [totient]
    rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin]
    let N : Fin a → Fin b → Nat := fun i j =>
      if Nat.gcd i.val a = 1 ∧ Nat.gcd j.val b = 1 then 1 else 0
    have hprod : sumFin (fun i : Fin a => sumFin (fun j : Fin b => N i j)) =
        sumFin (fun i : Fin a => if decide (Nat.gcd i.val a = 1) = true then 1 else 0) *
        sumFin (fun j : Fin b => if decide (Nat.gcd j.val b = 1) = true then 1 else 0) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro i
      by_cases hi : Nat.gcd i.val a = 1
      · rw [if_pos (decide_eq_true hi), Nat.one_mul]
        apply sumFin_congr; intro j
        dsimp [N]
        by_cases hj : Nat.gcd j.val b = 1
        · rw [if_pos ⟨hi, hj⟩, if_pos (decide_eq_true hj)]
        · rw [if_neg (fun h => hj h.2), if_neg (by rw [decide_eq_false hj]; decide)]
      · rw [if_neg (by rw [decide_eq_false hi]; decide), Nat.zero_mul]
        apply sumFin_zero; intro j
        dsimp [N]
        rw [if_neg (fun h => hi h.1)]
    rw [← hprod]
    have hflat : ∀ (r : Nat) (hr : r ≤ a),
        sumFin (fun y : Fin (r * b) =>
          if Q ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.mul_le_mul_right b hr)⟩ = true then 1 else 0) =
        sumFin (fun i : Fin r => sumFin (fun j : Fin b => N ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ j)) := by
      intro r hr
      induction r with
      | zero =>
        have hzero : ∀ {m : Nat} (h : m = 0) (g : Fin m → Nat), sumFin g = 0 := by
          intro m h; subst h; intro g; rfl
        exact hzero (Nat.zero_mul b) _
      | succ s ih =>
        have hs : s ≤ a := Nat.le_of_succ_le hr
        dsimp [sumFin]
        rw [← ih hs]
        have hsplit : ∀ (t : Nat) (ht : t ≤ b),
            sumFin (fun y : Fin (s * b + t) =>
              if Q ⟨y.val, Nat.lt_of_lt_of_le y.isLt (by
                have h1 : s * b + t ≤ s * b + b := Nat.add_le_add_left ht (s * b)
                have h2 : s * b + b = (s + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
                exact Nat.le_trans h1 (by rw [h2]; exact Nat.mul_le_mul_right b hr))⟩ = true then 1 else 0) =
            sumFin (fun y : Fin (s * b) =>
              if Q ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.mul_le_mul_right b hs)⟩ = true then 1 else 0) +
            sumFin (fun j : Fin t => N ⟨s, hr⟩ ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩) := by
          intro t ht
          induction t with
          | zero => rfl
          | succ u ihu =>
            dsimp [sumFin]
            rw [ihu (Nat.le_of_succ_le ht), Nat.add_assoc]
            congr 1
            congr 1
            dsimp [Q, N]
            have hdiv : (s * b + u) / b = s := by
              rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) ht), Nat.add_zero]
            have hmod : (s * b + u) % b = u := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self u) ht)]
            simp only [hdiv, hmod]
            by_cases h1 : Nat.gcd s a = 1
            · by_cases h2 : Nat.gcd u b = 1
              · rw [decide_eq_true h1, decide_eq_true h2, if_pos (by decide), if_pos ⟨h1, h2⟩]
              · rw [decide_eq_true h1, decide_eq_false h2, if_neg (by decide), if_neg (fun h => h2 h.2)]
            · rw [decide_eq_false h1, Bool.false_and, if_neg (by decide), if_neg (fun h => h1 h.1)]
        have hstep := hsplit b (Nat.le_refl b)
        have heq : (s + 1) * b = s * b + b := by rw [Nat.add_mul, Nat.one_mul]
        have hcast_gen : ∀ {m1 m2 : Nat} (h : m1 = m2) (g1 : Fin m1 → Nat) (g2 : Fin m2 → Nat),
            (∀ i : Fin m1, g1 i = g2 ⟨i.val, h ▸ i.isLt⟩) → sumFin g1 = sumFin g2 := by
          intro m1 m2 h; subst h; intro g1 g2 hg; exact sumFin_congr hg
        have hcast : sumFin (fun y : Fin ((s + 1) * b) =>
              if Q ⟨y.val, Nat.lt_of_lt_of_le y.isLt (Nat.mul_le_mul_right b hr)⟩ = true then 1 else 0) =
            sumFin (fun y : Fin (s * b + b) =>
              if Q ⟨y.val, Nat.lt_of_lt_of_le y.isLt (by rw [← heq]; exact Nat.mul_le_mul_right b hr)⟩ = true then 1 else 0) :=
          hcast_gen heq _ _ (fun _ => rfl)
        rw [hcast, hstep]
    exact hflat a (Nat.le_refl a)
  change countFin P = totient a * totient b
  rw [hbij, hQ]

private theorem gcd_prime_pow_eq_one_iff {p e x : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e) :
    Nat.gcd x (p ^ e) = 1 ↔ ¬ (p ∣ x) := by
  constructor
  · intro h hpx
    have hpe : p ∣ p ^ e := by
      have : e = (e - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      exact Nat.dvd_mul_left p _
    have hpd : p ∣ Nat.gcd x (p ^ e) := Nat.dvd_gcd hpx hpe
    rw [h] at hpd
    have := Nat.le_of_dvd (by decide) hpd
    have := hp.1; omega
  · intro hnpx
    have hd := Nat.gcd_dvd_right x (p ^ e)
    by_cases h1 : Nat.gcd x (p ^ e) = 1
    · exact h1
    · exfalso
      have hd_pos : 0 < Nat.gcd x (p ^ e) := Nat.gcd_pos_of_pos_right x (Nat.pow_pos (by have := hp.1; omega : 0 < p))
      have hd_ge2 : 2 ≤ Nat.gcd x (p ^ e) := by omega
      have hdiv_p : ∀ k d : Nat, 2 ≤ d → d ∣ p ^ k → p ∣ d := by
        intro k
        induction k with
        | zero =>
          intro d hd h1'
          rw [Nat.pow_zero] at h1'
          have := Nat.le_of_dvd (by decide) h1'
          omega
        | succ r ih =>
          intro d hd hdp
          rw [Nat.pow_succ] at hdp
          by_cases hpd : p ∣ d
          · exact hpd
          · have hcop : Nat.gcd p d = 1 := by
              rcases hp.2 (Nat.gcd p d) (Nat.gcd_dvd_left p d) with h' | h'
              · exact h'
              · exfalso; apply hpd; rw [← h']; exact Nat.gcd_dvd_right p d
            rcases bezout_nat p d with ⟨u, v, huv⟩
            rw [hcop] at huv
            rcases hdp with ⟨q, hq⟩
            have hdp_r : d ∣ p ^ r := by
              have hi : ((p ^ r : Nat) : Int) = (d : Int) * (u * (q : Int) + v * ((p ^ r : Nat) : Int)) := by
                have h2i : (p : Int) * (u * ((p ^ r : Nat) : Int)) = (d : Int) * (u * (q : Int)) := by
                  have hqi : ((p ^ r : Nat) : Int) * (p : Int) = (d : Int) * (q : Int) := by
                    rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
                  rw [Int.mul_left_comm (p : Int) u ((p ^ r : Nat) : Int),
                      Int.mul_comm (p : Int) ((p ^ r : Nat) : Int), hqi,
                      Int.mul_left_comm u (d : Int) (q : Int)]
                calc ((p ^ r : Nat) : Int)
                    = ((p : Int) * u + (d : Int) * v) * ((p ^ r : Nat) : Int) := by
                        rw [huv]; exact (Int.one_mul _).symm
                  _ = (p : Int) * (u * ((p ^ r : Nat) : Int)) + (d : Int) * (v * ((p ^ r : Nat) : Int)) := by
                        rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
                  _ = (d : Int) * (u * (q : Int)) + (d : Int) * (v * ((p ^ r : Nat) : Int)) := by
                        rw [h2i]
                  _ = (d : Int) * (u * (q : Int) + v * ((p ^ r : Nat) : Int)) := by
                        rw [← Int.mul_add]
              exact Int.ofNat_dvd.mp ⟨_, hi⟩
            exact ih d hd hdp_r
      have hpd := hdiv_p e (Nat.gcd x (p ^ e)) hd_ge2 hd
      exact hnpx (Nat.dvd_trans hpd (Nat.gcd_dvd_left x (p ^ e)))

private theorem totient_prime_pow {p e : Nat} (hp : IsPrimeNat p) (he : 1 ≤ e) :
    totient (p ^ e) = p ^ (e - 1) * (p - 1) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    have h : p ^ e = p ^ ((e - 1) + 1) := congrArg (p ^ ·) (by omega)
    rw [h, Nat.pow_succ]
  let P : Fin (p ^ e) → Bool := fun x => decide (Nat.gcd x.val (p ^ e) = 1)
  let M : Fin (p ^ e) → Bool := fun x => decide (p ∣ x.val)
  have hsum : countFin P + countFin M = p ^ e := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
    have h1 : sumFin (fun x : Fin (p ^ e) =>
        (if P x = true then 1 else 0) + (if M x = true then 1 else 0)) =
        sumFin (fun _ : Fin (p ^ e) => 1) := by
      apply sumFin_congr; intro x
      dsimp [P, M]
      by_cases hpx : p ∣ x.val
      · have hng : ¬ Nat.gcd x.val (p ^ e) = 1 := fun hg => (gcd_prime_pow_eq_one_iff hp he).mp hg hpx
        rw [if_neg (by rw [decide_eq_false hng]; decide), if_pos (decide_eq_true hpx)]
      · have hg : Nat.gcd x.val (p ^ e) = 1 := (gcd_prime_pow_eq_one_iff hp he).mpr hpx
        rw [if_pos (decide_eq_true hg), if_neg (by rw [decide_eq_false hpx]; decide)]
    rw [h1, sumFin_const, Nat.mul_one]
  have hM : countFin M = p ^ (e - 1) := by
    have htrue : countFin (fun _ : Fin (p ^ (e - 1)) => true) = p ^ (e - 1) := by
      rw [countFin_eq_sumFin]
      have h := sumFin_const (p ^ (e - 1)) 1
      rw [Nat.mul_one] at h; exact h
    rw [← htrue]
    apply countFin_bij M (fun _ : Fin (p ^ (e - 1)) => true)
      (fun x => ⟨x.val / p, by
        have hlt : x.val < p ^ (e - 1) * p := hpe_eq ▸ x.isLt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩)
      (fun k => ⟨k.val * p, by rw [hpe_eq]; exact Nat.mul_lt_mul_of_pos_right k.isLt hp_pos⟩)
    · intro x hx
      have hpx : p ∣ x.val := of_decide_eq_true hx
      refine ⟨rfl, Fin.ext ?_⟩
      dsimp
      rw [Nat.mul_comm]
      exact Nat.mul_div_cancel' hpx
    · intro k _
      refine ⟨decide_eq_true (Nat.dvd_mul_left p k.val), Fin.ext ?_⟩
      dsimp
      exact Nat.mul_div_cancel k.val hp_pos
  have htot : totient (p ^ e) = countFin P := rfl
  rw [htot]
  have hsub : p ^ (e - 1) * (p - 1) + p ^ (e - 1) = p ^ e := by
    have hsub' : p ^ (e - 1) * (p - 1) + p ^ (e - 1) = p ^ (e - 1) * ((p - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [hsub', show (p - 1) + 1 = p by have := hp.1; omega, ← hpe_eq]
  omega

private theorem exists_prime_factor {n : Nat} (hn : 2 ≤ n) :
    ∃ p : Nat, IsPrimeNat p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpr : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hpr⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hpr; intro d hd
        apply Classical.byContradiction
        intro hne
        exact hno ⟨d, hd, fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
      rcases hex with ⟨d, hd, hd1, hdn⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < n := by omega
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

private theorem extract_prime_pow {p n : Nat} (hp : IsPrimeNat p) (hn : 1 ≤ n) (hdvd : p ∣ n) :
    ∃ e m : Nat, 1 ≤ e ∧ 1 ≤ m ∧ m < n ∧ n = p ^ e * m ∧ Nat.gcd (p ^ e) m = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by
      cases q with
      | zero => rw [Nat.mul_zero] at hq; omega
      | succ _ => omega
    have hq_lt : q < n := by
      have hp2 := hp.1
      have h1 : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
      omega
    by_cases hpq : p ∣ q
    · rcases ih q hq_lt hq_pos hpq with ⟨e, m, he, hm, hmq, hqe, hcop⟩
      refine ⟨e + 1, m, by omega, hm, Nat.lt_trans hmq hq_lt, ?_, ?_⟩
      · rw [hq, hqe, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (p ^ e)]
      · rw [Nat.gcd_comm]
        exact (gcd_prime_pow_eq_one_iff hp (by omega)).mpr (fun hpm =>
          (gcd_prime_pow_eq_one_iff hp he).mp (by rw [Nat.gcd_comm]; exact hcop) hpm)
    · refine ⟨1, q, Nat.le_refl 1, hq_pos, hq_lt, ?_, ?_⟩
      · rw [Nat.pow_one]; exact hq
      · rw [Nat.gcd_comm]
        exact (gcd_prime_pow_eq_one_iff hp (Nat.le_refl 1)).mpr hpq

private theorem totient_sq_bound_aux (f : Nat) (hf : 1 ≤ f) :
    (f % 2 = 1 → f ≤ totient f * totient f) ∧ f ≤ 2 * totient f * totient f := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    by_cases hf1 : f = 1
    · subst hf1
      have ht1 : totient 1 = 1 := rfl
      rw [ht1]; exact ⟨fun _ => by omega, by omega⟩
    · have hf2 : 2 ≤ f := by omega
      rcases exists_prime_factor hf2 with ⟨p, hp, hpf⟩
      rcases extract_prime_pow hp hf hpf with ⟨e, m, he, hm, hmf, hfeq, hcop⟩
      have htm := ih m hmf hm
      have htot_eq : totient f = totient (p ^ e) * totient m := by
        rw [hfeq]
        exact totient_mul_coprime (Nat.pow_pos (by have := hp.1; omega : 0 < p)) hm hcop
      have htp : totient (p ^ e) = p ^ (e - 1) * (p - 1) := totient_prime_pow hp he
      have hpair : ∀ x y : Nat, (x * x) * (y * y) = (x * y) * (x * y) := by
        intro x y; rw [Nat.mul_assoc, Nat.mul_left_comm x y y, ← Nat.mul_assoc,
                       Nat.mul_assoc x y (x * y)]
      by_cases hp2 : p = 2
      · subst hp2
        have hm_odd : m % 2 = 1 := by
          by_cases h2m : 2 ∣ m
          · exfalso
            have h2e : 2 ∣ 2 ^ e := by
              have : e = (e - 1) + 1 := by omega
              rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            have h2g : 2 ∣ Nat.gcd (2 ^ e) m := Nat.dvd_gcd h2e h2m
            rw [hcop] at h2g
            have := Nat.le_of_dvd (by decide) h2g
            omega
          · omega
        have hf_even : f % 2 = 0 := by
          have h1 : 2 ^ e = 2 ^ ((e - 1) + 1) := congrArg (2 ^ ·) (by omega)
          rw [hfeq, h1, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (2 ^ (e - 1)) 2 m, Nat.mul_mod_right]
        have hm_bound : m ≤ totient m * totient m := htm.1 hm_odd
        have hp_bound : 2 ^ e ≤ 2 * totient (2 ^ e) * totient (2 ^ e) := by
          rw [htp, show 2 - 1 = 1 from rfl, Nat.mul_one]
          have h1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
            have h : 2 ^ e = 2 ^ ((e - 1) + 1) := congrArg (2 ^ ·) (by omega)
            rw [h, Nat.pow_succ, Nat.mul_comm]
          have hpos : 1 ≤ 2 ^ (e - 1) := Nat.pow_pos (by decide : 0 < 2)
          have hsq : 2 ^ (e - 1) ≤ 2 ^ (e - 1) * 2 ^ (e - 1) := by
            have := Nat.mul_le_mul_left (2 ^ (e - 1)) hpos
            rwa [Nat.mul_one] at this
          rw [h1, Nat.mul_assoc]
          exact Nat.mul_le_mul_left 2 hsq
        refine ⟨fun hodd => by omega, ?_⟩
        rw [htot_eq, hfeq]
        have hmul := Nat.mul_le_mul hp_bound hm_bound
        have hre : 2 * totient (2 ^ e) * totient (2 ^ e) * (totient m * totient m) =
            2 * (totient (2 ^ e) * totient m) * (totient (2 ^ e) * totient m) := by
          rw [Nat.mul_assoc 2 (totient (2 ^ e)), Nat.mul_assoc 2, hpair, ← Nat.mul_assoc]
        rw [← hre]
        exact hmul
      · have hp3 : 3 ≤ p := by have := hp.1; omega
        have hp_bound : p ^ e ≤ totient (p ^ e) * totient (p ^ e) := by
          rw [htp]
          have h1 : p ^ e = p ^ (e - 1) * p := by
            have h : p ^ e = p ^ ((e - 1) + 1) := congrArg (p ^ ·) (by omega)
            rw [h, Nat.pow_succ]
          have hsq1 : p ≤ (p - 1) * (p - 1) := by
            have h3 : 3 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right (p - 1) hp3
            have h4 : (p - 1) * (p - 1) + (p - 1) = p * (p - 1) := by
              have h4' : (p - 1) * (p - 1) + (p - 1) = ((p - 1) + 1) * (p - 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              rwa [show (p - 1) + 1 = p by omega] at h4'
            omega
          have hpos : 1 ≤ p ^ (e - 1) := Nat.pow_pos (by omega : 0 < p)
          have hsq2 : p ^ (e - 1) ≤ p ^ (e - 1) * p ^ (e - 1) := by
            have := Nat.mul_le_mul_left (p ^ (e - 1)) hpos
            rwa [Nat.mul_one] at this
          have hmul := Nat.mul_le_mul hsq2 hsq1
          rw [← h1, hpair] at hmul
          exact hmul
        refine ⟨?_, ?_⟩
        · intro hf_odd
          have hm_odd : m % 2 = 1 := by
            by_cases hme : m % 2 = 0
            · exfalso
              have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hme
              have h2f : 2 ∣ f := by rcases h2m with ⟨k, hk⟩; exact ⟨p ^ e * k, by rw [hfeq, hk, Nat.mul_left_comm]⟩
              omega
            · omega
          rw [htot_eq, hfeq]
          have hmul := Nat.mul_le_mul hp_bound (htm.1 hm_odd)
          rwa [hpair] at hmul
        · rw [htot_eq, hfeq]
          have hmul := Nat.mul_le_mul hp_bound htm.2
          have hre : totient (p ^ e) * totient (p ^ e) * (2 * totient m * totient m) =
              2 * (totient (p ^ e) * totient m) * (totient (p ^ e) * totient m) := by
            rw [Nat.mul_assoc 2 (totient m), Nat.mul_left_comm (totient (p ^ e) * totient (p ^ e)) 2,
                hpair, ← Nat.mul_assoc]
          rw [← hre]
          exact hmul

private theorem part2a_totient_bound (f : Nat) (hf : 1 ≤ f) :
    f ≤ 2 * totient f * totient f :=
  (totient_sq_bound_aux f hf).2

private theorem part2b_index_divergence :
    ∀ {wK rOrd clOrd f normF : Nat} (S : RayClassSetup wK rOrd clOrd (totient f)),
      1 ≤ f → normF ≤ f * f →
      normF ≤ 4 * wK ^ 4 * (imCard (iotaMap S)) ^ 4 ∧
      ∀ B : Nat, 4 * wK ^ 4 * B ^ 4 < normF → B < imCard (iotaMap S) := by
  intro wK rOrd clOrd f normF S hf hnorm
  have h1 := part2a_totient_bound f hf
  have h2 := (part1_ray_class_index S).2.2.2.1
  let I := imCard (iotaMap S)
  have hf_le : f ≤ 2 * (wK * I) * (wK * I) := by
    have hsq := Nat.mul_le_mul h2 h2
    have hmul := Nat.mul_le_mul_left 2 hsq
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hmul
    exact Nat.le_trans h1 hmul
  have hpow4 : ∀ x : Nat, x ^ 4 = x * x * (x * x) := by
    intro x
    rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ,
        show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ,
        show (2 : Nat) = 1 + 1 from rfl, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
  have hsq : f * f ≤ 4 * wK ^ 4 * I ^ 4 := by
    have hff := Nat.mul_le_mul hf_le hf_le
    have heq : 2 * (wK * I) * (wK * I) * (2 * (wK * I) * (wK * I)) = 4 * wK ^ 4 * I ^ 4 := by
      rw [hpow4 wK, hpow4 I]
      have hpair : ∀ a b : Nat, (a * b) * (a * b) = (a * a) * (b * b) := by
        intro a b
        rw [Nat.mul_assoc, Nat.mul_left_comm b a b, ← Nat.mul_assoc]
      have h2' : 2 * (wK * I) * (wK * I) = 2 * ((wK * wK) * (I * I)) := by
        rw [Nat.mul_assoc, hpair]
      rw [h2', hpair 2 ((wK * wK) * (I * I)), hpair (wK * wK) (I * I), ← Nat.mul_assoc]
    rw [heq] at hff
    exact hff
  have hbound : normF ≤ 4 * wK ^ 4 * I ^ 4 := Nat.le_trans hnorm hsq
  refine ⟨hbound, ?_⟩
  intro B hB
  by_cases hlt : B < I
  · exact hlt
  · exfalso
    have hle : I ≤ B := by omega
    have hle2 := Nat.mul_le_mul hle hle
    have hle4 := Nat.mul_le_mul hle2 hle2
    rw [← hpow4 I, ← hpow4 B] at hle4
    have h4 := Nat.mul_le_mul_left (4 * wK ^ 4) hle4
    omega

/-! ### Section 3: Concrete Gaussian Integers `ℤ[i]` — Split Primes & Inert Primes -/

private theorem int_prime_dvd_mul {p : Nat} {x y : Int} (hp : IsPrimeNat p)
    (hdvd : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hnat : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  rcases euclid_prime_dvd_mul hp hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

private theorem gNorm_mul (z w : GaussInt) :
    (gMul z w).re * (gMul z w).re + (gMul z w).im * (gMul z w).im =
      (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) := by
  dsimp [gMul]
  have e1 : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
      (z.re * w.re) * (z.re * w.re) - 2 * ((z.re * w.re) * (z.im * w.im)) +
      (z.im * w.im) * (z.im * w.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (z.im * w.im) (z.re * w.re)]; omega
  have e2 : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      (z.re * w.im) * (z.re * w.im) + 2 * ((z.re * w.im) * (z.im * w.re)) +
      (z.im * w.re) * (z.im * w.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (z.im * w.re) (z.re * w.im)]; omega
  have hcross : (z.re * w.re) * (z.im * w.im) = (z.re * w.im) * (z.im * w.re) := by
    rw [Int.mul_assoc, Int.mul_left_comm w.re z.im w.im, Int.mul_comm w.re w.im,
        Int.mul_left_comm z.im w.im w.re, ← Int.mul_assoc]
  have hsq : ∀ a b : Int, (a * b) * (a * b) = (a * a) * (b * b) := by
    intro a b; rw [Int.mul_assoc, Int.mul_left_comm b a b, ← Int.mul_assoc]
  rw [e1, e2, hcross, hsq, hsq, hsq, hsq, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

private theorem part3a_split_prime :
    ∀ (p : Nat) (a b : Int), IsPrimeNat p → 5 ≤ p → a * a + b * b = (p : Int) →
      (∀ z : GaussInt, ∃ r : Nat, r < p ∧ gMod z (gOfInt r) ⟨a, b⟩) ∧
      (∀ r₁ r₂ : Int, gMod (gOfInt r₁) (gOfInt r₂) ⟨a, b⟩ ↔ (p : Int) ∣ (r₁ - r₂)) ∧
      (∀ k₁ k₂ : Fin 4, gMod (gUnit k₁) (gUnit k₂) ⟨a, b⟩ → k₁ = k₂) := by
  intro p a b hp hp5 hab
  have hpb : ¬ ((p : Int) ∣ b) := by
    intro hdiv
    rcases hdiv with ⟨kb, hkb⟩
    have hpa2 : (p : Int) ∣ a * a := ⟨1 - (p : Int) * (kb * kb), by
      have hbb : b * b = (p : Int) * ((p : Int) * (kb * kb)) := by
        rw [hkb, Int.mul_assoc, Int.mul_left_comm kb (p : Int) kb, ← Int.mul_assoc]
      rw [Int.mul_sub, Int.mul_one]; omega⟩
    have hpa : (p : Int) ∣ a := (int_prime_dvd_mul hp hpa2).elim id id
    rcases hpa with ⟨ka, hka⟩
    have hpp : ((p * p : Nat) : Int) ∣ (p : Int) := by
      refine ⟨ka * ka + kb * kb, ?_⟩
      have haa : a * a = (p : Int) * (p : Int) * (ka * ka) := by
        rw [hka, Int.mul_assoc, Int.mul_left_comm ka (p : Int) ka, ← Int.mul_assoc]
      have hbb : b * b = (p : Int) * (p : Int) * (kb * kb) := by
        rw [hkb, Int.mul_assoc, Int.mul_left_comm kb (p : Int) kb, ← Int.mul_assoc]
      rw [Int.natCast_mul, Int.mul_add]; omega
    have hnat : p * p ∣ p := Int.ofNat_dvd.mp hpp
    have hle : p * p ≤ p := Nat.le_of_dvd (by omega) hnat
    have hgt : p < p * p := by
      have h := Nat.mul_le_mul_left p hp5
      omega
    omega
  have hcop : Nat.gcd b.natAbs p = 1 := by
    rcases hp.2 (Nat.gcd b.natAbs p) (Nat.gcd_dvd_right b.natAbs p) with h1 | hp'
    · exact h1
    · exfalso; apply hpb
      have hnat : p ∣ b.natAbs := by rw [← hp']; exact Nat.gcd_dvd_left b.natAbs p
      exact Int.ofNat_dvd_left.mpr hnat
  rcases bezout_nat b.natAbs p with ⟨u0, v0, hbez_nat⟩
  rw [hcop] at hbez_nat
  have hex_uv : ∃ u v : Int, b * u + (p : Int) * v = 1 := by
    by_cases hb0 : 0 ≤ b
    · have hbn : (b.natAbs : Int) = b := Int.natAbs_of_nonneg hb0
      rw [hbn] at hbez_nat
      exact ⟨u0, v0, hbez_nat⟩
    · have hbn : (b.natAbs : Int) = -b := by omega
      rw [hbn] at hbez_nat
      refine ⟨-u0, v0, ?_⟩
      rw [Int.mul_neg, ← Int.neg_mul]; exact hbez_nat
  rcases hex_uv with ⟨u, v, huv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z
    let r0 : Int := z.re - a * (u * z.im)
    let r : Nat := (r0 % (p : Int)).toNat
    have hr0_nonneg : 0 ≤ r0 % (p : Int) := Int.emod_nonneg r0 (by omega)
    have hr_lt : r < p := by
      have hlt : r0 % (p : Int) < (p : Int) := Int.emod_lt_of_pos r0 (by omega)
      omega
    refine ⟨r, hr_lt, ?_⟩
    let k : Int := r0 / (p : Int)
    have hr_eq : r0 - (r : Int) = (p : Int) * k := by
      have h : (p : Int) * k + r0 % (p : Int) = r0 := Int.mul_ediv_add_emod r0 (p : Int)
      have hr' : (r : Int) = r0 % (p : Int) := by omega
      omega
    refine ⟨⟨u * z.im + b * (v * z.im) + a * k, a * (v * z.im) - b * k⟩, ?_⟩
    dsimp [gSub, gOfInt, gMul]
    have hre : z.re - (r : Int) = a * (u * z.im + b * (v * z.im) + a * k) - b * (a * (v * z.im) - b * k) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_sub,
          Int.mul_left_comm b a (v * z.im), ← Int.mul_assoc a a k, ← Int.mul_assoc b b k]
      have hpk : (p : Int) * k = (a * a) * k + (b * b) * k := by rw [← hab, Int.add_mul]
      omega
    have him : z.im - 0 = a * (a * (v * z.im) - b * k) + b * (u * z.im + b * (v * z.im) + a * k) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_add,
          Int.mul_left_comm b a k, ← Int.mul_assoc a a (v * z.im), ← Int.mul_assoc b b (v * z.im),
          ← Int.mul_assoc b u z.im]
      have h1 : (a * a) * (v * z.im) + (b * b) * (v * z.im) = ((p : Int) * v) * z.im := by
        rw [← Int.add_mul, hab, Int.mul_assoc]
      have h2 : (b * u) * z.im + ((p : Int) * v) * z.im = z.im := by
        rw [← Int.add_mul, huv, Int.one_mul]
      omega
    rw [hre, him]
  · intro r₁ r₂
    constructor
    · rintro ⟨q, hq⟩
      have hn := congrArg (fun w : GaussInt => w.re * w.re + w.im * w.im) hq
      dsimp [gSub, gOfInt] at hn
      rw [gNorm_mul, hab] at hn
      have hsq : (p : Int) ∣ (r₁ - r₂) * (r₁ - r₂) := ⟨q.re * q.re + q.im * q.im, by omega⟩
      exact (int_prime_dvd_mul hp hsq).elim id id
    · rintro ⟨k, hk⟩
      refine ⟨⟨a * k, -b * k⟩, ?_⟩
      dsimp [gSub, gOfInt, gMul]
      have hre : r₁ - r₂ = a * (a * k) - b * (-b * k) := by
        rw [Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, ← Int.mul_assoc, hk, ← hab, Int.add_mul]; omega
      have him : (0 : Int) = a * (-b * k) + b * (a * k) := by
        rw [Int.neg_mul, Int.mul_neg, Int.mul_left_comm b a k]; omega
      rw [hre, him]
  · intro k₁ k₂ ⟨q, hq⟩
    have hn := congrArg (fun w : GaussInt => w.re * w.re + w.im * w.im) hq
    rw [gNorm_mul, hab] at hn
    have hq_nonneg : 0 ≤ q.re * q.re + q.im * q.im := by
      have sq : ∀ x : Int, 0 ≤ x * x := fun x => by
        by_cases h : 0 ≤ x
        · exact Int.mul_nonneg h h
        · have h1 := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x)
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1; exact h1
      have := sq q.re; have := sq q.im; omega
    have hle : (gSub (gUnit k₁) (gUnit k₂)).re * (gSub (gUnit k₁) (gUnit k₂)).re +
        (gSub (gUnit k₁) (gUnit k₂)).im * (gSub (gUnit k₁) (gUnit k₂)).im = 0 := by
      have hsmall : (gSub (gUnit k₁) (gUnit k₂)).re * (gSub (gUnit k₁) (gUnit k₂)).re +
          (gSub (gUnit k₁) (gUnit k₂)).im * (gSub (gUnit k₁) (gUnit k₂)).im ≤ 4 := by
        rcases k₁ with ⟨v1, hv1⟩; rcases k₂ with ⟨v2, hv2⟩
        match v1, v2 with
        | 0, 0 | 0, 1 | 0, 2 | 0, 3
        | 1, 0 | 1, 1 | 1, 2 | 1, 3
        | 2, 0 | 2, 1 | 2, 2 | 2, 3
        | 3, 0 | 3, 1 | 3, 2 | 3, 3 => simp only [gSub, gUnit]; omega
        | _ + 4, _ | _, _ + 4 => omega
      by_cases hq0 : q.re * q.re + q.im * q.im = 0
      · rw [hq0, Int.mul_zero] at hn; exact hn
      · have hq1 : 1 ≤ q.re * q.re + q.im * q.im := by omega
        have hge : (p : Int) ≤ (p : Int) * (q.re * q.re + q.im * q.im) := by
          have := Int.mul_le_mul_of_nonneg_left hq1 (by omega : (0 : Int) ≤ (p : Int))
          rwa [Int.mul_one] at this
        omega
    rcases k₁ with ⟨v1, hv1⟩; rcases k₂ with ⟨v2, hv2⟩
    apply Fin.ext
    match v1, v2 with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp only [gSub, gUnit] at hle; omega
    | _ + 4, _ | _, _ + 4 => omega

private def binomFermat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomFermat n k + binomFermat n (k + 1)

private def bsumFermat (x n : Nat) : Nat → Nat
  | 0 => binomFermat n 0 * x ^ 0
  | k + 1 => bsumFermat x n k + binomFermat n (k + 1) * x ^ (k + 1)

/-- Fermat's Little Theorem via binomial expansion `(x + 1)^p ≡ x^p + 1 (mod p)`. -/
private theorem fermat_little_nat {p : Nat} (hp : IsPrimeNat p) (a : Nat) :
    p ∣ a ^ p - a := by
  have hb0 : ∀ r, binomFermat r 0 = 1 := fun r => by cases r <;> rfl
  have hbgt : ∀ n k, n < k → binomFermat n k = 0 := by
    intro n
    induction n with
    | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
    | succ m ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ r => dsimp [binomFermat]; rw [ih r (by omega), ih (r + 1) (by omega)]
  have hbinom_mul : ∀ n k : Nat, (k + 1) * binomFermat (n + 1) (k + 1) = (n + 1) * binomFermat n k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ r => rfl
    | succ m ih =>
      intro k
      cases k with
      | zero =>
        have hb1 : ∀ r, binomFermat r 1 = r := by
          intro r
          induction r with
          | zero => rfl
          | succ s ihs => dsimp [binomFermat]; rw [hb0, ihs]; omega
        rw [hb1, hb0]; omega
      | succ r =>
        have h1 : binomFermat (m + 2) (r + 2) = binomFermat (m + 1) (r + 1) + binomFermat (m + 1) (r + 2) := rfl
        have h2 : binomFermat (m + 1) (r + 1) = binomFermat m r + binomFermat m (r + 1) := rfl
        have ih1 := ih r
        have ih2 := ih (r + 1)
        rw [h1, Nat.mul_add, ih2]
        have h3 : (r + 2) * binomFermat (m + 1) (r + 1) =
            (r + 1) * binomFermat (m + 1) (r + 1) + binomFermat (m + 1) (r + 1) := by
          rw [show r + 2 = (r + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
        rw [h3, ih1, h2, Nat.mul_add (m + 2), Nat.add_mul (m + 1) 1, Nat.add_mul (m + 1) 1,
            Nat.one_mul, Nat.one_mul]
        omega
  have hp_dvd_binom : ∀ k : Nat, 1 ≤ k → k < p → p ∣ binomFermat p k := by
    intro k hk1 hkp
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    have hk : k = (k - 1) + 1 := by omega
    have hmul := hbinom_mul (p - 1) (k - 1)
    rw [← hp1, ← hk] at hmul
    have hdvd : p ∣ k * binomFermat p k := ⟨binomFermat (p - 1) (k - 1), hmul⟩
    rcases euclid_prime_dvd_mul hp hdvd with hpk | hpb
    · exfalso; have := Nat.le_of_dvd (by omega) hpk; omega
    · exact hpb
  have hmod : a ^ p % p = a % p := by
    have hstep : ∀ x : Nat, (x + 1) ^ p % p = (x ^ p + 1) % p := by
      intro x
      have hbin_thm : ∀ n : Nat, bsumFermat x n n = (x + 1) ^ n := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          have hrec : ∀ k : Nat, bsumFermat x (m + 1) (k + 1) = bsumFermat x m (k + 1) + x * bsumFermat x m k := by
            intro k
            induction k with
            | zero =>
              dsimp [bsumFermat, binomFermat]
              rw [hb0, Nat.add_mul, Nat.one_mul, Nat.pow_one]
              omega
            | succ r ihr =>
              have hs1 : bsumFermat x (m + 1) (r + 2) =
                  bsumFermat x (m + 1) (r + 1) + binomFermat (m + 1) (r + 2) * x ^ (r + 2) := rfl
              have hs2 : bsumFermat x m (r + 2) =
                  bsumFermat x m (r + 1) + binomFermat m (r + 2) * x ^ (r + 2) := rfl
              have hs3 : bsumFermat x m (r + 1) =
                  bsumFermat x m r + binomFermat m (r + 1) * x ^ (r + 1) := rfl
              have hrhs : x * bsumFermat x m (r + 1) =
                  x * bsumFermat x m r + x * (binomFermat m (r + 1) * x ^ (r + 1)) := by
                rw [hs3, Nat.mul_add]
              rw [hs1, hs2, hrhs, ihr]
              have hb : binomFermat (m + 1) (r + 2) = binomFermat m (r + 1) + binomFermat m (r + 2) := rfl
              rw [hb, Nat.add_mul, Nat.pow_succ x (r + 1),
                  Nat.mul_comm (x ^ (r + 1)) x,
                  Nat.mul_left_comm (binomFermat m (r + 1)) x (x ^ (r + 1))]
              omega
          have htop : bsumFermat x m (m + 1) = bsumFermat x m m := by
            dsimp [bsumFermat]; rw [hbgt m (m + 1) (Nat.lt_succ_self m), Nat.zero_mul, Nat.add_zero]
          rw [hrec m, htop, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm x ((x + 1) ^ m)]
          omega
      have hge1 : ∀ j, 1 ≤ bsumFermat x p j := by
        intro j
        induction j with
        | zero => dsimp [bsumFermat]; rw [hb0]; omega
        | succ s ihs => dsimp [bsumFermat]; omega
      have hmid_dvd : ∀ k : Nat, k < p → p ∣ (bsumFermat x p k - 1) := by
        intro k hk
        induction k with
        | zero =>
          dsimp [bsumFermat]
          rw [hb0]; exact ⟨0, rfl⟩
        | succ r ihr =>
          dsimp [bsumFermat]
          have h1 := hge1 r
          rcases ihr (by omega) with ⟨q1, hq1⟩
          rcases hp_dvd_binom (r + 1) (by omega) hk with ⟨q2, hq2⟩
          refine ⟨q1 + q2 * x ^ (r + 1), ?_⟩
          rw [Nat.mul_add, ← Nat.mul_assoc, ← hq2]
          omega
      have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
      have hbp : binomFermat p p = 1 := by
        have hself : ∀ n, binomFermat n n = 1 := by
          intro n
          induction n with
          | zero => rfl
          | succ m ihm => dsimp [binomFermat]; rw [ihm, hbgt m (m + 1) (Nat.lt_succ_self m)]
        exact hself p
      have hfull : (x + 1) ^ p = bsumFermat x p (p - 1) + x ^ p := by
        rw [← hbin_thm p]
        have hsplit : bsumFermat x p p = bsumFermat x p ((p - 1) + 1) := congrArg (bsumFermat x p) hp1
        rw [hsplit]
        dsimp [bsumFermat]
        rw [← hp1, hbp, Nat.one_mul]
      rcases hmid_dvd (p - 1) (by have := hp.1; omega) with ⟨q, hq⟩
      have h1 := hge1 (p - 1)
      have heq : (x + 1) ^ p = (x ^ p + 1) + p * q := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    induction a with
    | zero =>
      have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
      rw [hp1, Nat.pow_succ, Nat.mul_zero]
    | succ x ihx =>
      rw [hstep x, Nat.add_mod, ihx, ← Nat.add_mod]
  have hle : a ≤ a ^ p := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ r =>
      have h1 : (r + 1) ^ 1 ≤ (r + 1) ^ p := Nat.pow_le_pow_right (by omega) (by have := hp.1; omega)
      rwa [Nat.pow_one] at h1
  have hsub : (a ^ p - a) % p = 0 := by
    have h1 := Nat.div_add_mod (a ^ p) p
    have h2 := Nat.div_add_mod a p
    rw [hmod] at h1
    have hdiff : a ^ p - a = p * (a ^ p / p - a / p) := by
      rw [Nat.mul_sub]; omega
    rw [hdiff, Nat.mul_mod_right]
  exact Nat.dvd_of_mod_eq_zero hsub

private theorem fermat_little_int {p : Nat} {x : Int} (hp : IsPrimeNat p) (hnx : ¬ ((p : Int) ∣ x)) :
    (p : Int) ∣ (x ^ (p - 1) - 1) := by
  let a : Nat := (x % (p : Int)).toNat
  have ha0 : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by have := hp.1; omega)
  have hax : (p : Int) ∣ (x - (a : Int)) := by
    refine ⟨x / (p : Int), ?_⟩
    have h := Int.mul_ediv_add_emod x (p : Int)
    have ha' : (a : Int) = x % (p : Int) := by omega
    omega
  have hpa : ¬ ((p : Int) ∣ (a : Int)) := by
    intro hda
    apply hnx
    rcases hax with ⟨k1, hk1⟩
    rcases hda with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by rw [Int.mul_add]; omega⟩
  have hpow_congr : ∀ k : Nat, (p : Int) ∣ (x ^ k - (a : Int) ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨0, by rw [Int.pow_zero, Int.pow_zero, Int.sub_self, Int.mul_zero]⟩
    | succ r ih =>
      rcases ih with ⟨q1, hq1⟩
      rcases hax with ⟨q2, hq2⟩
      refine ⟨q1 * x + (a : Int) ^ r * q2, ?_⟩
      have h1 : x ^ (r + 1) - (a : Int) ^ (r + 1) =
          (x ^ r - (a : Int) ^ r) * x + (a : Int) ^ r * (x - (a : Int)) := by
        rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_sub]; omega
      rw [h1, hq1, hq2, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (p : Int) ((a : Int) ^ r) q2]
  have hdvd_ap : (p : Int) ∣ ((a : Int) ^ p - (a : Int)) := by
    rcases fermat_little_nat hp a with ⟨k, hk⟩
    have hle : a ≤ a ^ p := by
      cases a with
      | zero => exact Nat.zero_le _
      | succ r =>
        have h := Nat.pow_le_pow_right (by omega : 0 < r + 1) (by have := hp.1; omega : 1 ≤ p)
        rwa [Nat.pow_one] at h
    refine ⟨(k : Int), ?_⟩
    have hnat : a ^ p = a + p * k := by omega
    have hint : ((a ^ p : Nat) : Int) = (a : Int) + (p : Int) * (k : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, hnat]
    rw [Int.natCast_pow] at hint
    omega
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hfac : (a : Int) ^ p - (a : Int) = (a : Int) * ((a : Int) ^ (p - 1) - 1) := by
    have hpow : (a : Int) ^ p = (a : Int) ^ ((p - 1) + 1) := congrArg ((a : Int) ^ ·) hp1
    rw [hpow, Int.pow_succ, Int.mul_sub, Int.mul_one, Int.mul_comm]
  rw [hfac] at hdvd_ap
  have hda1 : (p : Int) ∣ ((a : Int) ^ (p - 1) - 1) := (int_prime_dvd_mul hp hdvd_ap).resolve_left hpa
  rcases hpow_congr (p - 1) with ⟨q1, hq1⟩
  rcases hda1 with ⟨q2, hq2⟩
  exact ⟨q1 + q2, by rw [Int.mul_add]; omega⟩

private theorem part3b_inert_prime :
    ∀ p : Nat, IsPrimeNat p → p % 4 = 3 →
      (∀ x y : Int, (p : Int) ∣ (x * x + y * y) ↔ (p : Int) ∣ x ∧ (p : Int) ∣ y) ∧
      (∀ r : Int, (∃ k : Fin 4, gMod (gOfInt r) (gUnit k) (gOfInt p)) ↔
        (p : Int) ∣ (r - 1) ∨ (p : Int) ∣ (r + 1)) ∧
      ((p - 1) / 2) * ((p + 1) / 2) = (p * p - 1) / 4 := by
  intro p hp hp3
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro hxy
      by_cases hy : (p : Int) ∣ y
      · refine ⟨?_, hy⟩
        rcases hxy with ⟨k1, hk1⟩
        rcases hy with ⟨k2, hk2⟩
        have hx2 : (p : Int) ∣ x * x := ⟨k1 - (p : Int) * (k2 * k2), by
          have hyy : y * y = (p : Int) * ((p : Int) * (k2 * k2)) := by
            rw [hk2, Int.mul_assoc, Int.mul_left_comm k2 (p : Int) k2, ← Int.mul_assoc]
          rw [Int.mul_sub]; omega⟩
        exact (int_prime_dvd_mul hp hx2).elim id id
      · exfalso
        have hx : ¬ ((p : Int) ∣ x) := by
          intro hdx
          apply hy
          rcases hxy with ⟨k1, hk1⟩
          rcases hdx with ⟨k2, hk2⟩
          have hy2 : (p : Int) ∣ y * y := ⟨k1 - (p : Int) * (k2 * k2), by
            have hxx : x * x = (p : Int) * ((p : Int) * (k2 * k2)) := by
              rw [hk2, Int.mul_assoc, Int.mul_left_comm k2 (p : Int) k2, ← Int.mul_assoc]
            rw [Int.mul_sub]; omega⟩
          exact (int_prime_dvd_mul hp hy2).elim id id
        let m : Nat := (p - 1) / 2
        have hm2 : 2 * m = p - 1 := by omega
        have hpow_congr : ∀ k : Nat, (p : Int) ∣ ((x * x) ^ k - (-(y * y)) ^ k) := by
          intro k
          induction k with
          | zero => exact ⟨0, by rw [Int.pow_zero, Int.pow_zero, Int.sub_self, Int.mul_zero]⟩
          | succ r ih =>
            rcases ih with ⟨q1, hq1⟩
            rcases hxy with ⟨q2, hq2⟩
            refine ⟨q1 * (x * x) + (-(y * y)) ^ r * q2, ?_⟩
            have h1 : (x * x) ^ (r + 1) - (-(y * y)) ^ (r + 1) =
                ((x * x) ^ r - (-(y * y)) ^ r) * (x * x) + (-(y * y)) ^ r * (x * x + y * y) := by
              rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_add, Int.mul_neg]; omega
            rw [h1, hq1, hq2, Int.mul_add, Int.mul_assoc,
                Int.mul_left_comm (p : Int) ((-(y * y)) ^ r) q2]
        have hneg_pow : ∀ (k : Nat) (z : Int), (-z) ^ k = (-1 : Int) ^ k * z ^ k := by
          intro k z
          induction k with
          | zero => rw [Int.pow_zero, Int.pow_zero, Int.pow_zero, Int.mul_one]
          | succ r ih =>
            have hmz : -z = (-1 : Int) * z := by omega
            rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, hmz,
                Int.mul_assoc ((-1 : Int) ^ r), Int.mul_left_comm (z ^ r) (-1) z, ← Int.mul_assoc]
        have hneg1_odd : (-1 : Int) ^ m = -1 := by
          have hm_eq : m = 2 * (m / 2) + 1 := by omega
          have heven : ∀ t : Nat, (-1 : Int) ^ (2 * t) = 1 := by
            intro t
            induction t with
            | zero => rfl
            | succ s ihs =>
              have : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
              rw [this, Int.pow_succ, Int.pow_succ, ihs]; rfl
          rw [hm_eq, Int.pow_succ, heven]; rfl
        have hsq_pow : ∀ (k : Nat) (z : Int), (z * z) ^ k = z ^ (2 * k) := by
          intro k z
          induction k with
          | zero => rw [Nat.mul_zero, Int.pow_zero, Int.pow_zero]
          | succ r ih =>
            have : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
            rw [this, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]
        have hcm := hpow_congr m
        rw [hneg_pow m (y * y), hneg1_odd, hsq_pow m x, hsq_pow m y, hm2] at hcm
        have hfx := fermat_little_int hp hx
        have hfy := fermat_little_int hp hy
        rcases hcm with ⟨q1, hq1⟩
        rcases hfx with ⟨q2, hq2⟩
        rcases hfy with ⟨q3, hq3⟩
        have hp2 : (p : Int) ∣ (2 : Int) := ⟨q1 - q2 - q3, by
          rw [Int.mul_sub, Int.mul_sub]
          have : (-1 : Int) * y ^ (p - 1) = -(y ^ (p - 1)) := by omega
          rw [this] at hq1
          omega⟩
        have hnat2 : p ∣ 2 := Int.ofNat_dvd.mp hp2
        have hle2 := Nat.le_of_dvd (by decide) hnat2
        omega
    · rintro ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩
      refine ⟨(p : Int) * (kx * kx + ky * ky), ?_⟩
      rw [hkx, hky, Int.mul_add,
          Int.mul_assoc (p : Int) kx, Int.mul_left_comm kx (p : Int) kx, ← Int.mul_assoc (p : Int) (p : Int),
          Int.mul_assoc (p : Int) ky, Int.mul_left_comm ky (p : Int) ky, ← Int.mul_assoc (p : Int) (p : Int),
          Int.mul_assoc, Int.mul_assoc, ← Int.mul_add]
  · intro r
    constructor
    · rintro ⟨⟨kv, hkv⟩, q, hq⟩
      have hre := congrArg GaussInt.re hq
      have him := congrArg GaussInt.im hq
      dsimp [gSub, gOfInt, gMul] at hre him
      match kv with
      | 0 =>
        change r - 1 = (p : Int) * q.re - 0 * q.im at hre
        left; exact ⟨q.re, by omega⟩
      | 1 =>
        change r - (-1) = (p : Int) * q.re - 0 * q.im at hre
        right; exact ⟨q.re, by omega⟩
      | 2 =>
        change 0 - 1 = (p : Int) * q.im + 0 * q.re at him
        have h1 : (p : Int) ∣ (-1 : Int) := ⟨q.im, by omega⟩
        have hnat : p ∣ 1 := Int.ofNat_dvd_left.mp h1
        have := Nat.le_of_dvd (by decide) hnat
        omega
      | 3 =>
        change 0 - (-1) = (p : Int) * q.im + 0 * q.re at him
        have h1 : (p : Int) ∣ (1 : Int) := ⟨q.im, by omega⟩
        have hnat : p ∣ 1 := Int.ofNat_dvd.mp h1
        have := Nat.le_of_dvd (by decide) hnat
        omega
      | _ + 4 => omega
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · refine ⟨⟨0, by decide⟩, ⟨k, 0⟩, ?_⟩
        change ({ re := r - 1, im := 0 - 0 } : GaussInt) =
          { re := (p : Int) * k - 0 * 0, im := (p : Int) * 0 + 0 * k }
        have hre : r - 1 = (p : Int) * k - 0 * 0 := by omega
        have him : (0 : Int) - 0 = (p : Int) * 0 + 0 * k := by omega
        rw [hre, him]
      · refine ⟨⟨1, by decide⟩, ⟨k, 0⟩, ?_⟩
        change ({ re := r - (-1), im := 0 - 0 } : GaussInt) =
          { re := (p : Int) * k - 0 * 0, im := (p : Int) * 0 + 0 * k }
        have hre : r - (-1) = (p : Int) * k - 0 * 0 := by omega
        have him : (0 : Int) - 0 = (p : Int) * 0 + 0 * k := by omega
        rw [hre, him]
  · let t : Nat := p / 4
    have hp_eq : p = 4 * t + 3 := by omega
    rw [hp_eq]
    have h1 : (4 * t + 3 - 1) / 2 = 2 * t + 1 := by omega
    have h2 : (4 * t + 3 + 1) / 2 = 2 * t + 2 := by omega
    have h3 : ((4 * t + 3) * (4 * t + 3) - 1) / 4 = 4 * (t * t) + 6 * t + 2 := by
      have hexp : (4 * t + 3) * (4 * t + 3) = 16 * (t * t) + 24 * t + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h4 : 4 * t * (4 * t) = 16 * (t * t) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm t 4 t, ← Nat.mul_assoc]
        rw [h4]; omega
      rw [hexp]; omega
    rw [h1, h2, h3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h4 : 2 * t * (2 * t) = 4 * (t * t) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm t 2 t, ← Nat.mul_assoc]
    rw [h4]; omega

end OMA.S_mo_513170

theorem OMA.solution : type_of% @OMA.S_mo_513170.main :=
  ⟨OMA.S_mo_513170.part1_ray_class_index,
   OMA.S_mo_513170.part2a_totient_bound,
   OMA.S_mo_513170.part2b_index_divergence,
   OMA.S_mo_513170.part3a_split_prime,
   OMA.S_mo_513170.part3b_inert_prime⟩
