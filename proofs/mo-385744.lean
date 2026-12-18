import OMAStatements.S_mo_385744

-- Problem: Negative cyclic homology of the group algebra of discrete groups (mo-385744)
-- First-principles proof of OMA.S_mo_385744.main.

open OMA.S_mo_385744

/-! ## Section 1: Pillar 1 — Cyclic Nerve Conjugacy-Class Decomposition -/

private theorem g_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem g_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h := G.mul_one (G.inv (G.inv a))
  rw [← G.inv_mul a, ← G.mul_assoc, G.inv_mul, G.one_mul] at h
  exact h.symm

private theorem g_inv_mul_rev (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 := G.inv_mul (G.mul a b)
  have h2 := congrArg (fun z => G.mul z (G.mul (G.inv b) (G.inv a))) h1
  rw [G.one_mul, G.mul_assoc, G.mul_assoc a b, ← G.mul_assoc b (G.inv b),
    G.mul_inv, G.one_mul, G.mul_inv, G.mul_one] at h2
  exact h2

private theorem isConj_refl (G : GroupData) (x : G.carrier) : IsConj G x x :=
  ⟨G.one, by rw [G.one_mul, g_inv_one, G.mul_one]⟩

private theorem isConj_symm (G : GroupData) {x y : G.carrier} (h : IsConj G x y) :
    IsConj G y x := by
  rcases h with ⟨g, rfl⟩
  refine ⟨G.inv g, ?_⟩
  rw [g_inv_inv, ← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc,
    G.inv_mul, G.mul_one]

private theorem isConj_trans (G : GroupData) {x y z : G.carrier}
    (h1 : IsConj G x y) (h2 : IsConj G y z) : IsConj G x z := by
  rcases h1 with ⟨g1, rfl⟩
  rcases h2 with ⟨g2, rfl⟩
  refine ⟨G.mul g2 g1, ?_⟩
  rw [g_inv_mul_rev, G.mul_assoc g2 g1 x, ← G.mul_assoc (G.mul g2 (G.mul g1 x)),
    G.mul_assoc g2 (G.mul g1 x) (G.inv g1)]

private theorem isConj_swap_mul (G : GroupData) (a b : G.carrier) :
    IsConj G (G.mul a b) (G.mul b a) :=
  ⟨b, by rw [G.mul_assoc b (G.mul a b), G.mul_assoc a b, G.mul_inv, G.mul_one]⟩

private theorem prodFin_congr (G : GroupData) :
    ∀ {m : Nat} {u v : Fin m → G.carrier}, (∀ i, u i = v i) → prodFin G u = prodFin G v
  | 0, _, _, _ => rfl
  | m + 1, u, v, h => by
    change G.mul (prodFin G _) (u ⟨m, Nat.lt_succ_self m⟩) =
      G.mul (prodFin G _) (v ⟨m, Nat.lt_succ_self m⟩)
    rw [prodFin_congr G (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
      h ⟨m, Nat.lt_succ_self m⟩]

private theorem prodFin_mul_head (G : GroupData) :
    ∀ {m : Nat} (a : G.carrier) (v : Fin (m + 1) → G.carrier),
      prodFin G (fun j : Fin (m + 1) =>
        if j.val = 0 then G.mul a (v ⟨0, Nat.zero_lt_succ m⟩) else v j) =
      G.mul a (prodFin G v)
  | 0, a, v => by
    simp only [prodFin, G.one_mul, ite_true]
  | m + 1, a, v => by
    change G.mul
      (prodFin G (fun j : Fin (m + 1) =>
        if j.val = 0 then G.mul a (v ⟨0, Nat.zero_lt_succ (m + 1)⟩)
        else v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (if m + 1 = 0 then G.mul a (v ⟨0, Nat.zero_lt_succ (m + 1)⟩)
       else v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
      G.mul a (G.mul (prodFin G (fun i : Fin (m + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
    have hlast : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
    rw [if_neg hlast]
    have ih := prodFin_mul_head G a (fun i : Fin (m + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [ih, G.mul_assoc]

private theorem prodFin_cons (G : GroupData) :
    ∀ {m : Nat} (a : G.carrier) (v : Fin m → G.carrier),
      prodFin G (fun j : Fin (m + 1) =>
        if h0 : j.val = 0 then a
        else v ⟨j.val - 1, by omega⟩) =
      G.mul a (prodFin G v)
  | 0, a, _ => by
    simp only [prodFin, G.one_mul, G.mul_one, dite_true]
  | m + 1, a, v => by
    change G.mul
      (prodFin G (fun j : Fin (m + 1) =>
        if h0 : j.val = 0 then a
        else v ⟨j.val - 1, by omega⟩))
      (if h0 : m + 1 = 0 then a else v ⟨m + 1 - 1, by omega⟩) =
      G.mul a (G.mul (prodFin G (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m, Nat.lt_succ_self m⟩))
    have hlast : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
    rw [dif_neg hlast]
    have ih := prodFin_cons G a (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hpref : prodFin G (fun j : Fin (m + 1) =>
        if h0 : j.val = 0 then a else v ⟨j.val - 1, by omega⟩) =
        prodFin G (fun j : Fin (m + 1) =>
          if h0 : j.val = 0 then a
          else (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val - 1, by omega⟩) := by
      apply prodFin_congr
      intro j
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj]
    rw [hpref, ih, G.mul_assoc]
    rfl

private theorem faceInner_prod (G : GroupData) :
    ∀ {n : Nat} (i : Fin (n + 1)) (v : CycSimplex G (n + 1)),
      simplexProd G (faceInner G i v) = simplexProd G v
  | 0, i, v => by
    have hi : i.val = 0 := by omega
    simp only [simplexProd, prodFin, faceInner, hi, G.one_mul]
    simp
  | n + 1, i, v => by
    by_cases hlast : i.val = n + 1
    · change G.mul (prodFin G (fun j : Fin (n + 1) => faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
          (faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        G.mul (G.mul (prodFin G (fun j : Fin (n + 1) =>
            v ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩))
          (v ⟨n + 1, Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))⟩))
          (v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩)
      have h1 : faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
          G.mul (v ⟨n + 1, by omega⟩) (v ⟨n + 2, by omega⟩) := by
        simp [faceInner, hlast]
      have hpref : prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          prodFin G (fun j : Fin (n + 1) =>
            v ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩) := by
        apply prodFin_congr
        intro j
        have hj : j.val < i.val := by omega
        simp [faceInner, hj]
      rw [h1, hpref, ← G.mul_assoc]
    · have hi_lt : i.val < n + 1 := by omega
      change G.mul (prodFin G (fun j : Fin (n + 1) => faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
          (faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) =
        G.mul (prodFin G (fun j : Fin (n + 2) => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
          (v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩)
      have h1 : faceInner G i v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
          v ⟨n + 2, Nat.lt_succ_self (n + 2)⟩ := by
        have hnotlt : ¬ (n + 1 < i.val) := by omega
        have hnoteq : ¬ (n + 1 = i.val) := by omega
        simp [faceInner, hnotlt, hnoteq]
      have hpref : prodFin G (fun j : Fin (n + 1) =>
          faceInner G i v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
          simplexProd G (faceInner G ⟨i.val, hi_lt⟩
            (fun j : Fin (n + 2) => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) := by
        apply prodFin_congr
        intro j
        simp only [faceInner]
      rw [h1, hpref, faceInner_prod G ⟨i.val, hi_lt⟩]
      rfl

private theorem faceLast_conj (G : GroupData) {n : Nat} (v : CycSimplex G (n + 1)) :
    IsConj G (simplexProd G v) (simplexProd G (faceLast G v)) := by
  have h1 : simplexProd G (faceLast G v) =
      G.mul (v ⟨n + 1, Nat.lt_succ_self _⟩)
            (prodFin G (fun i : Fin (n + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
    have hcongr : simplexProd G (faceLast G v) =
        prodFin G (fun j : Fin (n + 1) =>
          if j.val = 0 then G.mul (v ⟨n + 1, Nat.lt_succ_self _⟩) (v ⟨0, Nat.zero_lt_succ (n + 1)⟩)
          else v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
      apply prodFin_congr
      intro j
      rfl
    rw [hcongr]
    exact prodFin_mul_head G (v ⟨n + 1, Nat.lt_succ_self _⟩)
      (fun i : Fin (n + 1) => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  rw [h1]
  exact isConj_swap_mul G _ _

private theorem cycOp_conj (G : GroupData) {n : Nat} (v : CycSimplex G n) :
    IsConj G (simplexProd G v) (simplexProd G (cycOp G v)) := by
  have h1 : simplexProd G (cycOp G v) =
      G.mul (v ⟨n, Nat.lt_succ_self n⟩)
            (prodFin G (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
    have hcongr : simplexProd G (cycOp G v) =
        prodFin G (fun j : Fin (n + 1) =>
          if h0 : j.val = 0 then v ⟨n, Nat.lt_succ_self n⟩
          else v ⟨j.val - 1, by omega⟩) := by
      apply prodFin_congr
      intro j
      rfl
    rw [hcongr]
    exact prodFin_cons G (v ⟨n, Nat.lt_succ_self n⟩)
      (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  rw [h1]
  exact isConj_swap_mul G _ _

private theorem extraDeg_prod (G : GroupData) {n : Nat} (v : CycSimplex G n) :
    simplexProd G (extraDeg G v) = simplexProd G v := by
  have h1 : simplexProd G (extraDeg G v) = G.mul G.one (prodFin G v) := by
    have hcongr : simplexProd G (extraDeg G v) =
        prodFin G (fun j : Fin (n + 2) =>
          if h0 : j.val = 0 then G.one else v ⟨j.val - 1, by omega⟩) := by
      apply prodFin_congr
      intro j
      rfl
    rw [hcongr]
    exact prodFin_cons G G.one v
  rw [h1, G.one_mul]
  rfl

/-! ## Section 2: Pillar 2 — Mixed Complexes & Negative Cyclic Differential -/

private theorem qvec_add_zero (V : QVec) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private theorem cast_zero (M : MixedComplex) {a b : Int} (h : a = b) :
    (h ▸ (M.deg a).zero : (M.deg b).Carrier) = (M.deg b).zero := by
  cases h; rfl

private theorem cast_add (M : MixedComplex) {a b : Int} (h : a = b)
    (x y : (M.deg a).Carrier) :
    (h ▸ (M.deg a).add x y : (M.deg b).Carrier) =
      (M.deg b).add (h ▸ x) (h ▸ y) := by
  cases h; rfl

private theorem cast_trans (M : MixedComplex) {a b c : Int} (h1 : a = b) (h2 : b = c)
    (x : (M.deg a).Carrier) :
    (h2 ▸ (h1 ▸ x) : (M.deg c).Carrier) = ((h1.trans h2) ▸ x : (M.deg c).Carrier) := by
  cases h1; cases h2; rfl

private theorem cast_b (M : MixedComplex) {a b : Int} (h : a = b)
    (x : (M.deg (a + 1)).Carrier) :
    (h ▸ (M.b a).toFun x : (M.deg b).Carrier) =
      (M.b b).toFun ((congrArg (· + 1) h) ▸ x) := by
  cases h; rfl

private theorem cast_B (M : MixedComplex) {a b : Int} (h : a = b)
    (x : (M.deg a).Carrier) :
    ((congrArg (· + 1) h) ▸ (M.B a).toFun x : (M.deg (b + 1)).Carrier) =
      (M.B b).toFun (h ▸ x) := by
  cases h; rfl

private theorem bB_anticomm_cast (M : MixedComplex) {a b : Int} (hab : a + 1 = b)
    (u : (M.deg b).Carrier) :
    (M.deg b).add ((M.b b).toFun ((M.B b).toFun u))
      (hab ▸ (M.B a).toFun ((M.b a).toFun (hab.symm ▸ u))) = (M.deg b).zero := by
  subst hab
  exact M.bB_anticomm a u

private theorem negCycD_sq_zero (M : MixedComplex) (n : Int)
    (x : NegCycChain M (n + 1 + 1)) (k : Nat) :
    negCycD M n (negCycD M (n + 1) x) k = negCycZero M n k := by
  cases k with
  | zero =>
    simp only [negCycD, negCycZero]
    have h1 : negCycDeg (n + 1) 0 = negCycDeg n 0 + 1 := by dsimp [negCycDeg]; omega
    have h2 : negCycDeg (n + 1 + 1) 0 = negCycDeg (n + 1) 0 + 1 := by dsimp [negCycDeg]; omega
    rw [cast_b M h1, cast_trans M h2 (congrArg (· + 1) h1)]
    exact M.b_sq (negCycDeg n 0) _
  | succ k =>
    cases k with
    | zero =>
      simp only [negCycD, negCycZero]
      have h1 : negCycDeg (n + 1) 1 = negCycDeg n 1 + 1 := by dsimp [negCycDeg]; omega
      have h2 : negCycDeg (n + 1 + 1) 1 = negCycDeg (n + 1) 1 + 1 := by dsimp [negCycDeg]; omega
      have h3 : negCycDeg (n + 1 + 1) 0 + 1 = negCycDeg (n + 1) 1 := by dsimp [negCycDeg]; omega
      have h5 : negCycDeg (n + 1) 0 + 1 = negCycDeg n 1 := by dsimp [negCycDeg]; omega
      have h6 : negCycDeg (n + 1 + 1) 0 = negCycDeg (n + 1) 0 + 1 := by dsimp [negCycDeg]; omega
      rw [cast_add M h1, (M.b (negCycDeg n 1)).map_add]
      have hbb : (M.b (negCycDeg n 1)).toFun
          (h1 ▸ (M.b (negCycDeg (n + 1) 1)).toFun (h2 ▸ x 1)) =
          (M.deg (negCycDeg n 1)).zero := by
        rw [cast_b M h1, cast_trans M h2 (congrArg (· + 1) h1)]
        exact M.b_sq (negCycDeg n 1) _
      rw [hbb, (M.deg (negCycDeg n 1)).zero_add]
      have harg : negCycDeg (n + 1 + 1) 0 = negCycDeg n 1 := by dsimp [negCycDeg]; omega
      have hterm1 : (M.b (negCycDeg n 1)).toFun
          (h1 ▸ (h3 ▸ (M.B (negCycDeg (n + 1 + 1) 0)).toFun (x 0))) =
          (M.b (negCycDeg n 1)).toFun ((M.B (negCycDeg n 1)).toFun (harg ▸ x 0)) := by
        rw [cast_trans M h3 h1]
        have hB := cast_B M harg (x 0)
        rw [← hB]
      rw [hterm1]
      have hanti := bB_anticomm_cast M h5 (harg ▸ x 0)
      rw [cast_trans M harg h5.symm] at hanti
      exact hanti
    | succ k =>
      simp only [negCycD, negCycZero]
      have h1 : negCycDeg (n + 1) (k + 2) = negCycDeg n (k + 2) + 1 := by dsimp [negCycDeg]; omega
      have h2 : negCycDeg (n + 1 + 1) (k + 2) = negCycDeg (n + 1) (k + 2) + 1 := by
        dsimp [negCycDeg]; omega
      have h3 : negCycDeg (n + 1 + 1) (k + 1) + 1 = negCycDeg (n + 1) (k + 2) := by
        dsimp [negCycDeg]; omega
      have h5 : negCycDeg (n + 1) (k + 1) + 1 = negCycDeg n (k + 2) := by
        dsimp [negCycDeg]; omega
      have h6 : negCycDeg (n + 1 + 1) (k + 1) = negCycDeg (n + 1) (k + 1) + 1 := by
        dsimp [negCycDeg]; omega
      have h7 : negCycDeg (n + 1 + 1) k + 1 = negCycDeg (n + 1) (k + 1) := by
        dsimp [negCycDeg]; omega
      rw [cast_add M h1, (M.b (negCycDeg n (k + 2))).map_add]
      have hbb : (M.b (negCycDeg n (k + 2))).toFun
          (h1 ▸ (M.b (negCycDeg (n + 1) (k + 2))).toFun (h2 ▸ x (k + 2))) =
          (M.deg (negCycDeg n (k + 2))).zero := by
        rw [cast_b M h1, cast_trans M h2 (congrArg (· + 1) h1)]
        exact M.b_sq (negCycDeg n (k + 2)) _
      rw [hbb, (M.deg (negCycDeg n (k + 2))).zero_add]
      rw [(M.B (negCycDeg (n + 1) (k + 1))).map_add, cast_add M h5]
      have hBB : h5 ▸ (M.B (negCycDeg (n + 1) (k + 1))).toFun
          (h7 ▸ (M.B (negCycDeg (n + 1 + 1) k)).toFun (x k)) =
          (M.deg (negCycDeg n (k + 2))).zero := by
        rw [← cast_B M h7, cast_trans M (congrArg (· + 1) h7) h5]
        have heq := M.B_sq (negCycDeg (n + 1 + 1) k) (x k)
        rw [heq, cast_zero]
      rw [hBB, qvec_add_zero]
      have harg : negCycDeg (n + 1 + 1) (k + 1) = negCycDeg n (k + 2) := by
        dsimp [negCycDeg]; omega
      have hterm1 : (M.b (negCycDeg n (k + 2))).toFun
          (h1 ▸ (h3 ▸ (M.B (negCycDeg (n + 1 + 1) (k + 1))).toFun (x (k + 1)))) =
          (M.b (negCycDeg n (k + 2))).toFun
            ((M.B (negCycDeg n (k + 2))).toFun (harg ▸ x (k + 1))) := by
        rw [cast_trans M h3 h1]
        have hB := cast_B M harg (x (k + 1))
        rw [← hB]
      rw [hterm1]
      have hanti := bB_anticomm_cast M h5 (harg ▸ x (k + 1))
      rw [cast_trans M harg h5.symm] at hanti
      exact hanti

private theorem negCycD_of_B_zero (M : MixedComplex)
    (hB0 : ∀ (m : Int) (u : (M.deg m).Carrier), (M.B m).toFun u = (M.deg (m + 1)).zero)
    (n : Int) (y : NegCycChain M (n + 1)) (k : Nat) :
    negCycD M n y k =
      (M.b (negCycDeg n k)).toFun
        ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k = negCycDeg n k + 1) ▸ y k) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [negCycD]
    rw [hB0, cast_zero, qvec_add_zero]

private theorem elliptic_sector (M : MixedComplex)
    (hB0 : ∀ (m : Int) (u : (M.deg m).Carrier), (M.B m).toFun u = (M.deg (m + 1)).zero) :
    (∀ (n : Int) (x : NegCycChain M n),
      IsNegCycCycle M n x ↔ ∀ k : Nat, IsHochCycle M (negCycDeg n k) (x k)) ∧
    (∀ (n : Int) (x : NegCycChain M n),
      IsNegCycBdry M n x → ∀ k : Nat, IsHochBdry M (negCycDeg n k) (x k)) ∧
    (∀ (n : Int) (y : NegCycChain M (n + 1)) (x : NegCycChain M n),
      (∀ k : Nat, negCycD M n y k = x k) ↔
      ∀ k : Nat, (M.b (negCycDeg n k)).toFun
        ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k = negCycDeg n k + 1) ▸ y k) = x k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x
    constructor
    · intro hx k
      have hk := hx k
      rw [negCycD_of_B_zero M hB0] at hk
      have hdeg : negCycDeg (n - 1) k = negCycDeg n k - 1 := by dsimp [negCycDeg]; omega
      have hcast := cast_b M hdeg
        ((by dsimp [negCycDeg]; omega : negCycDeg (n - 1 + 1) k = negCycDeg (n - 1) k + 1) ▸
          ((by dsimp [negCycDeg]; omega : negCycDeg n k = negCycDeg (n - 1 + 1) k) ▸ x k))
      have h0 : hdeg ▸ (M.b (negCycDeg (n - 1) k)).toFun
          ((by dsimp [negCycDeg]; omega : negCycDeg (n - 1 + 1) k = negCycDeg (n - 1) k + 1) ▸
            ((by dsimp [negCycDeg]; omega : negCycDeg n k = negCycDeg (n - 1 + 1) k) ▸ x k)) =
          (M.deg (negCycDeg n k - 1)).zero := by
        rw [hk, cast_zero]
      rw [hcast, cast_trans M, cast_trans M] at h0
      exact h0
    · intro hx k
      rw [negCycD_of_B_zero M hB0]
      have hdeg : negCycDeg n k - 1 = negCycDeg (n - 1) k := by dsimp [negCycDeg]; omega
      have h0 : hdeg ▸ (M.b (negCycDeg n k - 1)).toFun
          ((by omega : negCycDeg n k = (negCycDeg n k - 1) + 1) ▸ x k) =
          (M.deg (negCycDeg (n - 1) k)).zero := by
        rw [hx k, cast_zero]
      rw [cast_b M hdeg, cast_trans M] at h0
      rw [cast_trans M]
      exact h0
  · intro n x ⟨y, hy⟩ k
    have hk := hy k
    rw [negCycD_of_B_zero M hB0] at hk
    exact ⟨_, hk⟩
  · intro n y x
    constructor
    · intro h k; rw [← negCycD_of_B_zero M hB0]; exact h k
    · intro h k; rw [negCycD_of_B_zero M hB0]; exact h k

/-! ## Section 3: Pillar 3 — Complete Concrete Calculation for `ℚ[ℤ]` -/

private theorem laurentDeg_zero_of_ne {d : Int} (h0 : d ≠ 0) (h1 : d ≠ 1)
    (u : (laurentDeg d).Carrier) : u = (laurentDeg d).zero := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k =>
      cases k with
      | zero => exact absurd rfl h1
      | succ _ => cases u; rfl
  | negSucc _ => cases u; rfl

private theorem laurent_negCycD_zero_at_0 (m n : Int)
    (y : NegCycChain (laurentMixed m) (n + 1)) :
    negCycD (laurentMixed m) n y 0 = (laurentDeg (negCycDeg n 0)).zero := rfl

private theorem laurent_b_zero (m d : Int) (u : ((laurentMixed m).deg (d + 1)).Carrier) :
    ((laurentMixed m).b d).toFun u = ((laurentMixed m).deg d).zero := rfl

private theorem laurent_negCycD_succ (m n : Int)
    (y : NegCycChain (laurentMixed m) (n + 1)) (k : Nat) :
    negCycD (laurentMixed m) n y (k + 1) =
      ((by dsimp [negCycDeg]; omega : negCycDeg (n + 1) k + 1 = negCycDeg n (k + 1)) ▸
        ((laurentMixed m).B (negCycDeg (n + 1) k)).toFun (y k)) := by
  simp only [negCycD]
  rw [laurent_b_zero, ((laurentMixed m).deg (negCycDeg n (k + 1))).zero_add]

private theorem laurent0_B_zero (d : Int) (u : ((laurentMixed 0).deg d).Carrier) :
    ((laurentMixed 0).B d).toFun u = ((laurentMixed 0).deg (d + 1)).zero := by
  cases d with
  | ofNat k =>
    cases k with
    | zero =>
      exact Rat.zero_mul (u : Rat)
    | succ _ => rfl
  | negSucc _ => rfl

private theorem laurent0_negCycD_eq_zero (n : Int)
    (y : NegCycChain (laurentMixed 0) (n + 1)) (k : Nat) :
    negCycD (laurentMixed 0) n y k = ((laurentMixed 0).deg (negCycDeg n k)).zero := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [laurent_negCycD_succ, laurent0_B_zero, cast_zero (laurentMixed 0)]

private theorem laurent0_le_one (n : Int) (hn : n ≤ 1) :
    ∃ x : NegCycChain (laurentMixed 0) n,
      IsNegCycCycle (laurentMixed 0) n x ∧ ¬ IsNegCycBdry (laurentMixed 0) n x := by
  let k0 : Nat := Int.toNat ((1 - n) / 2)
  have hk0_eq : (k0 : Int) = (1 - n) / 2 := by
    dsimp [k0]; omega
  have hdeg : negCycDeg n k0 = 0 ∨ negCycDeg n k0 = 1 := by
    dsimp [negCycDeg]; omega
  have hrat : (laurentMixed 0).deg (negCycDeg n k0) = ratVec := by
    rcases hdeg with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  let x : NegCycChain (laurentMixed 0) n := fun k =>
    if hk : k = k0 then
      (hk.symm ▸ (congrArg QVec.Carrier hrat.symm ▸ (1 : ratVec.Carrier)))
    else
      ((laurentMixed 0).deg (negCycDeg n k)).zero
  refine ⟨x, ?_, ?_⟩
  · intro k
    exact laurent0_negCycD_eq_zero (n - 1) _ k
  · rintro ⟨y, hy⟩
    have hk := hy k0
    rw [laurent0_negCycD_eq_zero] at hk
    dsimp only [x] at hk
    rw [dif_pos rfl] at hk
    have h01 : (0 : Rat) = 1 := by
      have hzero : ∀ {V W : QVec} (h : V = W), (congrArg QVec.Carrier h) ▸ V.zero = W.zero := by
        intro V W h; subst h; rfl
      have hcancel : ∀ {V W : QVec} (h : V = W) (r : W.Carrier),
          (congrArg QVec.Carrier h) ▸ (congrArg QVec.Carrier h.symm ▸ r) = r := by
        intro V W h r; subst h; rfl
      have hcast := congrArg (fun z => (congrArg QVec.Carrier hrat) ▸ z) hk
      rw [hzero hrat, hcancel hrat (1 : ratVec.Carrier)] at hcast
      exact hcast
    exact absurd h01 (by decide)

private theorem laurent0_ge_two (n : Int) (hn : 2 ≤ n)
    (x : NegCycChain (laurentMixed 0) n) (k : Nat) :
    x k = negCycZero (laurentMixed 0) n k := by
  have h0 : negCycDeg n k ≠ 0 := by dsimp [negCycDeg]; omega
  have h1 : negCycDeg n k ≠ 1 := by dsimp [negCycDeg]; omega
  exact laurentDeg_zero_of_ne h0 h1 (x k)

private theorem int_rat_ne_zero {m : Int} (hm : m ≠ 0) : (m : Rat) ≠ 0 := by
  intro h
  have hnum : ((m : Rat)).num = (0 : Rat).num := congrArg Rat.num h
  exact hm hnum

private def toRat0 {m d : Int} (hd : d = 0) (u : ((laurentMixed m).deg d).Carrier) : Rat := by
  subst hd; exact u

private def fromRat0 {m d : Int} (hd : d = 0) (r : Rat) : ((laurentMixed m).deg d).Carrier := by
  subst hd; exact r

private def toRat1 {m d : Int} (hd : d = 1) (u : ((laurentMixed m).deg d).Carrier) : Rat := by
  subst hd; exact u

private def fromRat1 {m d : Int} (hd : d = 1) (r : Rat) : ((laurentMixed m).deg d).Carrier := by
  subst hd; exact r

private theorem negCycDeg_shift_one {n : Int} {k : Nat} (hk : negCycDeg (n + 1) k = 0) :
    negCycDeg n (k + 1) = 1 := by
  dsimp [negCycDeg] at hk ⊢; omega

private theorem laurent_B_of_ne_zero (m : Int) {d : Int} (hd : d ≠ 0)
    (u : ((laurentMixed m).deg d).Carrier) :
    ((laurentMixed m).B d).toFun u = ((laurentMixed m).deg (d + 1)).zero := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hd
    | succ _ => rfl
  | negSucc _ => rfl

private theorem laurent_negCycD_succ_of_ne_zero (m n : Int)
    (y : NegCycChain (laurentMixed m) (n + 1)) (k : Nat)
    (hne : negCycDeg (n + 1) k ≠ 0) :
    negCycD (laurentMixed m) n y (k + 1) = ((laurentMixed m).deg (negCycDeg n (k + 1))).zero := by
  simp only [negCycD]
  have hB : ((laurentMixed m).B (negCycDeg (n + 1) k)).toFun (y k) =
      ((laurentMixed m).deg (negCycDeg (n + 1) k + 1)).zero :=
    laurent_B_of_ne_zero m hne (y k)
  rw [laurent_b_zero, hB, cast_zero (laurentMixed m), ((laurentMixed m).deg (negCycDeg n (k + 1))).zero_add]

private theorem laurent_negCycD_succ_at_zero (m n : Int)
    (y : NegCycChain (laurentMixed m) (n + 1)) (k : Nat)
    (hk0 : negCycDeg (n + 1) k = 0) (hk1 : negCycDeg n (k + 1) = 1) :
    negCycD (laurentMixed m) n y (k + 1) =
      fromRat1 (m := m) hk1 ((m : Rat) * toRat0 (m := m) hk0 (y k)) := by
  simp only [negCycD]
  rw [laurent_b_zero, ((laurentMixed m).deg (negCycDeg n (k + 1))).zero_add]
  have hgen : ∀ (d0 d1 : Int) (hd0 : d0 = 0) (hd1 : d1 = 1) (h01 : d0 + 1 = d1)
      (u : ((laurentMixed m).deg d0).Carrier),
      (h01 ▸ ((laurentMixed m).B d0).toFun u : ((laurentMixed m).deg d1).Carrier) =
        fromRat1 (m := m) hd1 ((m : Rat) * toRat0 (m := m) hd0 u) := by
    intro d0 d1 hd0 hd1 h01 u
    subst hd0; subst hd1
    rfl
  exact hgen _ _ hk0 hk1 _ (y k)

private theorem toRat1_fromRat1 {m d : Int} (hd : d = 1) (r : Rat) :
    toRat1 (m := m) hd (fromRat1 (m := m) hd r) = r := by
  subst hd; rfl

private theorem fromRat1_toRat1 {m d : Int} (hd : d = 1) (u : ((laurentMixed m).deg d).Carrier) :
    fromRat1 (m := m) hd (toRat1 (m := m) hd u) = u := by
  subst hd; rfl

private theorem toRat0_fromRat0 {m d : Int} (hd : d = 0) (r : Rat) :
    toRat0 (m := m) hd (fromRat0 (m := m) hd r) = r := by
  subst hd; rfl

private theorem toRat1_zero {m d : Int} (hd : d = 1) :
    toRat1 (m := m) hd ((laurentMixed m).deg d).zero = 0 := by
  subst hd; rfl

private theorem eq_zero_of_toRat0 {m d : Int} (hd : d = 0) (u : ((laurentMixed m).deg d).Carrier)
    (h : toRat0 (m := m) hd u = 0) : u = ((laurentMixed m).deg d).zero := by
  subst hd; exact h

private theorem toRat0_cast {m d1 d2 : Int} (h12 : d1 = d2) (hd1 : d1 = 0) (hd2 : d2 = 0)
    (u : ((laurentMixed m).deg d1).Carrier) :
    toRat0 (m := m) hd2 (h12 ▸ u) = toRat0 (m := m) hd1 u := by
  subst h12; subst hd1; rfl

private theorem laurent_hyp_vanish (m : Int) (hm : m ≠ 0) (n : Int) (hn : n ≠ 1)
    (x : NegCycChain (laurentMixed m) n) (hx : IsNegCycCycle (laurentMixed m) n x) :
    IsNegCycBdry (laurentMixed m) n x := by
  have hmr : (m : Rat) ≠ 0 := int_rat_ne_zero hm
  let y : NegCycChain (laurentMixed m) (n + 1) := fun k =>
    if hk : negCycDeg (n + 1) k = 0 then
      fromRat0 (m := m) hk ((m : Rat)⁻¹ * toRat1 (m := m) (negCycDeg_shift_one hk) (x (k + 1)))
    else
      ((laurentMixed m).deg (negCycDeg (n + 1) k)).zero
  refine ⟨y, fun k => ?_⟩
  cases k with
  | zero =>
    rw [laurent_negCycD_zero_at_0]
    by_cases hn0 : negCycDeg n 0 = 0
    · have hc1 := hx 1
      have hdeg0 : negCycDeg (n - 1 + 1) 0 = 0 := by dsimp [negCycDeg] at hn0 ⊢; omega
      have hdeg1 : negCycDeg (n - 1) 1 = 1 := by dsimp [negCycDeg] at hn0 ⊢; omega
      rw [laurent_negCycD_succ_at_zero m (n - 1) _ 0 hdeg0 hdeg1] at hc1
      have hmul : (m : Rat) * toRat0 (m := m) hn0 (x 0) = 0 := by
        have hstep : toRat1 (m := m) hdeg1 (fromRat1 (m := m) hdeg1
            ((m : Rat) * toRat0 (m := m) hdeg0 ((by dsimp [negCycDeg]; omega : negCycDeg n 0 = negCycDeg (n - 1 + 1) 0) ▸ x 0))) =
            toRat1 (m := m) hdeg1 ((laurentMixed m).deg (negCycDeg (n - 1) 1)).zero :=
          congrArg (toRat1 (m := m) hdeg1) hc1
        rw [toRat1_fromRat1, toRat1_zero, toRat0_cast _ hn0 hdeg0] at hstep
        exact hstep
      have hx0_rat : toRat0 (m := m) hn0 (x 0) = 0 := by
        have hinv := congrArg ((m : Rat)⁻¹ * ·) hmul
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel (m : Rat) hmr, Rat.one_mul, Rat.mul_zero] at hinv
        exact hinv
      exact (eq_zero_of_toRat0 hn0 (x 0) hx0_rat).symm
    · have hn1 : negCycDeg n 0 ≠ 1 := by dsimp [negCycDeg]; omega
      exact (laurentDeg_zero_of_ne hn0 hn1 (x 0)).symm
  | succ k =>
    by_cases h1 : negCycDeg n (k + 1) = 1
    · have hk0 : negCycDeg (n + 1) k = 0 := by dsimp [negCycDeg] at h1 ⊢; omega
      rw [laurent_negCycD_succ_at_zero m n y k hk0 h1]
      have hyk : y k = fromRat0 (m := m) hk0 ((m : Rat)⁻¹ * toRat1 (m := m) h1 (x (k + 1))) := by
        dsimp only [y]
        rw [dif_pos hk0]
      rw [hyk, toRat0_fromRat0, ← Rat.mul_assoc, Rat.mul_inv_cancel (m : Rat) hmr,
        Rat.one_mul, fromRat1_toRat1]
    · have hne0 : negCycDeg (n + 1) k ≠ 0 := by dsimp [negCycDeg] at h1 ⊢; omega
      rw [laurent_negCycD_succ_of_ne_zero m n y k hne0]
      by_cases h0 : negCycDeg n (k + 1) = 0
      · have hc := hx (k + 2)
        have hdeg0 : negCycDeg (n - 1 + 1) (k + 1) = 0 := by dsimp [negCycDeg] at h0 ⊢; omega
        have hdeg1 : negCycDeg (n - 1) (k + 2) = 1 := by dsimp [negCycDeg] at h0 ⊢; omega
        rw [laurent_negCycD_succ_at_zero m (n - 1) _ (k + 1) hdeg0 hdeg1] at hc
        have hmul : (m : Rat) * toRat0 (m := m) h0 (x (k + 1)) = 0 := by
          have hstep : toRat1 (m := m) hdeg1 (fromRat1 (m := m) hdeg1
              ((m : Rat) * toRat0 (m := m) hdeg0 ((by dsimp [negCycDeg]; omega : negCycDeg n (k + 1) = negCycDeg (n - 1 + 1) (k + 1)) ▸ x (k + 1)))) =
              toRat1 (m := m) hdeg1 ((laurentMixed m).deg (negCycDeg (n - 1) (k + 2))).zero :=
            congrArg (toRat1 (m := m) hdeg1) hc
          rw [toRat1_fromRat1, toRat1_zero, toRat0_cast _ h0 hdeg0] at hstep
          exact hstep
        have hxk_rat : toRat0 (m := m) h0 (x (k + 1)) = 0 := by
          have hinv := congrArg ((m : Rat)⁻¹ * ·) hmul
          rw [← Rat.mul_assoc, Rat.inv_mul_cancel (m : Rat) hmr, Rat.one_mul, Rat.mul_zero] at hinv
          exact hinv
        exact (eq_zero_of_toRat0 h0 (x (k + 1)) hxk_rat).symm
      · exact (laurentDeg_zero_of_ne h0 h1 (x (k + 1))).symm

private theorem laurent_hyp_deg1 (m : Int) :
    IsNegCycCycle (laurentMixed m) 1 (laurentGen1 m) ∧
    ¬ IsNegCycBdry (laurentMixed m) 1 (laurentGen1 m) ∧
    (∀ (x : NegCycChain (laurentMixed m) 1),
      IsNegCycBdry (laurentMixed m) 1 x → ∀ k : Nat, x k = negCycZero (laurentMixed m) 1 k) ∧
    (∀ (x : NegCycChain (laurentMixed m) 1),
      IsNegCycCycle (laurentMixed m) 1 x →
        ∃ r : Rat, ∀ k : Nat, x k = negCycSmul (laurentMixed m) 1 r (laurentGen1 m) k) := by
  have hbdry_zero : ∀ (x : NegCycChain (laurentMixed m) 1),
      IsNegCycBdry (laurentMixed m) 1 x → ∀ k : Nat, x k = negCycZero (laurentMixed m) 1 k := by
    intro x ⟨y, hy⟩ k
    rw [← hy k]
    cases k with
    | zero => rfl
    | succ k =>
      have hne : negCycDeg (1 + 1) k ≠ 0 := by dsimp [negCycDeg]; omega
      exact laurent_negCycD_succ_of_ne_zero m 1 y k hne
  refine ⟨?_, ?_, hbdry_zero, ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      have hne : negCycDeg (1 - 1 + 1) k ≠ 0 := by dsimp [negCycDeg]; omega
      exact laurent_negCycD_succ_of_ne_zero m (1 - 1) _ k hne
  · intro hbd
    have h0 := hbdry_zero (laurentGen1 m) hbd 0
    have h10 : (1 : Rat) = 0 := h0
    exact absurd h10 (by decide)
  · intro x _
    have h1 : negCycDeg 1 0 = 1 := rfl
    let r : Rat := toRat1 (m := m) h1 (x 0)
    refine ⟨r, fun k => ?_⟩
    cases k with
    | zero =>
      dsimp only [r, toRat1, negCycSmul, laurentMixed, laurentGen1, negCycDeg]
      exact (Rat.mul_one (x 0 : Rat)).symm
    | succ k =>
      have h0 : negCycDeg 1 (k + 1) ≠ 0 := by dsimp [negCycDeg]; omega
      have h1' : negCycDeg 1 (k + 1) ≠ 1 := by dsimp [negCycDeg]; omega
      rw [laurentDeg_zero_of_ne h0 h1' (x (k + 1)),
        laurentDeg_zero_of_ne h0 h1' (negCycSmul (laurentMixed m) 1 r (laurentGen1 m) (k + 1))]

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_385744.main :=
  ⟨fun G =>
    ⟨isConj_refl G,
     fun _ _ h => isConj_symm G h,
     fun _ _ _ h1 h2 => isConj_trans G h1 h2,
     fun _ i v => faceInner_prod G i v,
     fun _ v => faceLast_conj G v,
     fun _ v => cycOp_conj G v,
     fun _ v => extraDeg_prod G v⟩,
   fun M =>
    ⟨negCycD_sq_zero M,
     fun hB0 => elliptic_sector M hB0⟩,
   ⟨laurent0_le_one,
    laurent0_ge_two,
    fun m hm =>
      ⟨laurent_hyp_vanish m hm,
       (laurent_hyp_deg1 m).1,
       (laurent_hyp_deg1 m).2.1,
       (laurent_hyp_deg1 m).2.2.1,
       (laurent_hyp_deg1 m).2.2.2⟩⟩⟩
