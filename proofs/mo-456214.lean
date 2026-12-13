import OMAStatements.S_mo_456214

namespace OMA.S_mo_456214.Proof

private lemma grp_mul_left_cancel (G : GroupData) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.inv_mul]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.inv_mul]
    _ = c := G.one_mul c

private lemma grp_inv_inv (G : GroupData) (a : G.Carrier) : G.inv (G.inv a) = a :=
  grp_mul_left_cancel G (a := G.inv a) (by rw [G.mul_inv, G.inv_mul])

private lemma grp_inv_mul (G : GroupData) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) :=
  grp_mul_left_cancel G (a := G.mul a b) (by
    rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv])

private lemma ab_neg_zero (A : AbData) : A.neg A.zero = A.zero := by
  calc
    A.neg A.zero = A.add A.zero (A.neg A.zero) := (A.zero_add _).symm
    _ = A.zero := A.add_neg A.zero

private lemma abNsmul_zero (A : AbData) (k : Nat) : abNsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp [abNsmul, A.zero_add, ih]

private lemma abZsmul_zero (A : AbData) (z : Int) : abZsmul A z A.zero = A.zero := by
  cases z with
  | ofNat k => exact abNsmul_zero A k
  | negSucc k => simp [abZsmul, abNsmul_zero, ab_neg_zero]

private lemma abListSum_eq_zero (A : AbData) (l : List A.Carrier)
    (h : ∀ x ∈ l, x = A.zero) : abListSum A l = A.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [abListSum]
    rw [h x (List.Mem.head _), A.zero_add]
    exact ih (fun y hy => h y (List.Mem.tail _ hy))

private lemma abFinSum_eq_zero (A : AbData) {m : Nat} (f : Fin m → A.Carrier)
    (h : ∀ i, f i = A.zero) : abFinSum A f = A.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [abFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, A.zero_add]
    exact ih (fun i => f i.succ) (fun i => h i.succ)

private lemma abFinSum_congr (A : AbData) {m : Nat} {f g : Fin m → A.Carrier}
    (h : ∀ i, f i = g i) : abFinSum A f = abFinSum A g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [abFinSum]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h i.succ)]

private lemma list_map_congr {α β : Type} {f g : α → β} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

private lemma fin_exists_list_all {α : Type} {m : Nat} {P : Fin m → α → Prop}
    (h : ∀ i : Fin m, ∃ S : List α, ∀ x, x ∉ S → P i x) :
    ∃ S : List α, ∀ (i : Fin m) (x : α), x ∉ S → P i x := by
  induction m with
  | zero => exact ⟨[], fun i => Fin.elim0 i⟩
  | succ m ih =>
    rcases h ⟨0, Nat.zero_lt_succ m⟩ with ⟨S0, hS0⟩
    rcases ih (fun i => h i.succ) with ⟨S1, hS1⟩
    refine ⟨S0 ++ S1, fun i x hx => ?_⟩
    have hx0 : x ∉ S0 := fun h0 => hx (List.mem_append.mpr (Or.inl h0))
    have hx1 : x ∉ S1 := fun h1 => hx (List.mem_append.mpr (Or.inr h1))
    cases i using Fin.cases with
    | zero => exact hS0 x hx0
    | succ j => exact hS1 j x hx1

private abbrev intGroup : GroupData where
  Carrier := Int
  one := 0
  mul := (· + ·)
  inv := (- ·)
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_inv := Int.add_right_neg
  inv_mul := Int.add_left_neg

private abbrev intAb : AbData where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg

private def realLineCx : FreeCocompactComplex intGroup where
  rk
    | 0 => 1
    | 1 => 1
    | _ => 0
  bdry
    | 0, _, _ => [(1, 1), (0, -1)]
    | _ + 1, j, _ => Fin.elim0 j

private lemma int_eq_of_diff_zero {a b : Int}
    (h : (a + 0) + (-(b + 0) + 0) + 0 = 0) : a = b := by
  omega

private lemma int_const_of_step {f : Int → Int} (hstep : ∀ h : Int, f (h + 1) = f h) :
    ∀ h : Int, f h = f 0 := by
  intro h
  cases h with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [h1, hstep, ih]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = (0 : Int) := by decide
      rw [← hstep (Int.negSucc 0), h1]
    | succ n ih =>
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [← hstep (Int.negSucc (n + 1)), h1, ih]

private def intListMax : List Int → Int
  | [] => 0
  | x :: xs => max x (intListMax xs)

private lemma int_le_listMax (S : List Int) : ∀ x ∈ S, x ≤ intListMax S := by
  induction S with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    cases hx with
    | head =>
      simp only [intListMax]
      omega
    | tail _ hy =>
      have h1 := ih x hy
      simp only [intListMax]
      omega

private lemma int_succ_listMax_not_mem (S : List Int) : intListMax S + 1 ∉ S := by
  intro hmem
  have hle := int_le_listMax S (intListMax S + 1) hmem
  omega

end OMA.S_mo_456214.Proof

open OMA.S_mo_456214 OMA.S_mo_456214.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_456214.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Cochain isomorphism for induced modules
    intro G A X n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- psiMap lands in compactly supported cochains
      intro φ
      have hEach : ∀ i : Fin (X.rk n),
          ∃ S : List G.Carrier, ∀ h : G.Carrier, h ∉ S → psiMap X A n φ h i = A.zero := by
        intro i
        rcases (φ i).property with ⟨Si, hSi⟩
        refine ⟨Si.map G.inv, fun h hh => ?_⟩
        apply hSi (G.inv h)
        intro hmem
        apply hh
        exact List.mem_map.mpr ⟨G.inv h, hmem, grp_inv_inv G h⟩
      rcases fin_exists_list_all hEach with ⟨S, hS⟩
      exact ⟨S, fun h i hh => hS i h hh⟩
    · -- psiMap is injective
      intro φ₁ φ₂ heq i h
      have h1 := heq (G.inv h) i
      simp only [psiMap, grp_inv_inv] at h1
      exact h1
    · -- psiMap is surjective onto compactly supported cochains
      intro Φ hΦ
      rcases hΦ with ⟨S, hS⟩
      refine ⟨fun i => ⟨fun h => Φ (G.inv h) i, ?_⟩, ?_⟩
      · refine ⟨S.map G.inv, fun h hh => ?_⟩
        apply hS (G.inv h) i
        intro hmem
        apply hh
        exact List.mem_map.mpr ⟨G.inv h, hmem, grp_inv_inv G h⟩
      · intro h i
        simp only [psiMap, grp_inv_inv]
    · -- homIndCobdry preserves finite support
      intro φ j
      have hEach : ∀ i : Fin (X.rk n),
          ∃ S : List G.Carrier, ∀ h : G.Carrier, h ∉ S →
            ∀ gm ∈ X.bdry n j i, (φ i).val (G.mul (G.inv gm.1) h) = A.zero := by
        intro i
        rcases (φ i).property with ⟨Si, hSi⟩
        refine ⟨(X.bdry n j i).flatMap (fun gm => Si.map (G.mul gm.1)), fun h hh gm hgm => ?_⟩
        apply hSi (G.mul (G.inv gm.1) h)
        intro hmem
        apply hh
        refine List.mem_flatMap.mpr ⟨gm, hgm, List.mem_map.mpr ⟨G.mul (G.inv gm.1) h, hmem, ?_⟩⟩
        rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      rcases fin_exists_list_all hEach with ⟨S, hS⟩
      refine ⟨S, fun h hh => ?_⟩
      unfold homIndCobdry
      apply abFinSum_eq_zero
      intro i
      apply abListSum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨gm, hgm, rfl⟩
      simp only [indLeftAct]
      rw [hS i h hh gm hgm]
      exact abZsmul_zero A gm.2
    · -- Coboundary equivariance: cellCobdry (psiMap φ) h j = homIndCobdry φ j (h⁻¹)
      intro φ h j
      unfold cellCobdry homIndCobdry
      apply abFinSum_congr
      intro i
      congr 1
      apply list_map_congr
      intro gm _
      simp only [psiMap, indLeftAct, grp_inv_mul]
  · -- Part 2: Homological counterpart via coinduced modules and locally finite chains
    intro G A X n
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- coindRightAct is a right G-action
      intro f g₁ g₂ h
      simp only [coindRightAct, grp_inv_mul, G.mul_assoc]
    · -- thetaMap is injective
      intro f₁ f₂ heq i h
      exact heq h i
    · -- thetaMap is surjective
      intro c
      exact ⟨fun i h => c h i, fun _ _ => rfl⟩
    · -- Boundary equivariance
      intro f h i
      rfl
  · -- Part 3: Concrete realization on G = Z acting on X = R with A = Z
    refine ⟨intGroup, rfl, intAb, rfl, realLineCx,
      fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · -- H^0(Z; Z) ≠ 0: constant 0-cochain φ(0) = 1 is a nonzero 0-cocycle
      refine ⟨fun _ => (1 : Int), ?_, ⟨0, Nat.zero_lt_succ 0⟩, by decide⟩
      intro j
      change ((1 : Int) + 0) + (-(1 + 0) + 0) + 0 = 0
      decide
    · -- H_c^0(R; Z) = 0: every compactly supported 0-cocycle vanishes identically
      intro Φ hΦ hcocycle
      rcases hΦ with ⟨S, hS⟩
      have hstep : ∀ h : Int, Φ (h + 1) ⟨0, Nat.zero_lt_succ 0⟩ = Φ h ⟨0, Nat.zero_lt_succ 0⟩ := by
        intro h
        have h0 := hcocycle h ⟨0, Nat.zero_lt_succ 0⟩
        change (Φ (h + 1) ⟨0, Nat.zero_lt_succ 0⟩ + 0) +
          (-(Φ (h + 0) ⟨0, Nat.zero_lt_succ 0⟩ + 0) + 0) + 0 = 0 at h0
        have hz : h + (0 : Int) = h := Int.add_zero h
        rw [hz] at h0
        exact int_eq_of_diff_zero h0
      have hconst := int_const_of_step (f := fun h => Φ h ⟨0, Nat.zero_lt_succ 0⟩) hstep
      have hzero : Φ 0 ⟨0, Nat.zero_lt_succ 0⟩ = 0 := by
        rw [← hconst (intListMax S + 1)]
        exact hS (intListMax S + 1) ⟨0, Nat.zero_lt_succ 0⟩ (int_succ_listMax_not_mem S)
      intro h i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi, hconst h, hzero]
    · -- H_1^{lf}(R; Z) ≠ 0: constant locally finite 1-chain c(h, 0) = 1 is a nonzero 1-cycle
      refine ⟨fun _ _ => (1 : Int), ?_, 0, ⟨0, Nat.zero_lt_succ 0⟩, by decide⟩
      intro h i
      change ((1 : Int) + 0) + (-(1 + 0) + 0) + 0 = 0
      decide
    · -- H_1(Z; Z[Z]) = 0: every finitely supported 1-cycle vanishes identically
      intro c hc hcycle
      rcases hc with ⟨S, hS⟩
      have hstep : ∀ h : Int, c (h + 1) ⟨0, Nat.zero_lt_succ 0⟩ = c h ⟨0, Nat.zero_lt_succ 0⟩ := by
        intro h
        have h0 := hcycle (h + 1) ⟨0, Nat.zero_lt_succ 0⟩
        change (c ((h + 1) + (-1)) ⟨0, Nat.zero_lt_succ 0⟩ + 0) +
          (-(c ((h + 1) + (-0)) ⟨0, Nat.zero_lt_succ 0⟩ + 0) + 0) + 0 = 0 at h0
        have h1 : (h + 1) + (-1 : Int) = h := by omega
        have h2 : (h + 1) + (-0 : Int) = h + 1 := by omega
        rw [h1, h2] at h0
        exact (int_eq_of_diff_zero h0).symm
      have hconst := int_const_of_step (f := fun h => c h ⟨0, Nat.zero_lt_succ 0⟩) hstep
      have hzero : c 0 ⟨0, Nat.zero_lt_succ 0⟩ = 0 := by
        rw [← hconst (intListMax S + 1)]
        exact hS (intListMax S + 1) ⟨0, Nat.zero_lt_succ 0⟩ (int_succ_listMax_not_mem S)
      intro h j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      rw [hj, hconst h, hzero]
