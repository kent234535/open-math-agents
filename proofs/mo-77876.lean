import OMAStatements.S_mo_77876

namespace OMA.S_mo_77876

/-!
## 1. Finite Integer Sums and Modular Arithmetic Helpers
-/

private theorem finSum_zero (g : Nat) : finSum g (fun _ => 0) = 0 := by
  induction g with
  | zero => rfl
  | succ g ih =>
      dsimp only [finSum]
      rw [ih]
      rfl

private theorem finSum_congr {g : Nat} {f h : Fin g → Int} (heq : ∀ i, f i = h i) :
    finSum g f = finSum g h := by
  induction g with
  | zero => rfl
  | succ g ih =>
      dsimp only [finSum]
      rw [ih (fun i => heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), heq ⟨g, Nat.lt_succ_self g⟩]

private theorem finSum_add (g : Nat) (f h : Fin g → Int) :
    finSum g (fun i => f i + h i) = finSum g f + finSum g h := by
  induction g with
  | zero => rfl
  | succ g ih =>
      dsimp only [finSum]
      rw [ih]
      omega

private theorem finSum_neg (g : Nat) (f : Fin g → Int) :
    finSum g (fun i => -f i) = -finSum g f := by
  induction g with
  | zero => rfl
  | succ g ih =>
      dsimp only [finSum]
      rw [ih]
      omega

private theorem finSum_mul_left (g : Nat) (c : Int) (f : Fin g → Int) :
    finSum g (fun i => c * f i) = c * finSum g f := by
  induction g with
  | zero =>
      dsimp only [finSum]
      exact (Int.mul_zero c).symm
  | succ g ih =>
      dsimp only [finSum]
      rw [ih, Int.mul_add]

private theorem finSum_single (g : Nat) (k : Fin g) (c : Int) :
    finSum g (fun i => if i = k then c else 0) = c := by
  induction g with
  | zero => exact False.elim (Nat.not_lt_zero k.val k.isLt)
  | succ g ih =>
      dsimp only [finSum]
      if hkg : k.val = g then
        have hlast : (⟨g, Nat.lt_succ_self g⟩ : Fin (g + 1)) = k := Fin.ext hkg.symm
        rw [if_pos hlast]
        have hrest : finSum g (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (g + 1)) = k then c else 0) = 0 := by
          rw [finSum_congr (h := fun _ => 0)]
          · exact finSum_zero g
          · intro i
            have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (g + 1)) ≠ k := by
              intro heq
              have hv : i.val = k.val := congrArg Fin.val heq
              have hi := i.isLt
              omega
            rw [if_neg hne]
        rw [hrest, Int.zero_add]
      else
        have hlt : k.val < g := by omega
        have hne_last : (⟨g, Nat.lt_succ_self g⟩ : Fin (g + 1)) ≠ k := by
          intro heq
          have hv : g = k.val := congrArg Fin.val heq
          omega
        rw [if_neg hne_last, Int.add_zero]
        have hrest : finSum g (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (g + 1)) = k then c else 0) =
                     finSum g (fun i => if i = ⟨k.val, hlt⟩ then c else 0) := by
          apply finSum_congr
          intro i
          if hik : i = ⟨k.val, hlt⟩ then
            have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (g + 1)) = k := by
              apply Fin.ext
              exact (congrArg Fin.val hik : i.val = k.val)
            rw [if_pos h1, if_pos hik]
          else
            have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (g + 1)) ≠ k := by
              intro heq
              apply hik
              apply Fin.ext
              exact (congrArg Fin.val heq : i.val = k.val)
            rw [if_neg h1, if_neg hik]
        rw [hrest]
        exact ih ⟨k.val, hlt⟩

private theorem mod_add_zero {a b m : Int} (ha : a % m = 0) (hb : b % m = 0) :
    (a + b) % m = 0 := by
  rw [Int.add_emod, ha, hb, Int.add_zero, Int.zero_emod]

private theorem mod_sub_zero {a b m : Int} (ha : a % m = 0) (hb : b % m = 0) :
    (a - b) % m = 0 := by
  rw [Int.sub_emod, ha, hb, Int.sub_self, Int.zero_emod]

private theorem mod_mul_left_zero {a b m : Int} (ha : a % m = 0) :
    (a * b) % m = 0 := by
  rw [Int.mul_emod, ha, Int.zero_mul, Int.zero_emod]

private theorem mod_mul_right_zero {a b m : Int} (hb : b % m = 0) :
    (a * b) % m = 0 := by
  rw [Int.mul_emod, hb, Int.mul_zero, Int.zero_emod]

private theorem mod_neg_zero_iff {a m : Int} : (-a) % m = 0 ↔ a % m = 0 := by
  constructor
  · intro h
    have h1 : (0 - (-a)) % m = 0 := mod_sub_zero (Int.zero_emod m) h
    have h2 : (0 : Int) - (-a) = a := by omega
    rw [h2] at h1
    exact h1
  · intro h
    have h1 : (0 - a) % m = 0 := mod_sub_zero (Int.zero_emod m) h
    have h2 : (0 : Int) - a = -a := by omega
    rw [h2] at h1
    exact h1

private theorem mod_eq_of_sub_mod_zero {a b m : Int} (h : (a - b) % m = 0) :
    a % m = b % m := by
  have heq : a = (a - b) + b := by omega
  conv => lhs; rw [heq]
  rw [Int.add_emod, h, Int.zero_add, Int.emod_emod]

private theorem finSum_mod_zero (g : Nat) (m : Int) (f : Fin g → Int)
    (hf : ∀ i, f i % m = 0) : finSum g f % m = 0 := by
  induction g with
  | zero => exact Int.zero_emod m
  | succ g ih =>
      dsimp only [finSum]
      exact mod_add_zero
        (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
            (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (hf ⟨g, Nat.lt_succ_self g⟩)

/-!
## 2. Part 1: Symplectic Riemann Form, Basis Identities, and Principal Polarization
-/

private theorem riemannForm_self (g : Nat) (x : LatticeVec g) :
    riemannForm g x x = 0 := by
  unfold riemannForm
  rw [finSum_congr (h := fun _ => 0)]
  · exact finSum_zero g
  · intro i
    rw [Int.mul_comm (x.v i) (x.u i), Int.sub_self]

private theorem riemannForm_skew (g : Nat) (x y : LatticeVec g) :
    riemannForm g x y = -riemannForm g y x := by
  unfold riemannForm
  rw [← finSum_neg]
  apply finSum_congr
  intro i
  rw [Int.mul_comm (y.u i) (x.v i), Int.mul_comm (y.v i) (x.u i)]
  omega

private theorem riemannForm_add_left (g : Nat) (x₁ x₂ y : LatticeVec g) :
    riemannForm g (lAdd x₁ x₂) y = riemannForm g x₁ y + riemannForm g x₂ y := by
  unfold riemannForm lAdd
  dsimp only
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [Int.add_mul, Int.add_mul]
  omega

private theorem riemannForm_smul_left (g : Nat) (c : Int) (x y : LatticeVec g) :
    riemannForm g (lSmul c x) y = c * riemannForm g x y := by
  unfold riemannForm lSmul
  dsimp only
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_sub]

private theorem riemannForm_basisF_right (g : Nat) (x : LatticeVec g) (k : Fin g) :
    riemannForm g x (basisF g k) = x.u k := by
  unfold riemannForm basisF
  dsimp only
  have h1 : finSum g (fun i => x.u i * (if i = k then 1 else 0) - x.v i * 0) =
            finSum g (fun i => if i = k then x.u k else 0) := by
    apply finSum_congr
    intro i
    rw [Int.mul_zero, Int.sub_zero]
    if hik : i = k then
      subst hik
      rw [if_pos rfl, if_pos rfl, Int.mul_one]
    else
      rw [if_neg hik, if_neg hik, Int.mul_zero]
  rw [h1]
  exact finSum_single g k (x.u k)

private theorem riemannForm_basisE_right (g : Nat) (x : LatticeVec g) (k : Fin g) :
    riemannForm g x (basisE g k) = -x.v k := by
  unfold riemannForm basisE
  dsimp only
  have h1 : finSum g (fun i => x.u i * 0 - x.v i * (if i = k then 1 else 0)) =
            finSum g (fun i => if i = k then -x.v k else 0) := by
    apply finSum_congr
    intro i
    rw [Int.mul_zero, Int.zero_sub]
    if hik : i = k then
      subst hik
      rw [if_pos rfl, if_pos rfl, Int.mul_one]
    else
      rw [if_neg hik, if_neg hik, Int.mul_zero]
      rfl
  rw [h1]
  exact finSum_single g k (-x.v k)

private theorem riemannForm_basisEF (g : Nat) (i j : Fin g) :
    riemannForm g (basisE g i) (basisF g j) = (if i = j then 1 else 0) := by
  rw [riemannForm_basisF_right]
  dsimp only [basisE]
  if hij : i = j then
    rw [if_pos hij, if_pos hij.symm]
  else
    have hji : j ≠ i := fun h => hij h.symm
    rw [if_neg hij, if_neg hji]

private theorem riemannForm_basisEE (g : Nat) (i j : Fin g) :
    riemannForm g (basisE g i) (basisE g j) = 0 := by
  rw [riemannForm_basisE_right]
  rfl

private theorem riemannForm_basisFF (g : Nat) (i j : Fin g) :
    riemannForm g (basisF g i) (basisF g j) = 0 := by
  rw [riemannForm_basisF_right]
  rfl

private theorem dualEval_polMap (g : Nat) (y x : LatticeVec g) :
    dualEval g (polMap g y) x = riemannForm g x y := by
  unfold dualEval polMap riemannForm
  dsimp only
  apply finSum_congr
  intro i
  rw [Int.mul_comm (y.v i) (x.u i), Int.neg_mul, Int.mul_comm (y.u i) (x.v i)]
  omega

private theorem polInv_polMap (g : Nat) (y : LatticeVec g) :
    polInv g (polMap g y) = y := by
  cases y with | mk yu yv =>
  unfold polInv polMap
  dsimp only
  congr 1
  funext i
  exact Int.neg_neg (yu i)

private theorem polMap_polInv (g : Nat) (ℓ : DualVec g) :
    polMap g (polInv g ℓ) = ℓ := by
  cases ℓ with | mk la lb =>
  unfold polMap polInv
  dsimp only
  congr 1
  funext i
  exact Int.neg_neg (lb i)

/-!
## 3. Part 2: Twisted Weil Pairing = Exponential of Riemann Form, Well-Definedness & Non-Degeneracy
-/

private theorem twistedWeil_eq_expRiemann (g n : Nat) (x y : LatticeVec g) :
    twistedWeil g n x y = expRiemannOnNTorsion g n x y := by
  unfold twistedWeil canonicalWeil expRiemannOnNTorsion
  rw [dualEval_polMap]

private theorem twistedWeil_level_one (g : Nat) (x y : LatticeVec g) :
    twistedWeil g 1 x y = 0 := by
  rw [twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  exact Int.emod_one _

private theorem twistedWeil_smul_n (g n : Nat) (x y : LatticeVec g) :
    twistedWeil g n (lSmul (Int.ofNat n) x) y = 0 := by
  rw [twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  rw [riemannForm_smul_left]
  exact Int.mul_emod_right (Int.ofNat n) (riemannForm g x y)

private theorem twistedWeil_self (g n : Nat) (x : LatticeVec g) :
    twistedWeil g n x x = 0 := by
  rw [twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  rw [riemannForm_self]
  exact Int.zero_emod _

private theorem twistedWeil_congr (g n : Nat) (x x' y y' : LatticeVec g)
    (hx : LatticeCong g n x x') (hy : LatticeCong g n y y') :
    twistedWeil g n x y = twistedWeil g n x' y' := by
  rw [twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  apply mod_eq_of_sub_mod_zero
  have hdiff : riemannForm g x y - riemannForm g x' y' =
      finSum g (fun i =>
        ((x.u i - x'.u i) * y.v i + x'.u i * (y.v i - y'.v i)) -
        ((x.v i - x'.v i) * y.u i + x'.v i * (y.u i - y'.u i))) := by
    unfold riemannForm
    have hsub : finSum g (fun i => x.u i * y.v i - x.v i * y.u i) -
                finSum g (fun i => x'.u i * y'.v i - x'.v i * y'.u i) =
                finSum g (fun i => (x.u i * y.v i - x.v i * y.u i) +
                                   (-(x'.u i * y'.v i - x'.v i * y'.u i))) := by
      rw [finSum_add, finSum_neg]
      omega
    rw [hsub]
    apply finSum_congr
    intro i
    rw [Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.mul_sub]
    omega
  rw [hdiff]
  apply finSum_mod_zero
  intro i
  obtain ⟨hxu, hxv⟩ := hx i
  obtain ⟨hyu, hyv⟩ := hy i
  exact mod_sub_zero
    (mod_add_zero (mod_mul_left_zero hxu) (mod_mul_right_zero hyv))
    (mod_add_zero (mod_mul_left_zero hxv) (mod_mul_right_zero hyu))

private theorem twistedWeil_add_left (g n : Nat) (x₁ x₂ y : LatticeVec g) :
    twistedWeil g n (lAdd x₁ x₂) y =
    (twistedWeil g n x₁ y + twistedWeil g n x₂ y) % Int.ofNat n := by
  rw [twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  rw [riemannForm_add_left, Int.add_emod]

private theorem twistedWeil_skew_mod (g n : Nat) (x y : LatticeVec g) :
    (twistedWeil g n x y + twistedWeil g n y x) % Int.ofNat n = 0 := by
  rw [twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  rw [← Int.add_emod, riemannForm_skew g y x]
  have h0 : riemannForm g x y + -riemannForm g x y = 0 := by omega
  rw [h0]
  exact Int.zero_emod _

private theorem twistedWeil_zero_left (g n : Nat) (y : LatticeVec g) :
    twistedWeil g n (lZero g) y = 0 := by
  rw [twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion riemannForm lZero
  dsimp only
  rw [finSum_congr (h := fun _ => 0)]
  · rw [finSum_zero]
    exact Int.zero_emod _
  · intro i
    rw [Int.zero_mul, Int.zero_mul, Int.sub_self]

private theorem latticeCong_refl (g n : Nat) (y : LatticeVec g) :
    LatticeCong g n y y := by
  intro i
  rw [Int.sub_self, Int.sub_self]
  exact ⟨Int.zero_emod _, Int.zero_emod _⟩

private theorem twistedWeil_nondegenerate (g n : Nat) (x : LatticeVec g) :
    (∀ y : LatticeVec g, twistedWeil g n x y = 0) ↔ LatticeCong g n x (lZero g) := by
  constructor
  · intro horth i
    have hF := horth (basisF g i)
    rw [twistedWeil_eq_expRiemann] at hF
    unfold expRiemannOnNTorsion at hF
    rw [riemannForm_basisF_right] at hF
    have hE := horth (basisE g i)
    rw [twistedWeil_eq_expRiemann] at hE
    unfold expRiemannOnNTorsion at hE
    rw [riemannForm_basisE_right] at hE
    have hxv : x.v i % Int.ofNat n = 0 := mod_neg_zero_iff.mp hE
    dsimp only [lZero]
    rw [Int.sub_zero, Int.sub_zero]
    exact ⟨hF, hxv⟩
  · intro hcong y
    rw [twistedWeil_congr g n x (lZero g) y y hcong (latticeCong_refl g n y)]
    exact twistedWeil_zero_left g n y

/-!
## 4. Part 3: Tate-Module Level Compatibility
-/

private theorem tate_level_compat (g m n : Nat) (x y : LatticeVec g)
    (hm : 0 < m) (hn : 0 < n) :
    (Int.ofNat m * twistedWeil g (m * n) x y) % Int.ofNat (m * n) =
    Int.ofNat m * twistedWeil g n x y := by
  rw [twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  let a : Int := riemannForm g x y
  let M : Int := Int.ofNat m
  let N : Int := Int.ofNat n
  have hMN_eq : Int.ofNat (m * n) = M * N := rfl
  rw [hMN_eq]
  have hM_pos : 0 < M := Int.ofNat_lt.mpr hm
  have hN_pos : 0 < N := Int.ofNat_lt.mpr hn
  have hN_ne : N ≠ 0 := by omega
  have h1 : (M * (a % (M * N))) % (M * N) = (M * a) % (M * N) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have h2 : (M * a) % (M * N) = (M * (a % N)) % (M * N) := by
    apply mod_eq_of_sub_mod_zero
    have hdiv : a - a % N = N * (a / N) := by
      have hed : a % N = a - N * (a / N) := Int.emod_def a N
      omega
    have hsub : M * a - M * (a % N) = (M * N) * (a / N) := by
      rw [← Int.mul_sub, hdiv, ← Int.mul_assoc]
    rw [hsub]
    exact Int.mul_emod_right (M * N) (a / N)
  have hrem_nn : 0 ≤ a % N := Int.emod_nonneg a hN_ne
  have hrem_lt : a % N < N := Int.emod_lt_of_pos a hN_pos
  have hprod_nn : 0 ≤ M * (a % N) := Int.mul_nonneg (Int.le_of_lt hM_pos) hrem_nn
  have hprod_lt : M * (a % N) < M * N := by
    have hdiff : 0 < N - a % N := by omega
    have hpos : 0 < M * (N - a % N) := Int.mul_pos hM_pos hdiff
    have hsub : M * (N - a % N) = M * N - M * (a % N) := Int.mul_sub M N (a % N)
    omega
  rw [h1, h2]
  exact Int.emod_eq_of_lt hprod_nn hprod_lt

/-!
## 5. Part 4 & Part 5: `Sp(2g, Z)` Invariance and Non-Principal Sharpness Contrast
-/

private theorem symplectic_preserves_twistedWeil (g n : Nat) (T : SymplecticEndo g)
    (x y : LatticeVec g) :
    twistedWeil g n (T.toFun x) (T.toFun y) = twistedWeil g n x y := by
  rw [twistedWeil_eq_expRiemann, twistedWeil_eq_expRiemann]
  unfold expRiemannOnNTorsion
  rw [T.preserves_form]

private theorem sp2Shear_nontrivial :
    sp2Shear.toFun (basisF 1 ⟨0, by decide⟩) ≠ basisF 1 ⟨0, by decide⟩ := by
  intro heq
  have hu := congrArg (fun v => v.u ⟨0, by decide⟩) heq
  dsimp only [sp2Shear, basisF] at hu
  omega

private theorem nonprincipal_basisE_nonzero_mod2 :
    ¬ LatticeCong 1 2 (basisE 1 ⟨0, by decide⟩) (lZero 1) := by
  intro hcong
  have h0 := (hcong ⟨0, by decide⟩).1
  dsimp only [basisE, lZero] at h0
  rw [if_pos rfl] at h0
  change ((1 : Int) - 0) % 2 = 0 at h0
  omega

private theorem nonprincipal_weil_degenerate (y : LatticeVec 1) :
    polarizedWeil 1 (fun _ => 2) 2 (basisE 1 ⟨0, by decide⟩) y = 0 := by
  unfold polarizedWeil polarizedForm basisE
  change (0 + 2 * ((if (⟨0, by decide⟩ : Fin 1) = ⟨0, by decide⟩ then (1 : Int) else 0) *
                   y.v ⟨0, by decide⟩ - 0 * y.u ⟨0, by decide⟩)) % 2 = 0
  rw [if_pos rfl, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.zero_add]
  exact Int.mul_emod_right 2 (y.v ⟨0, by decide⟩)

end OMA.S_mo_77876

theorem OMA.solution : type_of% @OMA.S_mo_77876.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro g x y
      exact ⟨OMA.S_mo_77876.riemannForm_self g x, OMA.S_mo_77876.riemannForm_skew g x y⟩
    · intro g x₁ x₂ y c
      exact ⟨OMA.S_mo_77876.riemannForm_add_left g x₁ x₂ y,
             OMA.S_mo_77876.riemannForm_smul_left g c x₁ y⟩
    · intro g i j
      exact ⟨OMA.S_mo_77876.riemannForm_basisEF g i j,
             OMA.S_mo_77876.riemannForm_basisEE g i j,
             OMA.S_mo_77876.riemannForm_basisFF g i j⟩
    · intro g y ℓ x
      exact ⟨OMA.S_mo_77876.dualEval_polMap g y x,
             OMA.S_mo_77876.polInv_polMap g y,
             OMA.S_mo_77876.polMap_polInv g ℓ⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro g n x y
      exact ⟨OMA.S_mo_77876.twistedWeil_eq_expRiemann g n x y,
             OMA.S_mo_77876.twistedWeil_level_one g x y,
             OMA.S_mo_77876.twistedWeil_smul_n g n x y,
             OMA.S_mo_77876.twistedWeil_self g n x⟩
    · intro g n x x' y y' _ hx hy
      exact OMA.S_mo_77876.twistedWeil_congr g n x x' y y' hx hy
    · intro g n x₁ x₂ y _
      exact ⟨OMA.S_mo_77876.twistedWeil_add_left g n x₁ x₂ y,
             OMA.S_mo_77876.twistedWeil_skew_mod g n x₁ y⟩
    · intro g n x _
      exact OMA.S_mo_77876.twistedWeil_nondegenerate g n x
  · intro g m n x y hm hn
    exact OMA.S_mo_77876.tate_level_compat g m n x y hm hn
  · exact ⟨OMA.S_mo_77876.symplectic_preserves_twistedWeil,
           OMA.S_mo_77876.sp2Shear_nontrivial⟩
  · exact ⟨OMA.S_mo_77876.nonprincipal_basisE_nonzero_mod2,
           OMA.S_mo_77876.nonprincipal_weil_degenerate⟩
