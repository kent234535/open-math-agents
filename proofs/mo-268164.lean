import OMAStatements.S_mo_268164

/-!
# Proof of MO-268164: Orbifold Vector Bundle from Parabolic Vector Bundle

Complete constructive first-principles proof of all four pillars using only
`Mathlib.Init`, zero `sorry`, and zero `Classical.choice` (`[propext, Quot.sound]`).
All helper declarations are `private`.
-/

open OMA.S_mo_268164

/-! ### Section 1: Basic Commutative Ring and Modular Arithmetic Lemmas -/

private theorem ring_add_zero (R : CommRingData) (a : R.Carrier) :
    R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_mul_one (R : CommRingData) (a : R.Carrier) :
    R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_mul_zero (R : CommRingData) (a : R.Carrier) :
    R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem ring_neg_zero (R : CommRingData) : R.neg R.zero = R.zero := by
  have h := R.add_left_neg R.zero
  rw [ring_add_zero] at h
  exact h

private theorem intModFin_val (N : Nat) (hN : 0 < N) (z : Int) :
    ((intModFin N hN z).val : Int) = z % (N : Int) := by
  unfold intModFin
  dsimp only
  have hge : 0 ≤ z % (N : Int) := Int.emod_nonneg z (by omega)
  omega

private theorem mod_add_one_inj {N a b : Nat} (ha : a < N) (hb : b < N)
    (h : (a + 1) % N = (b + 1) % N) : a = b := by
  if ha1 : a + 1 < N then
    rw [Nat.mod_eq_of_lt ha1] at h
    if hb1 : b + 1 < N then
      rw [Nat.mod_eq_of_lt hb1] at h; omega
    else
      have hbN : b + 1 = N := by omega
      rw [hbN, Nat.mod_self] at h; omega
  else
    have haN : a + 1 = N := by omega
    rw [haN, Nat.mod_self] at h
    if hb1 : b + 1 < N then
      rw [Nat.mod_eq_of_lt hb1] at h; omega
    else omega

private theorem intModFin_add_one (N : Nat) (hN : 0 < N) (z : Int) :
    intModFin N hN (z + 1) =
      ⟨((intModFin N hN z).val + 1) % N, Nat.mod_lt _ hN⟩ := by
  apply Fin.ext
  dsimp only
  have hz : ((intModFin N hN z).val : Int) = z % (N : Int) := intModFin_val N hN z
  have hz1 : ((intModFin N hN (z + 1)).val : Int) = (z + 1) % (N : Int) :=
    intModFin_val N hN (z + 1)
  have hadd : (z + 1) % (N : Int) = (z % (N : Int) + 1) % (N : Int) :=
    calc (z + 1) % (N : Int)
      _ = (z % (N : Int) + 1 % (N : Int)) % (N : Int) := Int.add_emod z 1 (N : Int)
      _ = (z % (N : Int) % (N : Int) + 1 % (N : Int)) % (N : Int) := by rw [Int.emod_emod]
      _ = (z % (N : Int) + 1) % (N : Int) := (Int.add_emod (z % (N : Int)) 1 (N : Int)).symm
  have hlt_z : (intModFin N hN z).val < N := (intModFin N hN z).isLt
  if hlt1 : (intModFin N hN z).val + 1 < N then
    rw [Nat.mod_eq_of_lt hlt1]
    have hlt_i : z % (N : Int) + 1 < (N : Int) := by omega
    have hge_i : 0 ≤ z % (N : Int) + 1 := by omega
    rw [Int.emod_eq_of_lt hge_i hlt_i] at hadd
    omega
  else
    have heqN : (intModFin N hN z).val + 1 = N := by omega
    rw [heqN, Nat.mod_self]
    have heqNi : z % (N : Int) + 1 = (N : Int) := by omega
    rw [heqNi, Int.emod_self] at hadd
    omega

private theorem intModFin_neg_N_add (N : Nat) (hN : 0 < N) (k : Nat) (hk : k < N) :
    intModFin N hN (-(N : Int) + (k : Int)) = ⟨k, hk⟩ := by
  apply Fin.ext
  dsimp only
  have hv := intModFin_val N hN (-(N : Int) + (k : Int))
  have hm : (-(N : Int) + (k : Int)) % (N : Int) = (k : Int) := by
    have h1 : -(N : Int) + (k : Int) = (k : Int) + (-1 : Int) * (N : Int) := by omega
    rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem intModFin_neg_nat (N m2 : Nat) (hN : 0 < N) (hm2 : 0 < m2) (hlt : m2 < N) :
    intModFin N hN (-(m2 : Int)) = ⟨N - m2, by omega⟩ := by
  have heq : -(m2 : Int) = -(N : Int) + ((N - m2 : Nat) : Int) := by omega
  rw [heq]
  exact intModFin_neg_N_add N hN (N - m2) (by omega)

/-! ### Section 2: Laurent Polynomial Operations and Helpers -/

private theorem l_ext {R : CommRingData} {f g : LaurentPoly R}
    (h : ∀ n : Int, lCoeff f n = lCoeff g n) : f = g :=
  Quotient.inductionOn₂ f g (fun _ _ h' => Quotient.sound h') h

private theorem lCoeff_zero (R : CommRingData) (n : Int) :
    lCoeff (lZero R) n = R.zero := rfl

private theorem lCoeff_add {R : CommRingData} (f g : LaurentPoly R) (n : Int) :
    lCoeff (lAdd f g) n = R.add (lCoeff f n) (lCoeff g n) :=
  Quotient.inductionOn₂ f g (fun _ _ => rfl)

private theorem lCoeff_shift {R : CommRingData} (k : Int) (f : LaurentPoly R) (n : Int) :
    lCoeff (lShift k f) n = lCoeff f (n - k) :=
  Quotient.inductionOn f (fun _ => rfl)

private def lNeg {R : CommRingData} (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => R.neg (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn, ring_neg_zero],
       fun n hn => by rw [a.zero_above n hn, ring_neg_zero]⟩)
    (fun a b (hf : ∀ m, a.coeff m = b.coeff m) => Quotient.sound fun n => by dsimp only; rw [hf n])
    f

private theorem lCoeff_neg {R : CommRingData} (f : LaurentPoly R) (n : Int) :
    lCoeff (lNeg f) n = R.neg (lCoeff f n) :=
  Quotient.inductionOn f (fun _ => rfl)

private def lSmul {R : CommRingData} (c : R.Carrier) (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => R.mul c (a.coeff n), a.lo, a.hi,
       fun n hn => by rw [a.zero_below n hn, ring_mul_zero],
       fun n hn => by rw [a.zero_above n hn, ring_mul_zero]⟩)
    (fun a b (hf : ∀ m, a.coeff m = b.coeff m) => Quotient.sound fun n => by dsimp only; rw [hf n])
    f

private theorem lCoeff_smul {R : CommRingData} (c : R.Carrier) (f : LaurentPoly R) (n : Int) :
    lCoeff (lSmul c f) n = R.mul c (lCoeff f n) :=
  Quotient.inductionOn f (fun _ => rfl)

private def lProj {R : CommRingData} (N : Nat) (hN : 0 < N) (i : Fin N) (f : LaurentPoly R) :
    LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => if intModFin N hN n = i then a.coeff n else R.zero, a.lo, a.hi,
       fun n hn => by
         if h : intModFin N hN n = i then rw [if_pos h, a.zero_below n hn]
         else rw [if_neg h],
       fun n hn => by
         if h : intModFin N hN n = i then rw [if_pos h, a.zero_above n hn]
         else rw [if_neg h]⟩)
    (fun a b (hf : ∀ m, a.coeff m = b.coeff m) => Quotient.sound fun n => by
      dsimp only
      if h : intModFin N hN n = i then rw [if_pos h, if_pos h, hf n]
      else rw [if_neg h, if_neg h])
    f

private theorem lCoeff_proj {R : CommRingData} (N : Nat) (hN : 0 < N) (i : Fin N)
    (f : LaurentPoly R) (n : Int) :
    lCoeff (lProj N hN i f) n = if intModFin N hN n = i then lCoeff f n else R.zero :=
  Quotient.inductionOn f (fun _ => rfl)

private def lMono (R : CommRingData) (m : Int) (c : R.Carrier) : LaurentPoly R :=
  Quotient.mk (laurentSetoid R)
    ⟨fun n => if n = m then c else R.zero, m, m,
     fun n hn => if_neg (by omega),
     fun n hn => if_neg (by omega)⟩

private theorem lShift_cancel {R : CommRingData} (k : Int) (f : LaurentPoly R) :
    lShift k (lShift (-k) f) = f := by
  apply l_ext; intro n
  rw [lCoeff_shift, lCoeff_shift]
  have h : n - k - -k = n := by omega
  rw [h]

private theorem lShift_cancel_left {R : CommRingData} (k : Int) (f : LaurentPoly R) :
    lShift (-k) (lShift k f) = f := by
  apply l_ext; intro n
  rw [lCoeff_shift, lCoeff_shift]
  have h : n - -k - k = n := by omega
  rw [h]

private theorem l_bounds {R : CommRingData} (f : LaurentPoly R) :
    ∃ lo hi : Int,
      (∀ n : Int, n < lo → lCoeff f n = R.zero) ∧
      (∀ n : Int, hi < n → lCoeff f n = R.zero) :=
  Quotient.inductionOn f fun a => ⟨a.lo, a.hi, a.zero_below, a.zero_above⟩

/-! ### Section 3: Concrete Graded Modules `W2Mod` and `KShiftMod` -/

private abbrev W2Carrier (R : CommRingData) (m2 : Nat) : Type :=
  { p : LaurentPoly R × LaurentPoly R // InW2 m2 p }

private abbrev W2Mod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) : GradedSMod R N hN where
  Carrier := W2Carrier R m2
  zero := ⟨(lZero R, lZero R), fun _ _ => rfl, fun _ _ => rfl⟩
  add x y := ⟨(lAdd x.val.1 y.val.1, lAdd x.val.2 y.val.2),
    fun n hn => by rw [lCoeff_add, x.property.1 n hn, y.property.1 n hn, R.zero_add],
    fun n hn => by rw [lCoeff_add, x.property.2 n hn, y.property.2 n hn, R.zero_add]⟩
  neg x := ⟨(lNeg x.val.1, lNeg x.val.2),
    fun n hn => by rw [lCoeff_neg, x.property.1 n hn, ring_neg_zero],
    fun n hn => by rw [lCoeff_neg, x.property.2 n hn, ring_neg_zero]⟩
  smul c x := ⟨(lSmul c x.val.1, lSmul c x.val.2),
    fun n hn => by rw [lCoeff_smul, x.property.1 n hn, ring_mul_zero],
    fun n hn => by rw [lCoeff_smul, x.property.2 n hn, ring_mul_zero]⟩
  actU x := ⟨(lShift 1 x.val.1, lShift 1 x.val.2),
    fun n hn => by rw [lCoeff_shift]; exact x.property.1 (n - 1) (by omega),
    fun n hn => by rw [lCoeff_shift]; exact x.property.2 (n - 1) (by omega)⟩
  proj i x := ⟨(lProj N hN i x.val.1, lProj N hN i x.val.2),
    fun n hn => by
      rw [lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, x.property.1 n hn] else rw [if_neg h],
    fun n hn => by
      rw [lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, x.property.2 n hn] else rw [if_neg h]⟩
  add_assoc x y z := Subtype.ext <| Prod.ext
    (l_ext fun n => by simp only [lCoeff_add]; exact R.add_assoc _ _ _)
    (l_ext fun n => by simp only [lCoeff_add]; exact R.add_assoc _ _ _)
  zero_add x := Subtype.ext <| Prod.ext
    (l_ext fun n => by rw [lCoeff_add, lCoeff_zero, R.zero_add])
    (l_ext fun n => by rw [lCoeff_add, lCoeff_zero, R.zero_add])
  add_comm x y := Subtype.ext <| Prod.ext
    (l_ext fun n => by simp only [lCoeff_add]; exact R.add_comm _ _)
    (l_ext fun n => by simp only [lCoeff_add]; exact R.add_comm _ _)
  add_left_neg x := Subtype.ext <| Prod.ext
    (l_ext fun n => by rw [lCoeff_add, lCoeff_neg, R.add_left_neg]; rfl)
    (l_ext fun n => by rw [lCoeff_add, lCoeff_neg, R.add_left_neg]; rfl)
  smul_add c x y := Subtype.ext <| Prod.ext
    (l_ext fun n => by simp only [lCoeff_smul, lCoeff_add]; exact R.left_distrib _ _ _)
    (l_ext fun n => by simp only [lCoeff_smul, lCoeff_add]; exact R.left_distrib _ _ _)
  smul_one x := Subtype.ext <| Prod.ext
    (l_ext fun n => by rw [lCoeff_smul, R.one_mul])
    (l_ext fun n => by rw [lCoeff_smul, R.one_mul])
  smul_mul a b x := Subtype.ext <| Prod.ext
    (l_ext fun n => by simp only [lCoeff_smul]; exact R.mul_assoc _ _ _)
    (l_ext fun n => by simp only [lCoeff_smul]; exact R.mul_assoc _ _ _)
  actU_add x y := Subtype.ext <| Prod.ext
    (l_ext fun n => by rw [lCoeff_shift, lCoeff_add, lCoeff_add, lCoeff_shift, lCoeff_shift])
    (l_ext fun n => by rw [lCoeff_shift, lCoeff_add, lCoeff_add, lCoeff_shift, lCoeff_shift])
  actU_smul c x := Subtype.ext <| Prod.ext
    (l_ext fun n => by rw [lCoeff_shift, lCoeff_smul, lCoeff_smul, lCoeff_shift])
    (l_ext fun n => by rw [lCoeff_shift, lCoeff_smul, lCoeff_smul, lCoeff_shift])
  proj_add i x y := Subtype.ext <| Prod.ext
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_add, lCoeff_add, lCoeff_proj, lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, if_neg h, R.zero_add])
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_add, lCoeff_add, lCoeff_proj, lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, if_neg h, R.zero_add])
  proj_smul i c x := Subtype.ext <| Prod.ext
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_smul, lCoeff_smul, lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, ring_mul_zero])
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_smul, lCoeff_smul, lCoeff_proj]
      if h : intModFin N hN n = i then rw [if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, ring_mul_zero])
  proj_idem i j x := by
    if hij : i = j then
      subst hij
      rw [if_pos rfl]
      exact Subtype.ext <| Prod.ext
        (l_ext fun n => by
          rw [lCoeff_proj, lCoeff_proj]
          if h : intModFin N hN n = i then rw [if_pos h, if_pos h] else rw [if_neg h, if_neg h])
        (l_ext fun n => by
          rw [lCoeff_proj, lCoeff_proj]
          if h : intModFin N hN n = i then rw [if_pos h, if_pos h] else rw [if_neg h, if_neg h])
    else
      rw [if_neg hij]
      exact Subtype.ext <| Prod.ext
        (l_ext fun n => by
          rw [lCoeff_proj, lCoeff_proj, lCoeff_zero]
          if h1 : intModFin N hN n = j then
            rw [if_pos h1, if_neg (fun h2 => hij (h2.symm.trans h1))]
          else rw [if_neg h1])
        (l_ext fun n => by
          rw [lCoeff_proj, lCoeff_proj, lCoeff_zero]
          if h1 : intModFin N hN n = j then
            rw [if_pos h1, if_neg (fun h2 => hij (h2.symm.trans h1))]
          else rw [if_neg h1])
  proj_actU i x := Subtype.ext <| Prod.ext
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_shift, lCoeff_shift, lCoeff_proj]
      have hiff : intModFin N hN n = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔
                  intModFin N hN (n - 1) = i := by
        have h1 : intModFin N hN n = intModFin N hN ((n - 1) + 1) := by
          congr 1; omega
        rw [h1, intModFin_add_one]
        constructor
        · intro heq
          exact Fin.ext (mod_add_one_inj (intModFin N hN (n - 1)).isLt i.isLt (congrArg Fin.val heq))
        · intro heq; rw [heq]
      if h : intModFin N hN (n - 1) = i then rw [if_pos (hiff.2 h), if_pos h]
      else rw [if_neg (fun h' => h (hiff.1 h')), if_neg h])
    (l_ext fun n => by
      rw [lCoeff_proj, lCoeff_shift, lCoeff_shift, lCoeff_proj]
      have hiff : intModFin N hN n = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔
                  intModFin N hN (n - 1) = i := by
        have h1 : intModFin N hN n = intModFin N hN ((n - 1) + 1) := by
          congr 1; omega
        rw [h1, intModFin_add_one]
        constructor
        · intro heq
          exact Fin.ext (mod_add_one_inj (intModFin N hN (n - 1)).isLt i.isLt (congrArg Fin.val heq))
        · intro heq; rw [heq]
      if h : intModFin N hN (n - 1) = i then rw [if_pos (hiff.2 h), if_pos h]
      else rw [if_neg (fun h' => h (hiff.1 h')), if_neg h])

private theorem W2Mod_isW2 (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsW2ModWith R N hN m2 (W2Mod R N hN m2) rfl :=
  ⟨rfl, fun _ _ => rfl,
   fun c x n => ⟨lCoeff_smul c x.val.1 n, lCoeff_smul c x.val.2 n⟩,
   fun _ => rfl,
   fun i x n => ⟨lCoeff_proj N hN i x.val.1 n, lCoeff_proj N hN i x.val.2 n⟩⟩

private theorem W2Mod_decomposed (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) :
    IsGradedDecomposed (W2Mod R N hN m2) := by
  intro x
  have hpart : ∀ (k : Nat) (hk : k ≤ N) (n : Int),
      lCoeff (modFinSum (W2Mod R N hN m2) k
        (fun i => (W2Mod R N hN m2).proj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x)).val.1 n =
        (if (intModFin N hN n).val < k then lCoeff x.val.1 n else R.zero) ∧
      lCoeff (modFinSum (W2Mod R N hN m2) k
        (fun i => (W2Mod R N hN m2).proj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x)).val.2 n =
        (if (intModFin N hN n).val < k then lCoeff x.val.2 n else R.zero) := by
    intro k
    induction k with
    | zero =>
        intro _ n
        exact ⟨by rw [if_neg (by omega)]; rfl, by rw [if_neg (by omega)]; rfl⟩
    | succ k ih =>
        intro hk n
        have ih' := ih (Nat.le_of_succ_le hk) n
        constructor
        · simp only [modFinSum]
          rw [lCoeff_add, ih'.1, lCoeff_proj]
          if hlt : (intModFin N hN n).val < k then
            have hne : intModFin N hN n ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            rw [if_pos hlt, if_neg hne, if_pos (by omega), ring_add_zero]
          else if heq : (intModFin N hN n).val = k then
            have hfin : intModFin N hN n = ⟨k, hk⟩ := Fin.ext heq
            rw [if_neg hlt, if_pos hfin, if_pos (by omega), R.zero_add]
          else
            have hne : intModFin N hN n ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
            rw [if_neg hlt, if_neg hne, if_neg (by omega), R.zero_add]
        · simp only [modFinSum]
          rw [lCoeff_add, ih'.2, lCoeff_proj]
          if hlt : (intModFin N hN n).val < k then
            have hne : intModFin N hN n ≠ ⟨k, hk⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            rw [if_pos hlt, if_neg hne, if_pos (by omega), ring_add_zero]
          else if heq : (intModFin N hN n).val = k then
            have hfin : intModFin N hN n = ⟨k, hk⟩ := Fin.ext heq
            rw [if_neg hlt, if_pos hfin, if_pos (by omega), R.zero_add]
          else
            have hne : intModFin N hN n ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
            rw [if_neg hlt, if_neg hne, if_neg (by omega), R.zero_add]
  apply Subtype.ext; apply Prod.ext
  · apply l_ext; intro n
    have h := (hpart N (Nat.le_refl N) n).1
    rw [if_pos (intModFin N hN n).isLt] at h
    exact h
  · apply l_ext; intro n
    have h := (hpart N (Nat.le_refl N) n).2
    rw [if_pos (intModFin N hN n).isLt] at h
    exact h

private abbrev KShiftMod (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    GradedSMod R N hN where
  Carrier := kShiftCarrier R m2
  zero := fun _ => R.zero
  add x y := fun j => R.add (x j) (y j)
  neg x := fun j => R.neg (x j)
  smul c x := fun j => R.mul c (x j)
  actU x := fun j => if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else R.zero
  proj i x := fun j =>
    if intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then x j else R.zero
  add_assoc _ _ _ := funext fun j => R.add_assoc _ _ _
  zero_add _ := funext fun j => R.zero_add _
  add_comm _ _ := funext fun j => R.add_comm _ _
  add_left_neg _ := funext fun j => R.add_left_neg _
  smul_add _ _ _ := funext fun j => R.left_distrib _ _ _
  smul_one _ := funext fun j => R.one_mul _
  smul_mul _ _ _ := funext fun j => R.mul_assoc _ _ _
  actU_add x y := funext fun j => by
    if h : 0 < j.val then simp only [dif_pos h]
    else simp only [dif_neg h, R.zero_add]
  actU_smul c x := funext fun j => by
    if h : 0 < j.val then simp only [dif_pos h]
    else simp only [dif_neg h, ring_mul_zero]
  proj_add i x y := funext fun j => by
    dsimp only
    if h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then
      rw [if_pos h, if_pos h, if_pos h]
    else rw [if_neg h, if_neg h, if_neg h, R.zero_add]
  proj_smul i c x := funext fun j => by
    dsimp only
    if h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = i then
      rw [if_pos h, if_pos h]
    else rw [if_neg h, if_neg h, ring_mul_zero]
  proj_idem i j x := by
    if hij : i = j then
      subst hij
      refine Eq.trans ?_ (if_pos (α := kShiftCarrier R m2) rfl).symm
      funext k
      if h : intModFin N hN (-(N : Int) + s + (k.val : Int)) = i then
        rw [if_pos h]
      else rw [if_neg h, if_neg h]
    else
      refine Eq.trans ?_ (if_neg (α := kShiftCarrier R m2) hij).symm
      funext k
      if h1 : intModFin N hN (-(N : Int) + s + (k.val : Int)) = j then
        rw [if_pos h1]; dsimp only
        rw [if_neg (fun h2 => hij (h2.symm.trans h1))]
      else rw [if_neg h1]
  proj_actU i x := funext fun j => by
    if hj : 0 < j.val then
      simp only [dif_pos hj]
      have hiff : intModFin N hN (-(N : Int) + s + (j.val : Int)) =
                    ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ ↔
                  intModFin N hN (-(N : Int) + s + ((j.val - 1 : Nat) : Int)) = i := by
        have h1 : intModFin N hN (-(N : Int) + s + (j.val : Int)) =
                  intModFin N hN ((-(N : Int) + s + ((j.val - 1 : Nat) : Int)) + 1) := by
          congr 1; omega
        rw [h1, intModFin_add_one]
        constructor
        · intro heq
          exact Fin.ext (mod_add_one_inj
            (intModFin N hN (-(N : Int) + s + ((j.val - 1 : Nat) : Int))).isLt i.isLt
            (congrArg Fin.val heq))
        · intro heq; rw [heq]
      if h : intModFin N hN (-(N : Int) + s + ((j.val - 1 : Nat) : Int)) = i then
        rw [if_pos (hiff.2 h), if_pos h]
      else rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
    else
      simp only [dif_neg hj]
      if h : intModFin N hN (-(N : Int) + s + (j.val : Int)) = ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩ then
        rw [if_pos h]
      else rw [if_neg h]

private theorem KShiftMod_isKShift (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    IsKShiftMod R N hN m2 s (KShiftMod R N hN m2 s) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem KShiftMod_decomposed (R : CommRingData) (N : Nat) (hN : 0 < N) (m2 : Nat) (s : Int) :
    IsGradedDecomposed (KShiftMod R N hN m2 s) := by
  intro x
  have hpart : ∀ (k : Nat) (hk : k ≤ N) (j : Fin m2),
      modFinSum (KShiftMod R N hN m2 s) k
        (fun i => (KShiftMod R N hN m2 s).proj ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ x) j =
        if (intModFin N hN (-(N : Int) + s + (j.val : Int))).val < k then x j else R.zero := by
    intro k
    induction k with
    | zero => intro _ j; rw [if_neg (by omega)]; rfl
    | succ k ih =>
        intro hk j
        have ih' := ih (Nat.le_of_succ_le hk) j
        change R.add (modFinSum (KShiftMod R N hN m2 s) k
          (fun i => (KShiftMod R N hN m2 s).proj ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ x) j)
          (if intModFin N hN (-(N : Int) + s + (j.val : Int)) = ⟨k, hk⟩ then x j else R.zero) = _
        rw [ih']
        if hlt : (intModFin N hN (-(N : Int) + s + (j.val : Int))).val < k then
          have hne : intModFin N hN (-(N : Int) + s + (j.val : Int)) ≠ ⟨k, hk⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          rw [if_pos hlt, if_neg hne, if_pos (by omega), ring_add_zero]
        else if heq : (intModFin N hN (-(N : Int) + s + (j.val : Int))).val = k then
          have hfin : intModFin N hN (-(N : Int) + s + (j.val : Int)) = ⟨k, hk⟩ := Fin.ext heq
          rw [if_neg hlt, if_pos hfin, if_pos (by omega), R.zero_add]
        else
          have hne : intModFin N hN (-(N : Int) + s + (j.val : Int)) ≠ ⟨k, hk⟩ := fun h =>
            heq (congrArg Fin.val h)
          rw [if_neg hlt, if_neg hne, if_neg (by omega), R.zero_add]
  funext j
  have h := hpart N (Nat.le_refl N) j
  rw [if_pos (intModFin N hN (-(N : Int) + s + (j.val : Int))).isLt] at h
  exact h

/-! ### Section 4: Pillar 1 — Exact Surjection `pi : W_2 -> K_true` and Kernel `W` -/

private def piMap (R : CommRingData) (N m2 : Nat) (hN : 0 < N) :
    GradedSHom (W2Mod R N hN m2) (KShiftMod R N hN m2 ((N : Int) - (m2 : Int))) where
  toFun x j := lCoeff x.val.1 (-(m2 : Int) + (j.val : Int))
  map_zero := funext fun _ => rfl
  map_add x y := funext fun j => lCoeff_add x.val.1 y.val.1 _
  map_smul c x := funext fun j => lCoeff_smul c x.val.1 _
  map_actU x := funext fun j => by
    change lCoeff (lShift 1 x.val.1) (-(m2 : Int) + (j.val : Int)) =
           if h : 0 < j.val then lCoeff x.val.1 (-(m2 : Int) + ((j.val - 1 : Nat) : Int)) else R.zero
    rw [lCoeff_shift]
    if h : 0 < j.val then
      simp only [dif_pos h]
      have heq : -(m2 : Int) + (j.val : Int) - 1 = -(m2 : Int) + ((j.val - 1 : Nat) : Int) := by omega
      rw [heq]
    else
      simp only [dif_neg h]
      exact x.property.1 (-(m2 : Int) + (j.val : Int) - 1) (by omega)
  map_proj i x := funext fun j => by
    change lCoeff (lProj N hN i x.val.1) (-(m2 : Int) + (j.val : Int)) =
           if intModFin N hN (-(N : Int) + ((N : Int) - (m2 : Int)) + (j.val : Int)) = i
           then lCoeff x.val.1 (-(m2 : Int) + (j.val : Int)) else R.zero
    rw [lCoeff_proj]
    have heq : -(N : Int) + ((N : Int) - (m2 : Int)) + (j.val : Int) = -(m2 : Int) + (j.val : Int) := by omega
    rw [heq]

private theorem prove_pillar1 : Pillar1ExactSurjectionAndKernelW := by
  intro R N m2 hN hm2 hlt
  refine ⟨W2Mod R N hN m2, KShiftMod R N hN m2 ((N : Int) - (m2 : Int)),
          piMap R N m2 hN, rfl,
          W2Mod_decomposed R N hN m2,
          KShiftMod_decomposed R N hN m2 ((N : Int) - (m2 : Int)),
          W2Mod_isW2 R N hN m2,
          KShiftMod_isKShift R N hN m2 ((N : Int) - (m2 : Int)),
          ?_, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of pi
    intro y
    let f1 : LaurentPoly R := Quotient.mk (laurentSetoid R)
      ⟨fun n => if h : -(m2 : Int) ≤ n ∧ n < 0 then y ⟨(n + (m2 : Int)).toNat, by omega⟩ else R.zero,
       -(m2 : Int), 0,
       fun n hn => dif_neg (by omega),
       fun n hn => dif_neg (by omega)⟩
    have hf1 : InShiftedS (-(m2 : Int)) f1 := fun n hn => dif_neg (by omega)
    refine ⟨⟨(f1, lZero R), hf1, fun _ _ => rfl⟩, funext fun j => ?_⟩
    change (if h : -(m2 : Int) ≤ -(m2 : Int) + (j.val : Int) ∧ -(m2 : Int) + (j.val : Int) < 0
            then y ⟨(-(m2 : Int) + (j.val : Int) + (m2 : Int)).toNat, _⟩ else R.zero) = y j
    have hj : -(m2 : Int) ≤ -(m2 : Int) + (j.val : Int) ∧ -(m2 : Int) + (j.val : Int) < 0 := by
      have := j.isLt; omega
    rw [dif_pos hj]
    congr 1
    apply Fin.ext; dsimp only; omega
  · -- ker(pi) = W
    intro x
    constructor
    · intro h0
      refine ⟨fun n hn => ?_, x.property.2⟩
      if hge : -(m2 : Int) ≤ n then
        have hlt_j : (n + (m2 : Int)).toNat < m2 := by omega
        have hj := congrFun h0 ⟨(n + (m2 : Int)).toNat, hlt_j⟩
        have heq : -(m2 : Int) + (((n + (m2 : Int)).toNat : Nat) : Int) = n := by omega
        change lCoeff x.val.1 (-(m2 : Int) + (((n + (m2 : Int)).toNat : Nat) : Int)) = R.zero at hj
        rw [heq] at hj
        exact hj
      else
        exact x.property.1 n (by omega)
    · intro hW
      funext j
      exact hW.1 (-(m2 : Int) + (j.val : Int)) (by have := j.isLt; omega)
  · -- p^* E <= W
    intro p hp
    exact ⟨hp.1, fun n hn => hp.2 n (by omega)⟩
  · -- W <= W_2
    intro p hp
    exact ⟨fun n hn => hp.1 n (by omega), hp.2⟩
  · -- W = p^* E + p^* E'(m_2 \tilde{D})
    intro p
    constructor
    · intro hp
      refine ⟨(p.1, lZero R), (lZero R, lShift (m2 : Int) p.2),
              ⟨hp.1, fun _ _ => rfl⟩,
              ⟨fun _ _ => rfl, fun n hn => by rw [lCoeff_shift]; exact hp.2 (n - (m2 : Int)) (by omega)⟩,
              Prod.ext ?_ ?_⟩
      · apply l_ext; intro n
        rw [lCoeff_add, lCoeff_shift, lCoeff_zero, ring_add_zero]
      · apply l_ext; intro n
        rw [lCoeff_add, lCoeff_zero, R.zero_add, lShift_cancel_left]
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨fun n hn => ?_, fun n hn => ?_⟩
      · rw [lCoeff_add, lCoeff_shift, ha.1 n hn, hb.1 (n - -(m2 : Int)) (by omega), R.zero_add]
      · rw [lCoeff_add, lCoeff_shift, ha.2 n (by omega), hb.2 (n - -(m2 : Int)) (by omega), R.zero_add]

/-! ### Section 5: Pillar 2 — Exact Biswas Parabolic Correspondence -/

private theorem gamma_inv_shift_zero {R : CommRingData} (N : Nat) (b : Int)
    (hb1 : -(N : Int) < b) (_hb2 : b ≤ 0) (f : LaurentPoly R)
    (hS : InShiftedS b f) (hG : IsGammaInvariant N f) : InShiftedS 0 f := by
  intro n hn
  if hnb : n < b then exact hS n hnb
  else
    have hmod : n % (N : Int) ≠ 0 := by
      have h1 : n = (n + (N : Int)) + (-1 : Int) * (N : Int) := by omega
      have h2 : n % (N : Int) = n + (N : Int) := by
        calc n % (N : Int)
          _ = ((n + (N : Int)) + (-1 : Int) * (N : Int)) % (N : Int) := congrArg (· % (N : Int)) h1
          _ = (n + (N : Int)) % (N : Int) := Int.add_mul_emod_self_right _ _ _
          _ = n + (N : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    exact hG n hmod

private theorem gamma_inv_shift_N {R : CommRingData} (N : Nat) (b : Int)
    (hb1 : 0 < b) (_hb2 : b ≤ (N : Int)) (f : LaurentPoly R)
    (hS : InShiftedS b f) (hG : IsGammaInvariant N f) : InShiftedS (N : Int) f := by
  intro n hn
  if hnb : n < b then exact hS n hnb
  else
    have hmod : n % (N : Int) ≠ 0 := by
      have hlt : n % (N : Int) = n := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    exact hG n hmod

private theorem prove_pillar2 : Pillar2BiswasParabolicCorrespondence := by
  intro R N m2 hm2 hlt
  refine ⟨?_, ?_, ?_⟩
  · -- a = 0: W^Gamma = E
    intro p
    constructor
    · rintro ⟨hW, hG1, hG2⟩
      exact ⟨hW.1, hG1, gamma_inv_shift_zero N (-(m2 : Int)) (by omega) (by omega) p.2 hW.2 hG2, hG2⟩
    · rintro ⟨h1, hG1, h2, hG2⟩
      exact ⟨⟨h1, fun n hn => h2 n (by omega)⟩, hG1, hG2⟩
  · -- 1 <= a <= m2: (u^a W)^Gamma = E'
    intro a p ha1 ha2
    constructor
    · rintro ⟨⟨w, hW, rfl⟩, hG1, hG2⟩
      have hs1 : InShiftedS (a : Int) (lShift (a : Int) w.1) := fun n hn => by
        rw [lCoeff_shift]; exact hW.1 (n - (a : Int)) (by omega)
      have hs2 : InShiftedS ((a : Int) - (m2 : Int)) (lShift (a : Int) w.2) := fun n hn => by
        rw [lCoeff_shift]; exact hW.2 (n - (a : Int)) (by omega)
      exact ⟨gamma_inv_shift_N N (a : Int) (by omega) (by omega) _ hs1 hG1, hG1,
             gamma_inv_shift_zero N ((a : Int) - (m2 : Int)) (by omega) (by omega) _ hs2 hG2, hG2⟩
    · rintro ⟨h1, hG1, h2, hG2⟩
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2),
               ⟨fun n hn => by rw [lCoeff_shift]; exact h1 (n - -(a : Int)) (by omega),
                fun n hn => by rw [lCoeff_shift]; exact h2 (n - -(a : Int)) (by omega)⟩,
               Prod.ext (lShift_cancel (a : Int) p.1).symm (lShift_cancel (a : Int) p.2).symm⟩,
              hG1, hG2⟩
  · -- m2 < a <= N: (u^a W)^Gamma = E(-D)
    intro a p ha1 ha2
    constructor
    · rintro ⟨⟨w, hW, rfl⟩, hG1, hG2⟩
      have hs1 : InShiftedS (a : Int) (lShift (a : Int) w.1) := fun n hn => by
        rw [lCoeff_shift]; exact hW.1 (n - (a : Int)) (by omega)
      have hs2 : InShiftedS ((a : Int) - (m2 : Int)) (lShift (a : Int) w.2) := fun n hn => by
        rw [lCoeff_shift]; exact hW.2 (n - (a : Int)) (by omega)
      exact ⟨gamma_inv_shift_N N (a : Int) (by omega) (by omega) _ hs1 hG1, hG1,
             gamma_inv_shift_N N ((a : Int) - (m2 : Int)) (by omega) (by omega) _ hs2 hG2, hG2⟩
    · rintro ⟨h1, hG1, h2, hG2⟩
      refine ⟨⟨(lShift (-(a : Int)) p.1, lShift (-(a : Int)) p.2),
               ⟨fun n hn => by rw [lCoeff_shift]; exact h1 (n - -(a : Int)) (by omega),
                fun n hn => by rw [lCoeff_shift]; exact h2 (n - -(a : Int)) (by omega)⟩,
               Prod.ext (lShift_cancel (a : Int) p.1).symm (lShift_cancel (a : Int) p.2).symm⟩,
              hG1, hG2⟩

/-! ### Section 6: Pillar 3 — Equivariant Obstruction to `W_2 -> K_1` -/

private theorem eq_rec_symm_cancel {α β : Type} (h : α = β) (x : β) :
    (h ▸ (h.symm ▸ x)) = x := by
  subst h; rfl

private theorem eq_rec_inj {α β : Type} (h : α = β) {x y : α}
    (heq : (h ▸ x) = (h ▸ y)) : x = y := by
  subst h; exact heq

private def lTail {R : CommRingData} (m2 : Nat) (f : LaurentPoly R) : LaurentPoly R :=
  Quotient.lift
    (fun a : RawLaurent R => Quotient.mk (laurentSetoid R)
      ⟨fun n => if n < -(m2 : Int) then R.zero else a.coeff (n + 1),
       -(m2 : Int), a.hi - 1,
       fun n hn => if_pos hn,
       fun n hn => by
         if h : n < -(m2 : Int) then exact if_pos h
         else rw [if_neg h]; exact a.zero_above (n + 1) (by omega)⟩)
    (fun a b (hab : ∀ m, a.coeff m = b.coeff m) => Quotient.sound fun n => by
      dsimp only
      if h : n < -(m2 : Int) then rw [if_pos h, if_pos h]
      else rw [if_neg h, if_neg h, hab (n + 1)])
    f

private theorem lCoeff_tail {R : CommRingData} (m2 : Nat) (f : LaurentPoly R) (n : Int) :
    lCoeff (lTail m2 f) n = if n < -(m2 : Int) then R.zero else lCoeff f (n + 1) :=
  Quotient.inductionOn f (fun _ => rfl)

private theorem W2_gen_decomp {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (W2 : GradedSMod R N hN)
    (hC : W2.Carrier = W2Carrier R m2)
    (hW2 : IsW2ModWith R N hN m2 W2 hC) :
    ∃ (gen1 gen2 : W2.Carrier),
      (W2.proj (intModFin N hN (-(m2 : Int))) gen1 = gen1) ∧
      (W2.proj (intModFin N hN (-(m2 : Int))) gen2 = gen2) ∧
      (∀ x : W2.Carrier,
        ∃ (c1 c2 : R.Carrier) (y : W2.Carrier),
          x = W2.add (W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)) (W2.actU y) ∧
          (∀ hi : Int,
            (∀ n : Int, hi < n → lCoeff (hC ▸ x).val.1 n = R.zero ∧ lCoeff (hC ▸ x).val.2 n = R.zero) →
            ∀ n : Int, hi - 1 < n → lCoeff (hC ▸ y).val.1 n = R.zero ∧ lCoeff (hC ▸ y).val.2 n = R.zero)) := by
  rcases hW2 with ⟨_, hadd, hsmul, hactU, hproj⟩
  let g1Raw : W2Carrier R m2 :=
    ⟨(lMono R (-(m2 : Int)) R.one, lZero R),
     fun n hn => if_neg (by omega), fun _ _ => rfl⟩
  let g2Raw : W2Carrier R m2 :=
    ⟨(lZero R, lMono R (-(m2 : Int)) R.one),
     fun _ _ => rfl, fun n hn => if_neg (by omega)⟩
  let gen1 : W2.Carrier := hC.symm ▸ g1Raw
  let gen2 : W2.Carrier := hC.symm ▸ g2Raw
  have hgen1_cast : (hC ▸ gen1) = g1Raw := eq_rec_symm_cancel hC g1Raw
  have hgen2_cast : (hC ▸ gen2) = g2Raw := eq_rec_symm_cancel hC g2Raw
  have hg1_proj : W2.proj (intModFin N hN (-(m2 : Int))) gen1 = gen1 := by
    apply eq_rec_inj hC
    apply Subtype.ext; apply Prod.ext
    · apply l_ext; intro n
      rw [(hproj _ gen1 n).1, hgen1_cast]
      change (if intModFin N hN n = intModFin N hN (-(m2 : Int)) then
                (if n = -(m2 : Int) then R.one else R.zero) else R.zero) =
             (if n = -(m2 : Int) then R.one else R.zero)
      if h : n = -(m2 : Int) then subst h; rw [if_pos rfl, if_pos rfl]
      else rw [if_neg h]; if h2 : intModFin N hN n = intModFin N hN (-(m2 : Int)) then rw [if_pos h2] else rw [if_neg h2]
    · apply l_ext; intro n
      rw [(hproj _ gen1 n).2, hgen1_cast]
      change (if intModFin N hN n = intModFin N hN (-(m2 : Int)) then R.zero else R.zero) = R.zero
      if h2 : intModFin N hN n = intModFin N hN (-(m2 : Int)) then rw [if_pos h2] else rw [if_neg h2]
  have hg2_proj : W2.proj (intModFin N hN (-(m2 : Int))) gen2 = gen2 := by
    apply eq_rec_inj hC
    apply Subtype.ext; apply Prod.ext
    · apply l_ext; intro n
      rw [(hproj _ gen2 n).1, hgen2_cast]
      change (if intModFin N hN n = intModFin N hN (-(m2 : Int)) then R.zero else R.zero) = R.zero
      if h2 : intModFin N hN n = intModFin N hN (-(m2 : Int)) then rw [if_pos h2] else rw [if_neg h2]
    · apply l_ext; intro n
      rw [(hproj _ gen2 n).2, hgen2_cast]
      change (if intModFin N hN n = intModFin N hN (-(m2 : Int)) then
                (if n = -(m2 : Int) then R.one else R.zero) else R.zero) =
             (if n = -(m2 : Int) then R.one else R.zero)
      if h : n = -(m2 : Int) then subst h; rw [if_pos rfl, if_pos rfl]
      else rw [if_neg h]; if h2 : intModFin N hN n = intModFin N hN (-(m2 : Int)) then rw [if_pos h2] else rw [if_neg h2]
  refine ⟨gen1, gen2, hg1_proj, hg2_proj, fun x => ?_⟩
  let c1 := lCoeff (hC ▸ x).val.1 (-(m2 : Int))
  let c2 := lCoeff (hC ▸ x).val.2 (-(m2 : Int))
  let yRaw : W2Carrier R m2 :=
    ⟨(lTail m2 (hC ▸ x).val.1, lTail m2 (hC ▸ x).val.2),
     fun n hn => by rw [lCoeff_tail, if_pos hn],
     fun n hn => by rw [lCoeff_tail, if_pos hn]⟩
  let y : W2.Carrier := hC.symm ▸ yRaw
  have hy_cast : (hC ▸ y) = yRaw := eq_rec_symm_cancel hC yRaw
  refine ⟨c1, c2, y, ?_, ?_⟩
  · apply eq_rec_inj hC
    apply Subtype.ext; apply Prod.ext
    · apply l_ext; intro n
      have ha1 : (hC ▸ W2.add (W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)) (W2.actU y)).val.1 =
          lAdd (hC ▸ W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)).val.1 (hC ▸ W2.actU y).val.1 :=
        congrArg Prod.fst (hadd _ _)
      have ha2 : (hC ▸ W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)).val.1 =
          lAdd (hC ▸ W2.smul c1 gen1).val.1 (hC ▸ W2.smul c2 gen2).val.1 :=
        congrArg Prod.fst (hadd _ _)
      rw [ha1, lCoeff_add, ha2, lCoeff_add,
          (hsmul c1 gen1 n).1, (hsmul c2 gen2 n).1,
          hgen1_cast, hgen2_cast]
      have ha3 : (hC ▸ W2.actU y).val.1 = lShift 1 (hC ▸ y).val.1 := congrArg Prod.fst (hactU y)
      rw [ha3, hy_cast, lCoeff_shift, lCoeff_tail]
      change lCoeff (hC ▸ x).val.1 n =
        R.add (R.add (R.mul c1 (if n = -(m2 : Int) then R.one else R.zero)) (R.mul c2 R.zero))
              (if n - 1 < -(m2 : Int) then R.zero else lCoeff (hC ▸ x).val.1 (n - 1 + 1))
      rw [ring_mul_zero, ring_add_zero]
      if hlt : n < -(m2 : Int) then
        have hx0 : lCoeff (hC ▸ x).val.1 n = R.zero := (hC ▸ x).property.1 n hlt
        rw [hx0, if_neg (by omega), ring_mul_zero, if_pos (by omega), R.zero_add]
      else if heq : n = -(m2 : Int) then
        subst heq
        rw [if_pos rfl, ring_mul_one, if_pos (by omega), ring_add_zero]
      else
        have h1 : n - 1 + 1 = n := by omega
        rw [if_neg heq, ring_mul_zero, if_neg (by omega), h1, R.zero_add]
    · apply l_ext; intro n
      have ha1 : (hC ▸ W2.add (W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)) (W2.actU y)).val.2 =
          lAdd (hC ▸ W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)).val.2 (hC ▸ W2.actU y).val.2 :=
        congrArg Prod.snd (hadd _ _)
      have ha2 : (hC ▸ W2.add (W2.smul c1 gen1) (W2.smul c2 gen2)).val.2 =
          lAdd (hC ▸ W2.smul c1 gen1).val.2 (hC ▸ W2.smul c2 gen2).val.2 :=
        congrArg Prod.snd (hadd _ _)
      rw [ha1, lCoeff_add, ha2, lCoeff_add,
          (hsmul c1 gen1 n).2, (hsmul c2 gen2 n).2,
          hgen1_cast, hgen2_cast]
      have ha3 : (hC ▸ W2.actU y).val.2 = lShift 1 (hC ▸ y).val.2 := congrArg Prod.snd (hactU y)
      rw [ha3, hy_cast, lCoeff_shift, lCoeff_tail]
      change lCoeff (hC ▸ x).val.2 n =
        R.add (R.add (R.mul c1 R.zero) (R.mul c2 (if n = -(m2 : Int) then R.one else R.zero)))
              (if n - 1 < -(m2 : Int) then R.zero else lCoeff (hC ▸ x).val.2 (n - 1 + 1))
      rw [ring_mul_zero, R.zero_add]
      if hlt : n < -(m2 : Int) then
        have hx0 : lCoeff (hC ▸ x).val.2 n = R.zero := (hC ▸ x).property.2 n hlt
        rw [hx0, if_neg (by omega), ring_mul_zero, if_pos (by omega), R.zero_add]
      else if heq : n = -(m2 : Int) then
        subst heq
        rw [if_pos rfl, ring_mul_one, if_pos (by omega), ring_add_zero]
      else
        have h1 : n - 1 + 1 = n := by omega
        rw [if_neg heq, ring_mul_zero, if_neg (by omega), h1, R.zero_add]
  · intro hi hhi n hn
    rw [hy_cast]
    constructor
    · rw [lCoeff_tail]
      if h : n < -(m2 : Int) then rw [if_pos h]
      else rw [if_neg h]; exact (hhi (n + 1) (by omega)).1
    · rw [lCoeff_tail]
      if h : n < -(m2 : Int) then rw [if_pos h]
      else rw [if_neg h]; exact (hhi (n + 1) (by omega)).2

private theorem non_surj_of_shift_ne {R : CommRingData} {N m2 s : Nat} {hN : 0 < N}
    (hm2 : 0 < m2) (hlt : m2 < N) (hs : s < N) (hne : s ≠ N - m2)
    (W2 : GradedSMod R N hN)
    (hC : W2.Carrier = W2Carrier R m2)
    (hW2 : IsW2ModWith R N hN m2 W2 hC)
    (Ks : GradedSMod R N hN)
    (hKs : IsKShiftMod R N hN m2 (s : Int) Ks)
    (phi : GradedSHom W2 Ks) :
    ¬ (∀ y : Ks.Carrier, ∃ x : W2.Carrier, phi.toFun x = y) := by
  rcases hKs with ⟨hCK, _, hKadd, hKsmul, hKactU, hKproj⟩
  rcases W2_gen_decomp W2 hC hW2 with ⟨gen1, gen2, hgen1, hgen2, hdecomp⟩
  have hgen_zero0 : ∀ g : W2.Carrier,
      W2.proj (intModFin N hN (-(m2 : Int))) g = g →
      (hCK ▸ phi.toFun g) ⟨0, hm2⟩ = R.zero := by
    intro g hg
    have hp : Ks.proj (intModFin N hN (-(m2 : Int))) (phi.toFun g) = phi.toFun g := by
      rw [← phi.map_proj, hg]
    have h0 := congrFun (congrArg (fun z => hCK ▸ z) hp) ⟨0, hm2⟩
    rw [hKproj] at h0
    have hmod_lhs : intModFin N hN (-(N : Int) + (s : Int) + ((0 : Nat) : Int)) = ⟨s, hs⟩ := by
      have heq : -(N : Int) + (s : Int) + ((0 : Nat) : Int) = -(N : Int) + (s : Int) := by omega
      rw [heq]; exact intModFin_neg_N_add N hN s hs
    have hmod_rhs : intModFin N hN (-(m2 : Int)) = ⟨N - m2, by omega⟩ :=
      intModFin_neg_nat N m2 hN hm2 hlt
    have hneq : intModFin N hN (-(N : Int) + (s : Int) + ((0 : Nat) : Int)) ≠
                intModFin N hN (-(m2 : Int)) := by
      rw [hmod_lhs, hmod_rhs]
      intro h; exact hne (congrArg Fin.val h)
    rw [if_neg hneq] at h0
    exact h0.symm
  have hg1_0 := hgen_zero0 gen1 hgen1
  have hg2_0 := hgen_zero0 gen2 hgen2
  intro hsurj
  let y0Raw : kShiftCarrier R m2 := fun j => if j.val = 0 then R.one else R.zero
  let y0 : Ks.Carrier := hCK.symm ▸ y0Raw
  rcases hsurj y0 with ⟨x, hx⟩
  rcases hdecomp x with ⟨c1, c2, y, hxeq, _⟩
  have h0 : (hCK ▸ phi.toFun x) ⟨0, hm2⟩ = R.one := by
    rw [hx, eq_rec_symm_cancel hCK y0Raw]; exact if_pos rfl
  rw [hxeq, phi.map_add, phi.map_add, phi.map_smul, phi.map_smul, phi.map_actU,
      hKadd, hKadd, hKsmul, hKsmul, hKactU, hg1_0, hg2_0,
      ring_mul_zero, ring_mul_zero, R.zero_add] at h0
  simp only [dif_neg (Nat.lt_irrefl 0)] at h0
  rw [R.zero_add] at h0
  exact R.one_ne_zero h0.symm

private theorem construct_pi_general {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (hlt : m2 < N)
    (W2 : GradedSMod R N hN)
    (hC : W2.Carrier = W2Carrier R m2)
    (hW2 : IsW2ModWith R N hN m2 W2 hC)
    (Kt : GradedSMod R N hN)
    (hKt : IsKShiftMod R N hN m2 ((N - m2 : Nat) : Int) Kt) :
    ∃ phi : GradedSHom W2 Kt, ∀ y : Kt.Carrier, ∃ x : W2.Carrier, phi.toFun x = y := by
  rcases hW2 with ⟨hWzero, hWadd, hWsmul, hWactU, hWproj⟩
  rcases hKt with ⟨hCK, hKzero, hKadd, hKsmul, hKactU, hKproj⟩
  let toRaw (x : W2.Carrier) : kShiftCarrier R m2 :=
    fun j => lCoeff (hC ▸ x).val.1 (-(m2 : Int) + (j.val : Int))
  let phi : GradedSHom W2 Kt := {
    toFun := fun x => hCK.symm ▸ toRaw x
    map_zero := by
      apply eq_rec_inj hCK
      rw [eq_rec_symm_cancel]
      funext j
      rw [hKzero]
      dsimp only [toRaw]
      rw [congrArg Prod.fst hWzero, lCoeff_zero]
    map_add := fun x y => by
      apply eq_rec_inj hCK
      rw [eq_rec_symm_cancel]
      funext j
      rw [hKadd, eq_rec_symm_cancel, eq_rec_symm_cancel]
      dsimp only [toRaw]
      rw [congrArg Prod.fst (hWadd x y), lCoeff_add]
    map_smul := fun c x => by
      apply eq_rec_inj hCK
      rw [eq_rec_symm_cancel]
      funext j
      rw [hKsmul, eq_rec_symm_cancel]
      dsimp only [toRaw]
      exact (hWsmul c x _).1
    map_actU := fun x => by
      apply eq_rec_inj hCK
      rw [eq_rec_symm_cancel]
      funext j
      rw [hKactU, eq_rec_symm_cancel]
      dsimp only [toRaw]
      rw [congrArg Prod.fst (hWactU x), lCoeff_shift]
      if h : 0 < j.val then
        simp only [dif_pos h]
        have heq : -(m2 : Int) + (j.val : Int) - 1 = -(m2 : Int) + ((j.val - 1 : Nat) : Int) := by omega
        rw [heq]
      else
        simp only [dif_neg h]
        exact (hC ▸ x).property.1 (-(m2 : Int) + (j.val : Int) - 1) (by omega)
    map_proj := fun i x => by
      apply eq_rec_inj hCK
      rw [eq_rec_symm_cancel]
      funext j
      rw [hKproj, eq_rec_symm_cancel]
      dsimp only [toRaw]
      rw [(hWproj i x _).1]
      have heq : -(N : Int) + ((N - m2 : Nat) : Int) + (j.val : Int) = -(m2 : Int) + (j.val : Int) := by omega
      rw [heq]
  }
  refine ⟨phi, fun y => ?_⟩
  let yRaw : kShiftCarrier R m2 := hCK ▸ y
  let f1 : LaurentPoly R := Quotient.mk (laurentSetoid R)
    ⟨fun n => if h : -(m2 : Int) ≤ n ∧ n < 0 then yRaw ⟨(n + (m2 : Int)).toNat, by omega⟩ else R.zero,
     -(m2 : Int), 0,
     fun n hn => dif_neg (by omega),
     fun n hn => dif_neg (by omega)⟩
  have hf1 : InShiftedS (-(m2 : Int)) f1 := fun n hn => dif_neg (by omega)
  let xRaw : W2Carrier R m2 := ⟨(f1, lZero R), hf1, fun _ _ => rfl⟩
  refine ⟨hC.symm ▸ xRaw, ?_⟩
  apply eq_rec_inj hCK
  dsimp only [phi]
  rw [eq_rec_symm_cancel]
  funext j
  dsimp only [toRaw]
  rw [eq_rec_symm_cancel hC xRaw]
  change (if h : -(m2 : Int) ≤ -(m2 : Int) + (j.val : Int) ∧ -(m2 : Int) + (j.val : Int) < 0
          then yRaw ⟨(-(m2 : Int) + (j.val : Int) + (m2 : Int)).toNat, _⟩ else R.zero) = yRaw j
  have hj : -(m2 : Int) ≤ -(m2 : Int) + (j.val : Int) ∧ -(m2 : Int) + (j.val : Int) < 0 := by
    have := j.isLt; omega
  rw [dif_pos hj]
  congr 1; apply Fin.ext; dsimp only; omega

private theorem strong_vanishing_K1 {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (hm2 : 0 < m2) (hlt : m2 < N) (h2m : 2 * m2 ≤ N)
    (W2 : GradedSMod R N hN)
    (hC : W2.Carrier = W2Carrier R m2)
    (hW2 : IsW2ModWith R N hN m2 W2 hC)
    (K1 : GradedSMod R N hN)
    (hK1 : IsKShiftMod R N hN m2 0 K1)
    (phi : GradedSHom W2 K1) :
    ∀ x : W2.Carrier, phi.toFun x = K1.zero := by
  rcases hK1 with ⟨hCK, hKzero, hKadd, hKsmul, hKactU, hKproj⟩
  rcases W2_gen_decomp W2 hC hW2 with ⟨gen1, gen2, hgen1, hgen2, hdecomp⟩
  have hgen_zero : ∀ g : W2.Carrier,
      W2.proj (intModFin N hN (-(m2 : Int))) g = g →
      phi.toFun g = K1.zero := by
    intro g hg
    have hp : K1.proj (intModFin N hN (-(m2 : Int))) (phi.toFun g) = phi.toFun g := by
      rw [← phi.map_proj, hg]
    apply eq_rec_inj hCK
    funext j
    have hj := congrFun (congrArg (fun z => hCK ▸ z) hp) j
    rw [hKproj] at hj
    have hmod_lhs : intModFin N hN (-(N : Int) + 0 + (j.val : Int)) = ⟨j.val, by have := j.isLt; omega⟩ := by
      have heq : -(N : Int) + 0 + (j.val : Int) = -(N : Int) + (j.val : Int) := by omega
      rw [heq]; exact intModFin_neg_N_add N hN j.val (by have := j.isLt; omega)
    have hmod_rhs : intModFin N hN (-(m2 : Int)) = ⟨N - m2, by omega⟩ :=
      intModFin_neg_nat N m2 hN hm2 hlt
    have hneq : intModFin N hN (-(N : Int) + 0 + (j.val : Int)) ≠ intModFin N hN (-(m2 : Int)) := by
      rw [hmod_lhs, hmod_rhs]
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; have := j.isLt; omega
    rw [if_neg hneq] at hj
    rw [hKzero]; exact hj.symm
  have hg1_0 := hgen_zero gen1 hgen1
  have hg2_0 := hgen_zero gen2 hgen2
  have hKactU_zero : K1.actU K1.zero = K1.zero := by
    apply eq_rec_inj hCK
    funext j
    rw [hKactU, hKzero]
    if h : 0 < j.val then simp only [dif_pos h, hKzero] else simp only [dif_neg h]
  have hind : ∀ (d : Nat) (x : W2.Carrier),
      (∀ n : Int, -(m2 : Int) + (d : Int) ≤ n →
        lCoeff (hC ▸ x).val.1 n = R.zero ∧ lCoeff (hC ▸ x).val.2 n = R.zero) →
      phi.toFun x = K1.zero := by
    intro d
    induction d with
    | zero =>
        intro x hx
        have hx0 : x = W2.zero := by
          apply eq_rec_inj hC
          apply Subtype.ext; apply Prod.ext
          · apply l_ext; intro n
            rw [congrArg Prod.fst hW2.1, lCoeff_zero]
            if hlt_n : n < -(m2 : Int) then exact (hC ▸ x).property.1 n hlt_n
            else exact (hx n (by omega)).1
          · apply l_ext; intro n
            rw [congrArg Prod.snd hW2.1, lCoeff_zero]
            if hlt_n : n < -(m2 : Int) then exact (hC ▸ x).property.2 n hlt_n
            else exact (hx n (by omega)).2
        rw [hx0, phi.map_zero]
    | succ d ih =>
        intro x hx
        rcases hdecomp x with ⟨c1, c2, y, hxeq, hybound⟩
        have hy0 : phi.toFun y = K1.zero := by
          apply ih y
          intro n hn
          exact hybound (-(m2 : Int) + (d : Int)) (fun m hm => hx m (by omega)) n (by omega)
        rw [hxeq, phi.map_add, phi.map_add, phi.map_smul, phi.map_smul, phi.map_actU,
            hg1_0, hg2_0, hy0, hKactU_zero]
        apply eq_rec_inj hCK
        funext j
        rw [hKadd, hKadd, hKsmul, hKsmul, hKzero, ring_mul_zero, ring_mul_zero, R.zero_add, R.zero_add]
  intro x
  rcases l_bounds (hC ▸ x).val.1 with ⟨_, hi1, _, hhi1⟩
  rcases l_bounds (hC ▸ x).val.2 with ⟨_, hi2, _, hhi2⟩
  let hi := if hi1 ≤ hi2 then hi2 else hi1
  let d : Nat := if -(m2 : Int) ≤ hi then (hi + (m2 : Int) + 1).toNat else 0
  apply hind d x
  intro n hn
  have h1 : hi1 < n := by
    dsimp only [hi, d] at hn
    split at hn <;> split at hn <;> omega
  have h2 : hi2 < n := by
    dsimp only [hi, d] at hn
    split at hn <;> split at hn <;> omega
  exact ⟨hhi1 n h1, hhi2 n h2⟩

private theorem prove_pillar3 : Pillar3EquivariantObstructionToK1 := by
  intro R N m2 hN hm2 hlt W2 hC hW2
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Unique equivariant twist s = N - m2
    intro s Ks hs hKs
    constructor
    · rintro ⟨phi, hsurj⟩
      if h : s = N - m2 then exact h
      else exact False.elim (non_surj_of_shift_ne hm2 hlt hs h W2 hC hW2 Ks hKs phi hsurj)
    · intro hs_eq
      subst hs_eq
      exact construct_pi_general hlt W2 hC hW2 Ks hKs
  · -- (b) Non-surjectivity onto Biswas's K_1 (s = 0)
    intro K1 hK1 phi
    exact non_surj_of_shift_ne hm2 hlt hN (by omega) W2 hC hW2 K1 hK1 phi
  · -- (c) Total vanishing when 2 * m2 <= N
    intro h2m K1 hK1 phi x
    exact strong_vanishing_K1 hm2 hlt h2m W2 hC hW2 K1 hK1 phi x

/-! ### Section 7: Pillar 4 — Quotient Length, Scheme-Theoretic Support, and Determinant Shift -/

private theorem actUPow_kShift {R : CommRingData} {N m2 : Nat} {hN : 0 < N}
    (K : GradedSMod R N hN)
    (hCK : K.Carrier = kShiftCarrier R m2)
    (hactU : ∀ x : K.Carrier, ∀ j : Fin m2,
      (hCK ▸ K.actU x) j = if h : 0 < j.val then (hCK ▸ x) ⟨j.val - 1, by omega⟩ else R.zero) :
    ∀ (k : Nat) (x : K.Carrier) (j : Fin m2),
      (hCK ▸ actUPow K k x) j =
        if h : k ≤ j.val then (hCK ▸ x) ⟨j.val - k, by omega⟩ else R.zero := by
  intro k
  induction k with
  | zero =>
      intro x j
      simp only [actUPow, Nat.zero_le, dite_true, Nat.sub_zero]
  | succ k ih =>
      intro x j
      simp only [actUPow]
      rw [hactU]
      if hj : 0 < j.val then
        simp only [dif_pos hj]
        rw [ih x ⟨j.val - 1, by omega⟩]
        if hk : k + 1 ≤ j.val then
          have hk' : k ≤ j.val - 1 := by omega
          simp only [dif_pos hk', dif_pos hk]
          have hfin : (⟨j.val - 1 - k, by omega⟩ : Fin m2) = ⟨j.val - (k + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          exact congrArg (hCK ▸ x) hfin
        else
          have hk' : ¬ (k ≤ j.val - 1) := by omega
          simp only [dif_neg hk', dif_neg hk]
      else
        simp only [dif_neg hj, dif_neg (by omega : ¬ (k + 1 ≤ j.val))]

private theorem prove_pillar4 : Pillar4QuotientLengthSupportAndDeterminant := by
  intro R N m2 hN hm2 _hlt Ktrue hKtrue
  rcases hKtrue with ⟨hCK, hKzero, hKadd, hKsmul, hKactU, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Explicit R-basis of K_true of cardinality m2
    let basisRaw : Fin m2 → kShiftCarrier R m2 := fun j i => if i = j then R.one else R.zero
    let basis : Fin m2 → Ktrue.Carrier := fun j => hCK.symm ▸ basisRaw j
    let coord : Ktrue.Carrier → Fin m2 → R.Carrier := fun x j => (hCK ▸ x) j
    have hsum : ∀ (k : Nat) (hk : k ≤ m2) (c : Fin m2 → R.Carrier) (j : Fin m2),
        (hCK ▸ modFinSum Ktrue k (fun i => Ktrue.smul (c ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
                                                      (basis ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))) j =
          if j.val < k then c j else R.zero := by
      intro k
      induction k with
      | zero =>
          intro _ c j
          simp only [Nat.not_lt_zero, ite_false]
          exact hKzero j
      | succ k ih =>
          intro hk c j
          simp only [modFinSum]
          rw [hKadd, ih (Nat.le_of_succ_le hk) c j, hKsmul]
          dsimp only [basis]
          rw [eq_rec_symm_cancel]
          if hlt_j : j.val < k then
            have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            rw [if_pos hlt_j, if_pos (by omega : j.val < k + 1)]
            change R.add (c j) (R.mul (c ⟨k, hk⟩) (if j = ⟨k, hk⟩ then R.one else R.zero)) = c j
            rw [if_neg hne, ring_mul_zero, ring_add_zero]
          else if heq : j.val = k then
            have hfin : j = ⟨k, hk⟩ := Fin.ext heq
            rw [if_neg hlt_j, if_pos (by omega : j.val < k + 1)]
            change R.add R.zero (R.mul (c ⟨k, hk⟩) (if j = ⟨k, hk⟩ then R.one else R.zero)) = c j
            rw [if_pos hfin, ring_mul_one, R.zero_add, hfin]
          else
            have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
            rw [if_neg hlt_j, if_neg (by omega : ¬ (j.val < k + 1))]
            change R.add R.zero (R.mul (c ⟨k, hk⟩) (if j = ⟨k, hk⟩ then R.one else R.zero)) = R.zero
            rw [if_neg hne, ring_mul_zero, R.zero_add]
    refine ⟨basis, coord, ?_, ?_⟩
    · intro x
      apply eq_rec_inj hCK
      funext j
      have h := hsum m2 (Nat.le_refl m2) (coord x) j
      rw [if_pos j.isLt] at h
      exact h
    · intro c j
      have h := hsum m2 (Nat.le_refl m2) c j
      rw [if_pos j.isLt] at h
      exact h
  · -- (b1) u^{m2} annihilates K_true
    intro x
    apply eq_rec_inj hCK
    funext j
    rw [actUPow_kShift Ktrue hCK hKactU m2 x j, dif_neg (by have := j.isLt; omega), hKzero]
  · -- (b2) u^{m2 - 1} does not annihilate K_true
    let x0Raw : kShiftCarrier R m2 := fun j => if j.val = 0 then R.one else R.zero
    let x0 : Ktrue.Carrier := hCK.symm ▸ x0Raw
    refine ⟨x0, fun h => ?_⟩
    have hlast := congrFun (congrArg (fun z => hCK ▸ z) h) ⟨m2 - 1, by omega⟩
    rw [actUPow_kShift Ktrue hCK hKactU (m2 - 1) x0 ⟨m2 - 1, by omega⟩,
        dif_pos (Nat.le_refl (m2 - 1)), eq_rec_symm_cancel hCK x0Raw, hKzero] at hlast
    change (if m2 - 1 - (m2 - 1) = 0 then R.one else R.zero) = R.zero at hlast
    rw [Nat.sub_self, if_pos rfl] at hlast
    exact R.one_ne_zero hlast
  · -- (c) Determinant shift: W -> W_2 is (g1, g2) |-> (u^{m2} g1, g2)
    intro f1 f2
    constructor
    · intro hW
      refine ⟨lShift (-(m2 : Int)) f1, f2,
              ⟨fun n hn => by rw [lCoeff_shift]; exact hW.1 (n - -(m2 : Int)) (by omega), hW.2⟩,
              (lShift_cancel (m2 : Int) f1).symm, rfl⟩
    · rintro ⟨g1, g2, hW2, rfl, rfl⟩
      exact ⟨fun n hn => by rw [lCoeff_shift]; exact hW2.1 (n - (m2 : Int)) (by omega), hW2.2⟩

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_268164.main :=
  ⟨prove_pillar1, prove_pillar2, prove_pillar3, prove_pillar4⟩
