import OMAStatements.S_mo_500775

open OMA.S_mo_500775

namespace OMA.P_mo_500775

/-! ### Section 1: Basic Group Theory & Part 1 (Levi + Central Isogeny) -/

private theorem grp_mul_right_inv (G : Grp) (a : G.G) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.mul_left_inv (G.inv a)
  calc G.mul a (G.inv a)
      = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) (G.mul a (G.inv a))) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by rw [G.mul_assoc]
    _ = G.mul (G.inv (G.inv a)) (G.mul G.one (G.inv a)) := by rw [G.mul_left_inv]
    _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.one_mul]
    _ = G.one := h1

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.G}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_inv (G : Grp) (a : G.G) : G.inv (G.inv a) = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [grp_mul_right_inv, G.mul_left_inv]

private theorem grp_inv_mul (G : Grp) (a b : G.G) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [grp_mul_right_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b),
      grp_mul_right_inv, G.one_mul, grp_mul_right_inv]

private theorem grp_hom_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply grp_mul_left_cancel H (a := f.toFun G.one)
  rw [← f.map_mul, G.one_mul, H.mul_one]

private theorem grp_hom_inv {G H : Grp} (f : GrpHom G H) (a : G.G) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_mul_left_cancel H (a := f.toFun a)
  rw [← f.map_mul, grp_mul_right_inv, grp_mul_right_inv, grp_hom_one]

private theorem part1_levi (G : Grp) (L : LeviDecomp G) :
    (∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r)) ∧
    (∀ r₁ r₂, L.Gphi.mem r₁ → L.Gphi.mem r₂ →
      (SameCoset L.Gphi0 r₁ r₂ ↔ SameCoset L.GX0 r₁ r₂)) ∧
    (∀ g, ∃ r, L.Gphi.mem r ∧ SameCoset L.GX0 g r) := by
  have hmem : ∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r) := by
    intro r hr
    constructor
    · intro hr0
      exact (L.gx0_char r).mpr ⟨r, G.one, hr0, L.UX.one_mem, (G.mul_one r).symm⟩
    · intro hgx
      rcases (L.gx0_char r).mp hgx with ⟨r0, u, hr0, hu, heq⟩
      have hr0_phi : L.Gphi.mem r0 := L.gphi0_normal.1 hr0
      have hu_eq : u = G.mul (G.inv r0) r := by
        apply grp_mul_left_cancel G (a := r0)
        rw [← G.mul_assoc, grp_mul_right_inv, G.one_mul, heq]
      have hu_phi : L.Gphi.mem u := by
        rw [hu_eq]
        exact L.Gphi.mul_mem (L.Gphi.inv_mem hr0_phi) hr
      have hu_one : u = G.one := L.disjoint u hu_phi hu
      rw [hu_one, G.mul_one] at heq
      rw [heq]
      exact hr0
  refine ⟨hmem, ?_, ?_⟩
  · intro r₁ r₂ hr₁ hr₂
    exact hmem (G.mul (G.inv r₁) r₂) (L.Gphi.mul_mem (L.Gphi.inv_mem hr₁) hr₂)
  · intro g
    rcases L.factor g with ⟨r, u, hr, hu, heq⟩
    refine ⟨r, hr, ?_⟩
    unfold SameCoset
    rw [heq, grp_inv_mul, G.mul_assoc, G.mul_left_inv, G.mul_one]
    exact (L.gx0_char (G.inv u)).mpr
      ⟨G.one, G.inv u, L.Gphi0.one_mem, L.UX.inv_mem hu, (G.one_mul _).symm⟩

private theorem part1_isogeny (G Gad : Grp) (I : CentralIsogeny G Gad)
    (Gphi Gphi0 : Subgrp G) (GadPhi0 : Subgrp Gad)
    (_hnorm : IsNormalIn Gphi Gphi0)
    (_hZ : ∀ z, I.Z.mem z → Gphi.mem z)
    (himg : ∀ y, GadPhi0.mem y ↔ ∃ r, Gphi0.mem r ∧ I.pi.toFun r = y) :
    (∀ r, Gphi.mem r →
      (GadPhi0.mem (I.pi.toFun r) ↔ ∃ z, I.Z.mem z ∧ SameCoset Gphi0 r z)) ∧
    (∀ z, I.Z.mem z → (SameCoset Gphi0 z G.one ↔ Gphi0.mem z)) := by
  constructor
  · intro r _hr
    constructor
    · intro hgad
      rcases (himg _).mp hgad with ⟨r0, hr0, hpi⟩
      refine ⟨G.mul r (G.inv r0), ?_, ?_⟩
      · apply (I.ker_eq _).mp
        rw [I.pi.map_mul, grp_hom_inv, ← hpi, grp_mul_right_inv]
      · unfold SameCoset
        rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
        exact Gphi0.inv_mem hr0
    · rintro ⟨z, hz, hcos⟩
      apply (himg _).mpr
      refine ⟨G.inv (G.mul (G.inv r) z), Gphi0.inv_mem hcos, ?_⟩
      rw [grp_hom_inv, I.pi.map_mul, grp_hom_inv, (I.ker_eq z).mpr hz,
          Gad.mul_one, grp_inv_inv]
  · intro z _hz
    unfold SameCoset
    rw [G.mul_one]
    constructor
    · intro hinv
      have h := Gphi0.inv_mem hinv
      rw [grp_inv_inv] at h
      exact h
    · intro hz0
      exact Gphi0.inv_mem hz0

/-! ### Section 2: Part 2 — Type A_{N-1} Constructive Bezout & Determinant-Lattice Torsion -/

private def natBezoutAux : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (1, 0)
    else
      let p := natBezoutAux fuel b (a % b)
      (p.2, p.1 - (a / b : Int) * p.2)

private theorem natBezoutAux_spec :
    ∀ fuel a b : Nat, b < fuel →
      (Nat.gcd a b : Int) =
        (a : Int) * (natBezoutAux fuel a b).1 + (b : Int) * (natBezoutAux fuel a b).2 := by
  intro fuel
  induction fuel with
  | zero => intro a b h; omega
  | succ fuel ih =>
    intro a b hlt
    unfold natBezoutAux
    by_cases hb : b = 0
    · subst hb
      simp [Nat.gcd_zero_right]
    · simp only [hb, ↓reduceIte]
      have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
      have hrec := ih b (a % b) (by omega)
      have hgcd_eq : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      rw [hgcd_eq, hrec]
      have hdiv : (a : Int) = (b : Int) * (a / b : Int) + (a % b : Int) := by
        have hnat : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hcast : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := congrArg Nat.cast hnat
        rw [Int.natCast_add, Int.natCast_mul] at hcast
        exact hcast
      let u := (natBezoutAux fuel b (a % b)).1
      let v := (natBezoutAux fuel b (a % b)).2
      show (b : Int) * u + (a % b : Int) * v = (a : Int) * v + (b : Int) * (u - (a / b : Int) * v)
      have hmod_eq : (a % b : Int) = (a : Int) - (b : Int) * (a / b : Int) := by omega
      rw [hmod_eq, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have hcomm : (b : Int) * ((a / b : Int) * v) = (b : Int) * (a / b : Int) * v :=
        (Int.mul_assoc _ _ _).symm
      rw [hcomm]
      omega

private def natBezout (a b : Nat) : Int × Int :=
  natBezoutAux (b + 1) a b

private theorem natBezout_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (a : Int) * (natBezout a b).1 + (b : Int) * (natBezout a b).2 :=
  natBezoutAux_spec (b + 1) a b (Nat.lt_succ_self b)

private def intSumFin : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + intSumFin k (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem intSumFin_add (k : Nat) (f g : Fin k → Int) :
    intSumFin k (fun j => f j + g j) = intSumFin k f + intSumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold intSumFin
    dsimp only
    rw [ih]
    omega

private theorem intSumFin_mul_left (k : Nat) (c : Int) (f : Fin k → Int) :
    intSumFin k (fun j => c * f j) = c * intSumFin k f := by
  induction k with
  | zero => simp [intSumFin]
  | succ k ih =>
    unfold intSumFin
    rw [ih, Int.mul_add]

private theorem intSumFin_congr (k : Nat) {f g : Fin k → Int} (h : ∀ j, f j = g j) :
    intSumFin k f = intSumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold intSumFin
    rw [h ⟨0, Nat.zero_lt_succ k⟩, ih (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

private def listBezout : (l : List Nat) → (Fin l.length → Int)
  | [] => fun j => nomatch j
  | a :: as =>
    let p := natBezout a (listGcd as)
    let rest := listBezout as
    fun j =>
      match j with
      | ⟨0, _⟩ => p.1
      | ⟨i + 1, hi⟩ => p.2 * rest ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem listBezout_spec (l : List Nat) :
    intSumFin l.length (fun j => listBezout l j * (l.get j : Int)) = (listGcd l : Int) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold listGcd
    show (natBezout a (listGcd as)).1 * (a : Int) +
      intSumFin as.length (fun j => (natBezout a (listGcd as)).2 * listBezout as j * (as.get j : Int)) =
      (Nat.gcd a (listGcd as) : Int)
    have htail : intSumFin as.length
        (fun j => (natBezout a (listGcd as)).2 * listBezout as j * (as.get j : Int)) =
        (natBezout a (listGcd as)).2 * (listGcd as : Int) := by
      have h1 : intSumFin as.length
          (fun j => (natBezout a (listGcd as)).2 * (listBezout as j * (as.get j : Int))) =
          (natBezout a (listGcd as)).2 * intSumFin as.length (fun j => listBezout as j * (as.get j : Int)) :=
        intSumFin_mul_left as.length _ _
      rw [ih] at h1
      rw [← h1]
      apply intSumFin_congr
      intro j
      exact Int.mul_assoc _ _ _
    rw [htail]
    have hspec := natBezout_spec a (listGcd as)
    rw [Int.mul_comm (a : Int), Int.mul_comm (listGcd as : Int)] at hspec
    exact hspec.symm

private theorem listGcd_dvd (l : List Nat) (j : Fin l.length) :
    listGcd l ∣ l.get j := by
  induction l with
  | nil => exact nomatch j
  | cons a as ih =>
    cases j with
    | mk idx hidx =>
      cases idx with
      | zero =>
        unfold listGcd
        exact Nat.gcd_dvd_left a (listGcd as)
      | succ i =>
        unfold listGcd
        exact Nat.dvd_trans (Nat.gcd_dvd_right a (listGcd as))
          (ih ⟨i, Nat.lt_of_succ_lt_succ hidx⟩)

private theorem listGcd_pos_of_head_pos (a : Nat) (as : List Nat) (ha : 1 ≤ a) :
    1 ≤ listGcd (a :: as) := by
  unfold listGcd
  have hpos : 0 < Nat.gcd a (listGcd as) := Nat.gcd_pos_of_pos_left (listGcd as) (by omega)
  omega

private theorem listGcd_dvd_partSum (parts : List (Nat × Nat)) :
    listGcd (partSizes parts) ∣ partSum parts := by
  induction parts with
  | nil =>
    exact ⟨0, by rfl⟩
  | cons p ps ih =>
    unfold partSizes partSum listGcd
    unfold partSizes partSum at ih
    dsimp only [List.map, List.foldr]
    have hd1 : Nat.gcd p.1 (listGcd (ps.map Prod.fst)) ∣ p.1 * p.2 :=
      Nat.dvd_trans (Nat.gcd_dvd_left p.1 _) ⟨p.2, rfl⟩
    have hd2 : Nat.gcd p.1 (listGcd (ps.map Prod.fst)) ∣
        (ps.map (fun q => q.1 * q.2)).foldr (· + ·) 0 :=
      Nat.dvd_trans (Nat.gcd_dvd_right p.1 _) ih
    exact Nat.dvd_add hd1 hd2

private theorem list_get_map {α β : Type} (f : α → β) (l : List α) (j : Fin l.length) :
    (l.map f).get ⟨j.val, by rw [List.length_map]; exact j.isLt⟩ = f (l.get j) := by
  induction l with
  | nil => exact nomatch j
  | cons a as ih =>
    cases j with
    | mk idx hidx =>
      cases idx with
      | zero => rfl
      | succ i => exact ih ⟨i, Nat.lt_of_succ_lt_succ hidx⟩

private theorem part2_typeA (parts : List (Nat × Nat)) (hA : IsTypeAPart parts) :
    let k := parts.length
    let vec : Fin k → Nat := fun j => (parts.get j).1
    let d := listGcd (partSizes parts)
    1 ≤ d ∧
    (∃ (toFin : (Fin k → Int) → Fin d) (fromFin : Fin d → (Fin k → Int)),
      (∀ c, IsTorsMod vec (fromFin c)) ∧
      (∀ c, toFin (fromFin c) = c) ∧
      (∀ a b, ModVec vec a b → toFin a = toFin b) ∧
      (∀ a, IsTorsMod vec a → ModVec vec a (fromFin (toFin a))) ∧
      (∀ a b, (toFin (fun j => a j + b j)).val = ((toFin a).val + (toFin b).val) % d)) ∧
    (d ∣ partSum parts) := by
  rcases hA with ⟨hne, hall⟩
  have hd_pos : 1 ≤ listGcd (partSizes parts) := by
    cases parts with
    | nil => exact False.elim (hne rfl)
    | cons p ps =>
      have hp1 : 1 ≤ p.1 := (hall p (List.Mem.head ps)).1
      exact listGcd_pos_of_head_pos p.1 (partSizes ps) hp1
  refine ⟨hd_pos, ?_, listGcd_dvd_partSum parts⟩
  let k := parts.length
  let d := listGcd (partSizes parts)
  let vec : Fin k → Nat := fun j => (parts.get j).1
  have hlen : (partSizes parts).length = k := List.length_map Prod.fst
  have hd_dvd : ∀ j : Fin k, d ∣ vec j := by
    intro j
    have hget : (partSizes parts).get ⟨j.val, by rw [hlen]; exact j.isLt⟩ = vec j := by
      unfold partSizes
      exact list_get_map Prod.fst parts j
    rw [← hget]
    exact listGcd_dvd (partSizes parts) ⟨j.val, by rw [hlen]; exact j.isLt⟩
  have hd_mul_div : ∀ j : Fin k, (vec j / d) * d = vec j := by
    intro j
    rw [Nat.mul_comm]
    exact Nat.mul_div_cancel' (hd_dvd j)
  let u : Fin k → Int := fun j => listBezout (partSizes parts) ⟨j.val, by rw [hlen]; exact j.isLt⟩
  have hu_spec : intSumFin k (fun j => u j * (vec j : Int)) = (d : Int) := by
    have h0 := listBezout_spec (partSizes parts)
    have hcast : ∀ (n m : Nat) (hnm : n = m) (f : Fin m → Int),
        intSumFin m f = intSumFin n (fun j => f ⟨j.val, hnm ▸ j.isLt⟩) := by
      intro n m hnm f
      subst hnm
      rfl
    rw [hcast k (partSizes parts).length hlen.symm] at h0
    rw [← h0]
    apply intSumFin_congr
    intro j
    have hget : (partSizes parts).get ⟨j.val, by rw [hlen]; exact j.isLt⟩ = vec j := by
      unfold partSizes
      exact list_get_map Prod.fst parts j
    rw [hget]
  have hu_prim : intSumFin k (fun j => u j * ((vec j / d : Nat) : Int)) = 1 := by
    have h1 : (d : Int) * intSumFin k (fun j => u j * ((vec j / d : Nat) : Int)) = (d : Int) := by
      rw [← intSumFin_mul_left]
      have hcongr : intSumFin k (fun j => (d : Int) * (u j * ((vec j / d : Nat) : Int))) =
          intSumFin k (fun j => u j * (vec j : Int)) := by
        apply intSumFin_congr
        intro j
        have hm : ((vec j / d : Nat) : Int) * (d : Int) = (vec j : Int) := by
          rw [← Int.natCast_mul, hd_mul_div j]
        calc (d : Int) * (u j * ((vec j / d : Nat) : Int))
            = u j * (((vec j / d : Nat) : Int) * (d : Int)) := by
              rw [Int.mul_comm (d : Int), Int.mul_assoc, Int.mul_comm ((vec j / d : Nat) : Int)]
          _ = u j * (vec j : Int) := by rw [hm]
      rw [hcongr, hu_spec]
    have h2 : (d : Int) * intSumFin k (fun j => u j * ((vec j / d : Nat) : Int)) = (d : Int) * 1 := by
      rw [Int.mul_one]; exact h1
    exact Int.eq_of_mul_eq_mul_left (by omega : (d : Int) ≠ 0) h2
  let evalU : (Fin k → Int) → Int := fun a => intSumFin k (fun j => u j * a j)
  let toFin : (Fin k → Int) → Fin d := fun a =>
    ⟨(evalU a % (d : Int)).toNat, by
      have hlt : evalU a % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ (by omega)
      have hnn : 0 ≤ evalU a % (d : Int) := Int.emod_nonneg _ (by omega)
      omega⟩
  let fromFin : Fin d → (Fin k → Int) := fun c j => (c.val : Int) * ((vec j / d : Nat) : Int)
  have htoFin_val : ∀ a, ((toFin a).val : Int) = evalU a % (d : Int) := by
    intro a
    dsimp only [toFin]
    have hnn : 0 ≤ evalU a % (d : Int) := Int.emod_nonneg _ (by omega)
    exact Int.toNat_of_nonneg hnn
  have heval_from : ∀ c : Fin d, evalU (fromFin c) = (c.val : Int) := by
    intro c
    dsimp only [evalU, fromFin]
    have hcongr : intSumFin k (fun j => u j * ((c.val : Int) * ((vec j / d : Nat) : Int))) =
        intSumFin k (fun j => (c.val : Int) * (u j * ((vec j / d : Nat) : Int))) := by
      apply intSumFin_congr
      intro j
      rw [← Int.mul_assoc, Int.mul_comm (u j) (c.val : Int), Int.mul_assoc]
    rw [hcongr, intSumFin_mul_left, hu_prim, Int.mul_one]
  refine ⟨toFin, fromFin, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    refine ⟨d, hd_pos, (c.val : Int), fun j => ?_⟩
    dsimp only [fromFin]
    rw [Int.sub_zero]
    have hm : ((vec j / d : Nat) : Int) * (d : Int) = (vec j : Int) := by
      rw [← Int.natCast_mul, hd_mul_div j]
    calc (d : Int) * ((c.val : Int) * ((vec j / d : Nat) : Int))
        = (c.val : Int) * (((vec j / d : Nat) : Int) * (d : Int)) := by
          rw [Int.mul_comm (d : Int), Int.mul_assoc, Int.mul_comm ((vec j / d : Nat) : Int)]
      _ = (c.val : Int) * (vec j : Int) := by rw [hm]
  · intro c
    apply Fin.ext
    have hval := htoFin_val (fromFin c)
    rw [heval_from c] at hval
    have hmod : (c.val : Int) % (d : Int) = (c.val : Int) :=
      Int.emod_eq_of_lt (by omega) (by have := c.isLt; omega)
    rw [hmod] at hval
    omega
  · intro a b hab
    rcases hab with ⟨q, hq⟩
    apply Fin.ext
    have hdiff : evalU a = evalU b + q * (d : Int) := by
      dsimp only [evalU]
      have h1 : intSumFin k (fun j => u j * a j) =
          intSumFin k (fun j => u j * b j + q * (u j * (vec j : Int))) := by
        apply intSumFin_congr
        intro j
        have haj : a j = b j + q * (vec j : Int) := by have h := hq j; dsimp only [vec] at h ⊢; omega
        rw [haj, Int.mul_add]
        have hcomm : u j * (q * (vec j : Int)) = q * (u j * (vec j : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (u j) q, Int.mul_assoc]
        rw [hcomm]
      rw [h1, intSumFin_add, intSumFin_mul_left, hu_spec]
    have hmod : evalU a % (d : Int) = evalU b % (d : Int) := by
      rw [hdiff, Int.add_mul_emod_self_right]
    have ha := htoFin_val a
    have hb := htoFin_val b
    omega
  · intro a htors
    rcases htors with ⟨m, hm_pos, q, hq⟩
    have hm_eq : (m : Int) * evalU a = q * (d : Int) := by
      dsimp only [evalU]
      rw [← intSumFin_mul_left]
      have hcongr : intSumFin k (fun j => (m : Int) * (u j * a j)) =
          intSumFin k (fun j => q * (u j * (vec j : Int))) := by
        apply intSumFin_congr
        intro j
        have hqj : (m : Int) * a j = q * (vec j : Int) := by have h := hq j; dsimp only [vec] at h ⊢; omega
        calc (m : Int) * (u j * a j)
            = u j * ((m : Int) * a j) := by
              rw [← Int.mul_assoc, Int.mul_comm (m : Int) (u j), Int.mul_assoc]
          _ = u j * (q * (vec j : Int)) := by rw [hqj]
          _ = q * (u j * (vec j : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm (u j) q, Int.mul_assoc]
      rw [hcongr, intSumFin_mul_left, hu_spec]
    have ha_eq : ∀ j : Fin k, a j = evalU a * ((vec j / d : Nat) : Int) := by
      intro j
      apply Int.eq_of_mul_eq_mul_left (by omega : (m : Int) ≠ 0)
      have hqj : (m : Int) * a j = q * (vec j : Int) := by have h := hq j; dsimp only [vec] at h ⊢; omega
      have hm_div : (d : Int) * ((vec j / d : Nat) : Int) = (vec j : Int) := by
        rw [← Int.natCast_mul, Nat.mul_comm, hd_mul_div j]
      calc (m : Int) * a j = q * (vec j : Int) := hqj
        _ = q * ((d : Int) * ((vec j / d : Nat) : Int)) := by rw [hm_div]
        _ = (q * (d : Int)) * ((vec j / d : Nat) : Int) := (Int.mul_assoc _ _ _).symm
        _ = ((m : Int) * evalU a) * ((vec j / d : Nat) : Int) := by rw [hm_eq]
        _ = (m : Int) * (evalU a * ((vec j / d : Nat) : Int)) := Int.mul_assoc _ _ _
    refine ⟨evalU a / (d : Int), fun j => ?_⟩
    rw [ha_eq j]
    dsimp only [fromFin]
    rw [htoFin_val a]
    have hdiv : evalU a - evalU a % (d : Int) = (d : Int) * (evalU a / (d : Int)) := by
      have h := Int.emod_add_mul_ediv (evalU a) (d : Int)
      omega
    have hm_div : (d : Int) * ((vec j / d : Nat) : Int) = (vec j : Int) := by
      rw [← Int.natCast_mul, Nat.mul_comm, hd_mul_div j]
    calc evalU a * ((vec j / d : Nat) : Int) - (evalU a % (d : Int)) * ((vec j / d : Nat) : Int)
        = (evalU a - evalU a % (d : Int)) * ((vec j / d : Nat) : Int) := (Int.sub_mul _ _ _).symm
      _ = ((d : Int) * (evalU a / (d : Int))) * ((vec j / d : Nat) : Int) := by rw [hdiv]
      _ = (evalU a / (d : Int)) * ((d : Int) * ((vec j / d : Nat) : Int)) := by
          rw [Int.mul_comm (d : Int), Int.mul_assoc]
      _ = (evalU a / (d : Int)) * (vec j : Int) := by rw [hm_div]
  · intro a b
    have hadd : evalU (fun j => a j + b j) = evalU a + evalU b := by
      dsimp only [evalU]
      rw [← intSumFin_add]
      apply intSumFin_congr
      intro j
      exact Int.mul_add _ _ _
    have h1 := htoFin_val (fun j => a j + b j)
    have h2 := htoFin_val a
    have h3 := htoFin_val b
    rw [hadd] at h1
    have hmod_add : (evalU a + evalU b) % (d : Int) =
        (((toFin a).val : Int) + ((toFin b).val : Int)) % (d : Int) := by
      rw [Int.add_emod, ← h2, ← h3]
    rw [hmod_add, ← Int.natCast_add, ← Int.natCast_emod] at h1
    exact Int.ofNat.inj h1

/-! ### Section 3: Part 3 — Type C_n Center Image & Adjoint Component Group -/

private def findTrue : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
    if f ⟨0, Nat.zero_lt_succ n⟩ = true then some ⟨0, Nat.zero_lt_succ n⟩
    else
      match findTrue n (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => none
      | some j => some ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

private theorem findTrue_sound :
    ∀ (n : Nat) (f : Fin n → Bool) (j : Fin n),
      findTrue n f = some j → f j = true := by
  intro n
  induction n with
  | zero => intro f j h; cases h
  | succ n ih =>
    intro f j h
    unfold findTrue at h
    by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ = true
    · rw [if_pos h0] at h
      cases h
      exact h0
    · rw [if_neg h0] at h
      cases hrec : findTrue n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
      | none => rw [hrec] at h; cases h
      | some i =>
        rw [hrec] at h
        cases h
        exact ih _ i hrec

private theorem findTrue_complete :
    ∀ (n : Nat) (f : Fin n → Bool),
      (∃ j : Fin n, f j = true) → findTrue n f ≠ none := by
  intro n
  induction n with
  | zero => rintro f ⟨j, _⟩; exact nomatch j
  | succ n ih =>
    intro f ⟨j, hj⟩
    unfold findTrue
    by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ = true
    · rw [if_pos h0]
      intro h; cases h
    · rw [if_neg h0]
      cases j with
      | mk idx hidx =>
        cases idx with
        | zero => exact False.elim (h0 hj)
        | succ i =>
          have hne := ih (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
            ⟨⟨i, Nat.lt_of_succ_lt_succ hidx⟩, hj⟩
          cases hrec : findTrue n (fun k => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) with
          | none => exact False.elim (hne hrec)
          | some k => simp

private theorem mem_iff_exists_get {α : Type} (l : List α) (x : α) :
    x ∈ l ↔ ∃ j : Fin l.length, l.get j = x := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨j, _⟩; exact nomatch j
  | cons a as ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | tail _ hmem =>
        rcases ih.mp hmem with ⟨j, hj⟩
        exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
    · rintro ⟨⟨idx, hidx⟩, hj⟩
      cases idx with
      | zero =>
        dsimp only [List.get] at hj
        rw [hj]
        exact List.Mem.head as
      | succ i =>
        dsimp only [List.get] at hj
        exact List.Mem.tail a (ih.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ hidx⟩, hj⟩)

private theorem part3_typeC (parts : List (Nat × Nat)) (_hC : IsSympPart parts) :
    (centerImgC parts = (fun _ => false) ↔ ∀ p ∈ evenParts parts, p.2 % 2 = 0) ∧
    ((∃ p ∈ evenParts parts, p.2 % 2 = 1) →
      let a := (evenParts parts).length
      ∃ (q : (Fin a → Bool) → (Fin (a - 1) → Bool))
        (s : (Fin (a - 1) → Bool) → (Fin a → Bool)),
        (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
        (∀ w, q (s w) = w) ∧
        (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = centerImgC parts)) := by
  constructor
  · constructor
    · intro hzero p hp
      rcases (mem_iff_exists_get (evenParts parts) p).mp hp with ⟨j, hj⟩
      have hfj := congrFun hzero j
      unfold centerImgC at hfj
      rw [hj] at hfj
      have hne1 : p.2 % 2 ≠ 1 := by
        intro h1
        rw [h1] at hfj
        cases hfj
      omega
    · intro hall
      funext j
      unfold centerImgC
      have hp : (evenParts parts).get j ∈ evenParts parts :=
        (mem_iff_exists_get (evenParts parts) _).mpr ⟨j, rfl⟩
      have hev := hall _ hp
      rw [hev]
      rfl
  · rintro ⟨p, hp, hodd⟩
    let a := (evenParts parts).length
    let c := centerImgC parts
    have hex_true : ∃ j : Fin a, c j = true := by
      rcases (mem_iff_exists_get (evenParts parts) p).mp hp with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      dsimp only [c, centerImgC]
      rw [hj, hodd]
      rfl
    have hne_none := findTrue_complete a c hex_true
    match hft : findTrue a c with
    | none => exact False.elim (hne_none hft)
    | some j0 =>
      have hj0_true : c j0 = true := findTrue_sound a c j0 hft
      have ha_pos : 1 ≤ a := by have := j0.isLt; omega
      let skip : Fin (a - 1) → Fin a := fun i =>
        if hlt : i.val < j0.val then ⟨i.val, by omega⟩
        else ⟨i.val + 1, by have := i.isLt; omega⟩
      let q : (Fin a → Bool) → (Fin (a - 1) → Bool) := fun v i =>
        xor (v (skip i)) (v j0 && c (skip i))
      let s : (Fin (a - 1) → Bool) → (Fin a → Bool) := fun w j =>
        if hlt : j.val < j0.val then w ⟨j.val, by have := j0.isLt; omega⟩
        else if heq : j.val = j0.val then false
        else w ⟨j.val - 1, by have := j.isLt; omega⟩
      refine ⟨q, s, ?_, ?_, ?_⟩
      · intro u v
        funext i
        dsimp only [q, vecXor]
        cases u (skip i) <;> cases v (skip i) <;> cases u j0 <;> cases v j0 <;> cases c (skip i) <;> rfl
      · intro w
        funext i
        dsimp only [q, s]
        have hsj0 : (if hlt : j0.val < j0.val then w ⟨j0.val, by have := j0.isLt; omega⟩
                     else if heq : j0.val = j0.val then false
                     else w ⟨j0.val - 1, by have := j0.isLt; omega⟩) = false := by
          have h1 : ¬ j0.val < j0.val := Nat.lt_irrefl _
          simp [h1]
        rw [hsj0]
        simp only [Bool.false_and, Bool.bne_false]
        dsimp only [skip]
        by_cases hlt : i.val < j0.val
        · simp [hlt]
        · have h1 : ¬ (i.val + 1 < j0.val) := by omega
          have h2 : ¬ (i.val + 1 = j0.val) := by omega
          simp [hlt, h1, h2]
      · intro v
        constructor
        · intro hq0
          cases hv0 : v j0 with
          | false =>
            left
            funext j
            by_cases hlt : j.val < j0.val
            · have hi := congrFun hq0 ⟨j.val, by have := j0.isLt; omega⟩
              dsimp only [q, skip] at hi
              simp only [hlt, ↓reduceDIte, hv0, Bool.false_and, Bool.bne_false] at hi
              exact hi
            · by_cases heq : j.val = j0.val
              · have hj_eq : j = j0 := Fin.ext heq
                rw [hj_eq]; exact hv0
              · have hi := congrFun hq0 ⟨j.val - 1, by have := j.isLt; omega⟩
                dsimp only [q, skip] at hi
                have hnlt : ¬ (j.val - 1 < j0.val) := by omega
                simp only [hnlt, ↓reduceDIte, hv0, Bool.false_and, Bool.bne_false] at hi
                have hj_eq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin a) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [hj_eq] at hi
                exact hi
          | true =>
            right
            funext j
            by_cases hlt : j.val < j0.val
            · have hi := congrFun hq0 ⟨j.val, by have := j0.isLt; omega⟩
              dsimp only [q, skip] at hi
              simp only [hlt, ↓reduceDIte, hv0, Bool.true_and] at hi
              cases h1 : v j <;> cases h2 : c j <;> dsimp only [c] at h2 hi <;> simp [h1, h2] at hi ⊢
            · by_cases heq : j.val = j0.val
              · have hj_eq : j = j0 := Fin.ext heq
                rw [hj_eq, hv0]; exact hj0_true.symm
              · have hi := congrFun hq0 ⟨j.val - 1, by have := j.isLt; omega⟩
                dsimp only [q, skip] at hi
                have hnlt : ¬ (j.val - 1 < j0.val) := by omega
                simp only [hnlt, ↓reduceDIte, hv0, Bool.true_and] at hi
                have hj_eq : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin a) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [hj_eq] at hi
                cases h1 : v j <;> cases h2 : c j <;> dsimp only [c] at h2 hi <;> simp [h1, h2] at hi ⊢
        · rintro (rfl | rfl)
          · funext i; dsimp only [q]; rfl
          · funext i
            dsimp only [q]
            change xor (c (skip i)) (c j0 && c (skip i)) = false
            rw [hj0_true, Bool.true_and]
            cases c (skip i) <;> rfl

/-! ### Section 4: Part 4 — Even-Parity Hyperplane & Concrete Clifford 2-Group -/

private theorem xorFinAux_zero (n : Nat) :
    xorFinAux n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFinAux
    rw [ih]
    rfl

private theorem xorFinAux_congr (n : Nat) {f g : Fin n → Bool} (h : ∀ j, f j = g j) :
    xorFinAux n f = xorFinAux n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFinAux
    rw [ih (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem xorFinAux_xor (n : Nat) (f g : Fin n → Bool) :
    xorFinAux n (fun j => xor (f j) (g j)) = xor (xorFinAux n f) (xorFinAux n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorFinAux
    dsimp only
    rw [ih]
    cases xorFinAux n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;>
    cases xorFinAux n (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <;>
    cases f ⟨n, Nat.lt_succ_self n⟩ <;>
    cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

private theorem xorFinAux_and_left (n : Nat) (c : Bool) (f : Fin n → Bool) :
    xorFinAux n (fun j => c && f j) = (c && xorFinAux n f) := by
  cases c with
  | false =>
    simp only [Bool.false_and]
    exact xorFinAux_zero n
  | true =>
    simp only [Bool.true_and]

private theorem xorFinAux_comm (m n : Nat) (f : Fin m → Fin n → Bool) :
    xorFinAux m (fun j => xorFinAux n (fun k => f j k)) =
    xorFinAux n (fun k => xorFinAux m (fun j => f j k)) := by
  induction m with
  | zero =>
    show false = xorFinAux n (fun _ => false)
    exact (xorFinAux_zero n).symm
  | succ m ih =>
    show xor (xorFinAux m (fun j => xorFinAux n (fun k => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ k)))
             (xorFinAux n (fun k => f ⟨m, Nat.lt_succ_self m⟩ k)) =
         xorFinAux n (fun k => xor (xorFinAux m (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ k))
                                   (f ⟨m, Nat.lt_succ_self m⟩ k))
    rw [ih, ← xorFinAux_xor]

private theorem xorFinAux_single (n : Nat) (j0 : Fin n) (val : Bool) :
    xorFinAux n (fun k => decide (k = j0) && val) = val := by
  induction n with
  | zero => exact nomatch j0
  | succ n ih =>
    unfold xorFinAux
    dsimp only
    cases j0 with
    | mk idx hidx =>
      by_cases hlast : idx = n
      · subst idx
        have hzero : xorFinAux n (fun j => decide ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨n, hidx⟩) && val) = false := by
          apply Eq.trans (b := xorFinAux n (fun _ => false))
          · apply xorFinAux_congr
            intro j
            have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨n, hidx⟩ := by
              intro heq
              have hv : j.val = n := congrArg Fin.val heq
              have := j.isLt
              omega
            simp [hne]
          · exact xorFinAux_zero n
        rw [hzero]
        have heq_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨n, hidx⟩ := Fin.ext rfl
        rw [heq_last]
        simp
      · have hlt : idx < n := by omega
        have hlast_false : (decide ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = ⟨idx, hidx⟩) && val) = false := by
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨idx, hidx⟩ := by
            intro heq
            have hv : n = idx := congrArg Fin.val heq
            omega
          simp [hne]
        rw [hlast_false, Bool.xor_false]
        have hcongr : xorFinAux n (fun j => decide ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨idx, hidx⟩) && val) =
            xorFinAux n (fun j => decide (j = ⟨idx, hlt⟩) && val) := by
          apply xorFinAux_congr
          intro j
          have hiff : ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨idx, hidx⟩) ↔ (j = ⟨idx, hlt⟩) := by
            constructor
            · intro h; exact Fin.ext (congrArg (Fin.val (n := n + 1)) h)
            · intro h; exact Fin.ext (congrArg (Fin.val (n := n)) h)
          by_cases h : j = ⟨idx, hlt⟩
          · have h' := hiff.mpr h
            rw [decide_eq_true h, decide_eq_true h']
          · have h' : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨idx, hidx⟩ :=
              fun heq => h (hiff.mp heq)
            simp [h, h']
        rw [hcongr]
        exact ih ⟨idx, hlt⟩

private theorem cliffBeta_zero_left (b : Nat) (w : Fin b → Bool) :
    cliffBeta (fun _ => false) w = false := by
  unfold cliffBeta
  apply Eq.trans (b := xorFinAux b (fun _ => false))
  · apply xorFinAux_congr
    intro j
    apply Eq.trans (b := xorFinAux b (fun _ => false))
    · apply xorFinAux_congr; intro k; simp
    · exact xorFinAux_zero b
  · exact xorFinAux_zero b

private theorem cliffBeta_zero_right (b : Nat) (v : Fin b → Bool) :
    cliffBeta v (fun _ => false) = false := by
  unfold cliffBeta
  apply Eq.trans (b := xorFinAux b (fun _ => false))
  · apply xorFinAux_congr
    intro j
    apply Eq.trans (b := xorFinAux b (fun _ => false))
    · apply xorFinAux_congr; intro k; simp
    · exact xorFinAux_zero b
  · exact xorFinAux_zero b

private theorem cliffBeta_xor_left {b : Nat} (u v w : Fin b → Bool) :
    cliffBeta (vecXor u v) w = xor (cliffBeta u w) (cliffBeta v w) := by
  unfold cliffBeta vecXor
  rw [← xorFinAux_xor]
  apply xorFinAux_congr
  intro j
  rw [← xorFinAux_xor]
  apply xorFinAux_congr
  intro k
  cases decide (k.val ≤ j.val) <;> cases u j <;> cases v j <;> cases w k <;> rfl

private theorem cliffBeta_xor_right {b : Nat} (u v w : Fin b → Bool) :
    cliffBeta u (vecXor v w) = xor (cliffBeta u v) (cliffBeta u w) := by
  unfold cliffBeta vecXor
  rw [← xorFinAux_xor]
  apply xorFinAux_congr
  intro j
  rw [← xorFinAux_xor]
  apply xorFinAux_congr
  intro k
  cases decide (k.val ≤ j.val) <;> cases u j <;> cases v k <;> cases w k <;> rfl

private theorem cliffBeta_comm_diff {b : Nat} (v w : Fin b → Bool) :
    xor (cliffBeta v w) (cliffBeta w v) = xor (parityOf v && parityOf w) (interParity v w) := by
  unfold cliffBeta parityOf interParity
  have hswap : xorFinAux b (fun j => xorFinAux b (fun k => decide (k.val ≤ j.val) && w j && v k)) =
      xorFinAux b (fun j => xorFinAux b (fun k => decide (j.val ≤ k.val) && v j && w k)) := by
    rw [xorFinAux_comm]
    apply xorFinAux_congr
    intro j
    apply xorFinAux_congr
    intro k
    cases decide (j.val ≤ k.val) <;> cases v j <;> cases w k <;> rfl
  rw [hswap, ← xorFinAux_xor]
  have h1 : xorFinAux b (fun j =>
      xor (xorFinAux b (fun k => decide (k.val ≤ j.val) && v j && w k))
          (xorFinAux b (fun k => decide (j.val ≤ k.val) && v j && w k))) =
      xorFinAux b (fun j =>
        xor (xorFinAux b (fun k => v j && w k))
            (xorFinAux b (fun k => decide (k = j) && (v j && w j)))) := by
    apply xorFinAux_congr
    intro j
    rw [← xorFinAux_xor, ← xorFinAux_xor]
    apply xorFinAux_congr
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : k.val ≠ j.val := fun hv => hkj (Fin.ext hv)
      have h1 : decide (k.val ≤ j.val) = true ∧ decide (j.val ≤ k.val) = false ∨
                decide (k.val ≤ j.val) = false ∧ decide (j.val ≤ k.val) = true := by
        by_cases hlt : k.val < j.val
        · left
          constructor
          · exact decide_eq_true (by omega)
          · exact decide_eq_false (by omega)
        · right
          constructor
          · exact decide_eq_false (by omega)
          · exact decide_eq_true (by omega)
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      · simp [hkj, ha, hb]
  rw [h1, xorFinAux_xor]
  have hprod : xorFinAux b (fun j => xorFinAux b (fun k => v j && w k)) =
      (xorFinAux b v && xorFinAux b w) := by
    have hc : xorFinAux b (fun j => xorFinAux b (fun k => v j && w k)) =
        xorFinAux b (fun j => v j && xorFinAux b w) := by
      apply xorFinAux_congr
      intro j
      exact xorFinAux_and_left b (v j) w
    rw [hc]
    cases xorFinAux b w with
    | false =>
      simp only [Bool.and_false]
      exact xorFinAux_zero b
    | true =>
      simp only [Bool.and_true]
  have hdiag : xorFinAux b (fun j => xorFinAux b (fun k => decide (k = j) && (v j && w j))) =
      xorFinAux b (fun j => v j && w j) := by
    apply xorFinAux_congr
    intro j
    exact xorFinAux_single b j (v j && w j)
  rw [hprod, hdiag]

private theorem vecXor_assoc {n : Nat} (u v w : Fin n → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext j; dsimp only [vecXor]; cases u j <;> cases v j <;> cases w j <;> rfl

private theorem vecXor_comm {n : Nat} (u v : Fin n → Bool) :
    vecXor u v = vecXor v u := by
  funext j; dsimp only [vecXor]; cases u j <;> cases v j <;> rfl

private theorem vecXor_zero_left {n : Nat} (v : Fin n → Bool) :
    vecXor (fun _ => false) v = v := by
  funext j; dsimp only [vecXor]; cases v j <;> rfl

private theorem vecXor_zero_right {n : Nat} (v : Fin n → Bool) :
    vecXor v (fun _ => false) = v := by
  funext j; dsimp only [vecXor]; cases v j <;> rfl

private theorem vecXor_self {n : Nat} (v : Fin n → Bool) :
    vecXor v v = (fun _ => false) := by
  funext j; dsimp only [vecXor]; cases v j <;> rfl

private theorem xorFinAux_pair {b : Nat} (i0 i1 : Fin b) (hne : i0 ≠ i1) :
    xorFinAux b (fun j => decide (j = i0) || decide (j = i1)) = false := by
  have hcongr : xorFinAux b (fun j => decide (j = i0) || decide (j = i1)) =
      xorFinAux b (fun j => xor (decide (j = i0) && true) (decide (j = i1) && true)) := by
    apply xorFinAux_congr
    intro j
    by_cases h0 : j = i0
    · subst h0
      simp [hne]
    · by_cases h1 : j = i1
      · subst h1
        simp [h0]
      · simp [h0, h1]
  rw [hcongr, xorFinAux_xor, xorFinAux_single, xorFinAux_single]
  rfl

private theorem cliffBeta_pair_self {b : Nat} (i0 i1 : Fin b) (hlt : i0.val < i1.val) :
    cliffBeta (fun j => decide (j = i0) || decide (j = i1))
              (fun j => decide (j = i0) || decide (j = i1)) = true := by
  let v : Fin b → Bool := fun j => decide (j = i0) || decide (j = i1)
  have hne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; omega
  have hv0 : v i0 = true := by simp [v]
  have hv1 : v i1 = true := by simp [v]
  unfold cliffBeta
  have hcongr : xorFinAux b (fun j => xorFinAux b (fun k => decide (k.val ≤ j.val) && v j && v k)) =
      xorFinAux b (fun j => decide (j = i0) && true) := by
    apply xorFinAux_congr
    intro j
    by_cases hj0 : j = i0
    · rw [hj0]
      have h1 : xorFinAux b (fun k => decide (k.val ≤ i0.val) && v i0 && v k) =
          xorFinAux b (fun k => decide (k = i0) && true) := by
        apply xorFinAux_congr
        intro k
        by_cases hk0 : k = i0
        · rw [hk0]; simp [hv0]
        · by_cases hk1 : k = i1
          · rw [hk1]
            have hnotle : decide (i1.val ≤ i0.val) = false := decide_eq_false (by omega)
            simp [hne.symm, hnotle]
          · simp [v, hk0, hk1]
      rw [h1, xorFinAux_single]
      simp
    · by_cases hj1 : j = i1
      · rw [hj1]
        have h1 : xorFinAux b (fun k => decide (k.val ≤ i1.val) && v i1 && v k) =
            xorFinAux b (fun k => decide (k = i0) || decide (k = i1)) := by
          apply xorFinAux_congr
          intro k
          by_cases hk0 : k = i0
          · rw [hk0]
            have hle : decide (i0.val ≤ i1.val) = true := decide_eq_true (by omega)
            simp [v, hv1, hle]
          · by_cases hk1 : k = i1
            · rw [hk1]
              simp [v, hv1]
            · simp [v, hk0, hk1]
        rw [h1, xorFinAux_pair i0 i1 hne]
        simp [hne.symm]
      · have hvf : v j = false := by simp [v, hj0, hj1]
        have h1 : xorFinAux b (fun k => decide (k.val ≤ j.val) && v j && v k) = false := by
          apply Eq.trans (b := xorFinAux b (fun _ => false))
          · apply xorFinAux_congr; intro k; simp [hvf]
          · exact xorFinAux_zero b
        rw [h1]
        simp [hj0]
  change xorFinAux b (fun j => xorFinAux b (fun k => decide (k.val ≤ j.val) && v j && v k)) = true
  rw [hcongr, xorFinAux_single]

private theorem interParity_01_12 {b : Nat} (hb : 3 ≤ b) :
    let i0 : Fin b := ⟨0, by omega⟩
    let i1 : Fin b := ⟨1, by omega⟩
    let i2 : Fin b := ⟨2, by omega⟩
    interParity (fun j => decide (j = i0) || decide (j = i1))
                (fun j => decide (j = i1) || decide (j = i2)) = true := by
  intro i0 i1 i2
  unfold interParity
  have hcongr : xorFinAux b (fun j => (decide (j = i0) || decide (j = i1)) &&
                                       (decide (j = i1) || decide (j = i2))) =
      xorFinAux b (fun j => decide (j = i1) && true) := by
    apply xorFinAux_congr
    intro j
    by_cases h1 : j = i1
    · subst h1; simp
    · by_cases h0 : j = i0
      · subst h0
        have h02 : i0 ≠ i2 := fun h => by have hv : (0 : Nat) = 2 := congrArg Fin.val h; omega
        simp [h1, h02]
      · simp [h0, h1]
  rw [hcongr, xorFinAux_single]

private theorem part4_clifford (b : Nat) :
    (∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
       (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
      (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
      (∀ w, IsEvenVec (fromH w)) ∧
      (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
      (∀ w, toH (fromH w) = w)) ∧
    (IsCliffEven (cliffOne b) ∧ IsCliffEven (cliffZ0 b) ∧
     (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → IsCliffEven (cliffMul x y)) ∧
     (∀ x : CliffElem b, IsCliffEven x → IsCliffEven (cliffInv x))) ∧
    (∀ x y z : CliffElem b, cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z)) ∧
    (∀ x : CliffElem b, cliffMul (cliffOne b) x = x ∧ cliffMul x (cliffOne b) = x) ∧
    (∀ x : CliffElem b, cliffMul (cliffInv x) x = cliffOne b ∧ cliffMul x (cliffInv x) = cliffOne b) ∧
    (cliffZ0 b ≠ cliffOne b ∧ cliffMul (cliffZ0 b) (cliffZ0 b) = cliffOne b ∧
     ∀ x : CliffElem b, cliffMul (cliffZ0 b) x = cliffMul x (cliffZ0 b)) ∧
    (∀ x y : CliffElem b, (cliffMul x y).2 = vecXor x.2 y.2) ∧
    (∀ v : Fin b → Bool, IsEvenVec v → ∃ x : CliffElem b, IsCliffEven x ∧ x.2 = v) ∧
    (∀ x : CliffElem b, x.2 = (fun _ => false) ↔ x = cliffOne b ∨ x = cliffZ0 b) ∧
    (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
      cliffMul x y =
        if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
        else cliffMul y x) ∧
    ((∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔ b ≤ 2) ∧
    (2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
      (∀ v, IsEvenVec v → (s v).2 = v) ∧
      (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v))) := by
  have h1 : ∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
              (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
      (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
      (∀ w, IsEvenVec (fromH w)) ∧
      (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
      (∀ w, toH (fromH w) = w) := by
    cases b with
    | zero =>
      refine ⟨(fun _ j => nomatch j), (fun _ j => nomatch j), ?_, ?_, ?_, ?_⟩
      · intro u v; funext j; exact nomatch j
      · intro w; rfl
      · intro v _; funext j; exact nomatch j
      · intro w; funext j; exact nomatch j
    | succ n =>
      let toH : (Fin (n + 1) → Bool) → (Fin n → Bool) := fun v i =>
        v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let fromH : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun w j =>
        if h : j.val < n then w ⟨j.val, h⟩ else xorFinAux n w
      refine ⟨toH, fromH, ?_, ?_, ?_, ?_⟩
      · intro u v; funext i; rfl
      · intro w
        unfold IsEvenVec parityOf xorFinAux
        have hpref : xorFinAux n (fun j => fromH w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
            xorFinAux n w := by
          apply xorFinAux_congr
          intro j
          dsimp only [fromH]
          simp [j.isLt]
        have hlast : fromH w ⟨n, Nat.lt_succ_self n⟩ = xorFinAux n w := by
          dsimp only [fromH]
          have hnot : ¬ (n < n) := Nat.lt_irrefl n
          simp [hnot]
        rw [hpref, hlast]
        cases xorFinAux n w <;> rfl
      · intro v hv
        unfold IsEvenVec parityOf xorFinAux at hv
        funext j
        dsimp only [fromH, toH]
        by_cases hlt : j.val < n
        · simp [hlt]
        · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          rw [hj_eq]
          simp only [Nat.lt_irrefl n, ↓reduceDIte]
          cases hpref : xorFinAux n (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) <;>
          cases hlast : v ⟨n, Nat.lt_succ_self n⟩ <;> simp [hpref, hlast] at hv ⊢
      · intro w
        funext i
        dsimp only [toH, fromH]
        simp [i.isLt]
  have h2 : IsCliffEven (cliffOne b) ∧ IsCliffEven (cliffZ0 b) ∧
      (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → IsCliffEven (cliffMul x y)) ∧
      (∀ x : CliffElem b, IsCliffEven x → IsCliffEven (cliffInv x)) := by
    refine ⟨xorFinAux_zero b, xorFinAux_zero b, ?_, ?_⟩
    · intro x y hx hy
      unfold IsCliffEven IsEvenVec parityOf at hx hy
      unfold IsCliffEven IsEvenVec parityOf cliffMul
      dsimp only
      unfold vecXor
      rw [xorFinAux_xor, hx, hy]
      rfl
    · intro x hx
      exact hx
  have h3 : ∀ x y z : CliffElem b, cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z) := by
    intro x y z
    unfold cliffMul
    apply Prod.ext
    · dsimp only
      rw [cliffBeta_xor_left, cliffBeta_xor_right]
      cases x.1 <;> cases y.1 <;> cases z.1 <;>
      cases cliffBeta x.2 y.2 <;> cases cliffBeta x.2 z.2 <;> cases cliffBeta y.2 z.2 <;> rfl
    · exact vecXor_assoc x.2 y.2 z.2
  have h4 : ∀ x : CliffElem b, cliffMul (cliffOne b) x = x ∧ cliffMul x (cliffOne b) = x := by
    intro x
    constructor
    · unfold cliffMul cliffOne
      apply Prod.ext
      · dsimp only
        rw [cliffBeta_zero_left]
        cases x.1 <;> rfl
      · exact vecXor_zero_left x.2
    · unfold cliffMul cliffOne
      apply Prod.ext
      · dsimp only
        rw [cliffBeta_zero_right]
        cases x.1 <;> rfl
      · exact vecXor_zero_right x.2
  have h5 : ∀ x : CliffElem b, cliffMul (cliffInv x) x = cliffOne b ∧ cliffMul x (cliffInv x) = cliffOne b := by
    intro x
    constructor
    · unfold cliffMul cliffInv cliffOne
      apply Prod.ext
      · dsimp only
        cases x.1 <;> cases cliffBeta x.2 x.2 <;> rfl
      · exact vecXor_self x.2
    · unfold cliffMul cliffInv cliffOne
      apply Prod.ext
      · dsimp only
        cases x.1 <;> cases cliffBeta x.2 x.2 <;> rfl
      · exact vecXor_self x.2
  have h6 : cliffZ0 b ≠ cliffOne b ∧ cliffMul (cliffZ0 b) (cliffZ0 b) = cliffOne b ∧
      ∀ x : CliffElem b, cliffMul (cliffZ0 b) x = cliffMul x (cliffZ0 b) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst h
      cases h1
    · unfold cliffMul cliffZ0 cliffOne
      apply Prod.ext
      · dsimp only; rw [cliffBeta_zero_left]; rfl
      · dsimp only; exact vecXor_zero_left _
    · intro x
      unfold cliffMul cliffZ0
      apply Prod.ext
      · dsimp only; rw [cliffBeta_zero_left, cliffBeta_zero_right]; cases x.1 <;> rfl
      · rw [vecXor_zero_left, vecXor_zero_right]
  have h7 : ∀ x y : CliffElem b, (cliffMul x y).2 = vecXor x.2 y.2 := fun _ _ => rfl
  have h8 : ∀ v : Fin b → Bool, IsEvenVec v → ∃ x : CliffElem b, IsCliffEven x ∧ x.2 = v :=
    fun v hv => ⟨(false, v), hv, rfl⟩
  have h9 : ∀ x : CliffElem b, x.2 = (fun _ => false) ↔ x = cliffOne b ∨ x = cliffZ0 b := by
    intro x
    cases x with
    | mk s v =>
      constructor
      · intro hv
        dsimp only at hv
        subst hv
        cases s with
        | false => left; rfl
        | true => right; rfl
      · rintro (h | h) <;> (rw [h]; rfl)
  have h10 : ∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
      cliffMul x y =
        if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
        else cliffMul y x := by
    intro x y hx hy
    have hdiff := cliffBeta_comm_diff x.2 y.2
    unfold IsCliffEven IsEvenVec at hx hy
    rw [hx, hy] at hdiff
    simp only [Bool.false_and, Bool.false_bne] at hdiff
    cases hint : interParity x.2 y.2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hint] at hdiff
      unfold cliffMul
      apply Prod.ext
      · dsimp only
        cases h1 : cliffBeta x.2 y.2 <;> cases h2 : cliffBeta y.2 x.2 <;>
        cases x.1 <;> cases y.1 <;> simp [h1, h2] at hdiff ⊢
      · exact vecXor_comm x.2 y.2
    | true =>
      simp only [↓reduceIte]
      rw [hint] at hdiff
      unfold cliffMul cliffZ0
      apply Prod.ext
      · dsimp only
        rw [cliffBeta_zero_left]
        cases h1 : cliffBeta x.2 y.2 <;> cases h2 : cliffBeta y.2 x.2 <;>
        cases x.1 <;> cases y.1 <;> simp [h1, h2] at hdiff ⊢
      · rw [vecXor_zero_left]
        exact vecXor_comm x.2 y.2
  have h11 : (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔ b ≤ 2 := by
    constructor
    · intro hcomm
      by_cases hle : b ≤ 2
      · exact hle
      · have hge3 : 3 ≤ b := by omega
        let i0 : Fin b := ⟨0, by omega⟩
        let i1 : Fin b := ⟨1, by omega⟩
        let i2 : Fin b := ⟨2, by omega⟩
        let x : CliffElem b := (false, fun j => decide (j = i0) || decide (j = i1))
        let y : CliffElem b := (false, fun j => decide (j = i1) || decide (j = i2))
        have hx : IsCliffEven x := xorFinAux_pair i0 i1 (fun h => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega)
        have hy : IsCliffEven y := xorFinAux_pair i1 i2 (fun h => by have hv : (1 : Nat) = 2 := congrArg Fin.val h; omega)
        have hxy := hcomm x y hx hy
        have hform := h10 x y hx hy
        have hint : interParity x.2 y.2 = true := interParity_01_12 hge3
        rw [hint] at hform
        simp only [↓reduceIte] at hform
        rw [hxy] at hform
        have hfst := congrArg Prod.fst hform
        unfold cliffMul cliffZ0 at hfst
        dsimp only at hfst
        rw [cliffBeta_zero_left] at hfst
        cases (xor (xor y.1 x.1) (cliffBeta y.2 x.2)) <;> simp at hfst
    · intro hle x y hx hy
      have hint_false : interParity x.2 y.2 = false := by
        cases b with
        | zero => rfl
        | succ b1 =>
          cases b1 with
          | zero =>
            unfold IsCliffEven IsEvenVec parityOf at hx
            unfold interParity
            simp only [xorFinAux, Bool.false_bne] at hx ⊢
            rw [hx]
            rfl
          | succ b2 =>
            cases b2 with
            | zero =>
              unfold IsCliffEven IsEvenVec parityOf at hx hy
              unfold interParity
              simp only [xorFinAux, Bool.false_bne] at hx hy ⊢
              have hx' : xor (x.2 ⟨0, by omega⟩) (x.2 ⟨1, by omega⟩) = false := hx
              have hy' : xor (y.2 ⟨0, by omega⟩) (y.2 ⟨1, by omega⟩) = false := hy
              show xor (x.2 ⟨0, by omega⟩ && y.2 ⟨0, by omega⟩)
                       (x.2 ⟨1, by omega⟩ && y.2 ⟨1, by omega⟩) = false
              revert hx' hy'
              cases x.2 ⟨0, by omega⟩ <;> cases x.2 ⟨1, by omega⟩ <;>
              cases y.2 ⟨0, by omega⟩ <;> cases y.2 ⟨1, by omega⟩ <;>
              intro hx' hy' <;> cases hx' <;> cases hy' <;> rfl
            | succ _ => omega
      have hform := h10 x y hx hy
      rw [hint_false] at hform
      exact hform
  have h12 : 2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
      (∀ v, IsEvenVec v → (s v).2 = v) ∧
      (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v)) := by
    intro hb2 ⟨s, hs_sec, hs_hom⟩
    let i0 : Fin b := ⟨0, by omega⟩
    let i1 : Fin b := ⟨1, by omega⟩
    let v : Fin b → Bool := fun j => decide (j = i0) || decide (j = i1)
    have hv_even : IsEvenVec v := xorFinAux_pair i0 i1 (fun h => by have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega)
    have h0_even : IsEvenVec (fun _ : Fin b => false) := xorFinAux_zero b
    have hs0_snd : (s (fun _ => false)).2 = (fun _ => false) := hs_sec _ h0_even
    have hs0_idem : s (fun _ => false) = cliffMul (s (fun _ => false)) (s (fun _ => false)) := by
      have h := hs_hom (fun _ => false) (fun _ => false) h0_even h0_even
      rw [vecXor_zero_left] at h
      exact h
    have hs0_fst : (s (fun _ => false)).1 = false := by
      have hfst := congrArg Prod.fst hs0_idem
      unfold cliffMul at hfst
      dsimp only at hfst
      rw [hs0_snd, cliffBeta_zero_left] at hfst
      cases hval : (s (fun _ => false)).1 <;> rw [hval] at hfst <;> simp at hfst ⊢
    have hvv := hs_hom v v hv_even hv_even
    rw [vecXor_self] at hvv
    have hfst := congrArg Prod.fst hvv
    rw [hs0_fst] at hfst
    unfold cliffMul at hfst
    dsimp only at hfst
    have hlt01 : i0.val < i1.val := by dsimp only [i0, i1]; omega
    rw [hs_sec v hv_even, cliffBeta_pair_self i0 i1 hlt01] at hfst
    cases (s v).1 <;> simp at hfst
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem part4_q8_witness :
    ∃ x y : CliffElem 3,
      IsCliffEven x ∧ IsCliffEven y ∧
      cliffMul x x = cliffZ0 3 ∧
      cliffMul y y = cliffZ0 3 ∧
      cliffMul (cliffMul x y) (cliffMul x y) = cliffZ0 3 ∧
      cliffMul x y = cliffMul (cliffZ0 3) (cliffMul y x) := by
  let x : CliffElem 3 := (false, fun j => decide (j.val = 0) || decide (j.val = 1))
  let y : CliffElem 3 := (false, fun j => decide (j.val = 1) || decide (j.val = 2))
  refine ⟨x, y, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · apply Prod.ext; rfl; funext j; rcases j with ⟨idx, hidx⟩; match idx with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · apply Prod.ext; rfl; funext j; rcases j with ⟨idx, hidx⟩; match idx with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · apply Prod.ext; rfl; funext j; rcases j with ⟨idx, hidx⟩; match idx with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
  · apply Prod.ext; rfl; funext j; rcases j with ⟨idx, hidx⟩; match idx with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega

private theorem part4_spin_pi1 (parts : List (Nat × Nat)) :
    spinPi1Nontrivial parts = true ↔ ∃ p ∈ oddParts parts, 2 ≤ p.2 := by
  unfold spinPi1Nontrivial
  induction oddParts parts with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨p, hp, _⟩; cases hp
  | cons p ps ih =>
    dsimp only [List.any]
    constructor
    · intro h
      by_cases hp2 : 2 ≤ p.2
      · exact ⟨p, List.Mem.head ps, hp2⟩
      · have hdec : decide (2 ≤ p.2) = false := decide_eq_false hp2
        rw [hdec, Bool.false_or] at h
        rcases ih.mp h with ⟨q, hq, hq2⟩
        exact ⟨q, List.Mem.tail p hq, hq2⟩
    · rintro ⟨q, hq, hq2⟩
      cases hq with
      | head =>
        have hdec : decide (2 ≤ p.2) = true := decide_eq_true hq2
        rw [hdec, Bool.true_or]
      | tail _ hmem =>
        rw [ih.mpr ⟨q, hmem, hq2⟩, Bool.or_true]

/-! ### Section 5: Part 5 — Exact Dimensions & Distinguished Orbits -/

private theorem foldr_add_eq_zero (l : List Nat) :
    l.foldr (· + ·) 0 = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil =>
    constructor
    · intro _ x hx; cases hx
    · intro _; rfl
  | cons a as ih =>
    dsimp only [List.foldr]
    constructor
    · intro h x hx
      have ha : a = 0 := by omega
      have has : as.foldr (· + ·) 0 = 0 := by omega
      cases hx with
      | head => exact ha
      | tail _ hmem => exact (ih.mp has) x hmem
    · intro hall
      have ha : a = 0 := hall a (List.Mem.head as)
      have has : as.foldr (· + ·) 0 = 0 := ih.mpr (fun x hx => hall x (List.Mem.tail a hx))
      omega

private theorem foldr_map_eq_zero {α : Type} (f : α → Nat) (l : List α) :
    (l.map f).foldr (· + ·) 0 = 0 ↔ ∀ p ∈ l, f p = 0 := by
  rw [foldr_add_eq_zero]
  constructor
  · intro h p hp
    exact h (f p) (List.mem_map_of_mem hp)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact h p hp

private theorem mem_oddParts_iff (parts : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ oddParts parts ↔ p ∈ parts ∧ p.1 % 2 = 1 := by
  unfold oddParts
  rw [List.mem_filter]
  constructor
  · rintro ⟨hp, hodd⟩
    exact ⟨hp, beq_iff_eq.mp hodd⟩
  · rintro ⟨hp, hodd⟩
    exact ⟨hp, beq_iff_eq.mpr hodd⟩

private theorem part5_distinguished (parts : List (Nat × Nat)) :
    (IsTypeAPart parts → (dimA parts = 0 ↔ ∃ n, parts = [(n, 1)] ∧ 1 ≤ n)) ∧
    (IsSympPart parts → (dimC parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 0 ∧ p.2 = 1)) ∧
    (IsOrthPart parts → (dimBD parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 1 ∧ p.2 = 1)) ∧
    (IsOrthPart parts → dimBD parts = 0 → spinPi1Nontrivial parts = false) := by
  have hA : IsTypeAPart parts → (dimA parts = 0 ↔ ∃ n, parts = [(n, 1)] ∧ 1 ≤ n) := by
    rintro ⟨hne, hall⟩
    constructor
    · intro hdim
      cases parts with
      | nil => exact False.elim (hne rfl)
      | cons p ps =>
        have hp := hall p (List.Mem.head ps)
        cases ps with
        | nil =>
          unfold dimA at hdim
          dsimp only [List.map, List.foldr] at hdim
          have hr1 : p.2 = 1 := by
            have : p.2 * p.2 ≤ 1 := by omega
            have hge1 : 1 ≤ p.2 := hp.2
            cases h2 : p.2 with
            | zero => omega
            | succ r' =>
              cases r' with
              | zero => rfl
              | succ r'' =>
                have hmul : 2 * 2 ≤ (r'' + 1 + 1) * (r'' + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
                rw [h2] at this
                omega
          refine ⟨p.1, ?_, hp.1⟩
          cases p with
          | mk a b =>
            dsimp only at hr1
            rw [hr1]
        | cons q qs =>
          have hq := hall q (List.Mem.tail p (List.Mem.head qs))
          unfold dimA at hdim
          dsimp only [List.map, List.foldr] at hdim
          have hp2 : 1 ≤ p.2 * p.2 := Nat.mul_le_mul hp.2 hp.2
          have hq2 : 1 ≤ q.2 * q.2 := Nat.mul_le_mul hq.2 hq.2
          omega
    · rintro ⟨n, rfl, _⟩
      rfl
  have hC : IsSympPart parts → (dimC parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 0 ∧ p.2 = 1) := by
    intro hsymp
    unfold dimC
    rw [foldr_map_eq_zero]
    constructor
    · intro h p hp
      have h0 := h p hp
      have hvalid := hsymp p hp
      by_cases hodd : p.1 % 2 = 1
      · have hbeq : (p.1 % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbeq, ↓reduceIte] at h0
        have hr1 : 1 ≤ p.2 := hvalid.2.1
        have hprod : 1 * 2 ≤ p.2 * (p.2 + 1) := Nat.mul_le_mul hr1 (by omega : 2 ≤ p.2 + 1)
        omega
      · have hev : p.1 % 2 = 0 := by omega
        have hbeq : (p.1 % 2 == 1) = false := by
          cases hb : (p.1 % 2 == 1) with
          | false => rfl
          | true => have := beq_iff_eq.mp hb; omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h0
        have hr1 : 1 ≤ p.2 := hvalid.2.1
        have hr_le : p.2 ≤ 1 := by
          by_cases hge2 : 2 ≤ p.2
          · have hprod : 2 * 1 ≤ p.2 * (p.2 - 1) := Nat.mul_le_mul hge2 (by omega : 1 ≤ p.2 - 1)
            omega
          · omega
        exact ⟨hev, by omega⟩
    · intro hall p hp
      rcases hall p hp with ⟨hev, hr1⟩
      have hbeq : (p.1 % 2 == 1) = false := by
        cases hb : (p.1 % 2 == 1) with
        | false => rfl
        | true => have := beq_iff_eq.mp hb; omega
      simp only [hbeq, hr1]
      rfl
  have hBD : IsOrthPart parts → (dimBD parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 1 ∧ p.2 = 1) := by
    intro horth
    unfold dimBD
    rw [foldr_map_eq_zero]
    constructor
    · intro h p hp
      have h0 := h p hp
      have hvalid := horth p hp
      by_cases hodd : p.1 % 2 = 1
      · have hbeq : (p.1 % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbeq, ↓reduceIte] at h0
        have hr1 : 1 ≤ p.2 := hvalid.2.1
        have hr_le : p.2 ≤ 1 := by
          by_cases hge2 : 2 ≤ p.2
          · have hprod : 2 * 1 ≤ p.2 * (p.2 - 1) := Nat.mul_le_mul hge2 (by omega : 1 ≤ p.2 - 1)
            omega
          · omega
        exact ⟨hodd, by omega⟩
      · have hbeq : (p.1 % 2 == 1) = false := by
          cases hb : (p.1 % 2 == 1) with
          | false => rfl
          | true => have := beq_iff_eq.mp hb; omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h0
        have hr1 : 1 ≤ p.2 := hvalid.2.1
        have hprod : 1 * 2 ≤ p.2 * (p.2 + 1) := Nat.mul_le_mul hr1 (by omega : 2 ≤ p.2 + 1)
        omega
    · intro hall p hp
      rcases hall p hp with ⟨hodd, hr1⟩
      have hbeq : (p.1 % 2 == 1) = true := beq_iff_eq.mpr hodd
      rw [hbeq, hr1]
      rfl
  refine ⟨hA, hC, hBD, ?_⟩
  intro horth hdim
  have hall := (hBD horth).mp hdim
  cases hsp : spinPi1Nontrivial parts with
  | false => rfl
  | true =>
    rcases (part4_spin_pi1 parts).mp hsp with ⟨p, hp_odd, hp2⟩
    have hp_mem : p ∈ parts := ((mem_oddParts_iff parts p).mp hp_odd).1
    have hp1 : p.2 = 1 := (hall p hp_mem).2
    omega

end OMA.P_mo_500775

theorem OMA.solution : type_of% @OMA.S_mo_500775.main :=
  ⟨OMA.P_mo_500775.part1_levi,
   OMA.P_mo_500775.part1_isogeny,
   OMA.P_mo_500775.part2_typeA,
   OMA.P_mo_500775.part3_typeC,
   OMA.P_mo_500775.part4_clifford,
   OMA.P_mo_500775.part4_q8_witness,
   OMA.P_mo_500775.part4_spin_pi1,
   OMA.P_mo_500775.part5_distinguished⟩
