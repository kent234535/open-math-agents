import OMAStatements.S_mo_480751

/-!
# Proof of `mo-480751`: Freudenthal Suspension Homomorphism and Hopf Invariant Kernel

Proves the exact EHP-Freudenthal reduction theorem, the mod-8 congruence
classification, and constructs explicit benchmark realizations for
`m = 2, 4, 6, 8, 14` from first principles.
-/

open OMA.S_mo_480751

namespace OMA.S_mo_480751_Proof

/-! ## Section 1: Basic Abelian Group and Homomorphism Lemmas -/

private theorem ab_add_zero (A : AbGroup) (a : A.carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGroup) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_eq_of_sub_eq_zero (A : AbGroup) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem ab_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem ab_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_add_left_cancel B (a := f.toFun a)
  rw [← f.map_add, ab_add_right_neg, ab_map_zero, ab_add_right_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  apply ab_add_left_cancel A (a := A.zero)
  rw [ab_add_right_neg, A.zero_add]

private theorem ab_hom_int_mul {B : AbGroup} (f : AbHom intGroup B)
    (h : AbHom B intGroup) (k c : Int) (hc : h.toFun (f.toFun (1 : Int)) = c) :
    h.toFun (f.toFun k) = k * c := by
  have hnat : ∀ n : Nat, h.toFun (f.toFun (Int.ofNat n)) = Int.ofNat n * c := by
    intro n
    induction n with
    | zero =>
      have h0 : f.toFun (0 : Int) = B.zero := ab_map_zero f
      have hh0 : h.toFun B.zero = (0 : Int) := ab_map_zero h
      change h.toFun (f.toFun (0 : Int)) = (0 : Int) * c
      rw [h0, hh0, Int.zero_mul]
    | succ n ih =>
      have hadd := f.map_add (Int.ofNat n) (1 : Int)
      have hhadd := h.map_add (f.toFun (Int.ofNat n)) (f.toFun (1 : Int))
      change h.toFun (f.toFun (intGroup.add (Int.ofNat n) (1 : Int))) = Int.ofNat (n + 1) * c
      rw [hadd, hhadd, ih, hc]
      change Int.ofNat n * c + c = (Int.ofNat n + 1) * c
      rw [Int.add_mul, Int.one_mul]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hstep1 : f.toFun (Int.negSucc n) = B.neg (f.toFun (Int.ofNat (n + 1))) :=
      ab_map_neg f (Int.ofNat (n + 1))
    have hstep2 : h.toFun (B.neg (f.toFun (Int.ofNat (n + 1)))) =
        intGroup.neg (h.toFun (f.toFun (Int.ofNat (n + 1)))) :=
      ab_map_neg h (f.toFun (Int.ofNat (n + 1)))
    rw [hstep1, hstep2, hnat (n + 1)]
    change -(Int.ofNat (n + 1) * c) = Int.negSucc n * c
    rw [← Int.neg_mul]
    rfl

private noncomputable def abIsoOfBijective {A B : AbGroup} (f : AbHom A B)
    (hinj : IsInjective f) (hsurj : IsSurjective f) : AbIso A B :=
  let invFun : B.carrier → A.carrier := fun y => Classical.choose (hsurj y)
  have hright : ∀ y, f.toFun (invFun y) = y := fun y => Classical.choose_spec (hsurj y)
  have hleft : ∀ x, invFun (f.toFun x) = x := fun x => hinj _ _ (hright (f.toFun x))
  { toHom := f
    invHom :=
      { toFun := invFun
        map_add := fun y1 y2 => by
          apply hinj
          rw [hright, f.map_add, hright, hright] }
    left_inv := hleft
    right_inv := hright }

private def abIsoRefl (A : AbGroup) : AbIso A A where
  toHom := { toFun := id, map_add := fun _ _ => rfl }
  invHom := { toFun := id, map_add := fun _ _ => rfl }
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fin2_surj_inj (f : Fin 2 → Fin 2) (hsurj : ∀ y, ∃ x, f x = y) :
    ∀ x1 x2, f x1 = f x2 → x1 = x2 := by
  rcases hsurj ⟨0, by omega⟩ with ⟨a0, ha0⟩
  rcases hsurj ⟨1, by omega⟩ with ⟨a1, ha1⟩
  have hne : a0.val ≠ a1.val := by
    intro h; have heq : a0 = a1 := Fin.ext h; subst heq; rw [ha0] at ha1; cases ha1
  intro x1 x2 hfx
  apply Fin.ext
  by_cases hneq : x1.val = x2.val
  · exact hneq
  · exfalso
    have h0 : x1 = a0 ∨ x1 = a1 := by
      by_cases h : x1.val = a0.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    have h1 : x2 = a0 ∨ x2 = a1 := by
      by_cases h : x2.val = a0.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl
    · exact hneq rfl
    · rw [ha0, ha1] at hfx; cases hfx
    · rw [ha1, ha0] at hfx; cases hfx
    · exact hneq rfl

private theorem no_surj_fin2_to_ge3 {d : Nat} (hd : 3 ≤ d) (f : Fin 2 → Fin d) :
    ¬ (∀ y : Fin d, ∃ x : Fin 2, f x = y) := by
  intro hsurj
  rcases hsurj ⟨0, by omega⟩ with ⟨x0, hx0⟩
  rcases hsurj ⟨1, by omega⟩ with ⟨x1, hx1⟩
  rcases hsurj ⟨2, by omega⟩ with ⟨x2, hx2⟩
  rcases x0 with ⟨v0, hv0⟩; rcases x1 with ⟨v1, hv1⟩; rcases x2 with ⟨v2, hv2⟩
  have h01 : v0 ≠ v1 := by
    intro heq; subst heq; rw [hx0] at hx1; cases hx1
  have h02 : v0 ≠ v2 := by
    intro heq; subst heq; rw [hx0] at hx2; cases hx2
  have h12 : v1 ≠ v2 := by
    intro heq; subst heq; rw [hx1] at hx2; cases hx2
  omega

/-! ## Section 2: Pillar 1 — Exact EHP-Freudenthal Reduction Theorem -/

private theorem ehp_zero_iff_hopf_inj (D : EHPFreudenthalData) :
    IsZeroHom D.E ↔ IsInjective D.h := by
  constructor
  · intro hE x y hxy
    have hdiff : D.h.toFun (D.piTarget.add x (D.piTarget.neg y)) = (0 : Int) := by
      rw [D.h.map_add, ab_map_neg D.h, hxy]
      exact ab_add_right_neg intGroup (D.h.toFun y)
    rcases (D.ehp_exact _).mp hdiff with ⟨u, hu⟩
    rw [hE u] at hu
    exact ab_eq_of_sub_eq_zero D.piTarget hu.symm
  · intro hinj u
    have h0 : D.h.toFun (D.E.toFun u) = (0 : Int) := (D.ehp_exact _).mpr ⟨u, rfl⟩
    apply hinj
    rw [h0, ab_map_zero D.h]; rfl

private theorem hopf_of_P (D : EHPFreudenthalData) (k : Int) :
    D.h.toFun (D.P.toFun k) = (2 : Int) * k := by
  rw [ab_hom_int_mul D.P D.h k 2 D.hopf_whitehead, Int.mul_comm]

private theorem ker_stab_inj (D : EHPFreudenthalData) :
    IsInjective ({ toFun := fun x : (kerGroup D.h).carrier => D.stab.toFun x.val
                   map_add := fun x y => D.stab.map_add x.val y.val } :
                 AbHom (kerGroup D.h) D.piStable) := by
  intro x y hxy
  have hdiff : D.stab.toFun (D.piTarget.add x.val (D.piTarget.neg y.val)) = D.piStable.zero := by
    rw [D.stab.map_add, ab_map_neg D.stab, hxy, ab_add_right_neg]
  rcases (D.stab_ker _).mp hdiff with ⟨k, hk⟩
  have h2k : (2 : Int) * k = 0 := by
    rw [← hopf_of_P D k, hk, D.h.map_add, ab_map_neg D.h, x.property, y.property]
    rfl
  have hk0 : k = 0 := by omega
  subst hk0
  change D.P.toFun intGroup.zero = _ at hk
  rw [ab_map_zero D.P] at hk
  exact Subtype.ext (ab_eq_of_sub_eq_zero D.piTarget hk.symm)

private theorem pillar1_hopf_two (D : EHPFreudenthalData) (h2 : HasHopfInvTwoOnly D) :
    Nonempty (AbIso (kerGroup D.h) D.piStable) ∧
    (IsZeroHom D.E ↔ IsTrivialGroup D.piStable) ∧
    (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
    (∀ (d : Nat) (hd : 2 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
      IsSurjective q → ¬ IsZeroHom D.E) := by
  let incl : AbHom (kerGroup D.h) D.piStable :=
    { toFun := fun x => D.stab.toFun x.val
      map_add := fun x y => D.stab.map_add x.val y.val }
  have hinj : IsInjective incl := ker_stab_inj D
  have hsurj : IsSurjective incl := by
    intro y
    rcases D.stab_surj y with ⟨x, hx⟩
    rcases h2 x with ⟨k, hk⟩
    let x' := D.piTarget.add x (D.piTarget.neg (D.P.toFun k))
    have hx'ker : D.h.toFun x' = (0 : Int) := by
      simp only [x']
      rw [D.h.map_add, ab_map_neg D.h, hk, hopf_of_P D k]
      exact ab_add_right_neg intGroup ((2 : Int) * k)
    refine ⟨⟨x', hx'ker⟩, ?_⟩
    change D.stab.toFun x' = y
    simp only [x']
    have hPk : D.stab.toFun (D.P.toFun k) = D.piStable.zero := (D.stab_ker _).mpr ⟨k, rfl⟩
    rw [D.stab.map_add, ab_map_neg D.stab, hx, hPk]
    have hneg0 : D.piStable.neg D.piStable.zero = D.piStable.zero := ab_neg_zero D.piStable
    rw [hneg0, ab_add_zero]
  have hiso : AbIso (kerGroup D.h) D.piStable := abIsoOfBijective incl hinj hsurj
  have hiff : IsZeroHom D.E ↔ IsTrivialGroup D.piStable := by
    rw [ehp_zero_iff_hopf_inj]
    constructor
    · intro hhinj y
      rcases hsurj y with ⟨x, rfl⟩
      have hx0 : x.val = D.piTarget.zero := by
        apply hhinj; rw [x.property, ab_map_zero D.h]
      change D.stab.toFun x.val = D.piStable.zero
      rw [hx0, ab_map_zero D.stab]
    · intro htriv x y hxy
      have hdiff : D.h.toFun (D.piTarget.add x (D.piTarget.neg y)) = (0 : Int) := by
        rw [D.h.map_add, ab_map_neg D.h, hxy]
        exact ab_add_right_neg intGroup (D.h.toFun y)
      let z : (kerGroup D.h).carrier := ⟨D.piTarget.add x (D.piTarget.neg y), hdiff⟩
      have hz0 : z = (kerGroup D.h).zero := by
        apply hinj
        rw [htriv (incl.toFun z), ab_map_zero incl]
      exact ab_eq_of_sub_eq_zero D.piTarget (congrArg Subtype.val hz0)
  refine ⟨⟨hiso⟩, hiff, ?_, ?_⟩
  · intro hE
    have htriv : IsTrivialGroup D.piStable := hiff.mp hE
    have hPinj : IsInjective D.P := by
      intro (k1 : Int) (k2 : Int) hPk
      have hh : (2 : Int) * k1 = (2 : Int) * k2 := by
        rw [← hopf_of_P D k1, ← hopf_of_P D k2, hPk]
      change k1 = k2
      omega
    have hPsurj : IsSurjective D.P := by
      intro x
      exact (D.stab_ker x).mp (htriv (D.stab.toFun x))
    have hisoP : AbIso intGroup D.piTarget := abIsoOfBijective D.P hPinj hPsurj
    exact ⟨{ toHom := hisoP.invHom
             invHom := hisoP.toHom
             left_inv := hisoP.right_inv
             right_inv := hisoP.left_inv }⟩
  · intro d hd q hqsurj hE
    have htriv : IsTrivialGroup D.piStable := hiff.mp hE
    rcases hqsurj ⟨1, by omega⟩ with ⟨y, hy⟩
    rw [htriv y, ab_map_zero q] at hy
    have hval := congrArg Fin.val hy
    simp [zModGroup] at hval

private theorem pillar1_hopf_one (D : EHPFreudenthalData) (h1 : HasHopfInvOne D) :
    (∃ (i : AbHom (kerGroup D.h) D.piStable)
       (p : AbHom D.piStable (zModGroup 2 (by omega))),
      IsShortExact (kerGroup D.h) D.piStable (zModGroup 2 (by omega)) i p) ∧
    (IsZeroHom D.E ↔ Nonempty (AbIso D.piStable (zModGroup 2 (by omega)))) ∧
    (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
    (∀ (d : Nat) (hd : 3 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
      IsSurjective q → ¬ IsZeroHom D.E) := by
  rcases h1 with ⟨g, hg⟩
  let z2 := zModGroup 2 (by omega)
  let incl : AbHom (kerGroup D.h) D.piStable :=
    { toFun := fun x => D.stab.toFun x.val
      map_add := fun x y => D.stab.map_add x.val y.val }
  have hinj : IsInjective incl := ker_stab_inj D
  let mod2Fin (a : Int) : Fin 2 := ⟨(a % 2).toNat, by omega⟩
  have hmod2_eq : ∀ a b : Int, (∃ k : Int, a - b = 2 * k) → mod2Fin a = mod2Fin b := by
    intro a b ⟨k, hk⟩
    apply Fin.ext
    simp only [mod2Fin]
    omega
  have hmod2_add : ∀ a b : Int, mod2Fin (a + b) = z2.add (mod2Fin a) (mod2Fin b) := by
    intro a b
    apply Fin.ext
    simp only [mod2Fin, z2, zModGroup]
    omega
  let pFun : D.piStable.carrier → Fin 2 := fun y =>
    mod2Fin (D.h.toFun (Classical.choose (D.stab_surj y)))
  have hp_spec : ∀ x : D.piTarget.carrier, pFun (D.stab.toFun x) = mod2Fin (D.h.toFun x) := by
    intro x
    let x0 := Classical.choose (D.stab_surj (D.stab.toFun x))
    have hx0 : D.stab.toFun x0 = D.stab.toFun x := Classical.choose_spec (D.stab_surj (D.stab.toFun x))
    have hdiff : D.stab.toFun (D.piTarget.add x0 (D.piTarget.neg x)) = D.piStable.zero := by
      rw [D.stab.map_add, ab_map_neg D.stab, hx0, ab_add_right_neg]
    rcases (D.stab_ker _).mp hdiff with ⟨k, hk⟩
    apply hmod2_eq
    refine ⟨k, ?_⟩
    have hhk : D.h.toFun (D.piTarget.add x0 (D.piTarget.neg x)) = 2 * k := by
      rw [← hk, hopf_of_P D k]; rfl
    rw [D.h.map_add, ab_map_neg D.h] at hhk
    exact hhk
  let p : AbHom D.piStable z2 :=
    { toFun := pFun
      map_add := fun y1 y2 => by
        rcases D.stab_surj y1 with ⟨x1, rfl⟩
        rcases D.stab_surj y2 with ⟨x2, rfl⟩
        rw [← D.stab.map_add, hp_spec, hp_spec, hp_spec, D.h.map_add]
        exact hmod2_add _ _ }
  have hpsurj : IsSurjective p := by
    intro r
    match r with
    | ⟨0, _⟩ =>
      refine ⟨D.piStable.zero, ab_map_zero p⟩
    | ⟨1, _⟩ =>
      refine ⟨D.stab.toFun g, ?_⟩
      change pFun (D.stab.toFun g) = ⟨1, by omega⟩
      rw [hp_spec, hg]
      rfl
  have hexact : ∀ y : D.piStable.carrier, p.toFun y = z2.zero ↔ ∃ x : (kerGroup D.h).carrier, incl.toFun x = y := by
    intro y
    constructor
    · intro hpy
      rcases D.stab_surj y with ⟨x, rfl⟩
      change pFun (D.stab.toFun x) = ⟨0, by omega⟩ at hpy
      rw [hp_spec] at hpy
      have hval := congrArg Fin.val hpy
      simp only [mod2Fin] at hval
      let hxInt : Int := D.h.toFun x
      let k : Int := hxInt / 2
      have hk : hxInt = 2 * k := by
        have hv' : (hxInt % 2).toNat = 0 := hval
        omega
      let x' := D.piTarget.add x (D.piTarget.neg (D.P.toFun k))
      have hx'ker : D.h.toFun x' = (0 : Int) := by
        simp only [x']
        rw [D.h.map_add, ab_map_neg D.h]
        let hp : Int := D.h.toFun (D.P.toFun k)
        have hpk : hp = 2 * k := hopf_of_P D k
        change hxInt + -hp = 0
        omega
      refine ⟨⟨x', hx'ker⟩, ?_⟩
      change D.stab.toFun x' = D.stab.toFun x
      simp only [x']
      have hPk : D.stab.toFun (D.P.toFun k) = D.piStable.zero := (D.stab_ker _).mpr ⟨k, rfl⟩
      rw [D.stab.map_add, ab_map_neg D.stab, hPk]
      have hneg0 : D.piStable.neg D.piStable.zero = D.piStable.zero := ab_neg_zero D.piStable
      rw [hneg0, ab_add_zero]
    · rintro ⟨x, rfl⟩
      change pFun (D.stab.toFun x.val) = ⟨0, by omega⟩
      rw [hp_spec, x.property]
      rfl
  have hses : IsShortExact (kerGroup D.h) D.piStable z2 incl p := ⟨hinj, hpsurj, hexact⟩
  have hiff : IsZeroHom D.E ↔ Nonempty (AbIso D.piStable z2) := by
    rw [ehp_zero_iff_hopf_inj]
    constructor
    · intro hhinj
      have hpinj : IsInjective p := by
        intro y1 y2 hp12
        have hdiff : p.toFun (D.piStable.add y1 (D.piStable.neg y2)) = z2.zero := by
          rw [p.map_add, ab_map_neg p, hp12, ab_add_right_neg]
        rcases (hexact _).mp hdiff with ⟨x, hx⟩
        have hx0 : x.val = D.piTarget.zero := by
          apply hhinj; rw [x.property, ab_map_zero D.h]
        change D.stab.toFun x.val = _ at hx
        rw [hx0, ab_map_zero D.stab] at hx
        exact ab_eq_of_sub_eq_zero D.piStable hx.symm
      exact ⟨abIsoOfBijective p hpinj hpsurj⟩
    · rintro ⟨e⟩
      have hcomp_surj : ∀ r : Fin 2, ∃ t : Fin 2, p.toFun (e.invHom.toFun t) = r := by
        intro r
        rcases hpsurj r with ⟨y, hy⟩
        exact ⟨e.toHom.toFun y, by rw [e.left_inv, hy]⟩
      have hcomp_inj := fin2_surj_inj (fun t => p.toFun (e.invHom.toFun t)) hcomp_surj
      have hpinj : IsInjective p := by
        intro y1 y2 hp12
        have heq : e.toHom.toFun y1 = e.toHom.toFun y2 := by
          apply hcomp_inj
          rw [e.left_inv, e.left_inv, hp12]
        rw [← e.left_inv y1, ← e.left_inv y2, heq]
      intro x1 x2 hh12
      have hdiff : D.h.toFun (D.piTarget.add x1 (D.piTarget.neg x2)) = (0 : Int) := by
        rw [D.h.map_add, ab_map_neg D.h, hh12]
        exact ab_add_right_neg intGroup (D.h.toFun x2)
      let z : (kerGroup D.h).carrier := ⟨D.piTarget.add x1 (D.piTarget.neg x2), hdiff⟩
      have hpz : p.toFun (incl.toFun z) = z2.zero := (hexact _).mpr ⟨z, rfl⟩
      have hiz : incl.toFun z = D.piStable.zero := by
        apply hpinj; rw [hpz, ab_map_zero p]
      have hz0 : z = (kerGroup D.h).zero := by
        apply hinj; rw [hiz, ab_map_zero incl]
      exact ab_eq_of_sub_eq_zero D.piTarget (congrArg Subtype.val hz0)
  refine ⟨⟨incl, p, hses⟩, hiff, ?_, ?_⟩
  · intro hE
    have hhinj : IsInjective D.h := (ehp_zero_iff_hopf_inj D).mp hE
    have hhsurj : IsSurjective D.h := by
      intro k
      let zsmul : Int → D.piTarget.carrier :=
        fun n =>
          match n with
          | Int.ofNat m => Nat.rec D.piTarget.zero (fun _ acc => D.piTarget.add g acc) m
          | Int.negSucc m =>
              D.piTarget.neg (Nat.rec D.piTarget.zero (fun _ acc => D.piTarget.add g acc) (m + 1))
      have hzsmul_h : ∀ n : Int, D.h.toFun (zsmul n) = n := by
        have hnat : ∀ m : Nat,
            D.h.toFun (Nat.rec D.piTarget.zero (fun _ acc => D.piTarget.add g acc) m) = Int.ofNat m := by
          intro m
          induction m with
          | zero => exact ab_map_zero D.h
          | succ m ih =>
            dsimp only
            rw [D.h.map_add, hg, ih]
            change (1 : Int) + (m : Int) = ((m + 1 : Nat) : Int)
            omega
        intro n
        cases n with
        | ofNat m => exact hnat m
        | negSucc m =>
          dsimp only [zsmul]
          rw [ab_map_neg D.h, hnat (m + 1)]
          rfl
      exact ⟨zsmul k, hzsmul_h k⟩
    exact ⟨abIsoOfBijective D.h hhinj hhsurj⟩
  · intro d hd q hqsurj hE
    rcases hiff.mp hE with ⟨e⟩
    apply no_surj_fin2_to_ge3 hd (fun t => q.toFun (e.invHom.toFun t))
    intro r
    rcases hqsurj r with ⟨y, hy⟩
    exact ⟨e.toHom.toFun y, by rw [e.left_inv, hy]⟩

/-! ## Section 3: Pillar 2 — Congruence Classification mod 8 -/

private theorem pillar2_mod8 (m : Nat) (hge : 2 ≤ m) (heven : m % 2 = 0) :
    m = 2 ∨ m = 6 ∨ (m % 4 = 0 ∨ (m % 8 = 2 ∧ 10 ≤ m)) ∨ (m % 8 = 6 ∧ 14 ≤ m) := by
  omega

/-! ## Section 4: Pillar 3 — Concrete Benchmark Realizations (`m = 2, 4, 6, 8, 14`) -/

private def trivialGroup : AbGroup where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private def prodGroup (A B : AbGroup) : AbGroup where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  add_left_neg a := Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)

private def intModFin (d : Nat) (hd : 0 < d) (a : Int) : Fin d :=
  ⟨(a % (d : Int)).toNat, by
    have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
    have hlt : a % (d : Int) < (d : Int) := Int.emod_lt_of_pos a hdI
    omega⟩

private theorem intModFin_add (d : Nat) (hd : 0 < d) (a b : Int) :
    intModFin d hd (a + b) = (zModGroup d hd).add (intModFin d hd a) (intModFin d hd b) := by
  apply Fin.ext
  simp only [intModFin, zModGroup]
  have hdI : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have ha0 : 0 ≤ a % (d : Int) := Int.emod_nonneg a (Int.ne_of_gt hdI)
  have hb0 : 0 ≤ b % (d : Int) := Int.emod_nonneg b (Int.ne_of_gt hdI)
  have ha1 : a % (d : Int) < (d : Int) := Int.emod_lt_of_pos a hdI
  have hb1 : b % (d : Int) < (d : Int) := Int.emod_lt_of_pos b hdI
  have h1 : (a + b) % (d : Int) = (a % (d : Int) + b % (d : Int)) % (d : Int) :=
    Int.add_emod a b (d : Int)
  rw [h1]
  have heq : a % (d : Int) + b % (d : Int) = (((a % (d : Int)).toNat + (b % (d : Int)).toNat : Nat) : Int) := by
    omega
  rw [heq, ← Int.natCast_emod]
  rfl

/-- Benchmark `m = 2`: `0 -> Z -id-> Z`, `Z -*2-> Z -mod 2-> Z/2Z -> 0`. -/
private def benchD2 : EHPFreudenthalData where
  piUnstable := trivialGroup
  piTarget := intGroup
  piStable := zModGroup 2 (by omega)
  E := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  h := { toFun := fun (x : Int) => x, map_add := fun _ _ => rfl }
  P := { toFun := fun (k : Int) => (2 : Int) * k, map_add := fun (a b : Int) => Int.mul_add 2 a b }
  stab := { toFun := fun (x : Int) => intModFin 2 (by omega) x,
            map_add := fun (a b : Int) => intModFin_add 2 (by omega) a b }
  ehp_exact := fun (x : Int) => by
    constructor
    · intro hx; exact ⟨(), hx.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  stab_surj r := ⟨((r.val : Nat) : Int), by
    apply Fin.ext; simp only [intModFin]; omega⟩
  stab_ker := fun (x : Int) => by
    constructor
    · intro hx
      have hv := congrArg Fin.val hx
      simp only [intModFin, zModGroup] at hv
      exact ⟨x / 2, by change (2 : Int) * (x / 2) = x; omega⟩
    · rintro ⟨(k : Int), rfl⟩
      apply Fin.ext
      simp only [intModFin, zModGroup]
      omega
  hopf_whitehead := rfl

/-- Generic benchmark for `m = 4` (`n = 12`) and `m = 8` (`n = 120`):
    `Z/nZ -> Z x Z/nZ -> Z`, `Z -> Z x Z/nZ -> Z/(2n)Z -> 0`. -/
private def mkHopfOneBench (n : Nat) (hn : 0 < n) : EHPFreudenthalData where
  piUnstable := zModGroup n hn
  piTarget := prodGroup intGroup (zModGroup n hn)
  piStable := zModGroup (2 * n) (by omega)
  E :=
    { toFun := fun t => ((0 : Int), t)
      map_add := fun _ _ => Prod.ext rfl rfl }
  h :=
    { toFun := fun (x : Int × Fin n) => x.1
      map_add := fun _ _ => rfl }
  P :=
    { toFun := fun (k : Int) => ((2 : Int) * k, intModFin n hn k)
      map_add := fun (a b : Int) => Prod.ext (Int.mul_add 2 a b) (intModFin_add n hn a b) }
  stab :=
    { toFun := fun (x : Int × Fin n) => intModFin (2 * n) (by omega) (x.1 - (2 : Int) * (x.2.val : Int))
      map_add := fun (x y : Int × Fin n) => by
        let x1 : Int := x.1
        let y1 : Int := y.1
        let x2 : Nat := x.2.val
        let y2 : Nat := y.2.val
        have hdivN : n * ((x2 + y2) / n) + (x2 + y2) % n = x2 + y2 := Nat.div_add_mod (x2 + y2) n
        have hdivI : (n : Int) * (((x2 + y2) / n : Nat) : Int) + (((x2 + y2) % n : Nat) : Int) =
            (x2 : Int) + (y2 : Int) := by
          have := congrArg (fun t : Nat => (t : Int)) hdivN
          simpa [Int.natCast_add, Int.natCast_mul] using this
        have h2nI : ((2 * n : Nat) : Int) * (((x2 + y2) / n : Nat) : Int) =
            2 * ((n : Int) * (((x2 + y2) / n : Nat) : Int)) := by
          rw [Int.natCast_mul, Int.mul_assoc]; rfl
        have hsum : (x1 + y1) - 2 * (((x2 + y2) % n : Nat) : Int) =
            (x1 - 2 * (x2 : Int)) + (y1 - 2 * (y2 : Int)) +
            ((2 * n : Nat) : Int) * (((x2 + y2) / n : Nat) : Int) := by
          rw [h2nI]; omega
        change intModFin (2 * n) (by omega) ((x1 + y1) - 2 * (((x2 + y2) % n : Nat) : Int)) =
          (zModGroup (2 * n) (by omega)).add
            (intModFin (2 * n) (by omega) (x1 - 2 * (x2 : Int)))
            (intModFin (2 * n) (by omega) (y1 - 2 * (y2 : Int)))
        rw [hsum]
        have hmod : intModFin (2 * n) (by omega)
            ((x1 - 2 * (x2 : Int)) + (y1 - 2 * (y2 : Int)) +
             ((2 * n : Nat) : Int) * (((x2 + y2) / n : Nat) : Int)) =
            intModFin (2 * n) (by omega) ((x1 - 2 * (x2 : Int)) + (y1 - 2 * (y2 : Int))) := by
          apply Fin.ext
          simp only [intModFin]
          rw [Int.add_mul_emod_self_left]
        rw [hmod]
        exact intModFin_add (2 * n) (by omega) _ _ }
  ehp_exact := fun (x : Int × Fin n) => by
    constructor
    · intro hx
      exact ⟨x.2, Prod.ext hx.symm rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  stab_surj r := ⟨((r.val : Int), ⟨0, hn⟩), by
    apply Fin.ext
    simp only [intModFin]
    change (((r.val : Int) - 2 * (0 : Int)) % ((2 * n : Nat) : Int)).toNat = r.val
    rw [Int.mul_zero, Int.sub_zero, Int.emod_eq_of_lt (by omega) (by omega)]
    omega⟩
  stab_ker := fun (x : Int × Fin n) => by
    constructor
    · intro hx
      let x1 : Int := x.1
      let x2 : Fin n := x.2
      have hv := congrArg Fin.val hx
      simp only [intModFin, zModGroup] at hv
      have h2n : (0 : Int) < ((2 * n : Nat) : Int) := by omega
      have hmod0 : (x1 - 2 * (x2.val : Int)) % ((2 * n : Nat) : Int) = 0 := by
        have hnn : 0 ≤ (x1 - 2 * (x2.val : Int)) % ((2 * n : Nat) : Int) :=
          Int.emod_nonneg _ (Int.ne_of_gt h2n)
        change ((x1 - 2 * (x2.val : Int)) % ((2 * n : Nat) : Int)).toNat = 0 at hv
        omega
      let q : Int := (x1 - 2 * (x2.val : Int)) / ((2 * n : Nat) : Int)
      have hdiv : x1 - 2 * (x2.val : Int) = ((2 * n : Nat) : Int) * q := by
        have hdm := Int.mul_ediv_add_emod (x1 - 2 * (x2.val : Int)) ((2 * n : Nat) : Int)
        change ((2 * n : Nat) : Int) * q + (x1 - 2 * (x2.val : Int)) % ((2 * n : Nat) : Int) =
          x1 - 2 * (x2.val : Int) at hdm
        omega
      have h2nq : ((2 * n : Nat) : Int) * q = 2 * ((n : Int) * q) := by
        rw [Int.natCast_mul, Int.mul_assoc]; rfl
      let k : Int := (x2.val : Int) + (n : Int) * q
      refine ⟨k, Prod.ext ?_ ?_⟩
      · change 2 * k = x1
        have : 2 * k = 2 * (x2.val : Int) + 2 * ((n : Int) * q) := Int.mul_add 2 _ _
        omega
      · apply Fin.ext
        simp only [intModFin]
        have hkmod : k % (n : Int) = (x2.val : Int) := by
          have hkdef : k = (x2.val : Int) + (n : Int) * q := rfl
          rw [hkdef, Int.add_mul_emod_self_left,
              Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hkmod]
        omega
    · rintro ⟨(k : Int), rfl⟩
      apply Fin.ext
      simp only [intModFin, zModGroup]
      have hnI : (0 : Int) < (n : Int) := by omega
      have hkm : 0 ≤ k % (n : Int) := Int.emod_nonneg k (Int.ne_of_gt hnI)
      have hdiv := Int.mul_ediv_add_emod k (n : Int)
      have h2nq : ((2 * n : Nat) : Int) * (k / (n : Int)) = 2 * ((n : Int) * (k / (n : Int))) := by
        rw [Int.natCast_mul, Int.mul_assoc]; rfl
      have hdiff : (2 : Int) * k - 2 * (((k % (n : Int)).toNat : Nat) : Int) =
          ((2 * n : Nat) : Int) * (k / (n : Int)) := by
        rw [h2nq]; omega
      change (((2 : Int) * k - 2 * (((k % (n : Int)).toNat : Nat) : Int)) %
        ((2 * n : Nat) : Int)).toNat = 0
      rw [hdiff, Int.mul_emod_right]
      rfl
  hopf_whitehead := rfl

/-- Benchmark `m = 6`: `Z/2Z -0-> Z -*2-> Z`, `Z -id-> Z -> 0 -> 0`. -/
private def benchD6 : EHPFreudenthalData where
  piUnstable := zModGroup 2 (by omega)
  piTarget := intGroup
  piStable := trivialGroup
  E := { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  h := { toFun := fun (x : Int) => (2 : Int) * x, map_add := fun (a b : Int) => Int.mul_add 2 a b }
  P := { toFun := fun (k : Int) => k, map_add := fun _ _ => rfl }
  stab := { toFun := fun _ => (), map_add := fun _ _ => rfl }
  ehp_exact := fun (x : Int) => by
    constructor
    · intro hx
      refine ⟨⟨0, by omega⟩, ?_⟩
      change (2 : Int) * x = 0 at hx
      change (0 : Int) = x
      omega
    · rintro ⟨_, rfl⟩; rfl
  stab_surj _ := ⟨(0 : Int), rfl⟩
  stab_ker x := by
    constructor
    · intro _; exact ⟨x, rfl⟩
    · intro _; rfl
  hopf_whitehead := rfl

/-- Benchmark `m = 14`: `Z/3Z -> Z x Z/3Z -> Z`, `Z -> Z x Z/3Z -> Z/3Z -> 0`. -/
private def benchD14 : EHPFreudenthalData where
  piUnstable := zModGroup 3 (by omega)
  piTarget := prodGroup intGroup (zModGroup 3 (by omega))
  piStable := zModGroup 3 (by omega)
  E := { toFun := fun t => ((0 : Int), t), map_add := fun _ _ => Prod.ext rfl rfl }
  h := { toFun := fun (x : Int × Fin 3) => (2 : Int) * x.1,
         map_add := fun (a b : Int × Fin 3) => Int.mul_add 2 a.1 b.1 }
  P := { toFun := fun (k : Int) => (k, ⟨0, by omega⟩), map_add := fun _ _ => Prod.ext rfl rfl }
  stab := { toFun := fun (x : Int × Fin 3) => x.2, map_add := fun _ _ => rfl }
  ehp_exact := fun (x : Int × Fin 3) => by
    constructor
    · intro hx
      refine ⟨x.2, Prod.ext ?_ rfl⟩
      change (2 : Int) * x.1 = 0 at hx
      change (0 : Int) = x.1
      omega
    · rintro ⟨_, rfl⟩; rfl
  stab_surj r := ⟨((0 : Int), r), rfl⟩
  stab_ker x := by
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  hopf_whitehead := rfl

private theorem pillar3_benchmarks :
    ∃ (D2 D4 D6 D8 D14 : EHPFreudenthalData),
      (HasHopfInvOne D2 ∧ Nonempty (AbIso D2.piStable (zModGroup 2 (by omega))) ∧ IsZeroHom D2.E) ∧
      (HasHopfInvOne D4 ∧ Nonempty (AbIso D4.piStable (zModGroup 24 (by omega))) ∧ ¬ IsZeroHom D4.E) ∧
      (HasHopfInvTwoOnly D6 ∧ IsTrivialGroup D6.piStable ∧ IsZeroHom D6.E) ∧
      (HasHopfInvOne D8 ∧ Nonempty (AbIso D8.piStable (zModGroup 240 (by omega))) ∧ ¬ IsZeroHom D8.E) ∧
      (HasHopfInvTwoOnly D14 ∧ Nonempty (AbIso D14.piStable (zModGroup 3 (by omega))) ∧ ¬ IsZeroHom D14.E) := by
  let D4 := mkHopfOneBench 12 (by omega)
  let D8 := mkHopfOneBench 120 (by omega)
  refine ⟨benchD2, D4, benchD6, D8, benchD14, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨(1 : Int), rfl⟩, ⟨abIsoRefl (zModGroup 2 (by omega))⟩, fun _ => rfl⟩
  · refine ⟨⟨((1 : Int), (⟨0, by omega⟩ : Fin 12)), rfl⟩,
            ⟨abIsoRefl (zModGroup 24 (by omega))⟩, ?_⟩
    intro h0
    have h1 := congrArg Prod.snd (h0 (⟨1, by omega⟩ : Fin 12))
    have hv := congrArg Fin.val h1
    simp [D4, mkHopfOneBench, prodGroup, zModGroup] at hv
  · exact ⟨fun (x : Int) => ⟨x, rfl⟩, fun (x : Unit) => by cases x; rfl, fun _ => rfl⟩
  · refine ⟨⟨((1 : Int), (⟨0, by omega⟩ : Fin 120)), rfl⟩,
            ⟨abIsoRefl (zModGroup 240 (by omega))⟩, ?_⟩
    intro h0
    have h1 := congrArg Prod.snd (h0 (⟨1, by omega⟩ : Fin 120))
    have hv := congrArg Fin.val h1
    simp [D8, mkHopfOneBench, prodGroup, zModGroup] at hv
  · refine ⟨fun (x : Int × Fin 3) => ⟨x.1, rfl⟩, ⟨abIsoRefl (zModGroup 3 (by omega))⟩, ?_⟩
    intro h0
    have h1 := congrArg Prod.snd (h0 (⟨1, by omega⟩ : Fin 3))
    have hv := congrArg Fin.val h1
    simp [benchD14, prodGroup, zModGroup] at hv

end OMA.S_mo_480751_Proof

theorem OMA.solution : type_of% @OMA.S_mo_480751.main :=
  ⟨fun D => ⟨OMA.S_mo_480751_Proof.ehp_zero_iff_hopf_inj D,
             OMA.S_mo_480751_Proof.pillar1_hopf_two D,
             OMA.S_mo_480751_Proof.pillar1_hopf_one D⟩,
   OMA.S_mo_480751_Proof.pillar2_mod8,
   OMA.S_mo_480751_Proof.pillar3_benchmarks⟩
