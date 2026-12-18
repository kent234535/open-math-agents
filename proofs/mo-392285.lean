import OMAStatements.S_mo_392285

open OMA.S_mo_392285

private lemma ab_add_right_neg (A : AbGrp) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  calc A.neg A.zero
      = A.add (A.neg A.zero) A.zero := (A.add_zero _).symm
    _ = A.zero := A.add_left_neg A.zero

private lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  calc A.neg (A.neg a)
      = A.add (A.neg (A.neg a)) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg (A.neg a)) (A.add (A.neg a) a) := by rw [A.add_left_neg]
    _ = A.add (A.add (A.neg (A.neg a)) (A.neg a)) a := (A.add_assoc _ _ _).symm
    _ = A.add A.zero a := by rw [A.add_left_neg]
    _ = a := A.zero_add a

private lemma ab_neg_add (A : AbGrp) (u v : A.Carrier) :
    A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := by
  have hsum : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
    calc A.add (A.add (A.neg u) (A.neg v)) (A.add u v)
        = A.add (A.add (A.neg u) u) (A.add (A.neg v) v) := by
            rw [A.add_assoc, ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u,
                A.add_assoc u, ← A.add_assoc]
      _ = A.add A.zero A.zero := by rw [A.add_left_neg, A.add_left_neg]
      _ = A.zero := A.zero_add A.zero
  calc A.neg (A.add u v)
      = A.add A.zero (A.neg (A.add u v)) := (A.zero_add _).symm
    _ = A.add (A.add (A.add (A.neg u) (A.neg v)) (A.add u v)) (A.neg (A.add u v)) := by rw [hsum]
    _ = A.add (A.add (A.neg u) (A.neg v)) (A.add (A.add u v) (A.neg (A.add u v))) :=
          A.add_assoc _ _ _
    _ = A.add (A.add (A.neg u) (A.neg v)) A.zero := by rw [ab_add_right_neg]
    _ = A.add (A.neg u) (A.neg v) := A.add_zero _

private lemma ab_eq_of_sub_eq_zero (A : AbGrp) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  calc x = A.add x A.zero := (A.add_zero x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc _ _ _).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

private lemma abHom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  calc f.toFun (A.neg x)
      = B.add (f.toFun (A.neg x)) B.zero := (B.add_zero _).symm
    _ = B.add (f.toFun (A.neg x)) (B.add (f.toFun x) (B.neg (f.toFun x))) := by
          rw [ab_add_right_neg]
    _ = B.add (B.add (f.toFun (A.neg x)) (f.toFun x)) (B.neg (f.toFun x)) :=
          (B.add_assoc _ _ _).symm
    _ = B.add B.zero (B.neg (f.toFun x)) := by rw [h1]
    _ = B.neg (f.toFun x) := B.zero_add _

private lemma intertwine_inv {P Q : AbGrp} {dP : AbHom P P} {dQ : AbHom Q Q}
    (κ : AbIso P Q)
    (hκ : ∀ x, κ.toHom.toFun (dP.toFun x) = dQ.toFun (κ.toHom.toFun x)) :
    ∀ y, κ.invHom.toFun (dQ.toFun y) = dP.toFun (κ.invHom.toFun y) := by
  intro y
  have h1 := hκ (κ.invHom.toFun y)
  rw [κ.right_inv y] at h1
  calc κ.invHom.toFun (dQ.toFun y)
      = κ.invHom.toFun (κ.toHom.toFun (dP.toFun (κ.invHom.toFun y))) := by rw [← h1]
    _ = dP.toFun (κ.invHom.toFun y) := κ.left_inv _

/-- Part 1: Universal Milnor short exact sequence from a product-preserving fiber LES. -/
private def milnorIota (T1 : Tower) (L : FiberLES)
    (κ1 : AbIso L.P1 (CountableProd T1.obj))
    (hκ1 : ∀ x, κ1.toHom.toFun (L.d1.toFun x) = (milnorDiff T1).toFun (κ1.toHom.toFun x)) :
    AbHom (TowerLim1 T1) L.Hn where
  toFun :=
    Quot.lift
      (fun x => L.bdry.toFun (κ1.invHom.toFun x))
      (fun x y ⟨z, hz⟩ => by
        have hinv := intertwine_inv κ1 hκ1 z
        have hdiff : L.Hn.add (L.bdry.toFun (κ1.invHom.toFun x))
            (L.Hn.neg (L.bdry.toFun (κ1.invHom.toFun y))) = L.Hn.zero := by
          rw [← abHom_map_neg L.bdry, ← abHom_map_neg κ1.invHom,
              ← L.bdry.map_add, ← κ1.invHom.map_add, hz, hinv]
          exact L.exact_P1.1 (κ1.invHom.toFun z)
        exact ab_eq_of_sub_eq_zero L.Hn hdiff)
  map_zero := by
    change L.bdry.toFun (κ1.invHom.toFun (CountableProd T1.obj).zero) = L.Hn.zero
    rw [κ1.invHom.map_zero, L.bdry.map_zero]
  map_add a b := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        change L.bdry.toFun (κ1.invHom.toFun ((CountableProd T1.obj).add x y)) =
          L.Hn.add (L.bdry.toFun (κ1.invHom.toFun x)) (L.bdry.toFun (κ1.invHom.toFun y))
        rw [κ1.invHom.map_add, L.bdry.map_add]

private def milnorPi (T0 : Tower) (L : FiberLES)
    (κ0 : AbIso L.P0 (CountableProd T0.obj))
    (hκ0 : ∀ x, κ0.toHom.toFun (L.d0.toFun x) = (milnorDiff T0).toFun (κ0.toHom.toFun x)) :
    AbHom L.Hn (TowerLim T0) where
  toFun h := ⟨κ0.toHom.toFun (L.j.toFun h), by
    rw [← hκ0, L.exact_P0.1 h, κ0.toHom.map_zero]⟩
  map_zero := Subtype.ext (by
    change κ0.toHom.toFun (L.j.toFun L.Hn.zero) = (CountableProd T0.obj).zero
    rw [L.j.map_zero, κ0.toHom.map_zero])
  map_add h1 h2 := Subtype.ext (by
    change κ0.toHom.toFun (L.j.toFun (L.Hn.add h1 h2)) =
      (CountableProd T0.obj).add (κ0.toHom.toFun (L.j.toFun h1)) (κ0.toHom.toFun (L.j.toFun h2))
    rw [L.j.map_add, κ0.toHom.map_add])

private lemma milnor_short_exact (T1 T0 : Tower) (L : FiberLES)
    (κ1 : AbIso L.P1 (CountableProd T1.obj))
    (κ0 : AbIso L.P0 (CountableProd T0.obj))
    (hκ1 : ∀ x, κ1.toHom.toFun (L.d1.toFun x) = (milnorDiff T1).toFun (κ1.toHom.toFun x))
    (hκ0 : ∀ x, κ0.toHom.toFun (L.d0.toFun x) = (milnorDiff T0).toFun (κ0.toHom.toFun x)) :
    IsShortExact (milnorIota T1 L κ1 hκ1) (milnorPi T0 L κ0 hκ0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        have hzero : L.bdry.toFun (κ1.invHom.toFun
            ((CountableProd T1.obj).add x ((CountableProd T1.obj).neg y))) = L.Hn.zero := by
          rw [κ1.invHom.map_add, abHom_map_neg κ1.invHom, L.bdry.map_add, abHom_map_neg L.bdry]
          rw [show L.bdry.toFun (κ1.invHom.toFun x) = L.bdry.toFun (κ1.invHom.toFun y) from hab]
          exact ab_add_right_neg L.Hn _
        obtain ⟨w, hw⟩ := L.exact_P1.2 _ hzero
        apply Quot.sound
        refine ⟨κ1.toHom.toFun w, ?_⟩
        rw [← hκ1 w, hw, κ1.right_inv]
  · intro a
    induction a using Quot.ind with
    | _ x =>
      apply Subtype.ext
      change κ0.toHom.toFun (L.j.toFun (L.bdry.toFun (κ1.invHom.toFun x))) =
        (CountableProd T0.obj).zero
      rw [L.exact_Hn.1, κ0.toHom.map_zero]
  · intro h hh
    have hval : κ0.toHom.toFun (L.j.toFun h) = (CountableProd T0.obj).zero :=
      congrArg Subtype.val hh
    have hj : L.j.toFun h = L.P0.zero := by
      calc L.j.toFun h
          = κ0.invHom.toFun (κ0.toHom.toFun (L.j.toFun h)) := (κ0.left_inv _).symm
        _ = κ0.invHom.toFun (CountableProd T0.obj).zero := by rw [hval]
        _ = L.P0.zero := κ0.invHom.map_zero
    obtain ⟨p, hp⟩ := L.exact_Hn.2 h hj
    refine ⟨Quot.mk (CokerRel (milnorDiff T1)) (κ1.toHom.toFun p), ?_⟩
    change L.bdry.toFun (κ1.invHom.toFun (κ1.toHom.toFun p)) = h
    rw [κ1.left_inv, hp]
  · intro ⟨x, hx⟩
    have hd0 : L.d0.toFun (κ0.invHom.toFun x) = L.P0.zero := by
      rw [← intertwine_inv κ0 hκ0 x, hx, κ0.invHom.map_zero]
    obtain ⟨h, hh⟩ := L.exact_P0.2 _ hd0
    refine ⟨h, Subtype.ext ?_⟩
    change κ0.toHom.toFun (L.j.toFun h) = x
    rw [hh, κ0.right_inv]

/-- Part 2: Explicit constructive lift for split-surjective (Mittag-Leffler) towers. -/
private def splitLift {T : Tower} (S : SplitSurjectiveTower T)
    (x : (CountableProd T.obj).Carrier) : (n : Nat) → (T.obj n).Carrier
  | 0 => (T.obj 0).zero
  | n + 1 => (S.sec n).toFun ((T.obj n).add (splitLift S x n) ((T.obj n).neg (x n)))

private lemma milnorDiff_splitLift {T : Tower} (S : SplitSurjectiveTower T)
    (x : (CountableProd T.obj).Carrier) :
    (milnorDiff T).toFun (splitLift S x) = x := by
  funext n
  let A := T.obj n
  change A.add (splitLift S x n) (A.neg ((T.trans n).toFun (splitLift S x (n + 1)))) = x n
  dsimp only [splitLift]
  rw [S.right_inv n]
  calc A.add (splitLift S x n) (A.neg (A.add (splitLift S x n) (A.neg (x n))))
      = A.add (splitLift S x n) (A.add (A.neg (splitLift S x n)) (A.neg (A.neg (x n)))) := by
          rw [ab_neg_add A]
    _ = A.add (A.add (splitLift S x n) (A.neg (splitLift S x n))) (x n) := by
          rw [← A.add_assoc, ab_neg_neg A]
    _ = A.add A.zero (x n) := by rw [ab_add_right_neg A]
    _ = x n := A.zero_add (x n)

private lemma split_surjective_lim1_trivial {T : Tower} (S : SplitSurjectiveTower T) :
    IsTrivialAb (TowerLim1 T) := by
  intro q
  induction q using Quot.ind with
  | _ x =>
    apply Quot.sound
    refine ⟨splitLift S x, ?_⟩
    rw [milnorDiff_splitLift S x, ab_neg_zero (CountableProd T.obj),
        (CountableProd T.obj).add_zero]

private lemma shortExact_bijective_of_trivial_left {A B C : AbGrp}
    {f : AbHom A B} {g : AbHom B C}
    (hse : IsShortExact f g) (htriv : IsTrivialAb A) :
    IsBijective g := by
  refine ⟨?_, hse.2.2⟩
  intro x y hxy
  have hsub : g.toFun (B.add x (B.neg y)) = C.zero := by
    rw [g.map_add, abHom_map_neg g, hxy, ab_add_right_neg C]
  obtain ⟨a, ha⟩ := hse.2.1.2 _ hsub
  have ha0 : a = A.zero := htriv a
  rw [ha0, f.map_zero] at ha
  exact ab_eq_of_sub_eq_zero B ha.symm

/-- Part 3: Concrete `×2` tower on `ℤ` with `lim = 0` and `lim^1 ≠ 0`. -/
private abbrev AbInt : AbGrp where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private abbrev mul2Hom : AbHom AbInt AbInt where
  toFun x := 2 * x
  map_zero := by decide
  map_add x y := Int.mul_add 2 x y

private abbrev twoAdicTower : Tower where
  obj _ := AbInt
  trans _ := mul2Hom

private lemma nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

private lemma eq_zero_of_div_two_pow (w : Nat → Int)
    (hw : ∀ n, w n = 2 * w (n + 1)) : ∀ n, w n = 0 := by
  have hpow : ∀ k n, w n = Int.ofNat (2 ^ k) * w (n + k) := by
    intro k
    induction k with
    | zero =>
      intro n
      simp
    | succ k ih =>
      intro n
      rw [ih n, hw (n + k)]
      have h1 : Int.ofNat (2 ^ (k + 1)) = Int.ofNat (2 ^ k) * 2 := by
        change ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((2 : Nat) : Int)
        rw [Nat.pow_succ, Int.natCast_mul]
      rw [h1, Int.mul_assoc]
      have h2 : n + k + 1 = n + (k + 1) := by omega
      rw [h2]
  intro n
  cases h : (w n).natAbs with
  | zero => exact Int.natAbs_eq_zero.mp h
  | succ m =>
    exfalso
    let k := m + 2
    have heq := hpow k n
    have habs : (w n).natAbs = 2 ^ k * (w (n + k)).natAbs := by
      have h1 := congrArg Int.natAbs heq
      rw [Int.natAbs_mul] at h1
      simpa using h1
    have hpos : 1 ≤ (w (n + k)).natAbs := by
      cases h2 : (w (n + k)).natAbs with
      | zero =>
        rw [h, h2, Nat.mul_zero] at habs
        omega
      | succ r => omega
    have hlt : k < 2 ^ k := nat_lt_two_pow k
    have hge : 2 ^ k ≤ 2 ^ k * (w (n + k)).natAbs :=
      Nat.le_mul_of_pos_right (2 ^ k) hpos
    omega

private lemma twoAdic_lim_trivial : IsTrivialAb (TowerLim twoAdicTower) := by
  intro ⟨x, hx⟩
  apply Subtype.ext
  funext n
  let xi : Nat → Int := x
  have hrec : ∀ m, xi m = 2 * xi (m + 1) := by
    intro m
    have hm : xi m + -(2 * xi (m + 1)) = 0 := congrFun hx m
    omega
  exact eq_zero_of_div_two_pow xi hrec n

private def altSeq : (CountableProd twoAdicTower.obj).Carrier :=
  fun n => if n % 2 = 0 then 1 else 0

private def inMilnorImage (x : (CountableProd twoAdicTower.obj).Carrier) : Prop :=
  ∃ y : (CountableProd twoAdicTower.obj).Carrier, (milnorDiff twoAdicTower).toFun y = x

private lemma inMilnorImage_sound (x₁ x₂ : (CountableProd twoAdicTower.obj).Carrier)
    (h : CokerRel (milnorDiff twoAdicTower) x₁ x₂) :
    inMilnorImage x₁ = inMilnorImage x₂ := by
  obtain ⟨z, hz⟩ := h
  let u₁ : Nat → Int := x₁
  let u₂ : Nat → Int := x₂
  let zi : Nat → Int := z
  apply propext
  constructor
  · rintro ⟨y, hy⟩
    let yi : Nat → Int := y
    refine ⟨fun n => yi n - zi n, funext fun n => ?_⟩
    have h1 : yi n + -(2 * yi (n + 1)) = u₁ n := congrFun hy n
    have h2 : u₁ n + -(u₂ n) = zi n + -(2 * zi (n + 1)) := congrFun hz n
    change (yi n - zi n) + -(2 * (yi (n + 1) - zi (n + 1))) = u₂ n
    omega
  · rintro ⟨y, hy⟩
    let yi : Nat → Int := y
    refine ⟨fun n => yi n + zi n, funext fun n => ?_⟩
    have h1 : yi n + -(2 * yi (n + 1)) = u₂ n := congrFun hy n
    have h2 : u₁ n + -(u₂ n) = zi n + -(2 * zi (n + 1)) := congrFun hz n
    change (yi n + zi n) + -(2 * (yi (n + 1) + zi (n + 1))) = u₁ n
    omega

private lemma twoAdic_lim1_nontrivial : ¬ IsTrivialAb (TowerLim1 twoAdicTower) := by
  intro htriv
  have heq : Quot.mk (CokerRel (milnorDiff twoAdicTower)) altSeq =
      (TowerLim1 twoAdicTower).zero := htriv _
  let pred : (TowerLim1 twoAdicTower).Carrier → Prop :=
    Quot.lift inMilnorImage inMilnorImage_sound
  have hpred_eq : pred (Quot.mk (CokerRel (milnorDiff twoAdicTower)) altSeq) =
      pred (TowerLim1 twoAdicTower).zero := congrArg pred heq
  have hzero : inMilnorImage (CountableProd twoAdicTower.obj).zero :=
    ⟨(CountableProd twoAdicTower.obj).zero, (milnorDiff twoAdicTower).map_zero⟩
  have halt : inMilnorImage altSeq := by
    change pred (Quot.mk (CokerRel (milnorDiff twoAdicTower)) altSeq)
    rw [hpred_eq]
    exact hzero
  obtain ⟨y, hy⟩ := halt
  let yi : Nat → Int := y
  have heven : ∀ k, yi (2 * k) - 2 * yi (2 * k + 1) = 1 := by
    intro k
    have hk : yi (2 * k) + -(2 * yi (2 * k + 1)) = (if (2 * k) % 2 = 0 then 1 else 0) :=
      congrFun hy (2 * k)
    have hmod : (2 * k) % 2 = 0 := by omega
    rw [if_pos hmod] at hk
    omega
  have hodd : ∀ k, yi (2 * k + 1) - 2 * yi (2 * k + 2) = 0 := by
    intro k
    have hk : yi (2 * k + 1) + -(2 * yi (2 * k + 1 + 1)) =
        (if (2 * k + 1) % 2 = 0 then 1 else 0) := congrFun hy (2 * k + 1)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod, show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at hk
    omega
  let w : Nat → Int := fun n =>
    if n % 2 = 0 then 3 * yi n + 1 else 2 * (3 * yi (n + 1) + 1)
  have hw : ∀ n, w n = 2 * w (n + 1) := by
    intro n
    by_cases hn : n % 2 = 0
    · have hk : n = 2 * (n / 2) := by omega
      have h1 := heven (n / 2)
      have h2 := hodd (n / 2)
      have hn1 : (n + 1) % 2 ≠ 0 := by omega
      dsimp only [w]
      rw [if_pos hn, if_neg hn1]
      have ha : n + 1 + 1 = 2 * (n / 2) + 2 := by omega
      have hb : 2 * (n / 2) + 1 = n + 1 := by omega
      rw [← hk] at h1
      rw [hb, ← ha] at h2
      omega
    · have hn1 : (n + 1) % 2 = 0 := by omega
      dsimp only [w]
      rw [if_neg hn, if_pos hn1]
  have hw0 : w 0 = 0 := eq_zero_of_div_two_pow w hw 0
  dsimp only [w] at hw0
  have h0mod : (0 : Nat) % 2 = 0 := by decide
  rw [if_pos h0mod] at hw0
  omega

/-- Part 4: Comparison homomorphism `ker(d0) -> lim(T0)` and direct-sum obstruction model. -/
private def kerComparison (T0 : Tower) (P0 : AbGrp) (d0 : AbHom P0 P0)
    (κ0 : AbHom P0 (CountableProd T0.obj))
    (hκ0 : ∀ x, κ0.toFun (d0.toFun x) = (milnorDiff T0).toFun (κ0.toFun x)) :
    AbHom (KerAb d0) (TowerLim T0) where
  toFun x := ⟨κ0.toFun x.val, by rw [← hκ0 x.val, x.property, κ0.map_zero]⟩
  map_zero := Subtype.ext κ0.map_zero
  map_add x y := Subtype.ext (κ0.map_add x.val y.val)

private abbrev idHom (A : AbGrp) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

private abbrev constIntTower : Tower where
  obj _ := AbInt
  trans _ := idHom AbInt

private abbrev FinSuppInt : AbGrp where
  Carrier := { f : Nat → Int // ∃ N : Nat, ∀ n, N ≤ n → f n = 0 }
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  add f g := ⟨fun n => f.val n + g.val n, by
    obtain ⟨Nf, hf⟩ := f.property
    obtain ⟨Ng, hg⟩ := g.property
    refine ⟨Nf + Ng, fun n hn => ?_⟩
    dsimp only
    rw [hf n (by omega), hg n (by omega)]
    rfl⟩
  neg f := ⟨fun n => -(f.val n), by
    obtain ⟨Nf, hf⟩ := f.property
    refine ⟨Nf, fun n hn => ?_⟩
    dsimp only
    rw [hf n hn]
    rfl⟩
  add_assoc f g h := Subtype.ext (funext fun n => Int.add_assoc (f.val n) (g.val n) (h.val n))
  zero_add f := Subtype.ext (funext fun n => Int.zero_add (f.val n))
  add_zero f := Subtype.ext (funext fun n => Int.add_zero (f.val n))
  add_left_neg f := Subtype.ext (funext fun n => Int.add_left_neg (f.val n))
  add_comm f g := Subtype.ext (funext fun n => Int.add_comm (f.val n) (g.val n))

private def finSuppDiff : AbHom FinSuppInt FinSuppInt where
  toFun f := ⟨fun n => f.val n + -(f.val (n + 1)), by
    obtain ⟨N, hN⟩ := f.property
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    rw [hN n hn, hN (n + 1) (by omega)]
    rfl⟩
  map_zero := Subtype.ext (funext fun _ => rfl)
  map_add f g := Subtype.ext (funext fun n => by
    change (f.val n + g.val n) + -(f.val (n + 1) + g.val (n + 1)) =
      (f.val n + -(f.val (n + 1))) + (g.val n + -(g.val (n + 1)))
    omega)

private def finSuppIncl : AbHom FinSuppInt (CountableProd constIntTower.obj) where
  toFun f := f.val
  map_zero := rfl
  map_add _ _ := rfl

private lemma finSupp_ker_trivial : IsTrivialAb (KerAb finSuppDiff) := by
  intro ⟨⟨f, ⟨N, hN⟩⟩, hf⟩
  apply Subtype.ext
  apply Subtype.ext
  funext n
  have hstep : ∀ m, f m = f (m + 1) := by
    intro m
    have hm := congrFun (congrArg Subtype.val hf) m
    change f m + -(f (m + 1)) = 0 at hm
    omega
  have hconst : ∀ k, f n = f (n + k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih, hstep (n + k)]
      rfl
  change f n = 0
  rw [hconst N, hN (n + N) (by omega)]

private lemma constInt_lim_nontrivial : ¬ IsTrivialAb (TowerLim constIntTower) := by
  intro htriv
  let c1 : (TowerLim constIntTower).Carrier :=
    ⟨fun _ => (1 : Int), funext fun _ => rfl⟩
  have h0 : c1 = (TowerLim constIntTower).zero := htriv c1
  have h00 := congrFun (congrArg Subtype.val h0) 0
  change (1 : Int) = 0 at h00
  omega

theorem OMA.solution : type_of% @OMA.S_mo_392285.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T1 T0 L κ1 κ0 hκ1 hκ0
    exact ⟨milnorIota T1 L κ1 hκ1, milnorPi T0 L κ0 hκ0,
      milnor_short_exact T1 T0 L κ1 κ0 hκ1 hκ0⟩
  · intro T1 T0 L κ1 κ0 hκ1 hκ0 S
    have htriv := split_surjective_lim1_trivial S
    have hse := milnor_short_exact T1 T0 L κ1 κ0 hκ1 hκ0
    exact ⟨htriv, milnorPi T0 L κ0 hκ0, shortExact_bijective_of_trivial_left hse htriv⟩
  · exact ⟨twoAdicTower, twoAdic_lim_trivial, twoAdic_lim1_nontrivial⟩
  · intro T0 P0 d0 κ0 hκ0
    exact ⟨kerComparison T0 P0 d0 κ0 hκ0, fun _ => rfl⟩
  · exact ⟨constIntTower, FinSuppInt, finSuppDiff, finSuppIncl,
      fun _ => rfl, fun _ _ h => Subtype.ext h,
      finSupp_ker_trivial, constInt_lim_nontrivial⟩
