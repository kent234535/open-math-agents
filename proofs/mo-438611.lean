import OMAStatements.S_mo_438611

/-!
# Proof of Projective Bundle Formula for Deligne Cohomology (MO-438611)

Constructive (zero `Classical.choice`, `[propext, Quot.sound]` only) proof of the projective
bundle formula for Deligne cohomology via finite-choice exactness of direct sums and the
abelian-group Five Lemma, together with a concrete non-vacuous witness modeling `P^r -> pt`.
-/

open OMA.S_mo_438611

namespace MO438611Proof

private theorem finSumAux_add (B : AbGroup) : ∀ (m : Nat) (u v : Fin m → B.carrier),
    finSumAux B m (fun i => B.add (u i) (v i)) = B.add (finSumAux B m u) (finSumAux B m v)
  | 0, _, _ => (B.zero_add B.zero).symm
  | m + 1, u, v => by
    change B.add (finSumAux B m (fun i => B.add (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
      (B.add (u ⟨m, Nat.lt_succ_self m⟩) (v ⟨m, Nat.lt_succ_self m⟩)) =
      B.add (B.add (finSumAux B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (u ⟨m, Nat.lt_succ_self m⟩))
      (B.add (finSumAux B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m, Nat.lt_succ_self m⟩))
    rw [finSumAux_add B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let a := finSumAux B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := finSumAux B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let c := u ⟨m, Nat.lt_succ_self m⟩
    let d := v ⟨m, Nat.lt_succ_self m⟩
    change B.add (B.add a b) (B.add c d) = B.add (B.add a c) (B.add b d)
    rw [B.add_assoc a b (B.add c d), ← B.add_assoc b c d, B.add_comm b c,
      B.add_assoc c b d, ← B.add_assoc a c (B.add b d)]

private theorem finSumAux_zero (B : AbGroup) : ∀ (m : Nat),
    finSumAux B m (fun _ => B.zero) = B.zero
  | 0 => rfl
  | m + 1 => by
    change B.add (finSumAux B m (fun _ => B.zero)) B.zero = B.zero
    rw [finSumAux_zero B m, B.add_zero]

private theorem finSumAux_neg (B : AbGroup) : ∀ (m : Nat) (u : Fin m → B.carrier),
    finSumAux B m (fun i => B.neg (u i)) = B.neg (finSumAux B m u)
  | 0, _ => by
    have h0 : B.add (B.neg B.zero) B.zero = B.zero := B.add_left_neg B.zero
    rw [B.add_zero] at h0
    exact h0.symm
  | m + 1, u => by
    change B.add (finSumAux B m (fun i => B.neg (u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
      (B.neg (u ⟨m, Nat.lt_succ_self m⟩)) =
      B.neg (B.add (finSumAux B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (u ⟨m, Nat.lt_succ_self m⟩))
    rw [finSumAux_neg B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let a := finSumAux B m (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := u ⟨m, Nat.lt_succ_self m⟩
    change B.add (B.neg a) (B.neg b) = B.neg (B.add a b)
    have h1 : B.add (B.add (B.neg a) (B.neg b)) (B.add a b) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (B.neg b), B.add_comm (B.neg b) a,
        B.add_assoc a, B.add_left_neg, B.add_zero, B.add_left_neg]
    have h2 : B.add (B.add (B.neg a) (B.neg b))
        (B.add (B.add a b) (B.neg (B.add a b))) =
        B.add B.zero (B.neg (B.add a b)) := by
      rw [← B.add_assoc, h1]
    rw [B.add_comm (B.add a b) (B.neg (B.add a b)), B.add_left_neg,
      B.add_zero, B.zero_add] at h2
    exact h2

private def sumAbHom (r : Nat) (A : Fin (r + 1) → AbGroup) (B : AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) B) : AbHom (FinDirectSum r A) B where
  toFun := sumMap r A B f
  map_add := fun x y => by
    have hfun : (fun k => (f k).toFun ((A k).add (x k) (y k))) =
        (fun k => B.add ((f k).toFun (x k)) ((f k).toFun (y k))) :=
      funext fun k => (f k).map_add (x k) (y k)
    change finSumAux B (r + 1) (fun k => (f k).toFun ((A k).add (x k) (y k))) = _
    rw [hfun]
    exact finSumAux_add B (r + 1) (fun k => (f k).toFun (x k)) (fun k => (f k).toFun (y k))
  map_zero := by
    have hfun : (fun k => (f k).toFun ((A k).zero)) = (fun _ => B.zero) :=
      funext fun k => (f k).map_zero
    change finSumAux B (r + 1) (fun k => (f k).toFun ((A k).zero)) = B.zero
    rw [hfun]
    exact finSumAux_zero B (r + 1)
  map_neg := fun x => by
    have hfun : (fun k => (f k).toFun ((A k).neg (x k))) =
        (fun k => B.neg ((f k).toFun (x k))) :=
      funext fun k => (f k).map_neg (x k)
    change finSumAux B (r + 1) (fun k => (f k).toFun ((A k).neg (x k))) = _
    rw [hfun]
    exact finSumAux_neg B (r + 1) (fun k => (f k).toFun (x k))

private theorem ab_add_right_neg (A : AbGroup) (x : A.carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_sub_eq_zero (A : AbGroup) (x y : A.carrier)
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 : A.add (A.add x (A.neg y)) y = A.add A.zero y := by rw [h]
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_hom_inj_of_ker {A B : AbGroup} (f : AbHom A B)
    (hker : ∀ x, f.toFun x = B.zero → x = A.zero) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y hxy
  have h0 : f.toFun (A.add x (A.neg y)) = B.zero := by
    rw [f.map_add, f.map_neg, hxy, ab_add_right_neg]
  exact ab_sub_eq_zero A x y (hker _ h0)

private theorem four_lemma_surj
    {A2 A3 A4 A5 B2 B3 B4 B5 : AbGroup}
    (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (h2 : AbHom A2 B2) (h3 : AbHom A3 B3) (h4 : AbHom A4 B4) (h5 : AbHom A5 B5)
    (exA4 : ExactAt f3 f4) (exB3 : ExactAt g2 g3) (exB4 : ExactAt g3 g4)
    (sq2 : ∀ x, h3.toFun (f2.toFun x) = g2.toFun (h2.toFun x))
    (sq3 : ∀ x, h4.toFun (f3.toFun x) = g3.toFun (h3.toFun x))
    (sq4 : ∀ x, h5.toFun (f4.toFun x) = g4.toFun (h4.toFun x))
    (h2_surj : ∀ y, ∃ x, h2.toFun x = y)
    (h4_surj : ∀ y, ∃ x, h4.toFun x = y)
    (h5_inj : ∀ x y, h5.toFun x = h5.toFun y → x = y) :
    ∀ b3, ∃ a3, h3.toFun a3 = b3 := by
  intro b3
  rcases h4_surj (g3.toFun b3) with ⟨a4, ha4⟩
  have hf4 : f4.toFun a4 = A5.zero := by
    apply h5_inj
    rw [sq4, ha4, exB4.1 b3, h5.map_zero]
  rcases exA4.2 a4 hf4 with ⟨a3, ha3⟩
  have hg3 : g3.toFun (B3.add b3 (B3.neg (h3.toFun a3))) = B4.zero := by
    rw [g3.map_add, g3.map_neg, ← sq3, ha3, ha4, ab_add_right_neg]
  rcases exB3.2 _ hg3 with ⟨b2, hb2⟩
  rcases h2_surj b2 with ⟨a2, ha2⟩
  refine ⟨A3.add a3 (f2.toFun a2), ?_⟩
  rw [h3.map_add, sq2, ha2, hb2, B3.add_comm, B3.add_assoc, B3.add_left_neg, B3.add_zero]

private theorem five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (h1 : AbHom A1 B1) (h2 : AbHom A2 B2) (h3 : AbHom A3 B3)
    (h4 : AbHom A4 B4) (h5 : AbHom A5 B5)
    (exA2 : ExactAt f1 f2) (exA3 : ExactAt f2 f3) (exA4 : ExactAt f3 f4)
    (exB2 : ExactAt g1 g2) (exB3 : ExactAt g2 g3) (exB4 : ExactAt g3 g4)
    (sq1 : ∀ x, h2.toFun (f1.toFun x) = g1.toFun (h1.toFun x))
    (sq2 : ∀ x, h3.toFun (f2.toFun x) = g2.toFun (h2.toFun x))
    (sq3 : ∀ x, h4.toFun (f3.toFun x) = g3.toFun (h3.toFun x))
    (sq4 : ∀ x, h5.toFun (f4.toFun x) = g4.toFun (h4.toFun x))
    (bh1 : IsBijective h1.toFun) (bh2 : IsBijective h2.toFun)
    (bh4 : IsBijective h4.toFun) (bh5 : IsBijective h5.toFun) :
    IsBijective h3.toFun := by
  constructor
  · apply ab_hom_inj_of_ker
    intro a3 ha3
    have hf3 : f3.toFun a3 = A4.zero := by
      apply bh4.1
      rw [sq3, ha3, g3.map_zero, h4.map_zero]
    rcases exA3.2 a3 hf3 with ⟨a2, ha2⟩
    have hg2 : g2.toFun (h2.toFun a2) = B3.zero := by
      rw [← sq2, ha2, ha3]
    rcases exB2.2 (h2.toFun a2) hg2 with ⟨b1, hb1⟩
    rcases bh1.2 b1 with ⟨a1, ha1⟩
    have hf1 : f1.toFun a1 = a2 := by
      apply bh2.1
      rw [sq1, ha1, hb1]
    rw [← ha2, ← hf1, exA2.1 a1]
  · exact four_lemma_surj f2 f3 f4 g2 g3 g4 h2 h3 h4 h5
      exA4 exB3 exB4 sq2 sq3 sq4 bh2.2 bh4.2 bh5.1

private theorem fin_exists_choice : ∀ (m : Nat) (P : Fin m → Type)
    (Q : (i : Fin m) → P i → Prop),
    (∀ i, ∃ x, Q i x) → ∃ (f : (i : Fin m) → P i), ∀ i, Q i (f i)
  | 0, _, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, P, Q, h => by
    have hinit : ∀ (i : Fin m), ∃ x, Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x :=
      fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    rcases fin_exists_choice m (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i x => Q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x) hinit with ⟨f0, hf0⟩
    rcases h ⟨m, Nat.lt_succ_self m⟩ with ⟨xm, hxm⟩
    refine ⟨fun i =>
      if hi : i.val < m then
        cast (congrArg P (Fin.ext rfl)) (f0 ⟨i.val, hi⟩)
      else
        cast (congrArg P (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt)
          (Nat.le_of_not_lt hi)).symm)) xm, ?_⟩
    intro i
    dsimp only
    split
    · next hi => exact hf0 ⟨i.val, hi⟩
    · next hi =>
      have heq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = i :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)).symm
      cases heq
      exact hxm

private def directSumMap (r : Nat) (A B : Fin (r + 1) → AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) (B k)) :
    AbHom (FinDirectSum r A) (FinDirectSum r B) where
  toFun := fun x k => (f k).toFun (x k)
  map_add := fun x y => funext fun k => (f k).map_add (x k) (y k)
  map_zero := funext fun k => (f k).map_zero
  map_neg := fun x => funext fun k => (f k).map_neg (x k)

private theorem directSum_exact (r : Nat) (A B C : Fin (r + 1) → AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) (B k))
    (g : (k : Fin (r + 1)) → AbHom (B k) (C k))
    (hex : ∀ k, ExactAt (f k) (g k)) :
    ExactAt (directSumMap r A B f) (directSumMap r B C g) := by
  constructor
  · intro a
    exact funext fun k => (hex k).1 (a k)
  · intro b hb
    have hpt : ∀ k, ∃ a, (f k).toFun a = b k := fun k =>
      (hex k).2 (b k) (congrFun hb k)
    rcases fin_exists_choice (r + 1) (fun k => (A k).carrier)
      (fun k a => (f k).toFun a = b k) hpt with ⟨a, ha⟩
    exact ⟨a, funext ha⟩

private theorem finSumAux_map {B C : AbGroup} (g : AbHom B C) :
    ∀ (m : Nat) (v : Fin m → B.carrier),
      g.toFun (finSumAux B m v) = finSumAux C m (fun i => g.toFun (v i))
  | 0, _ => g.map_zero
  | m + 1, v => by
    change g.toFun (B.add (finSumAux B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m, Nat.lt_succ_self m⟩)) =
      C.add (finSumAux C m (fun i => g.toFun (v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
        (g.toFun (v ⟨m, Nat.lt_succ_self m⟩))
    rw [g.map_add, finSumAux_map g m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private def castAbHom {A B : AbGroup} (h : A = B) : AbHom A B := by
  cases h
  exact {
    toFun := fun x => x
    map_add := fun _ _ => rfl
    map_zero := rfl
    map_neg := fun _ => rfl
  }

private def compAbHom {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_zero := by rw [f.map_zero, g.map_zero]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]

private theorem exactAt_cast_left {A A' B C : AbGroup} (h : A' = A)
    (f : AbHom A B) (g : AbHom B C) (hex : ExactAt f g) :
    ExactAt (compAbHom f (castAbHom h)) g := by
  cases h
  exact hex

private theorem exactAt_deligne_shifted (S : DeligneCohomologySystem) (m1 m2 p : Int)
    (hm : m1 = m2 - 1) :
    ExactAt (S.beta m1 p)
      (compAbHom (S.delta m2 p) (castAbHom (congrFun (congrArg S.H_dR hm) p))) := by
  cases hm
  exact S.exact_at_dR m2 p

private theorem castAbHom_apply {A B : AbGroup} (h : A = B) (x : A.carrier) :
    (castAbHom h).toFun x = cast (congrArg AbGroup.carrier h) x := by
  cases h
  rfl

private theorem deligne_pbf_bijective (r : Nat) (P : ProjectiveBundleDeligneData r) (n p : Int) :
    IsBijective (delignePBFMap P n p) := by
  let A1 : Fin (r + 1) → AbGroup :=
    fun k => P.base.H_B ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))
  let A2 : Fin (r + 1) → AbGroup :=
    fun k => P.base.H_dR ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))
  let A3 : Fin (r + 1) → AbGroup :=
    fun k => P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))
  let A4 : Fin (r + 1) → AbGroup :=
    fun k => P.base.H_B (n - 2 * (k.val : Int)) (p - (k.val : Int))
  let A5 : Fin (r + 1) → AbGroup :=
    fun k => P.base.H_dR (n - 2 * (k.val : Int)) (p - (k.val : Int))
  have hshift : ∀ (k : Fin (r + 1)),
      (n - 1) - 2 * (k.val : Int) = (n - 2 * (k.val : Int)) - 1 := fun k => by omega
  let f1k : (k : Fin (r + 1)) → AbHom (A1 k) (A2 k) :=
    fun k => P.base.beta ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))
  let f2k : (k : Fin (r + 1)) → AbHom (A2 k) (A3 k) :=
    fun k => compAbHom (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int)))
      (castAbHom (congrFun (congrArg P.base.H_dR (hshift k)) (p - (k.val : Int))))
  let f3k : (k : Fin (r + 1)) → AbHom (A3 k) (A4 k) :=
    fun k => P.base.alpha (n - 2 * (k.val : Int)) (p - (k.val : Int))
  let f4k : (k : Fin (r + 1)) → AbHom (A4 k) (A5 k) :=
    fun k => P.base.beta (n - 2 * (k.val : Int)) (p - (k.val : Int))
  have exA2k : ∀ k, ExactAt (f1k k) (f2k k) := fun k =>
    exactAt_deligne_shifted P.base ((n - 1) - 2 * (k.val : Int))
      (n - 2 * (k.val : Int)) (p - (k.val : Int)) (hshift k)
  have exA3k : ∀ k, ExactAt (f2k k) (f3k k) := fun k =>
    exactAt_cast_left (congrFun (congrArg P.base.H_dR (hshift k)) (p - (k.val : Int)))
      (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int)))
      (f3k k)
      (P.base.exact_at_D (n - 2 * (k.val : Int)) (p - (k.val : Int)))
  have exA4k : ∀ k, ExactAt (f3k k) (f4k k) := fun k =>
    P.base.exact_at_B (n - 2 * (k.val : Int)) (p - (k.val : Int))
  have sq1 : ∀ x, (sumAbHom r A2 (P.bundle.H_dR (n - 1) p) (P.psi_dR (n - 1) p)).toFun
      ((directSumMap r A1 A2 f1k).toFun x) =
      (P.bundle.beta (n - 1) p).toFun
        ((sumAbHom r A1 (P.bundle.H_B (n - 1) p) (P.psi_B (n - 1) p)).toFun x) := by
    intro x
    change finSumAux (P.bundle.H_dR (n - 1) p) (r + 1)
        (fun k => (P.psi_dR (n - 1) p k).toFun ((f1k k).toFun (x k))) =
      (P.bundle.beta (n - 1) p).toFun
        (finSumAux (P.bundle.H_B (n - 1) p) (r + 1) (fun k => (P.psi_B (n - 1) p k).toFun (x k)))
    rw [finSumAux_map (P.bundle.beta (n - 1) p)]
    congr 1
    exact funext fun k => (P.comm_beta (n - 1) p k (x k)).symm
  have sq2 : ∀ x, (sumAbHom r A3 (P.bundle.H_D n p) (P.psi_D n p)).toFun
      ((directSumMap r A2 A3 f2k).toFun x) =
      (P.bundle.delta n p).toFun
        ((sumAbHom r A2 (P.bundle.H_dR (n - 1) p) (P.psi_dR (n - 1) p)).toFun x) := by
    intro x
    change finSumAux (P.bundle.H_D n p) (r + 1)
        (fun k => (P.psi_D n p k).toFun ((f2k k).toFun (x k))) =
      (P.bundle.delta n p).toFun
        (finSumAux (P.bundle.H_dR (n - 1) p) (r + 1)
          (fun k => (P.psi_dR (n - 1) p k).toFun (x k)))
    rw [finSumAux_map (P.bundle.delta n p)]
    congr 1
    funext k
    change (P.psi_D n p k).toFun ((P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
      ((castAbHom (congrFun (congrArg P.base.H_dR (hshift k)) (p - (k.val : Int)))).toFun (x k))) = _
    rw [castAbHom_apply]
    exact (P.comm_delta n p k (x k)).symm
  have sq3 : ∀ x, (sumAbHom r A4 (P.bundle.H_B n p) (P.psi_B n p)).toFun
      ((directSumMap r A3 A4 f3k).toFun x) =
      (P.bundle.alpha n p).toFun
        ((sumAbHom r A3 (P.bundle.H_D n p) (P.psi_D n p)).toFun x) := by
    intro x
    change finSumAux (P.bundle.H_B n p) (r + 1)
        (fun k => (P.psi_B n p k).toFun ((f3k k).toFun (x k))) =
      (P.bundle.alpha n p).toFun
        (finSumAux (P.bundle.H_D n p) (r + 1) (fun k => (P.psi_D n p k).toFun (x k)))
    rw [finSumAux_map (P.bundle.alpha n p)]
    congr 1
    exact funext fun k => (P.comm_alpha n p k (x k)).symm
  have sq4 : ∀ x, (sumAbHom r A5 (P.bundle.H_dR n p) (P.psi_dR n p)).toFun
      ((directSumMap r A4 A5 f4k).toFun x) =
      (P.bundle.beta n p).toFun
        ((sumAbHom r A4 (P.bundle.H_B n p) (P.psi_B n p)).toFun x) := by
    intro x
    change finSumAux (P.bundle.H_dR n p) (r + 1)
        (fun k => (P.psi_dR n p k).toFun ((f4k k).toFun (x k))) =
      (P.bundle.beta n p).toFun
        (finSumAux (P.bundle.H_B n p) (r + 1) (fun k => (P.psi_B n p k).toFun (x k)))
    rw [finSumAux_map (P.bundle.beta n p)]
    congr 1
    exact funext fun k => (P.comm_beta n p k (x k)).symm
  exact five_lemma
    (directSumMap r A1 A2 f1k) (directSumMap r A2 A3 f2k)
    (directSumMap r A3 A4 f3k) (directSumMap r A4 A5 f4k)
    (P.bundle.beta (n - 1) p) (P.bundle.delta n p)
    (P.bundle.alpha n p) (P.bundle.beta n p)
    (sumAbHom r A1 (P.bundle.H_B (n - 1) p) (P.psi_B (n - 1) p))
    (sumAbHom r A2 (P.bundle.H_dR (n - 1) p) (P.psi_dR (n - 1) p))
    (sumAbHom r A3 (P.bundle.H_D n p) (P.psi_D n p))
    (sumAbHom r A4 (P.bundle.H_B n p) (P.psi_B n p))
    (sumAbHom r A5 (P.bundle.H_dR n p) (P.psi_dR n p))
    (directSum_exact r A1 A2 A3 f1k f2k exA2k)
    (directSum_exact r A2 A3 A4 f2k f3k exA3k)
    (directSum_exact r A3 A4 A5 f3k f4k exA4k)
    (P.bundle.exact_at_dR n p)
    (P.bundle.exact_at_D n p)
    (P.bundle.exact_at_B n p)
    sq1 sq2 sq3 sq4
    (P.betti_pbf (n - 1) p) (P.dR_pbf (n - 1) p)
    (P.betti_pbf n p) (P.dR_pbf n p)

private def intAbGroup : AbGroup where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private def zeroAbGroup : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

private def condAbGroup (b : Bool) : AbGroup :=
  if b then intAbGroup else zeroAbGroup

private def zeroAbHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_zero := rfl
  map_neg := fun _ => by
    have h0 : B.add (B.neg B.zero) B.zero = B.zero := B.add_left_neg B.zero
    rw [B.add_zero] at h0
    exact h0.symm

private def idAbHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

private def condHom (b1 b2 : Bool) : AbHom (condAbGroup b1) (condAbGroup b2) :=
  match b1, b2 with
  | true, true => idAbHom intAbGroup
  | true, false => zeroAbHom intAbGroup zeroAbGroup
  | false, true => zeroAbHom zeroAbGroup intAbGroup
  | false, false => zeroAbHom zeroAbGroup zeroAbGroup

private theorem cond_exact_dR (s c d : Bool) :
    ExactAt (condHom s (s && c)) (zeroAbHom (condAbGroup (s && c)) (condAbGroup d)) := by
  cases s <;> cases c <;> cases d
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(condAbGroup true).zero, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(condAbGroup true).zero, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩

private theorem cond_exact_D (a s c : Bool) :
    ExactAt (zeroAbHom (condAbGroup a) (condAbGroup (s && !c))) (condHom (s && !c) s) := by
  cases a <;> cases s <;> cases c
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ hb => ⟨(), hb.symm⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(condAbGroup true).zero, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(condAbGroup true).zero, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ hb => ⟨(condAbGroup true).zero, hb.symm⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(condAbGroup true).zero, rfl⟩⟩

private theorem cond_exact_B (s c : Bool) :
    ExactAt (condHom (s && !c) s) (condHom s (s && c)) := by
  cases s <;> cases c
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩
  · exact ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ hb => ⟨(), hb.symm⟩⟩

private theorem condHom_square (s1 c1 s2 c2 : Bool)
    (himp : s1 = true → s2 = true ∧ c1 = c2)
    (x : (condAbGroup s1).carrier) :
    (condHom s2 (s2 && c2)).toFun ((condHom s1 s2).toFun x) =
      (condHom (s1 && c1) (s2 && c2)).toFun ((condHom s1 (s1 && c1)).toFun x) := by
  cases s1
  · cases s2 <;> cases c2 <;> rfl
  · rcases himp rfl with ⟨hs2, hc⟩
    subst hs2; subst hc
    cases c1 <;> rfl

private theorem condHom_alpha_square (s1 c1 s2 c2 : Bool)
    (himp : s1 = true → s2 = true ∧ c1 = c2)
    (x : (condAbGroup (s1 && !c1)).carrier) :
    (condHom (s2 && !c2) s2).toFun ((condHom (s1 && !c1) (s2 && !c2)).toFun x) =
      (condHom s1 s2).toFun ((condHom (s1 && !c1) s1).toFun x) := by
  cases s1
  · cases s2 <;> cases c2 <;> rfl
  · rcases himp rfl with ⟨hs2, hc⟩
    subst hs2; subst hc
    cases c1 <;> rfl

private def boolDeligneSystem (supp : Int → Bool) (cut : Int → Int → Bool) :
    DeligneCohomologySystem where
  H_B := fun n _ => condAbGroup (supp n)
  H_dR := fun n p => condAbGroup (supp n && cut n p)
  H_D := fun n p => condAbGroup (supp n && !(cut n p))
  beta := fun n p => condHom (supp n) (supp n && cut n p)
  delta := fun n p => zeroAbHom (condAbGroup (supp (n - 1) && cut (n - 1) p))
    (condAbGroup (supp n && !(cut n p)))
  alpha := fun n p => condHom (supp n && !(cut n p)) (supp n)
  exact_at_dR := fun n p => cond_exact_dR (supp (n - 1)) (cut (n - 1) p) (supp n && !(cut n p))
  exact_at_D := fun n p => cond_exact_D (supp (n - 1) && cut (n - 1) p) (supp n) (cut n p)
  exact_at_B := fun n p => cond_exact_B (supp n) (cut n p)

private def inEvenRange (r : Nat) (n : Int) : Bool :=
  decide (0 ≤ n ∧ n ≤ 2 * (r : Int) ∧ n % 2 = 0)

private theorem finSumAux_single (B : AbGroup) :
    ∀ (m : Nat) (v : Fin m → B.carrier) (j : Fin m),
      (∀ i, i ≠ j → v i = B.zero) → finSumAux B m v = v j
  | 0, _, j, _ => Fin.elim0 j
  | m + 1, v, j, hv => by
    change B.add (finSumAux B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (v ⟨m, Nat.lt_succ_self m⟩) = v j
    cases (inferInstance : Decidable (j.val < m)) with
    | isTrue hjm =>
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro heq
        have : m = j.val := congrArg Fin.val heq
        omega
      rw [hv ⟨m, Nat.lt_succ_self m⟩ hne, B.add_zero]
      have hsub : ∀ (i : Fin m), i ≠ ⟨j.val, hjm⟩ →
          v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = B.zero := by
        intro i hi
        apply hv
        intro heq
        apply hi
        apply Fin.ext
        have hval : i.val = j.val := congrArg Fin.val heq
        exact hval
      rw [finSumAux_single B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hjm⟩ hsub]
    | isFalse hjm =>
      have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hjm))
      subst hjeq
      have hzero : (fun i : Fin m => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = fun _ => B.zero := by
        funext i
        apply hv
        intro heq
        have : i.val = m := congrArg Fin.val heq
        omega
      rw [hzero, finSumAux_zero, B.zero_add]

private theorem condAbGroup_false_eq {b : Bool} (hb : b = false)
    (x y : (condAbGroup b).carrier) : x = y := by
  cases hb
  exact Unit.ext x y

private theorem condHom_false_zero {b : Bool} (hb : b = false)
    (x : (condAbGroup b).carrier) : (condHom b true).toFun x = (condAbGroup true).zero := by
  cases hb
  rfl

private theorem condHom_true_inj {b : Bool} (hb : b = true)
    (x y : (condAbGroup b).carrier)
    (h : (condHom b true).toFun x = (condHom b true).toFun y) : x = y := by
  cases hb
  exact h

private theorem condHom_true_cast {b : Bool} (hb : b = true)
    (y : (condAbGroup true).carrier) :
    (condHom b true).toFun (cast (congrArg (fun t => (condAbGroup t).carrier) hb.symm) y) = y := by
  cases hb
  rfl

private theorem sum_condHom_bijective (r : Nat) (n : Int)
    (baseB : Fin (r + 1) → Bool) (targetB : Bool)
    (hspec : ∀ (k : Fin (r + 1)), baseB k = (decide (n = 2 * (k.val : Int)) && targetB))
    (htarget : targetB = true → ∃ (k : Fin (r + 1)), n = 2 * (k.val : Int)) :
    IsBijective (sumMap r (fun k => condAbGroup (baseB k)) (condAbGroup targetB)
      (fun k => condHom (baseB k) targetB)) := by
  cases ht : targetB
  · constructor
    · intro x y _
      funext k
      have hbk : baseB k = false := by rw [hspec k, ht, Bool.and_false]
      exact condAbGroup_false_eq hbk (x k) (y k)
    · intro y
      refine ⟨(FinDirectSum r (fun k => condAbGroup (baseB k))).zero, Unit.ext _ y⟩
  · rcases htarget ht with ⟨k0, hk0⟩
    have hbk0 : baseB k0 = true := by
      rw [hspec k0, ht, Bool.and_true, decide_eq_true_eq]
      exact hk0
    have hother : ∀ (k : Fin (r + 1)), k ≠ k0 → baseB k = false := by
      intro k hne
      rw [hspec k, ht, Bool.and_true, decide_eq_false_iff_not]
      intro heq
      apply hne
      apply Fin.ext
      omega
    have heval : ∀ (x : (FinDirectSum r (fun k => condAbGroup (baseB k))).carrier),
        sumMap r (fun k => condAbGroup (baseB k)) (condAbGroup true)
          (fun k => condHom (baseB k) true) x =
        (condHom (baseB k0) true).toFun (x k0) := by
      intro x
      change finSumAux (condAbGroup true) (r + 1)
          (fun k => (condHom (baseB k) true).toFun (x k)) = _
      apply finSumAux_single
      intro k hne
      exact condHom_false_zero (hother k hne) (x k)
    constructor
    · intro x y hxy
      rw [heval x, heval y] at hxy
      funext k
      cases (inferInstance : Decidable (k = k0)) with
      | isTrue hkk0 =>
        subst hkk0
        exact condHom_true_inj hbk0 (x k) (y k) hxy
      | isFalse hkk0 =>
        exact condAbGroup_false_eq (hother k hkk0) (x k) (y k)
    · intro y
      let x : (FinDirectSum r (fun k => condAbGroup (baseB k))).carrier :=
        fun k => if hkk0 : k = k0 then
          cast (congrArg (fun t => (condAbGroup t).carrier) (by rw [hkk0, hbk0])) y
        else (condAbGroup (baseB k)).zero
      refine ⟨x, ?_⟩
      rw [heval x]
      dsimp only [x]
      rw [dif_pos rfl]
      exact condHom_true_cast hbk0 y

private def ptProjectiveBundle (r : Nat) : ProjectiveBundleDeligneData r where
  base := boolDeligneSystem (fun n => decide (n = 0)) (fun _ p => decide (p > 0))
  bundle := boolDeligneSystem (inEvenRange r) (fun n p => decide (2 * p > n))
  psi_B := fun n _ k =>
    condHom (decide (n - 2 * (k.val : Int) = 0)) (inEvenRange r n)
  psi_dR := fun n p k =>
    condHom (decide (n - 2 * (k.val : Int) = 0) && decide (p - (k.val : Int) > 0))
      (inEvenRange r n && decide (2 * p > n))
  psi_D := fun n p k =>
    condHom (decide (n - 2 * (k.val : Int) = 0) && !(decide (p - (k.val : Int) > 0)))
      (inEvenRange r n && !(decide (2 * p > n)))
  comm_beta := fun n p k _ => by
    apply condHom_square
    intro h0
    rw [decide_eq_true_eq] at h0
    have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
    constructor
    · unfold inEvenRange
      rw [decide_eq_true_eq]
      omega
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  comm_delta := fun n p k _ => by
    have hzero : ((condHom (decide (n - 2 * (k.val : Int) = 0) && !(decide (p - (k.val : Int) > 0)))
        (inEvenRange r n && !(decide (2 * p > n)))).toFun
      (condAbGroup (decide (n - 2 * (k.val : Int) = 0) && !(decide (p - (k.val : Int) > 0)))).zero) =
      (condAbGroup (inEvenRange r n && !(decide (2 * p > n)))).zero :=
      (condHom _ _).map_zero
    exact hzero.symm
  comm_alpha := fun n p k _ => by
    apply condHom_alpha_square
    intro h0
    rw [decide_eq_true_eq] at h0
    have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
    constructor
    · unfold inEvenRange
      rw [decide_eq_true_eq]
      omega
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  betti_pbf := fun n _ => by
    apply sum_condHom_bijective r n
    · intro k
      have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, inEvenRange]
      omega
    · intro hin
      unfold inEvenRange at hin
      rw [decide_eq_true_eq] at hin
      refine ⟨⟨(n / 2).toNat, by omega⟩, ?_⟩
      dsimp only
      omega
  dR_pbf := fun n p => by
    apply sum_condHom_bijective r n
    · intro k
      have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, inEvenRange]
      omega
    · intro hboth
      simp only [Bool.and_eq_true, inEvenRange, decide_eq_true_eq] at hboth
      refine ⟨⟨(n / 2).toNat, by omega⟩, ?_⟩
      dsimp only
      omega

private theorem main_proof :
    (∀ (r : Nat) (P : ProjectiveBundleDeligneData r) (n p : Int),
      (∃ (f : AbHom (FinDirectSum r (fun k => P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))))
          (P.bundle.H_D n p)), f.toFun = delignePBFMap P n p) ∧
      IsBijective (delignePBFMap P n p)) ∧
    (∀ (r : Nat) (P : ProjectiveBundleDeligneData r) (n : Int),
      IsBijective (delignePBFMap P n n)) ∧
    (∀ (r : Nat), ∃ (P : ProjectiveBundleDeligneData r),
      ∀ (k : Fin (r + 1)),
        ∃ (x : (P.bundle.H_D (2 * (k.val : Int)) 0).carrier),
          x ≠ (P.bundle.H_D (2 * (k.val : Int)) 0).zero) := by
  refine ⟨fun r P n p => ⟨⟨sumAbHom r _ _ (P.psi_D n p), rfl⟩, deligne_pbf_bijective r P n p⟩,
    fun r P n => deligne_pbf_bijective r P n n, fun r => ?_⟩
  refine ⟨ptProjectiveBundle r, fun k => ?_⟩
  have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
  have htrue : (inEvenRange r (2 * (k.val : Int)) && !(decide ((2 : Int) * 0 > 2 * (k.val : Int)))) = true := by
    unfold inEvenRange
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  change ∃ (x : (condAbGroup (inEvenRange r (2 * (k.val : Int)) &&
      !(decide ((2 : Int) * 0 > 2 * (k.val : Int))))).carrier),
    x ≠ (condAbGroup (inEvenRange r (2 * (k.val : Int)) &&
      !(decide ((2 : Int) * 0 > 2 * (k.val : Int))))).zero
  rw [htrue]
  exact ⟨(1 : Int), by change (1 : Int) ≠ 0; decide⟩

end MO438611Proof

theorem OMA.solution : type_of% @OMA.S_mo_438611.main :=
  MO438611Proof.main_proof
