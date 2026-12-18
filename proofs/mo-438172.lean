import OMAStatements.S_mo_438172

/-!
# Proof of MathOverflow 438172: Using higher topos theory to study Čech cohomology

This file provides a complete, constructive (zero `Classical.choice`) first-principles proof
of `OMA.S_mo_438172.main`:
1. Construction of the total cochain complex `Tot(K)` of any first-quadrant bicomplex `K^{p,q}`,
   the acyclic-row staircase / tik-tak-toe quasi-isomorphism `A^• → Tot(K)` (Theorem 3.8:
   ∞-sheaf Čech descent for `RΓ(-, A)`), and the binary Mayer-Vietoris connecting homomorphism
   and long exact cohomology sequence for any short exact sequence of cochain complexes.
2. Dold-Kan Eilenberg-MacLane cohomology profile `H^n(F[n]) ≅ F`, `H^k(F[n]) = 0` (`k ≠ n`),
   and the delooping quasi-isomorphism `shiftDown (EMComplex F (n + 1)) → EMComplex F n`.
3. Bicomplex transposition isomorphism `Tot(K^T) ≅ Tot(K)` yielding the acyclic-column Leray
   quasi-isomorphism `C^• → Tot(K)` and the canonical Čech-to-sheaf comparison zig-zag
   `C^• → Tot(K) ← A^•` (Theorem 3.7).
4. Concrete 3-entry Čech-injective bicomplex witness with `H^1 ≅ ℤ ≠ 0`.
-/

namespace OMA.P_mo_438172

open OMA.S_mo_438172

/-! ### Basic Abelian Group & Sign Helpers -/

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_add_neg_cancel_right (G : AbGrp) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero]

private theorem ab_neg_add_cancel_right (G : AbGrp) (a b : G.Carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, ab_add_neg_cancel, ab_add_zero]

private theorem ab_eq_of_add_neg_eq_zero (G : AbGrp) (a b : G.Carrier)
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  calc a = G.add (G.add a (G.neg b)) b := (ab_add_neg_cancel_right G a b).symm
       _ = G.add G.zero b := by rw [h]
       _ = b := G.zero_add b

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  have h := G.neg_add_cancel G.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (G : AbGrp) (a : G.Carrier) : G.neg (G.neg a) = a := by
  apply ab_eq_of_add_neg_eq_zero G (G.neg (G.neg a)) a
  exact G.neg_add_cancel (G.neg a)

private theorem ab_neg_add (G : AbGrp) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc b (G.neg a) (G.neg b),
        G.add_comm b (G.neg a), G.add_assoc (G.neg a) b (G.neg b),
        ab_add_neg_cancel, ab_add_zero, ab_add_neg_cancel]
  calc G.neg (G.add a b)
      = G.add (G.neg (G.add a b)) G.zero := (ab_add_zero G _).symm
    _ = G.add (G.neg (G.add a b)) (G.add (G.add a b) (G.add (G.neg a) (G.neg b))) := by rw [h1]
    _ = G.add (G.add (G.neg (G.add a b)) (G.add a b)) (G.add (G.neg a) (G.neg b)) := by rw [← G.add_assoc]
    _ = G.add G.zero (G.add (G.neg a) (G.neg b)) := by rw [G.neg_add_cancel]
    _ = G.add (G.neg a) (G.neg b) := G.zero_add _

private theorem ab_add_four_swap (G : AbGrp) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d]

private theorem ab_staircase_cancel (G : AbGrp) (a b c : G.Carrier) :
    G.add (G.add a (G.neg (G.add b (G.neg c)))) (G.neg c) = G.add a (G.neg b) := by
  rw [ab_neg_add, ab_neg_neg, G.add_assoc, ab_neg_add_cancel_right]

private theorem signNeg_zero (G : AbGrp) (p : Nat) : signNeg G p G.zero = G.zero := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_zero G

private theorem signNeg_add (G : AbGrp) (p : Nat) (a b : G.Carrier) :
    signNeg G p (G.add a b) = G.add (signNeg G p a) (signNeg G p b) := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_add G a b

private theorem signNeg_neg (G : AbGrp) (p : Nat) (a : G.Carrier) :
    signNeg G p (G.neg a) = G.neg (signNeg G p a) := by
  unfold signNeg
  split
  · rfl
  · rfl

private theorem signNeg_map {G H : AbGrp} (f : AbHom G H) (p : Nat) (a : G.Carrier) :
    f.toFun (signNeg G p a) = signNeg H p (f.toFun a) := by
  unfold signNeg
  split
  · rfl
  · exact f.map_neg a

private theorem signNeg_add_succ (G : AbGrp) (p : Nat) (a : G.Carrier) :
    G.add (signNeg G p a) (signNeg G (p + 1) a) = G.zero := by
  unfold signNeg
  if h : p % 2 = 0 then
    have h1 : ¬ ((p + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
    exact ab_add_neg_cancel G a
  else
    have h1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    exact G.neg_add_cancel a

private theorem signNeg_twice (G : AbGrp) (p : Nat) (a : G.Carrier) :
    signNeg G p (signNeg G p a) = a := by
  unfold signNeg
  split
  · rfl
  · exact ab_neg_neg G a

private theorem signNeg_mod2_eq (G : AbGrp) {p q : Nat} (h : p % 2 = q % 2) (a : G.Carrier) :
    signNeg G p a = signNeg G q a := by
  unfold signNeg
  rw [h]

private theorem signNeg_mul_signNeg (G : AbGrp) (p q : Nat) (a : G.Carrier) :
    signNeg G p (signNeg G q a) = signNeg G (p + q) a := by
  unfold signNeg
  if hp : p % 2 = 0 then
    if hq : q % 2 = 0 then
      have hpq : (p + q) % 2 = 0 := by omega
      rw [if_pos hp, if_pos hq, if_pos hpq]
    else
      have hpq : ¬ ((p + q) % 2 = 0) := by omega
      rw [if_pos hp, if_neg hq, if_neg hpq]
  else
    if hq : q % 2 = 0 then
      have hpq : ¬ ((p + q) % 2 = 0) := by omega
      rw [if_neg hp, if_pos hq, if_neg hpq]
    else
      have hpq : (p + q) % 2 = 0 := by omega
      rw [if_neg hp, if_neg hq, if_pos hpq, ab_neg_neg]

/-! ### Part 1a: Total Cochain Complex `Tot(K)` & Vertical Edge Quasi-Isomorphism -/

private def totDiffHom (K : Bicomplex) (n : Nat) : AbHom (TotGrp K n) (TotGrp K (n + 1)) where
  toFun := totDiffFun K n
  map_zero := by
    funext p q h
    match p, q with
    | 0, 0 => exact absurd h (by omega)
    | 0, q' + 1 => exact (K.dv 0 q').map_zero
    | p' + 1, 0 => exact (K.dh p' 0).map_zero
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero, signNeg_zero,
          (K.obj (p' + 1) (q' + 1)).zero_add]
  map_add x y := by
    funext p q h
    match p, q with
    | 0, 0 => exact absurd h (by omega)
    | 0, q' + 1 => exact (K.dv 0 q').map_add _ _
    | p' + 1, 0 => exact (K.dh p' 0).map_add _ _
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_add, (K.dv (p' + 1) q').map_add, signNeg_add,
          ab_add_four_swap]
  map_neg x := by
    funext p q h
    match p, q with
    | 0, 0 => exact absurd h (by omega)
    | 0, q' + 1 => exact (K.dv 0 q').map_neg _
    | p' + 1, 0 => exact (K.dh p' 0).map_neg _
    | p' + 1, q' + 1 =>
      dsimp only [totDiffFun, TotGrp]
      rw [(K.dh p' (q' + 1)).map_neg, (K.dv (p' + 1) q').map_neg, signNeg_neg,
          ← ab_neg_add]

private theorem totDiffFun_add (K : Bicomplex) (n : Nat) (x y : (TotGrp K n).Carrier) :
    totDiffFun K n ((TotGrp K n).add x y) =
      (TotGrp K (n + 1)).add (totDiffFun K n x) (totDiffFun K n y) :=
  (totDiffHom K n).map_add x y

private theorem totDiffFun_neg (K : Bicomplex) (n : Nat) (x : (TotGrp K n).Carrier) :
    totDiffFun K n ((TotGrp K n).neg x) =
      (TotGrp K (n + 1)).neg (totDiffFun K n x) :=
  (totDiffHom K n).map_neg x

private theorem totDiff_sq (K : Bicomplex) (n : Nat) (x : TotCarrier K n) :
    totDiffFun K (n + 1) (totDiffFun K n x) = (TotGrp K (n + 2)).zero := by
  funext p q h
  match p, q with
  | 0, 0 => exact absurd h (by omega)
  | 0, 1 => exact absurd h (by omega)
  | 0, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    exact K.dv_sq 0 q' (x 0 q' (by omega))
  | 1, 0 => exact absurd h (by omega)
  | 1, 1 =>
    dsimp only [totDiffFun, TotGrp]
    rw [K.comm 0 0 (x 0 0 (by omega))]
    exact ab_add_neg_cancel (K.obj 1 1) _
  | 1, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dv 1 (q' + 1)).map_add, signNeg_map, K.dv_sq 1 q', signNeg_zero,
        ab_add_zero, K.comm 0 (q' + 1)]
    exact ab_add_neg_cancel (K.obj 1 (q' + 2)) _
  | p' + 2, 0 =>
    dsimp only [totDiffFun, TotGrp]
    exact K.dh_sq p' 0 (x p' 0 (by omega))
  | p' + 2, 1 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dh (p' + 1) 1).map_add, K.dh_sq p' 1, (K.obj (p' + 2) 1).zero_add,
        signNeg_map, K.comm (p' + 1) 0]
    exact signNeg_add_succ (K.obj (p' + 2) 1) (p' + 1) _
  | p' + 2, q' + 2 =>
    dsimp only [totDiffFun, TotGrp]
    rw [(K.dh (p' + 1) (q' + 2)).map_add, K.dh_sq p' (q' + 2),
        (K.obj (p' + 2) (q' + 2)).zero_add, signNeg_map,
        (K.dv (p' + 2) (q' + 1)).map_add, signNeg_map, K.dv_sq (p' + 2) q',
        signNeg_zero, ab_add_zero, K.comm (p' + 1) (q' + 1)]
    exact signNeg_add_succ (K.obj (p' + 2) (q' + 2)) (p' + 1) _

private def totComplex (K : Bicomplex) : CochainComplex where
  obj := TotGrp K
  d := totDiffHom K
  d_sq := totDiff_sq K

private theorem totComplex_isTot (K : Bicomplex) : IsTotComplex K (totComplex K) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

private def vertEdgeFun (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (n : Nat) (a : (A.obj n).Carrier) : TotCarrier K n
  | 0, q, h => (ε.eps q).toFun (cast (congrArg (fun m => (A.obj m).Carrier) (by omega : n = q)) a)
  | _ + 1, q, _ => (K.obj _ q).zero

private def vertEdgeMap (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A) :
    CochainMap A (totComplex K) where
  f n :=
    { toFun := vertEdgeFun K A ε n
      map_zero := by
        funext p q h
        match p with
        | 0 =>
          have hnq : n = q := by omega
          subst hnq
          exact (ε.eps n).map_zero
        | p' + 1 => rfl
      map_add a b := by
        funext p q h
        match p with
        | 0 =>
          have hnq : n = q := by omega
          subst hnq
          exact (ε.eps n).map_add a b
        | p' + 1 =>
          exact ((K.obj (p' + 1) q).zero_add _).symm
      map_neg a := by
        funext p q h
        match p with
        | 0 =>
          have hnq : n = q := by omega
          subst hnq
          exact (ε.eps n).map_neg a
        | p' + 1 =>
          exact (ab_neg_zero (K.obj (p' + 1) q)).symm }
  comm n a := by
    funext p q h
    match p, q with
    | 0, 0 => exact absurd h (by omega)
    | 0, q' + 1 =>
      have hnq : n = q' := by omega
      subst hnq
      exact ε.comm_dv n a
    | 1, 0 =>
      have hn0 : n = 0 := by omega
      subst hn0
      exact ε.dh_eps 0 a
    | 1, q' + 1 =>
      have hnq : n = q' + 1 := by omega
      subst hnq
      change (K.obj 1 (q' + 1)).add ((K.dh 0 (q' + 1)).toFun ((ε.eps (q' + 1)).toFun a))
        (signNeg (K.obj 1 (q' + 1)) 1 ((K.dv 1 q').toFun (K.obj 1 q').zero)) = (K.obj 1 (q' + 1)).zero
      rw [ε.dh_eps (q' + 1) a, (K.dv 1 q').map_zero, signNeg_zero, (K.obj 1 (q' + 1)).zero_add]
    | p' + 2, 0 =>
      exact (K.dh (p' + 1) 0).map_zero
    | p' + 2, q' + 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, vertEdgeFun]
      rw [(K.dh (p' + 1) (q' + 1)).map_zero, (K.dv (p' + 2) q').map_zero, signNeg_zero,
          (K.obj (p' + 2) (q' + 1)).zero_add]

/-! ### Staircase / Tik-Tak-Toe Lemma for Exact Rows -/

private def SupportedLe (K : Bicomplex) (n r : Nat) (x : TotCarrier K n) : Prop :=
  ∀ p q (h : p + q = n), r < p → x p q h = (K.obj p q).zero

private def singleEntry (K : Bicomplex) {n p0 q0 : Nat} (_hpq : p0 + q0 = n)
    (u : (K.obj p0 q0).Carrier) : TotCarrier K n :=
  fun p q _ =>
    if hp : p = p0 then
      if hq : q = q0 then
        cast (by rw [hp, hq]) u
      else (K.obj p q).zero
    else (K.obj p q).zero

private theorem singleEntry_self (K : Bicomplex) {n p0 q0 : Nat} (hpq : p0 + q0 = n)
    (u : (K.obj p0 q0).Carrier) : singleEntry K hpq u p0 q0 hpq = u := by
  simp [singleEntry]

private theorem singleEntry_ne_p (K : Bicomplex) {n p0 q0 p q : Nat} (hpq : p0 + q0 = n)
    (h : p + q = n) (hne : p ≠ p0) (u : (K.obj p0 q0).Carrier) :
    singleEntry K hpq u p q h = (K.obj p q).zero := by
  simp [singleEntry, hne]

private theorem totDiff_singleEntry_gt (K : Bicomplex) {n p0 q0 p q : Nat}
    (hpq : p0 + q0 = n) (h : p + q = n + 1) (hgt : p0 + 1 < p)
    (u : (K.obj p0 q0).Carrier) :
    totDiffFun K n (singleEntry K hpq u) p q h = (K.obj p q).zero := by
  match p, q with
  | 0, _ => omega
  | p' + 1, 0 =>
    dsimp only [totDiffFun]
    rw [singleEntry_ne_p K hpq _ (by omega), (K.dh p' 0).map_zero]
  | p' + 1, q' + 1 =>
    dsimp only [totDiffFun]
    rw [singleEntry_ne_p K hpq _ (by omega), singleEntry_ne_p K hpq _ (by omega),
        (K.dh p' (q' + 1)).map_zero, (K.dv (p' + 1) q').map_zero, signNeg_zero,
        (K.obj (p' + 1) (q' + 1)).zero_add]

private theorem totDiff_singleEntry_succ (K : Bicomplex) {n p0 q0 : Nat}
    (hpq : p0 + q0 = n) (u : (K.obj p0 q0).Carrier) :
    totDiffFun K n (singleEntry K hpq u) (p0 + 1) q0 (by omega) = (K.dh p0 q0).toFun u := by
  match q0 with
  | 0 =>
    dsimp only [totDiffFun]
    rw [singleEntry_self]
  | q' + 1 =>
    dsimp only [totDiffFun]
    rw [singleEntry_self, singleEntry_ne_p K hpq _ (by omega),
        (K.dv (p0 + 1) q').map_zero, signNeg_zero, ab_add_zero]

private theorem dh_zero_of_totDiff_zero (K : Bicomplex) {n r q : Nat}
    (x : TotCarrier K n) (hrq : (r + 1) + q = n)
    (hsup : SupportedLe K n (r + 1) x)
    (hdx : totDiffFun K n x (r + 2) q (by omega) = (K.obj (r + 2) q).zero) :
    (K.dh (r + 1) q).toFun (x (r + 1) q hrq) = (K.obj (r + 2) q).zero := by
  match q with
  | 0 => exact hdx
  | q' + 1 =>
    dsimp only [totDiffFun] at hdx
    rw [hsup (r + 2) q' (by omega) (by omega), (K.dv (r + 2) q').map_zero,
        signNeg_zero, ab_add_zero] at hdx
    exact hdx

private theorem staircase_cocycle (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (hRows : HasExactRows K A ε) (n : Nat) :
    ∀ r, r ≤ n → ∀ z : TotCarrier K n,
      IsCocycle (totComplex K) n z →
      SupportedLe K n r z →
      ∃ z0 : TotCarrier K n,
        IsCocycle (totComplex K) n z0 ∧
        SupportedLe K n 0 z0 ∧
        Cohomologous (totComplex K) n z0 z := by
  intro r
  induction r with
  | zero =>
    intro _ z hz hsup
    refine ⟨z, hz, hsup, ?_⟩
    cases n with
    | zero => exact ab_add_neg_cancel (TotGrp K 0) z
    | succ m =>
      refine ⟨((totComplex K).obj m).zero, ?_⟩
      rw [((totComplex K).d m).map_zero]
      exact (ab_add_neg_cancel (TotGrp K (m + 1)) z).symm
  | succ r' ih =>
    intro hr z hz hsup
    obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 1 := ⟨n - 1, by omega⟩
    let q : Nat := m - r'
    have hrq : (r' + 1) + q = m + 1 := by omega
    have hdx : totDiffFun K (m + 1) z (r' + 2) q (by omega) = (K.obj (r' + 2) q).zero :=
      congrFun (congrFun (congrFun hz (r' + 2)) q) (by omega)
    have hdh : (K.dh (r' + 1) q).toFun (z (r' + 1) q hrq) = (K.obj (r' + 2) q).zero :=
      dh_zero_of_totDiff_zero K z hrq hsup hdx
    rcases (hRows.2.2 r' q (z (r' + 1) q hrq)).mp hdh with ⟨u, hu⟩
    let b : TotCarrier K m := singleEntry K (by omega : r' + q = m) u
    let z' : TotCarrier K (m + 1) :=
      (TotGrp K (m + 1)).add z ((TotGrp K (m + 1)).neg (totDiffFun K m b))
    have hz' : IsCocycle (totComplex K) (m + 1) z' := by
      change totDiffFun K (m + 1) z' = (TotGrp K (m + 2)).zero
      dsimp only [z']
      have h1 := totDiffFun_add K (m + 1) z ((TotGrp K (m + 1)).neg (totDiffFun K m b))
      have h2 := totDiffFun_neg K (m + 1) (totDiffFun K m b)
      have hz0 : totDiffFun K (m + 1) z = (TotGrp K (m + 2)).zero := hz
      rw [h1, h2, hz0, totDiff_sq, ab_neg_zero]
      exact (TotGrp K (m + 2)).zero_add _
    have hsup' : SupportedLe K (m + 1) r' z' := by
      intro p q' hpq' hp
      dsimp only [z', TotGrp]
      if hp1 : p = r' + 1 then
        subst hp1
        have hqeq : q' = q := by omega
        subst hqeq
        rw [totDiff_singleEntry_succ K (by omega : r' + q = m) u, hu]
        exact ab_add_neg_cancel (K.obj (r' + 1) q) _
      else
        have hgt : r' + 1 < p := by omega
        rw [hsup p q' hpq' hgt, totDiff_singleEntry_gt K (by omega : r' + q = m) hpq' hgt u,
            ab_neg_zero, (K.obj p q').zero_add]
    rcases ih (by omega) z' hz' hsup' with ⟨z0, hz0, hsup0, ⟨c, hc⟩⟩
    refine ⟨z0, hz0, hsup0, ?_⟩
    refine ⟨(TotGrp K m).add c ((TotGrp K m).neg b), ?_⟩
    change totDiffFun K m ((TotGrp K m).add c ((TotGrp K m).neg b)) = _
    have h1 := totDiffFun_add K m c ((TotGrp K m).neg b)
    have h2 := totDiffFun_neg K m b
    have hc0 : totDiffFun K m c = (TotGrp K (m + 1)).add z0 ((TotGrp K (m + 1)).neg z') := hc
    rw [h1, h2, hc0]
    exact ab_staircase_cancel (TotGrp K (m + 1)) z0 z (totDiffFun K m b)

private theorem staircase_primitive (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (hRows : HasExactRows K A ε) (m : Nat) (a : (A.obj (m + 1)).Carrier) :
    ∀ r, r ≤ m → ∀ w : TotCarrier K m,
      totDiffFun K m w = vertEdgeFun K A ε (m + 1) a →
      SupportedLe K m r w →
      ∃ w0 : TotCarrier K m,
        totDiffFun K m w0 = vertEdgeFun K A ε (m + 1) a ∧
        SupportedLe K m 0 w0 := by
  intro r
  induction r with
  | zero =>
    intro _ w hw hsup
    exact ⟨w, hw, hsup⟩
  | succ r' ih =>
    intro hr w hw hsup
    obtain ⟨m', rfl⟩ : ∃ m' : Nat, m = m' + 1 := ⟨m - 1, by omega⟩
    let q : Nat := m' - r'
    have hrq : (r' + 1) + q = m' + 1 := by omega
    have hdw : totDiffFun K (m' + 1) w (r' + 2) q (by omega) = (K.obj (r' + 2) q).zero := by
      rw [hw]
      rfl
    have hdh : (K.dh (r' + 1) q).toFun (w (r' + 1) q hrq) = (K.obj (r' + 2) q).zero :=
      dh_zero_of_totDiff_zero K w hrq hsup hdw
    rcases (hRows.2.2 r' q (w (r' + 1) q hrq)).mp hdh with ⟨u, hu⟩
    let c : TotCarrier K m' := singleEntry K (by omega : r' + q = m') u
    let w' : TotCarrier K (m' + 1) :=
      (TotGrp K (m' + 1)).add w ((TotGrp K (m' + 1)).neg (totDiffFun K m' c))
    have hw' : totDiffFun K (m' + 1) w' = vertEdgeFun K A ε (m' + 2) a := by
      dsimp only [w']
      have h1 := totDiffFun_add K (m' + 1) w ((TotGrp K (m' + 1)).neg (totDiffFun K m' c))
      have h2 := totDiffFun_neg K (m' + 1) (totDiffFun K m' c)
      rw [h1, h2, hw, totDiff_sq, ab_neg_zero]
      exact ab_add_zero (TotGrp K (m' + 2)) _
    have hsup' : SupportedLe K (m' + 1) r' w' := by
      intro p q' hpq' hp
      dsimp only [w', TotGrp]
      if hp1 : p = r' + 1 then
        subst hp1
        have hqeq : q' = q := by omega
        subst hqeq
        rw [totDiff_singleEntry_succ K (by omega : r' + q = m') u, hu]
        exact ab_add_neg_cancel (K.obj (r' + 1) q) _
      else
        have hgt : r' + 1 < p := by omega
        rw [hsup p q' hpq' hgt, totDiff_singleEntry_gt K (by omega : r' + q = m') hpq' hgt u,
            ab_neg_zero, (K.obj p q').zero_add]
    exact ih (by omega) w' hw' hsup'

private theorem vertEdge_isQuasiIso (K : Bicomplex) (A : CochainComplex) (ε : VertAugmentation K A)
    (hRows : HasExactRows K A ε) : IsQuasiIso (vertEdgeMap K A ε) := by
  intro n
  constructor
  · -- Injectivity on H^n
    intro a _ hcb
    cases n with
    | zero =>
      have h0 : (ε.eps 0).toFun a = (K.obj 0 0).zero :=
        congrFun (congrFun (congrFun hcb 0) 0) rfl
      exact hRows.1 0 a (A.obj 0).zero (h0.trans (ε.eps 0).map_zero.symm)
    | succ m =>
      rcases hcb with ⟨w, hw⟩
      have hsup_init : SupportedLe K m m w := fun p q h hp => absurd h (by omega)
      rcases staircase_primitive K A ε hRows m a m (Nat.le_refl m) w hw hsup_init with
        ⟨w0, hw0, hsup0⟩
      have hdw1 : totDiffFun K m w0 1 m (by omega) = (K.obj 1 m).zero := by
        rw [hw0]; rfl
      have hdh0 : (K.dh 0 m).toFun (w0 0 m (by omega)) = (K.obj 1 m).zero := by
        cases m with
        | zero => exact hdw1
        | succ m' =>
          dsimp only [totDiffFun] at hdw1
          rw [hsup0 1 m' (by omega) (by omega), (K.dv 1 m').map_zero,
              signNeg_zero, ab_add_zero] at hdw1
          exact hdw1
      rcases (hRows.2.1 m (w0 0 m (by omega))).mp hdh0 with ⟨b, hb⟩
      have hdw0 : totDiffFun K m w0 0 (m + 1) (by omega) = (ε.eps (m + 1)).toFun a := by
        rw [hw0]; rfl
      dsimp only [totDiffFun] at hdw0
      rw [← hb, ε.comm_dv m b] at hdw0
      exact ⟨b, hRows.1 (m + 1) _ _ hdw0⟩
  · -- Surjectivity on H^n
    intro z hz
    have hsup_init : SupportedLe K n n z := fun p q h hp => absurd h (by omega)
    rcases staircase_cocycle K A ε hRows n n (Nat.le_refl n) z hz hsup_init with
      ⟨z0, hz0, hsup0, hcoh⟩
    have hdz1 : totDiffFun K n z0 1 n (by omega) = (K.obj 1 n).zero :=
      congrFun (congrFun (congrFun hz0 1) n) (by omega)
    have hdh0 : (K.dh 0 n).toFun (z0 0 n (by omega)) = (K.obj 1 n).zero := by
      cases n with
      | zero => exact hdz1
      | succ n' =>
        dsimp only [totDiffFun] at hdz1
        rw [hsup0 1 n' (by omega) (by omega), (K.dv 1 n').map_zero,
            signNeg_zero, ab_add_zero] at hdz1
        exact hdz1
    rcases (hRows.2.1 n (z0 0 n (by omega))).mp hdh0 with ⟨a, ha⟩
    have ha_coc : IsCocycle A n a := by
      have hdz0 : totDiffFun K n z0 0 (n + 1) (by omega) = (K.obj 0 (n + 1)).zero :=
        congrFun (congrFun (congrFun hz0 0) (n + 1)) (by omega)
      dsimp only [totDiffFun] at hdz0
      rw [← ha, ε.comm_dv n a] at hdz0
      exact hRows.1 (n + 1) _ _ (hdz0.trans (ε.eps (n + 1)).map_zero.symm)
    have hve : vertEdgeFun K A ε n a = z0 := by
      funext p q h
      match p with
      | 0 =>
        have hnq : n = q := by omega
        subst hnq
        exact ha
      | p' + 1 =>
        exact (hsup0 (p' + 1) q h (by omega)).symm
    exact ⟨a, ha_coc, by change Cohomologous (totComplex K) n (vertEdgeFun K A ε n a) z; rw [hve]; exact hcoh⟩

/-! ### Part 1b: Binary Mayer-Vietoris / Short Exact Sequence of Cochain Complexes -/

private theorem part1b_mayer_vietoris (A B C : CochainComplex) (S : ShortExactCochain A B C)
    (n : Nat) :
    (∀ b, IsCocycle B n b → IsCoboundary C n ((S.p.f n).toFun b) →
      ∃ a, IsCocycle A n a ∧ Cohomologous B n ((S.i.f n).toFun a) b) ∧
    (∀ c, IsCocycle C n c →
      ∃ a, IsCocycle A (n + 1) a ∧
        (IsCoboundary A (n + 1) a ↔
          ∃ b, IsCocycle B n b ∧ Cohomologous C n ((S.p.f n).toFun b) c) ∧
        IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a)) ∧
    (∀ a, IsCocycle A (n + 1) a → IsCoboundary B (n + 1) ((S.i.f (n + 1)).toFun a) →
      ∃ (c : (C.obj n).Carrier) (b : (B.obj n).Carrier),
        IsCocycle C n c ∧ (S.p.f n).toFun b = c ∧
        (S.i.f (n + 1)).toFun a = (B.d n).toFun b) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Exactness at H^n(B)
    intro b hb hpb
    cases n with
    | zero =>
      rcases (S.exact 0 b).mp hpb with ⟨a, ha⟩
      have ha_coc : IsCocycle A 0 a := by
        apply S.i_inj 1
        rw [← S.i.comm 0 a, ha, hb, (S.i.f 1).map_zero]
      refine ⟨a, ha_coc, ?_⟩
      change (B.obj 0).add ((S.i.f 0).toFun a) ((B.obj 0).neg b) = (B.obj 0).zero
      rw [ha, ab_add_neg_cancel]
    | succ m =>
      rcases hpb with ⟨c', hc'⟩
      rcases S.p_surj m c' with ⟨b', hb'⟩
      let b0 := (B.obj (m + 1)).add b ((B.obj (m + 1)).neg ((B.d m).toFun b'))
      have hpb0 : (S.p.f (m + 1)).toFun b0 = (C.obj (m + 1)).zero := by
        dsimp only [b0]
        rw [(S.p.f (m + 1)).map_add, (S.p.f (m + 1)).map_neg, ← S.p.comm m b', hb', hc',
            ab_add_neg_cancel]
      rcases (S.exact (m + 1) b0).mp hpb0 with ⟨a, ha⟩
      have ha_coc : IsCocycle A (m + 1) a := by
        apply S.i_inj (m + 2)
        rw [← S.i.comm (m + 1) a, ha]
        dsimp only [b0]
        rw [(B.d (m + 1)).map_add, (B.d (m + 1)).map_neg, hb, B.d_sq m b', ab_neg_zero,
            (B.obj (m + 2)).zero_add, (S.i.f (m + 2)).map_zero]
      refine ⟨a, ha_coc, ⟨(B.obj m).neg b', ?_⟩⟩
      rw [(B.d m).map_neg, ha]
      dsimp only [b0]
      rw [(B.obj (m + 1)).add_comm b _, (B.obj (m + 1)).add_assoc, ab_add_neg_cancel, ab_add_zero]
  · -- Connecting homomorphism δ : Z^n(C) → Z^{n+1}(A) and exactness at H^n(C)
    intro c hc
    rcases S.p_surj n c with ⟨b, hb⟩
    have hpdb : (S.p.f (n + 1)).toFun ((B.d n).toFun b) = (C.obj (n + 1)).zero := by
      rw [← S.p.comm n b, hb, hc]
    rcases (S.exact (n + 1) ((B.d n).toFun b)).mp hpdb with ⟨a, ha⟩
    have ha_coc : IsCocycle A (n + 1) a := by
      apply S.i_inj (n + 2)
      rw [← S.i.comm (n + 1) a, ha, B.d_sq n b, (S.i.f (n + 2)).map_zero]
    refine ⟨a, ha_coc, ?_, ⟨b, ha.symm⟩⟩
    constructor
    · rintro ⟨a', ha'⟩
      let b0 := (B.obj n).add b ((B.obj n).neg ((S.i.f n).toFun a'))
      have hb0_coc : IsCocycle B n b0 := by
        dsimp only [b0]
        change (B.d n).toFun _ = _
        rw [(B.d n).map_add, (B.d n).map_neg, S.i.comm n a', ha', ha, ab_add_neg_cancel]
      have hpb0 : (S.p.f n).toFun b0 = c := by
        dsimp only [b0]
        have hpi : (S.p.f n).toFun ((S.i.f n).toFun a') = (C.obj n).zero :=
          (S.exact n _).mpr ⟨a', rfl⟩
        rw [(S.p.f n).map_add, (S.p.f n).map_neg, hb, hpi, ab_neg_zero, ab_add_zero]
      refine ⟨b0, hb0_coc, ?_⟩
      cases n with
      | zero =>
        change (C.obj 0).add ((S.p.f 0).toFun b0) ((C.obj 0).neg c) = (C.obj 0).zero
        rw [hpb0, ab_add_neg_cancel]
      | succ m =>
        refine ⟨(C.obj m).zero, ?_⟩
        rw [(C.d m).map_zero, hpb0, ab_add_neg_cancel]
    · rintro ⟨b0, hb0_coc, hcoh⟩
      cases n with
      | zero =>
        have hpb0 : (S.p.f 0).toFun b0 = c := ab_eq_of_add_neg_eq_zero (C.obj 0) _ _ hcoh
        have hpdiff : (S.p.f 0).toFun ((B.obj 0).add b ((B.obj 0).neg b0)) = (C.obj 0).zero := by
          rw [(S.p.f 0).map_add, (S.p.f 0).map_neg, hb, hpb0, ab_add_neg_cancel]
        rcases (S.exact 0 _).mp hpdiff with ⟨a', ha'⟩
        refine ⟨a', ?_⟩
        apply S.i_inj 1
        rw [← S.i.comm 0 a', ha', (B.d 0).map_add, (B.d 0).map_neg, hb0_coc,
            ab_neg_zero, ab_add_zero, ha]
      | succ m =>
        rcases hcoh with ⟨c', hc'⟩
        rcases S.p_surj m c' with ⟨b', hb'⟩
        let diff := (B.obj (m + 1)).add ((B.obj (m + 1)).add b0 ((B.obj (m + 1)).neg b))
          ((B.obj (m + 1)).neg ((B.d m).toFun b'))
        have hpdiff : (S.p.f (m + 1)).toFun diff = (C.obj (m + 1)).zero := by
          dsimp only [diff]
          rw [(S.p.f (m + 1)).map_add, (S.p.f (m + 1)).map_add,
              (S.p.f (m + 1)).map_neg, (S.p.f (m + 1)).map_neg,
              hb, ← S.p.comm m b', hb', hc', ab_add_neg_cancel]
        rcases (S.exact (m + 1) diff).mp hpdiff with ⟨a', ha'⟩
        refine ⟨(A.obj (m + 1)).neg a', ?_⟩
        apply S.i_inj (m + 2)
        rw [(A.d (m + 1)).map_neg, (S.i.f (m + 2)).map_neg, ← S.i.comm (m + 1) a', ha']
        dsimp only [diff]
        rw [(B.d (m + 1)).map_add, (B.d (m + 1)).map_add,
            (B.d (m + 1)).map_neg, (B.d (m + 1)).map_neg,
            hb0_coc, B.d_sq m b', (B.obj (m + 2)).zero_add,
            ab_neg_zero, ab_add_zero, ab_neg_neg, ha]
  · -- Exactness at H^{n+1}(A)
    intro a _ ⟨b, hb⟩
    refine ⟨(S.p.f n).toFun b, b, ?_, rfl, hb.symm⟩
    change (C.d n).toFun ((S.p.f n).toFun b) = (C.obj (n + 1)).zero
    rw [S.p.comm n b, hb]
    exact (S.exact (n + 1) _).mpr ⟨a, rfl⟩

/-! ### Part 2: Dold-Kan Eilenberg-MacLane Object `B^n F ↔ F[n]` & Delooping -/

private theorem part2_eilenberg_maclane (F : AbGrp) (n : Nat) :
    (∀ x : ((EMComplex F n).obj n).Carrier,
      IsCocycle (EMComplex F n) n x ∧
      (∀ y, Cohomologous (EMComplex F n) n x y ↔ x = y)) ∧
    (∀ k, k ≠ n → ∀ x : ((EMComplex F n).obj k).Carrier,
      IsCocycle (EMComplex F n) k x → IsCoboundary (EMComplex F n) k x) ∧
    (∃ φ : CochainMap (shiftDown (EMComplex F (n + 1))) (EMComplex F n), IsQuasiIso φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨rfl, fun y => ?_⟩
    constructor
    · intro hcb
      have hzero : ((EMComplex F n).obj n).add x (((EMComplex F n).obj n).neg y) =
          ((EMComplex F n).obj n).zero := by
        cases n with
        | zero => exact hcb
        | succ m =>
          rcases hcb with ⟨_, h⟩
          exact h.symm
      exact ab_eq_of_add_neg_eq_zero ((EMComplex F n).obj n) x y hzero
    · rintro rfl
      cases n with
      | zero => exact ab_add_neg_cancel ((EMComplex F 0).obj 0) x
      | succ m =>
        refine ⟨((EMComplex F (m + 1)).obj m).zero, ?_⟩
        exact (ab_add_neg_cancel ((EMComplex F (m + 1)).obj (m + 1)) x).symm
  · intro k hk x _
    have hobj : (EMComplex F n).obj k = ZeroGrp := by
      dsimp only [EMComplex]
      rw [if_neg hk]
    cases k with
    | zero =>
      change x = ((EMComplex F n).obj 0).zero
      have hx : ∀ u v : ((EMComplex F n).obj 0).Carrier, u = v := by
        rw [hobj]; intro u v; cases u; cases v; rfl
      exact hx x _
    | succ m =>
      refine ⟨((EMComplex F n).obj m).zero, ?_⟩
      have hx : ∀ u v : ((EMComplex F n).obj (m + 1)).Carrier, u = v := by
        rw [hobj]; intro u v; cases u; cases v; rfl
      exact hx _ x
  · -- Delooping quasi-isomorphism shiftDown (EMComplex F (n + 1)) → EMComplex F n
    have hobj_eq : ∀ k, (shiftDown (EMComplex F (n + 1))).obj k = (EMComplex F n).obj k := by
      intro k
      dsimp only [shiftDown, EMComplex]
      simp
    have hcast_zero : ∀ {G H : AbGrp} (h : G = H), cast (congrArg AbGrp.Carrier h) G.zero = H.zero := by
      intro G H h; cases h; rfl
    have hcast_add : ∀ {G H : AbGrp} (h : G = H) (a b : G.Carrier),
        cast (congrArg AbGrp.Carrier h) (G.add a b) =
          H.add (cast (congrArg AbGrp.Carrier h) a) (cast (congrArg AbGrp.Carrier h) b) := by
      intro G H h _ _; cases h; rfl
    have hcast_neg : ∀ {G H : AbGrp} (h : G = H) (a : G.Carrier),
        cast (congrArg AbGrp.Carrier h) (G.neg a) = H.neg (cast (congrArg AbGrp.Carrier h) a) := by
      intro G H h _; cases h; rfl
    have hcast_inj_zero : ∀ {G H : AbGrp} (h : G = H) (x : G.Carrier),
        cast (congrArg AbGrp.Carrier h) x = H.zero → x = G.zero := by
      intro G H h x hx; cases h; exact hx
    have hcast_rl : ∀ {G H : AbGrp} (h : G = H) (y : H.Carrier),
        cast (congrArg AbGrp.Carrier h) (cast (congrArg AbGrp.Carrier h.symm) y) = y := by
      intro G H h y; cases h; rfl
    let φ : CochainMap (shiftDown (EMComplex F (n + 1))) (EMComplex F n) :=
      { f k :=
          { toFun x := cast (congrArg AbGrp.Carrier (hobj_eq k)) x
            map_zero := hcast_zero (hobj_eq k)
            map_add a b := hcast_add (hobj_eq k) a b
            map_neg a := hcast_neg (hobj_eq k) a }
        comm k _ := (hcast_zero (hobj_eq (k + 1))).symm }
    refine ⟨φ, ?_⟩
    intro k
    constructor
    · intro x _ hcb
      cases k with
      | zero => exact hcast_inj_zero (hobj_eq 0) x hcb
      | succ m =>
        rcases hcb with ⟨_, hy⟩
        refine ⟨((shiftDown (EMComplex F (n + 1))).obj m).zero, ?_⟩
        exact (hcast_inj_zero (hobj_eq (m + 1)) x hy.symm).symm
    · intro y _
      let x := cast (congrArg AbGrp.Carrier (hobj_eq k).symm) y
      have hfx : (φ.f k).toFun x = y := hcast_rl (hobj_eq k) y
      refine ⟨x, rfl, ?_⟩
      cases k with
      | zero =>
        change ((EMComplex F n).obj 0).add ((φ.f 0).toFun x) (((EMComplex F n).obj 0).neg y) = _
        rw [hfx, ab_add_neg_cancel]
      | succ m =>
        refine ⟨((EMComplex F n).obj m).zero, ?_⟩
        rw [hfx]
        exact (ab_add_neg_cancel ((EMComplex F n).obj (m + 1)) y).symm

/-! ### Part 3: Bicomplex Transposition & Čech-to-Sheaf Comparison (Theorem 3.7) -/

private def transposeBicomplex (K : Bicomplex) : Bicomplex where
  obj p q := K.obj q p
  dh p q := K.dv q p
  dv p q := K.dh q p
  dh_sq p q x := K.dv_sq q p x
  dv_sq p q x := K.dh_sq q p x
  comm p q x := (K.comm q p x).symm

private def transposeVertAug (K : Bicomplex) (C : CochainComplex) (η : HorizAugmentation K C) :
    VertAugmentation (transposeBicomplex K) C where
  eps := η.eta
  dh_eps := η.dv_eta
  comm_dv := η.comm_dh

private theorem transpose_hasExactRows (K : Bicomplex) (C : CochainComplex)
    (η : HorizAugmentation K C) (hCols : HasExactColumns K C η) :
    HasExactRows (transposeBicomplex K) C (transposeVertAug K C η) :=
  ⟨hCols.1, hCols.2.1, fun p q => hCols.2.2 q p⟩

private def totTransposeFun (K : Bicomplex) (n : Nat) (x : TotCarrier (transposeBicomplex K) n) :
    TotCarrier K n :=
  fun p q h => signNeg (K.obj p q) (p * q) (x q p (by omega))

private def totTransposeMap (K : Bicomplex) :
    CochainMap (totComplex (transposeBicomplex K)) (totComplex K) where
  f n :=
    { toFun := totTransposeFun K n
      map_zero := by
        funext p q h
        exact signNeg_zero (K.obj p q) (p * q)
      map_add x y := by
        funext p q h
        exact signNeg_add (K.obj p q) (p * q) _ _
      map_neg x := by
        funext p q h
        exact signNeg_neg (K.obj p q) (p * q) _ }
  comm n x := by
    let xf : TotCarrier (transposeBicomplex K) n := x
    funext p q h
    match p, q with
    | 0, 0 => exact absurd h (by omega)
    | 0, q' + 1 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, totTransposeFun, transposeBicomplex]
      simp [signNeg]
    | p' + 1, 0 =>
      dsimp only [totComplex, totDiffHom, totDiffFun, totTransposeFun, transposeBicomplex]
      simp [signNeg]
    | p' + 1, q' + 1 =>
      let a : (K.obj p' (q' + 1)).Carrier := xf (q' + 1) p' (by omega)
      let b : (K.obj (p' + 1) q').Carrier := xf q' (p' + 1) (by omega)
      change (K.obj (p' + 1) (q' + 1)).add
          ((K.dh p' (q' + 1)).toFun (signNeg (K.obj p' (q' + 1)) (p' * (q' + 1)) a))
          (signNeg (K.obj (p' + 1) (q' + 1)) (p' + 1)
            ((K.dv (p' + 1) q').toFun (signNeg (K.obj (p' + 1) q') ((p' + 1) * q') b))) =
        signNeg (K.obj (p' + 1) (q' + 1)) ((p' + 1) * (q' + 1))
          ((K.obj (p' + 1) (q' + 1)).add
            ((K.dv (p' + 1) q').toFun b)
            (signNeg (K.obj (p' + 1) (q' + 1)) (q' + 1)
              ((K.dh p' (q' + 1)).toFun a)))
      rw [signNeg_map (K.dh p' (q' + 1)), signNeg_map (K.dv (p' + 1) q'),
          signNeg_add, signNeg_mul_signNeg, signNeg_mul_signNeg]
      have h1 : ((p' + 1) + (p' + 1) * q') % 2 = ((p' + 1) * (q' + 1)) % 2 := by
        have heq : (p' + 1) + (p' + 1) * q' = (p' + 1) * (q' + 1) := by
          rw [Nat.mul_succ, Nat.add_comm]
        rw [heq]
      have h2 : (p' * (q' + 1)) % 2 = ((p' + 1) * (q' + 1) + (q' + 1)) % 2 := by
        have heq : (p' + 1) * (q' + 1) + (q' + 1) = p' * (q' + 1) + 2 * (q' + 1) := by
          rw [Nat.succ_mul, Nat.add_assoc, ← Nat.two_mul]
        rw [heq, Nat.add_mul_mod_self_left]
      rw [signNeg_mod2_eq _ h1, signNeg_mod2_eq _ h2, (K.obj (p' + 1) (q' + 1)).add_comm]

private theorem totTranspose_invol (K : Bicomplex) (n : Nat) (x : TotCarrier K n) :
    totTransposeFun K n (totTransposeFun (transposeBicomplex K) n x) = x := by
  funext p q h
  dsimp only [totTransposeFun, transposeBicomplex]
  rw [Nat.mul_comm q p, signNeg_twice]

private def cochainComp {A B C : CochainComplex} (g : CochainMap B C) (f : CochainMap A B) :
    CochainMap A C where
  f n :=
    { toFun a := (g.f n).toFun ((f.f n).toFun a)
      map_zero := by rw [(f.f n).map_zero, (g.f n).map_zero]
      map_add a b := by rw [(f.f n).map_add, (g.f n).map_add]
      map_neg a := by rw [(f.f n).map_neg, (g.f n).map_neg] }
  comm n a := by
    dsimp only []
    rw [g.comm n, f.comm n]

private theorem isQuasiIso_of_inv {A B : CochainComplex} (φ : CochainMap A B) (ψ : CochainMap B A)
    (hl : ∀ n x, (ψ.f n).toFun ((φ.f n).toFun x) = x)
    (hr : ∀ n y, (φ.f n).toFun ((ψ.f n).toFun y) = y) : IsQuasiIso φ := by
  intro n
  constructor
  · intro x _ hcb
    cases n with
    | zero =>
      have h := congrArg (ψ.f 0).toFun hcb
      rw [hl 0 x, (ψ.f 0).map_zero] at h
      exact h
    | succ m =>
      rcases hcb with ⟨b, hb⟩
      refine ⟨(ψ.f m).toFun b, ?_⟩
      rw [ψ.comm m b, hb, hl (m + 1) x]
  · intro y hy
    refine ⟨(ψ.f n).toFun y, ?_, ?_⟩
    · change (A.d n).toFun ((ψ.f n).toFun y) = (A.obj (n + 1)).zero
      rw [ψ.comm n y, hy, (ψ.f (n + 1)).map_zero]
    · cases n with
      | zero =>
        change (B.obj 0).add ((φ.f 0).toFun ((ψ.f 0).toFun y)) ((B.obj 0).neg y) = (B.obj 0).zero
        rw [hr 0 y, ab_add_neg_cancel]
      | succ m =>
        refine ⟨(B.obj m).zero, ?_⟩
        rw [(B.d m).map_zero, hr (m + 1) y, ab_add_neg_cancel]

private theorem isQuasiIso_comp {A B C : CochainComplex} {g : CochainMap B C} {f : CochainMap A B}
    (hg : IsQuasiIso g) (hf : IsQuasiIso f) : IsQuasiIso (cochainComp g f) := by
  intro n
  constructor
  · intro x hx hcb
    have hfx : IsCocycle B n ((f.f n).toFun x) := by
      change (B.d n).toFun ((f.f n).toFun x) = _
      rw [f.comm n x, hx, (f.f (n + 1)).map_zero]
    exact (hf n).1 x hx ((hg n).1 _ hfx hcb)
  · intro z hz
    rcases (hg n).2 z hz with ⟨y, hy, hcoh1⟩
    rcases (hf n).2 y hy with ⟨x, hx, hcoh2⟩
    refine ⟨x, hx, ?_⟩
    cases n with
    | zero =>
      have h1 : (g.f 0).toFun y = z := ab_eq_of_add_neg_eq_zero (C.obj 0) _ _ hcoh1
      have h2 : (f.f 0).toFun x = y := ab_eq_of_add_neg_eq_zero (B.obj 0) _ _ hcoh2
      change (C.obj 0).add ((g.f 0).toFun ((f.f 0).toFun x)) ((C.obj 0).neg z) = (C.obj 0).zero
      rw [h2, h1, ab_add_neg_cancel]
    | succ m =>
      rcases hcoh1 with ⟨c1, hc1⟩
      rcases hcoh2 with ⟨b2, hb2⟩
      refine ⟨(C.obj m).add ((g.f m).toFun b2) c1, ?_⟩
      rw [(C.d m).map_add, g.comm m b2, hb2, (g.f (m + 1)).map_add, (g.f (m + 1)).map_neg, hc1]
      dsimp only [cochainComp]
      rw [(C.obj (m + 1)).add_assoc,
          ← (C.obj (m + 1)).add_assoc ((C.obj (m + 1)).neg ((g.f (m + 1)).toFun y))
            ((g.f (m + 1)).toFun y) ((C.obj (m + 1)).neg z),
          (C.obj (m + 1)).neg_add_cancel, (C.obj (m + 1)).zero_add]

private theorem part3_cech_sheaf_comparison (K : Bicomplex) (A C : CochainComplex)
    (ε : VertAugmentation K A) (η : HorizAugmentation K C)
    (hRows : HasExactRows K A ε) (hCols : HasExactColumns K C η) :
    ∃ (T : CochainComplex) (φA : CochainMap A T) (φC : CochainMap C T),
      IsTotComplex K T ∧ IsQuasiIso φA ∧ IsQuasiIso φC := by
  let φA := vertEdgeMap K A ε
  let ψC := vertEdgeMap (transposeBicomplex K) C (transposeVertAug K C η)
  let τ := totTransposeMap K
  let τinv := totTransposeMap (transposeBicomplex K)
  have hτ : IsQuasiIso τ :=
    isQuasiIso_of_inv τ τinv
      (fun n x => totTranspose_invol (transposeBicomplex K) n x)
      (fun n y => totTranspose_invol K n y)
  have hψC : IsQuasiIso ψC :=
    vertEdge_isQuasiIso (transposeBicomplex K) C (transposeVertAug K C η)
      (transpose_hasExactRows K C η hCols)
  exact ⟨totComplex K, φA, cochainComp τ ψC, totComplex_isTot K,
         vertEdge_isQuasiIso K A ε hRows, isQuasiIso_comp hτ hψC⟩

/-! ### Part 4: Concrete 3-Entry Non-Vacuity Witness (`H^1 ≅ ℤ ≠ 0`) -/

private def abIdHom (G : AbGrp) : AbHom G G where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def witObj : Nat → Nat → AbGrp
  | 0, 0 => ZGrp
  | 1, 0 => ZGrp
  | 0, 1 => ZGrp
  | _, _ => ZeroGrp

private def witDh : ∀ p q, AbHom (witObj p q) (witObj (p + 1) q)
  | 0, 0 => abIdHom ZGrp
  | p, q => abZeroHom (witObj p q) (witObj (p + 1) q)

private def witDv : ∀ p q, AbHom (witObj p q) (witObj p (q + 1))
  | 0, 0 => abIdHom ZGrp
  | p, q => abZeroHom (witObj p q) (witObj p (q + 1))

private def witBicomplex : Bicomplex where
  obj := witObj
  dh := witDh
  dv := witDv
  dh_sq p q x := by
    match p, q with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, _ => rfl
  dv_sq p q x := by
    match p, q with
    | 0, 0 => rfl
    | _ + 1, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, _ + 1 => rfl
  comm p q x := by
    match p, q with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, 0 => rfl
    | _ + 1, _ + 1 => rfl

private def witEps : ∀ q, AbHom ((EMComplex ZGrp 1).obj q) (witObj 0 q)
  | 1 => abIdHom ZGrp
  | q => abZeroHom ((EMComplex ZGrp 1).obj q) (witObj 0 q)

private def witVertAug : VertAugmentation witBicomplex (EMComplex ZGrp 1) where
  eps := witEps
  dh_eps q a := by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  comm_dv q a := by
    match q with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

private def witEta : ∀ p, AbHom ((EMComplex ZGrp 1).obj p) (witObj p 0)
  | 1 => abIdHom ZGrp
  | p => abZeroHom ((EMComplex ZGrp 1).obj p) (witObj p 0)

private def witHorizAug : HorizAugmentation witBicomplex (EMComplex ZGrp 1) where
  eta := witEta
  dv_eta p c := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  comm_dh p c := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

private theorem wit_hasExactRows : HasExactRows witBicomplex (EMComplex ZGrp 1) witVertAug := by
  refine ⟨?_, ?_, ?_⟩
  · intro q a b hab
    match q with
    | 0 => cases a; cases b; rfl
    | 1 => exact hab
    | _ + 2 => cases a; cases b; rfl
  · intro q b
    match q with
    | 0 => exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    | 1 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | _ + 2 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  · intro p q b
    match p, q with
    | 0, 0 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | 0, 1 => cases b; exact ⟨fun _ => ⟨ZGrp.zero, rfl⟩, fun _ => rfl⟩
    | 0, _ + 2 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    | _ + 1, 0 => cases b; exact ⟨fun _ => ⟨(witObj _ 0).zero, rfl⟩, fun _ => rfl⟩
    | p' + 1, q' + 1 =>
      dsimp only [witBicomplex, witObj, ZeroGrp] at b
      cases b
      exact ⟨fun _ => ⟨(witObj (p' + 1) (q' + 1)).zero, rfl⟩, fun _ => rfl⟩

private theorem wit_hasExactCols : HasExactColumns witBicomplex (EMComplex ZGrp 1) witHorizAug := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a b hab
    match p with
    | 0 => cases a; cases b; rfl
    | 1 => exact hab
    | _ + 2 => cases a; cases b; rfl
  · intro p b
    match p with
    | 0 => exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
    | 1 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | _ + 2 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  · intro p q b
    match p, q with
    | 0, 0 => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | 1, 0 => cases b; exact ⟨fun _ => ⟨ZGrp.zero, rfl⟩, fun _ => rfl⟩
    | _ + 2, 0 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    | 0, _ + 1 => cases b; exact ⟨fun _ => ⟨(witObj 0 _).zero, rfl⟩, fun _ => rfl⟩
    | 1, _ + 1 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    | _ + 2, _ + 1 => cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩

private theorem part4_witness :
    ∃ (K : Bicomplex) (ε : VertAugmentation K (EMComplex ZGrp 1))
      (η : HorizAugmentation K (EMComplex ZGrp 1))
      (z : ((EMComplex ZGrp 1).obj 1).Carrier),
      HasExactRows K (EMComplex ZGrp 1) ε ∧
      HasExactColumns K (EMComplex ZGrp 1) η ∧
      IsCocycle (EMComplex ZGrp 1) 1 z ∧
      ¬ IsCoboundary (EMComplex ZGrp 1) 1 z := by
  refine ⟨witBicomplex, witVertAug, witHorizAug, (1 : Int),
          wit_hasExactRows, wit_hasExactCols, rfl, ?_⟩
  rintro ⟨_, h⟩
  have h01 : (0 : Int) = 1 := h
  cases h01

end OMA.P_mo_438172

/-- Complete constructive proof of `OMA.S_mo_438172.main` (zero `Classical.choice`). -/
theorem OMA.solution : type_of% @OMA.S_mo_438172.main :=
  ⟨⟨fun K => ⟨OMA.P_mo_438172.totComplex K, OMA.P_mo_438172.totComplex_isTot K⟩,
    fun K A ε h => ⟨OMA.P_mo_438172.totComplex K, OMA.P_mo_438172.vertEdgeMap K A ε,
                    OMA.P_mo_438172.totComplex_isTot K,
                    OMA.P_mo_438172.vertEdge_isQuasiIso K A ε h⟩,
    OMA.P_mo_438172.part1b_mayer_vietoris⟩,
   OMA.P_mo_438172.part2_eilenberg_maclane,
   OMA.P_mo_438172.part3_cech_sheaf_comparison,
   OMA.P_mo_438172.part4_witness⟩
