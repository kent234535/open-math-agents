import OMAStatements.S_mo_303779

namespace OMA.S_mo_303779

section QVecHelpers

private theorem qv_add_right_neg (V : QVec) (a : V.Carrier) :
    V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem qv_add_left_cancel (V : QVec) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem qv_eq_neg_of_add_eq_zero (V : QVec) {a b : V.Carrier}
    (h : V.add a b = V.zero) : a = V.neg b := by
  apply qv_add_left_cancel V (a := b)
  rw [V.add_comm b a, h, qv_add_right_neg]

private theorem qv_neg_zero (V : QVec) : V.neg V.zero = V.zero :=
  (qv_eq_neg_of_add_eq_zero V (V.zero_add V.zero)).symm

private theorem qv_neg_neg (V : QVec) (a : V.Carrier) : V.neg (V.neg a) = a :=
  (qv_eq_neg_of_add_eq_zero V (qv_add_right_neg V a)).symm

private theorem qv_neg_add (V : QVec) (a b : V.Carrier) :
    V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  symm
  apply qv_eq_neg_of_add_eq_zero V
  rw [V.add_assoc, ← V.add_assoc (V.neg b) a b, V.add_comm (V.neg b) a,
    V.add_assoc a (V.neg b) b, V.add_left_neg, V.add_zero, V.add_left_neg]

private theorem qv_zero_smul (V : QVec) (a : V.Carrier) : V.smul 0 a = V.zero := by
  have h : V.add (V.smul 0 a) (V.smul 0 a) = V.add (V.smul 0 a) V.zero := by
    rw [← V.add_smul, Rat.zero_add, V.add_zero]
  exact qv_add_left_cancel V h

private theorem qv_neg_one_smul (V : QVec) (a : V.Carrier) :
    V.smul (-1) a = V.neg a := by
  apply qv_eq_neg_of_add_eq_zero V
  have h1 : V.add (V.smul (-1) a) a = V.add (V.smul (-1) a) (V.smul 1 a) := by
    rw [V.one_smul]
  rw [h1, ← V.add_smul, Rat.neg_add_cancel, qv_zero_smul]

private theorem qv_smul_zero (V : QVec) (r : Rat) : V.smul r V.zero = V.zero := by
  have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.add (V.smul r V.zero) V.zero := by
    rw [← V.smul_add, V.zero_add, V.add_zero]
  exact qv_add_left_cancel V h

private theorem qv_smul_neg (V : QVec) (r : Rat) (a : V.Carrier) :
    V.smul r (V.neg a) = V.neg (V.smul r a) := by
  rw [← qv_neg_one_smul V a, ← V.mul_smul, Rat.mul_comm, V.mul_smul, qv_neg_one_smul]

private theorem qv_map_zero {V W : QVec} (f : QHom V W) :
    f.toFun V.zero = W.zero := by
  rw [← qv_zero_smul V V.zero, f.map_smul, qv_zero_smul]

private theorem qv_map_neg {V W : QVec} (f : QHom V W) (a : V.Carrier) :
    f.toFun (V.neg a) = W.neg (f.toFun a) := by
  rw [← qv_neg_one_smul V a, f.map_smul, qv_neg_one_smul]

private theorem qv_map_sub {V W : QVec} (f : QHom V W) (a b : V.Carrier) :
    f.toFun (qSub V a b) = qSub W (f.toFun a) (f.toFun b) := by
  dsimp only [qSub]
  rw [f.map_add, qv_map_neg]

private theorem qv_sub_zero (V : QVec) (a : V.Carrier) :
    qSub V a V.zero = a := by
  dsimp only [qSub]
  rw [qv_neg_zero, V.add_zero]

private theorem qv_add_eq_zero_imp (V : QVec) {a b : V.Carrier}
    (h : V.add a b = V.zero) : a = V.neg b :=
  qv_eq_neg_of_add_eq_zero V h

private theorem qv_sub_eq_zero_imp (V : QVec) {a b : V.Carrier}
    (h : qSub V a b = V.zero) : a = b := by
  dsimp only [qSub] at h
  have h1 := qv_eq_neg_of_add_eq_zero V h
  rw [qv_neg_neg] at h1
  exact h1

private theorem qv_sub_add_cancel (V : QVec) (a b : V.Carrier) :
    V.add (qSub V a b) b = a := by
  dsimp only [qSub]
  rw [V.add_assoc, V.add_left_neg, V.add_zero]

private theorem qv_add4_cancel (V : QVec) (a b c d : V.Carrier)
    (h1 : a = V.zero) (h2 : V.add b c = V.zero) (h3 : d = V.zero) :
    V.add (V.add a b) (V.add c d) = V.zero := by
  rw [h1, h3, V.zero_add, V.add_zero, h2]

private theorem oneSubT_zero (D : GenCyclicData) (n : Nat) :
    oneSubT D n (D.C n).zero = (D.C n).zero := by
  dsimp only [oneSubT, qSub]
  rw [qv_map_zero, qv_neg_zero, (D.C n).add_zero]

private theorem oneSubT_add (D : GenCyclicData) (n : Nat) (x y : (D.C n).Carrier) :
    oneSubT D n ((D.C n).add x y) = (D.C n).add (oneSubT D n x) (oneSubT D n y) := by
  dsimp only [oneSubT, qSub]
  rw [(D.t n).map_add, qv_neg_add]
  rw [(D.C n).add_assoc x y, ← (D.C n).add_assoc y ((D.C n).neg ((D.t n).toFun x)),
    (D.C n).add_comm y ((D.C n).neg ((D.t n).toFun x)),
    (D.C n).add_assoc ((D.C n).neg ((D.t n).toFun x)) y,
    ← (D.C n).add_assoc x ((D.C n).neg ((D.t n).toFun x))]

private theorem oneSubT_neg (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n ((D.C n).neg x) = (D.C n).neg (oneSubT D n x) := by
  dsimp only [oneSubT, qSub]
  rw [qv_map_neg, qv_neg_add]

private theorem oneSubT_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C n).Carrier) :
    oneSubT D n ((D.C n).smul r x) = (D.C n).smul r (oneSubT D n x) := by
  dsimp only [oneSubT, qSub]
  rw [(D.t n).map_smul, ← qv_smul_neg, ← (D.C n).smul_add]

private theorem sigmaTilde_zero (D : GenCyclicData) (n : Nat) :
    sigmaTilde D n (D.C n).zero = (D.C n).zero := by
  dsimp only [sigmaTilde]
  rw [qv_map_zero, qv_map_zero]

private theorem sigmaTilde_add (D : GenCyclicData) (n : Nat) (x y : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).add x y) = (D.C n).add (sigmaTilde D n x) (sigmaTilde D n y) := by
  dsimp only [sigmaTilde]
  rw [(D.sigma n).map_add, (D.lamInv n).map_add]

private theorem sigmaTilde_neg (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).neg x) = (D.C n).neg (sigmaTilde D n x) := by
  dsimp only [sigmaTilde]
  rw [qv_map_neg, qv_map_neg]

private theorem sigmaTilde_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).smul r x) = (D.C n).smul r (sigmaTilde D n x) := by
  dsimp only [sigmaTilde]
  rw [(D.sigma n).map_smul, (D.lamInv n).map_smul]

end QVecHelpers

section Part1_Bicomplex

private theorem totCC_arg_eq {D : GenCyclicData} {m : Nat} (xi : TotCC D m)
    {p q : Nat} (h1 h2 : p + q = m) : xi p q h1 = xi p q h2 := rfl

private theorem deltaCC_add (D : GenCyclicData) (n : Nat) (x y : TotCC D (n + 1)) :
    deltaCC D n (totCCAdd D (n + 1) x y) =
      totCCAdd D n (deltaCC D n x) (deltaCC D n y) := by
  funext p q h
  dsimp only [deltaCC, totCCAdd]
  split
  · rw [(D.b q).map_add, oneSubT_add]
    rw [(D.C q).add_assoc, ← (D.C q).add_assoc ((D.b q).toFun (y p (q + 1) _)),
      (D.C q).add_comm ((D.b q).toFun (y p (q + 1) _)) (oneSubT D q (x (p + 1) q _)),
      (D.C q).add_assoc (oneSubT D q (x (p + 1) q _)),
      ← (D.C q).add_assoc ((D.b q).toFun (x p (q + 1) _))]
  · rw [(D.b' q).map_add, qv_neg_add, (D.norm q).map_add]
    rw [(D.C q).add_assoc, ← (D.C q).add_assoc ((D.C q).neg ((D.b' q).toFun (y p (q + 1) _))),
      (D.C q).add_comm ((D.C q).neg ((D.b' q).toFun (y p (q + 1) _))) ((D.norm q).toFun (x (p + 1) q _)),
      (D.C q).add_assoc ((D.norm q).toFun (x (p + 1) q _)),
      ← (D.C q).add_assoc ((D.C q).neg ((D.b' q).toFun (x p (q + 1) _)))]

private theorem deltaCC_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : TotCC D (n + 1)) :
    deltaCC D n (totCCSmul D (n + 1) r x) =
      totCCSmul D n r (deltaCC D n x) := by
  funext p q h
  dsimp only [deltaCC, totCCSmul]
  split
  · rw [(D.b q).map_smul, oneSubT_smul, ← (D.C q).smul_add]
  · rw [(D.b' q).map_smul, ← qv_smul_neg, (D.norm q).map_smul, ← (D.C q).smul_add]

private theorem mod2_succ_of_zero {p : Nat} (hp : p % 2 = 0) : (p + 1) % 2 = 1 := by
  rw [Nat.add_mod, hp]

private theorem mod2_eq_one_of_succ {p k : Nat} (hp : p % 2 = k + 1) : p % 2 = 1 := by
  have hlt : p % 2 < 2 := Nat.mod_lt p Nat.zero_lt_two
  cases k with
  | zero => exact hp
  | succ k' =>
    rw [hp] at hlt
    exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))

private theorem mod2_succ_of_one {p : Nat} (hp : p % 2 = 1) : (p + 1) % 2 = 0 := by
  rw [Nat.add_mod, hp]

private theorem deltaCC_sq (D : GenCyclicData) (n : Nat) (x : TotCC D (n + 2)) :
    deltaCC D n (deltaCC D (n + 1) x) = totCCZero D n := by
  funext p q h
  dsimp only [deltaCC, totCCZero]
  cases hpar : p % 2 with
  | zero =>
    have hp1 : (p + 1) % 2 = 1 := mod2_succ_of_zero hpar
    simp only [hp1]
    rw [(D.b q).map_add, oneSubT_add, oneSubT_neg]
    apply qv_add4_cancel (D.C q)
    · exact D.b_sq q _
    · dsimp only [oneSubT]; rw [← D.one_sub_t_b' q _, qv_add_right_neg]
    · exact D.one_sub_t_norm q _
  | succ k =>
    have hpar1 : p % 2 = 1 := mod2_eq_one_of_succ hpar
    have hp1 : (p + 1) % 2 = 0 := mod2_succ_of_one hpar1
    simp only [hp1]
    rw [(D.b' q).map_add, qv_map_neg, qv_neg_add, qv_neg_neg, (D.norm q).map_add]
    apply qv_add4_cancel (D.C q)
    · exact D.b'_sq q _
    · rw [D.b'_norm q _, (D.C q).add_left_neg]
    · exact D.norm_one_sub_t q _

private theorem shiftCC_add (D : GenCyclicData) (n : Nat) (x y : TotCC D (n + 2)) :
    shiftCC D n (totCCAdd D (n + 2) x y) =
      totCCAdd D n (shiftCC D n x) (shiftCC D n y) := rfl

private theorem shiftCC_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : TotCC D (n + 2)) :
    shiftCC D n (totCCSmul D (n + 2) r x) =
      totCCSmul D n r (shiftCC D n x) := rfl

private theorem shiftCC_deltaCC (D : GenCyclicData) (n : Nat) (x : TotCC D (n + 3)) :
    shiftCC D n (deltaCC D (n + 2) x) =
      deltaCC D n (shiftCC D (n + 1) x) := by
  funext p q h
  dsimp only [shiftCC, deltaCC]
  rw [Nat.add_mod_right p 2]

end Part1_Bicomplex

section Part2_ExplicitS

private theorem explicitS_add (D : GenCyclicData) (n : Nat) (x y : (D.C (n + 2)).Carrier) :
    explicitS D n ((D.C (n + 2)).add x y) =
      (D.C n).add (explicitS D n x) (explicitS D n y) := by
  dsimp only [explicitS]
  rw [(D.b (n + 1)).map_add, sigmaTilde_add, (D.b' n).map_add, (D.lamInv n).map_add, qv_neg_add]

private theorem explicitS_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C (n + 2)).Carrier) :
    explicitS D n ((D.C (n + 2)).smul r x) =
      (D.C n).smul r (explicitS D n x) := by
  dsimp only [explicitS]
  rw [(D.b (n + 1)).map_smul, sigmaTilde_smul, (D.b' n).map_smul, (D.lamInv n).map_smul,
    ← qv_smul_neg]

private theorem eq_oneSubT_of_norm_zero (D : GenCyclicData) (m : Nat) (z : (D.C m).Carrier)
    (hz : (D.norm m).toFun z = (D.C m).zero) :
    z = oneSubT D m (sigmaTilde D m z) := by
  have h := D.one_sub_t_sigmaTilde m z
  change oneSubT D m (sigmaTilde D m z) = qSub (D.C m) z ((D.lamInv m).toFun ((D.norm m).toFun z)) at h
  rw [hz, qv_map_zero, qv_sub_zero] at h
  exact h.symm

private theorem lamInv_norm_eq_self_of_oneSubT_zero (D : GenCyclicData) (m : Nat)
    (z : (D.C m).Carrier) (hz : oneSubT D m z = (D.C m).zero) :
    (D.lamInv m).toFun ((D.norm m).toFun z) = z := by
  have h := D.sigmaTilde_one_sub_t m z
  change sigmaTilde D m (oneSubT D m z) = qSub (D.C m) z ((D.lamInv m).toFun ((D.norm m).toFun z)) at h
  rw [hz, sigmaTilde_zero] at h
  exact (qv_sub_eq_zero_imp (D.C m) h.symm).symm

private theorem explicitS_preserves_cycle (D : GenCyclicData) (n : Nat)
    (x : (D.C (n + 2)).Carrier) (hx : IsCyclicCycle D (n + 2) x) :
    IsCyclicCycle D n (explicitS D n x) := by
  cases n with
  | zero => trivial
  | succ n' =>
    rcases hx with ⟨w, hw⟩
    refine ⟨sigmaTilde D n' ((D.b n').toFun (explicitS D (n' + 1) x)), ?_⟩
    apply eq_oneSubT_of_norm_zero D n'
    -- Need: norm n' (b n' (explicitS D (n'+1) x)) = 0
    have hnb : (D.norm (n' + 2)).toFun ((D.b (n' + 2)).toFun x) = (D.C (n' + 2)).zero := by
      rw [hw]
      exact D.norm_one_sub_t (n' + 2) w
    have hy : oneSubT D (n' + 2) (sigmaTilde D (n' + 2) ((D.b (n' + 2)).toFun x)) =
        (D.b (n' + 2)).toFun x :=
      (eq_oneSubT_of_norm_zero D (n' + 2) _ hnb).symm
    have h1t_b'y : oneSubT D (n' + 1)
        ((D.b' (n' + 1)).toFun (sigmaTilde D (n' + 2) ((D.b (n' + 2)).toFun x))) =
        (D.C (n' + 1)).zero := by
      dsimp only [oneSubT]
      rw [D.one_sub_t_b' (n' + 1)]
      change (D.b (n' + 1)).toFun (oneSubT D (n' + 2) (sigmaTilde D (n' + 2) ((D.b (n' + 2)).toFun x))) = _
      rw [hy, D.b_sq (n' + 1)]
    have hfix := lamInv_norm_eq_self_of_oneSubT_zero D (n' + 1) _ h1t_b'y
    dsimp only [explicitS]
    rw [← D.b'_norm n', qv_map_neg, D.norm_lamInv_comm (n' + 1), hfix, qv_map_neg,
      D.b'_sq n', qv_neg_zero]

private theorem explicitS_preserves_boundary (D : GenCyclicData) (n : Nat)
    (x : (D.C (n + 2)).Carrier) (hx : IsCyclicBoundary D (n + 2) x) :
    IsCyclicBoundary D n (explicitS D n x) := by
  rcases hx with ⟨u, v, huv⟩
  rw [huv, explicitS_add]
  have hbu : explicitS D n ((D.b (n + 2)).toFun u) = (D.C n).zero := by
    dsimp only [explicitS]
    rw [D.b_sq (n + 1), sigmaTilde_zero, qv_map_zero, qv_map_zero, qv_neg_zero]
  rw [hbu, (D.C n).zero_add]
  -- Compute explicitS D n (oneSubT D (n + 2) v)
  let c := (D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v)
  have hsig : sigmaTilde D (n + 1) ((D.b (n + 1)).toFun (oneSubT D (n + 2) v)) =
      qSub (D.C (n + 1)) ((D.b' (n + 1)).toFun v) ((D.norm (n + 1)).toFun c) := by
    have h1 : (D.b (n + 1)).toFun (oneSubT D (n + 2) v) =
        oneSubT D (n + 1) ((D.b' (n + 1)).toFun v) := (D.one_sub_t_b' (n + 1) v).symm
    rw [h1]
    have h2 := D.sigmaTilde_one_sub_t (n + 1) ((D.b' (n + 1)).toFun v)
    change sigmaTilde D (n + 1) (oneSubT D (n + 1) ((D.b' (n + 1)).toFun v)) =
      qSub (D.C (n + 1)) ((D.b' (n + 1)).toFun v)
        ((D.lamInv (n + 1)).toFun ((D.norm (n + 1)).toFun ((D.b' (n + 1)).toFun v))) at h2
    rw [h2, ← D.norm_lamInv_comm (n + 1)]
  have hb'sig : (D.b' n).toFun (sigmaTilde D (n + 1) ((D.b (n + 1)).toFun (oneSubT D (n + 2) v))) =
      (D.C n).neg ((D.norm n).toFun ((D.b n).toFun c)) := by
    rw [hsig, qv_map_sub, D.b'_sq n, D.b'_norm n]
    dsimp only [qSub]
    rw [(D.C n).zero_add]
  have hS : explicitS D n (oneSubT D (n + 2) v) =
      (D.lamInv n).toFun ((D.norm n).toFun ((D.b n).toFun c)) := by
    dsimp only [explicitS]
    rw [hb'sig, qv_map_neg, qv_neg_neg]
  refine ⟨c, (D.C n).neg (sigmaTilde D n ((D.b n).toFun c)), ?_⟩
  rw [hS, oneSubT_neg]
  have hdecomp := D.one_sub_t_sigmaTilde n ((D.b n).toFun c)
  change oneSubT D n (sigmaTilde D n ((D.b n).toFun c)) =
    qSub (D.C n) ((D.b n).toFun c) ((D.lamInv n).toFun ((D.norm n).toFun ((D.b n).toFun c))) at hdecomp
  rw [hdecomp]
  dsimp only [qSub]
  rw [qv_neg_add, qv_neg_neg, ← (D.C n).add_assoc, qv_add_right_neg, (D.C n).zero_add]

end Part2_ExplicitS

section Part3_HomologyAndLoday

private theorem bicomplex_cycle_agreement (D : GenCyclicData) (n : Nat)
    (xi : TotCC D (n + 2)) (hxi : deltaCC D (n + 1) xi = totCCZero D (n + 1)) :
    IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) ∧
    IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
    CyclicHomologous D n
      (explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))))
      (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  -- Extract col 0 equation at (p=0, q=n+1): b (xi 0 (n+2)) + (1 - t) (xi 1 (n+1)) = 0
  have hcol0 : (D.C (n + 1)).add
      ((D.b (n + 1)).toFun (xi 0 (n + 2) (Nat.zero_add (n + 2))))
      (oneSubT D (n + 1) (xi 1 (n + 1) (Nat.add_comm 1 (n + 1)))) = (D.C (n + 1)).zero := by
    have h0 := congrFun (congrFun (congrFun hxi 0) (n + 1)) (Nat.zero_add (n + 1))
    exact h0
  have hb0 : (D.b (n + 1)).toFun (xi 0 (n + 2) (Nat.zero_add (n + 2))) =
      oneSubT D (n + 1) ((D.C (n + 1)).neg (xi 1 (n + 1) (Nat.add_comm 1 (n + 1)))) := by
    rw [oneSubT_neg]
    exact qv_add_eq_zero_imp (D.C (n + 1)) hcol0
  -- Extract col 1 equation at (p=1, q=n): -b' (xi 1 (n+1)) + N (xi 2 n) = 0
  have hcol1 : (D.C n).add
      ((D.C n).neg ((D.b' n).toFun (xi 1 (n + 1) (Nat.add_comm 1 (n + 1)))))
      ((D.norm n).toFun (xi 2 n (Nat.add_comm 2 n))) = (D.C n).zero := by
    have h1 := congrFun (congrFun (congrFun hxi 1) n) (Nat.add_comm 1 n)
    exact h1
  have hnorm2 : (D.norm n).toFun (xi 2 n (Nat.add_comm 2 n)) =
      (D.b' n).toFun (xi 1 (n + 1) (Nat.add_comm 1 (n + 1))) := by
    rw [(D.C n).add_comm] at hcol1
    have h2 := qv_add_eq_zero_imp (D.C n) hcol1
    rw [qv_neg_neg] at h2
    exact h2
  -- Part 3a: xi 0 (n+2) is a cyclic cycle
  have hcyc0 : IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) :=
    ⟨(D.C (n + 1)).neg (xi 1 (n + 1) (Nat.add_comm 1 (n + 1))), hb0⟩
  -- Part 3b: shiftCC D n xi 0 n = xi 2 n is a cyclic cycle
  have hcyc2 : IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) := by
    cases n with
    | zero => trivial
    | succ n' =>
      have hcol2 : (D.C n').add
          ((D.b n').toFun (xi 2 (n' + 1) (Nat.add_comm 2 (n' + 1))))
          (oneSubT D n' (xi 3 n' (Nat.add_comm 3 n'))) = (D.C n').zero := by
        have h2 := congrFun (congrFun (congrFun hxi 2) n') (by rw [Nat.add_comm 2 n'])
        exact h2
      refine ⟨(D.C n').neg (xi 3 n' (Nat.add_comm 3 n')), ?_⟩
      dsimp only [shiftCC]
      rw [oneSubT_neg]
      exact qv_add_eq_zero_imp (D.C n') hcol2
  -- Part 3c: explicitS D n (xi 0 (n+2)) - xi 2 n ∈ im(b) + im(1 - t)
  refine ⟨hcyc0, hcyc2, ?_⟩
  let xi1 := xi 1 (n + 1) (Nat.add_comm 1 (n + 1))
  let xi2 := xi 2 n (Nat.add_comm 2 n)
  let u := (D.C (n + 1)).neg ((D.lamInv (n + 1)).toFun xi1)
  have hsig : sigmaTilde D (n + 1) ((D.b (n + 1)).toFun (xi 0 (n + 2) (Nat.zero_add (n + 2)))) =
      qSub (D.C (n + 1)) ((D.C (n + 1)).neg xi1) ((D.norm (n + 1)).toFun u) := by
    rw [hb0]
    have h2 := D.sigmaTilde_one_sub_t (n + 1) ((D.C (n + 1)).neg xi1)
    change sigmaTilde D (n + 1) (oneSubT D (n + 1) ((D.C (n + 1)).neg xi1)) =
      qSub (D.C (n + 1)) ((D.C (n + 1)).neg xi1)
        ((D.lamInv (n + 1)).toFun ((D.norm (n + 1)).toFun ((D.C (n + 1)).neg xi1))) at h2
    rw [h2, ← D.norm_lamInv_comm (n + 1), qv_map_neg]
  have hb'sig : (D.b' n).toFun (sigmaTilde D (n + 1)
      ((D.b (n + 1)).toFun (xi 0 (n + 2) (Nat.zero_add (n + 2))))) =
      (D.C n).neg ((D.norm n).toFun ((D.C n).add xi2 ((D.b n).toFun u))) := by
    rw [hsig, qv_map_sub, qv_map_neg, D.b'_norm n, ← hnorm2]
    dsimp only [qSub]
    rw [(D.norm n).map_add, qv_neg_add]
  have hS : explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))) =
      (D.lamInv n).toFun ((D.norm n).toFun ((D.C n).add xi2 ((D.b n).toFun u))) := by
    dsimp only [explicitS]
    rw [hb'sig, qv_map_neg, qv_neg_neg]
  -- Now qSub (explicitS ...) xi2 = b u + (1 - t)(-sigmaTilde(xi2 + b u))
  dsimp only [CyclicHomologous, IsCyclicBoundary, shiftCC]
  refine ⟨u, (D.C n).neg (sigmaTilde D n ((D.C n).add xi2 ((D.b n).toFun u))), ?_⟩
  rw [hS, oneSubT_neg]
  have hdecomp := D.one_sub_t_sigmaTilde n ((D.C n).add xi2 ((D.b n).toFun u))
  change oneSubT D n (sigmaTilde D n ((D.C n).add xi2 ((D.b n).toFun u))) =
    qSub (D.C n) ((D.C n).add xi2 ((D.b n).toFun u))
      ((D.lamInv n).toFun ((D.norm n).toFun ((D.C n).add xi2 ((D.b n).toFun u)))) at hdecomp
  rw [hdecomp]
  dsimp only [qSub]
  rw [qv_neg_add, qv_neg_neg, qv_neg_add]
  -- Goal: lamInv(norm(xi2 + b u)) + (-xi2) = b u + ((-xi2 + -(b u)) + lamInv(norm(xi2 + b u)))
  rw [(D.C n).add_comm ((D.C n).neg xi2) ((D.C n).neg ((D.b n).toFun u)),
    ← (D.C n).add_assoc ((D.b n).toFun u) ((D.C n).add ((D.C n).neg ((D.b n).toFun u)) ((D.C n).neg xi2)),
    ← (D.C n).add_assoc ((D.b n).toFun u) ((D.C n).neg ((D.b n).toFun u)) ((D.C n).neg xi2),
    qv_add_right_neg, (D.C n).zero_add, (D.C n).add_comm]

private theorem rat_ofNat_succ_ne_zero (m : Nat) : (Int.ofNat (m + 1) : Rat) ≠ 0 := by
  intro h
  have hnum := congrArg Rat.num h
  exact Nat.succ_ne_zero m (Int.ofNat.inj hnum)

private theorem rat_mul_inv_eq (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * b⁻¹ = (b * a)⁻¹ := by
  have hba : b * a ≠ 0 := by
    intro h
    have h1 := congrArg (fun x => x * a⁻¹) h
    simp only [Rat.zero_mul] at h1
    rw [Rat.mul_assoc, Rat.mul_inv_cancel a ha, Rat.mul_one] at h1
    exact hb h1
  have hprod : (b * a) * (a⁻¹ * b⁻¹) = 1 := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc a a⁻¹ b⁻¹, Rat.mul_inv_cancel a ha,
      Rat.one_mul, Rat.mul_inv_cancel b hb]
  have h2 := congrArg (fun x => (b * a)⁻¹ * x) hprod
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel (b * a) hba, Rat.one_mul, Rat.mul_one] at h2
  exact h2

private theorem rat_neg_one_mul (r : Rat) : (-1 : Rat) * r = -r := by
  rw [Rat.neg_mul, Rat.one_mul]

private theorem loday_associative_specialization (D : GenCyclicData) (n : Nat)
    (hlam : ∀ (m : Nat) (z : (D.C m).Carrier),
      (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z)
    (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
      (D.C n).smul (-(((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹))
        ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x))) := by
  have hlamInv : ∀ (m : Nat) (y : (D.C m).Carrier),
      (D.lamInv m).toFun y = (D.C m).smul ((Int.ofNat (m + 1) : Rat)⁻¹) y := by
    intro m y
    let k : Rat := (Int.ofNat (m + 1) : Rat)
    have hk : k ≠ 0 := rat_ofNat_succ_ne_zero m
    have h1 : (D.lam m).toFun ((D.C m).smul k⁻¹ y) = y := by
      rw [hlam m, ← (D.C m).mul_smul, Rat.mul_inv_cancel k hk, (D.C m).one_smul]
    calc (D.lamInv m).toFun y
        = (D.lamInv m).toFun ((D.lam m).toFun ((D.C m).smul k⁻¹ y)) := by rw [h1]
      _ = (D.C m).smul k⁻¹ y := D.lamInv_lam m _
  dsimp only [explicitS, sigmaTilde]
  rw [hlamInv (n + 1), (D.b' n).map_smul, hlamInv n, ← (D.C n).mul_smul,
    ← qv_neg_one_smul (D.C n), ← (D.C n).mul_smul,
    rat_mul_inv_eq _ _ (rat_ofNat_succ_ne_zero n) (rat_ofNat_succ_ne_zero (n + 1)),
    rat_neg_one_mul]

end Part3_HomologyAndLoday

section Part4_DgSplitting

private theorem explicitS_dg_splitting (D : GenCyclicData) (sp : DifferentialSplitting D)
    (n : Nat) (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
      (D.C n).neg ((D.lamInv n).toFun
        ((D.C n).add
          ((D.C n).add
            ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
            ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))
          ((D.C n).add
            ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
            ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x)))))) := by
  dsimp only [explicitS]
  rw [sp.b_eq (n + 1) x, sigmaTilde_add, sp.b'_eq n, (sp.b'Alg n).map_add, (sp.b'Hi n).map_add]

end Part4_DgSplitting

section Part5_DgWitness

private abbrev qVecRat : QVec where
  Carrier := Rat
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r * a
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_left_neg := Rat.neg_add_cancel
  one_smul := Rat.one_mul
  mul_smul := Rat.mul_assoc
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul

private abbrev qVecUnit : QVec where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

private abbrev qVecProd (V W : QVec) : QVec where
  Carrier := V.Carrier × W.Carrier
  zero := (V.zero, W.zero)
  add := fun a b => (V.add a.1 b.1, W.add a.2 b.2)
  neg := fun a => (V.neg a.1, W.neg a.2)
  smul := fun r a => (V.smul r a.1, W.smul r a.2)
  add_assoc := fun a b c => Prod.ext (V.add_assoc a.1 b.1 c.1) (W.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (V.add_comm a.1 b.1) (W.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (V.zero_add a.1) (W.zero_add a.2)
  add_zero := fun a => Prod.ext (V.add_zero a.1) (W.add_zero a.2)
  add_left_neg := fun a => Prod.ext (V.add_left_neg a.1) (W.add_left_neg a.2)
  one_smul := fun a => Prod.ext (V.one_smul a.1) (W.one_smul a.2)
  mul_smul := fun r s a => Prod.ext (V.mul_smul r s a.1) (W.mul_smul r s a.2)
  smul_add := fun r a b => Prod.ext (V.smul_add r a.1 b.1) (W.smul_add r a.2 b.2)
  add_smul := fun r s a => Prod.ext (V.add_smul r s a.1) (W.add_smul r s a.2)

private abbrev qVecRat2 : QVec := qVecProd qVecRat qVecRat
private abbrev qVecRat3 : QVec := qVecProd qVecRat qVecRat2

private def qZeroHom (V W : QVec) : QHom V W where
  toFun := fun _ => W.zero
  map_add := fun _ _ => (W.zero_add W.zero).symm
  map_smul := fun r _ => (qv_smul_zero W r).symm

private def qIdHom (V : QVec) : QHom V V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def qScaleHom (V : QVec) (k : Rat) : QHom V V where
  toFun := fun x => V.smul k x
  map_add := fun a b => V.smul_add k a b
  map_smul := fun r a => by
    rw [← V.mul_smul, Rat.mul_comm k r, V.mul_smul]

private abbrev dgC : Nat → QVec
  | 0 => qVecRat
  | 1 => qVecRat2
  | 2 => qVecRat3
  | _ + 3 => qVecUnit

private theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := rat_ofNat_succ_ne_zero 1
private theorem rat_three_ne_zero : (3 : Rat) ≠ 0 := rat_ofNat_succ_ne_zero 2
private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := rat_ofNat_succ_ne_zero 0

private theorem rat_neg_one_ne_zero : (-1 : Rat) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => -x) h
  rw [Rat.neg_neg, Rat.neg_zero] at h1
  exact rat_one_ne_zero h1

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 :=
  (Rat.intCast_add 1 1).symm

private theorem rat_half_add_half : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
  have h : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
    rw [Rat.add_mul, Rat.one_mul]
  rw [h, rat_one_add_one, Rat.mul_inv_cancel 2 rat_two_ne_zero]

private theorem rat_sub_add_sub (a b c d : Rat) :
    (a + c) + -(b + d) = (a + -b) + (c + -d) := by
  rw [Rat.neg_add, Rat.add_assoc a c, ← Rat.add_assoc c (-b), Rat.add_comm c (-b),
    Rat.add_assoc (-b) c, ← Rat.add_assoc a (-b)]

private theorem rat_mul_sub (r a b : Rat) :
    r * a + -(r * b) = r * (a + -b) := by
  rw [Rat.mul_add, Rat.mul_neg]

private theorem rat_add_add_swap (a b c d : Rat) :
    (a + c) + (b + d) = (a + b) + (c + d) := by
  rw [Rat.add_assoc a c, ← Rat.add_assoc c b, Rat.add_comm c b,
    Rat.add_assoc b c, ← Rat.add_assoc a b]

private theorem rat_half_cancel (u v : Rat) :
    (2 : Rat)⁻¹ * -v + -((2 : Rat)⁻¹ * -u) = u + -((2 : Rat)⁻¹ * (u + v)) := by
  have h1 : (2 : Rat)⁻¹ * -v + -((2 : Rat)⁻¹ * -u) = (2 : Rat)⁻¹ * u + (2 : Rat)⁻¹ * -v := by
    rw [Rat.mul_neg, Rat.mul_neg, Rat.neg_neg, Rat.add_comm]
  have h2 : u + -((2 : Rat)⁻¹ * (u + v)) = (2 : Rat)⁻¹ * u + (2 : Rat)⁻¹ * -v := by
    have hu : u = (2 : Rat)⁻¹ * u + (2 : Rat)⁻¹ * u := by
      rw [← Rat.add_mul, rat_half_add_half, Rat.one_mul]
    rw [Rat.mul_add, Rat.neg_add, Rat.mul_neg]
    calc u + (-((2 : Rat)⁻¹ * u) + -((2 : Rat)⁻¹ * v))
        = ((2 : Rat)⁻¹ * u + (2 : Rat)⁻¹ * u) + (-((2 : Rat)⁻¹ * u) + -((2 : Rat)⁻¹ * v)) := by rw [← hu]
      _ = (2 : Rat)⁻¹ * u + (((2 : Rat)⁻¹ * u + -((2 : Rat)⁻¹ * u)) + -((2 : Rat)⁻¹ * v)) := by
            rw [Rat.add_assoc, ← Rat.add_assoc ((2 : Rat)⁻¹ * u) (-((2 : Rat)⁻¹ * u))]
      _ = (2 : Rat)⁻¹ * u + -((2 : Rat)⁻¹ * v) := by
            rw [Rat.add_comm ((2 : Rat)⁻¹ * u) (-((2 : Rat)⁻¹ * u)), Rat.neg_add_cancel, Rat.zero_add]
  rw [h1, h2]

private theorem rat_half_cancel2 (u v : Rat) :
    (2 : Rat)⁻¹ * -(v + -u) = u + -((2 : Rat)⁻¹ * (u + v)) := by
  have h1 : (2 : Rat)⁻¹ * -(v + -u) = (2 : Rat)⁻¹ * -v + -((2 : Rat)⁻¹ * -u) := by
    rw [Rat.neg_add, Rat.mul_add, Rat.neg_neg, Rat.mul_neg (2 : Rat)⁻¹ u, Rat.neg_neg]
  rw [h1, rat_half_cancel]

private theorem rat_third_three (c : Rat) : (3 : Rat)⁻¹ * (3 * c) = c := by
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel 3 rat_three_ne_zero, Rat.one_mul]

private theorem rat_three_third (c : Rat) : 3 * ((3 : Rat)⁻¹ * c) = c := by
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel 3 rat_three_ne_zero, Rat.one_mul]

private theorem rat_half_two (c : Rat) : (2 : Rat)⁻¹ * (2 * c) = c := by
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel 2 rat_two_ne_zero, Rat.one_mul]

private theorem rat_two_half (c : Rat) : 2 * ((2 : Rat)⁻¹ * c) = c := by
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel 2 rat_two_ne_zero, Rat.one_mul]

private def dgT1 : QHom qVecRat2 qVecRat2 where
  toFun := fun x => (x.2, x.1)
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private theorem rat_mul_left_comm (k r a : Rat) : k * (r * a) = r * (k * a) := by
  rw [← Rat.mul_assoc, Rat.mul_comm k r, Rat.mul_assoc]

private def dgN1 : QHom qVecRat2 qVecRat2 where
  toFun := fun x => (x.1 + x.2, x.1 + x.2)
  map_add := fun a b => Prod.ext (rat_add_add_swap a.1 a.2 b.1 b.2) (rat_add_add_swap a.1 a.2 b.1 b.2)
  map_smul := fun r a => Prod.ext (Rat.mul_add r a.1 a.2).symm (Rat.mul_add r a.1 a.2).symm

private def dgSigma1 : QHom qVecRat2 qVecRat2 where
  toFun := fun x => (-x.2, -x.1)
  map_add := fun _ _ => Prod.ext Rat.neg_add Rat.neg_add
  map_smul := fun r a => Prod.ext (Rat.mul_neg r a.2).symm (Rat.mul_neg r a.1).symm

private def dgT2 : QHom qVecRat3 qVecRat3 where
  toFun := fun x => (x.1, (x.2.2, x.2.1))
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def dgN2 : QHom qVecRat3 qVecRat3 where
  toFun := fun x => (3 * x.1, (x.2.1 + x.2.2, x.2.1 + x.2.2))
  map_add := fun a b => Prod.ext (Rat.mul_add 3 a.1 b.1)
    (Prod.ext (rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2) (rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2))
  map_smul := fun r a => Prod.ext (rat_mul_left_comm 3 r a.1)
    (Prod.ext (Rat.mul_add r a.2.1 a.2.2).symm (Rat.mul_add r a.2.1 a.2.2).symm)

private def dgLam2 : QHom qVecRat3 qVecRat3 where
  toFun := fun x => (3 * x.1, (2 * x.2.1, 2 * x.2.2))
  map_add := fun a b => Prod.ext (Rat.mul_add 3 a.1 b.1)
    (Prod.ext (Rat.mul_add 2 a.2.1 b.2.1) (Rat.mul_add 2 a.2.2 b.2.2))
  map_smul := fun r a => Prod.ext (rat_mul_left_comm 3 r a.1)
    (Prod.ext (rat_mul_left_comm 2 r a.2.1) (rat_mul_left_comm 2 r a.2.2))

private def dgLamInv2 : QHom qVecRat3 qVecRat3 where
  toFun := fun x => ((3 : Rat)⁻¹ * x.1, ((2 : Rat)⁻¹ * x.2.1, (2 : Rat)⁻¹ * x.2.2))
  map_add := fun a b => Prod.ext (Rat.mul_add (3 : Rat)⁻¹ a.1 b.1)
    (Prod.ext (Rat.mul_add (2 : Rat)⁻¹ a.2.1 b.2.1) (Rat.mul_add (2 : Rat)⁻¹ a.2.2 b.2.2))
  map_smul := fun r a => Prod.ext (rat_mul_left_comm (3 : Rat)⁻¹ r a.1)
    (Prod.ext (rat_mul_left_comm (2 : Rat)⁻¹ r a.2.1) (rat_mul_left_comm (2 : Rat)⁻¹ r a.2.2))

private def dgSigma2 : QHom qVecRat3 qVecRat3 where
  toFun := fun x => (0, (-x.2.2, -x.2.1))
  map_add := fun _ _ => Prod.ext (Rat.add_zero 0).symm (Prod.ext Rat.neg_add Rat.neg_add)
  map_smul := fun r a => Prod.ext (Rat.mul_zero r).symm
    (Prod.ext (Rat.mul_neg r a.2.2).symm (Rat.mul_neg r a.2.1).symm)

private def dgB'0 : QHom qVecRat2 qVecRat where
  toFun := fun x => x.1 + -x.2
  map_add := fun a b => rat_sub_add_sub a.1 a.2 b.1 b.2
  map_smul := fun r a => rat_mul_sub r a.1 a.2

private def dgBAlg1 : QHom qVecRat3 qVecRat2 where
  toFun := fun x => (x.1, 0)
  map_add := fun _ _ => Prod.ext rfl (Rat.add_zero 0).symm
  map_smul := fun r _ => Prod.ext rfl (Rat.mul_zero r).symm

private def dgBHi1 : QHom qVecRat3 qVecRat2 where
  toFun := fun x => (x.2.1 + x.2.2, x.2.1 + x.2.2)
  map_add := fun a b => Prod.ext (rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2)
    (rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2)
  map_smul := fun r a => Prod.ext (Rat.mul_add r a.2.1 a.2.2).symm (Rat.mul_add r a.2.1 a.2.2).symm

private def dgB'Alg1 : QHom qVecRat3 qVecRat2 where
  toFun := fun x => ((3 : Rat)⁻¹ * x.1, (3 : Rat)⁻¹ * x.1)
  map_add := fun a b => Prod.ext (Rat.mul_add (3 : Rat)⁻¹ a.1 b.1)
    (Rat.mul_add (3 : Rat)⁻¹ a.1 b.1)
  map_smul := fun r a => Prod.ext (rat_mul_left_comm (3 : Rat)⁻¹ r a.1)
    (rat_mul_left_comm (3 : Rat)⁻¹ r a.1)

private def dgB1 : QHom qVecRat3 qVecRat2 where
  toFun := fun x => (x.1 + (x.2.1 + x.2.2), x.2.1 + x.2.2)
  map_add := fun a b => Prod.ext
    (by dsimp only; rw [rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2,
      rat_add_add_swap a.1 (a.2.1 + a.2.2) b.1 (b.2.1 + b.2.2)])
    (rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2)
  map_smul := fun r a => Prod.ext
    (by dsimp only; rw [← Rat.mul_add r a.2.1 a.2.2, ← Rat.mul_add r a.1 (a.2.1 + a.2.2)])
    (Rat.mul_add r a.2.1 a.2.2).symm

private def dgB'1 : QHom qVecRat3 qVecRat2 where
  toFun := fun x => ((3 : Rat)⁻¹ * x.1 + (x.2.1 + x.2.2), (3 : Rat)⁻¹ * x.1 + (x.2.1 + x.2.2))
  map_add := fun a b => Prod.ext
    (by dsimp only; rw [Rat.mul_add (3 : Rat)⁻¹ a.1 b.1, rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2,
      rat_add_add_swap ((3 : Rat)⁻¹ * a.1) (a.2.1 + a.2.2) ((3 : Rat)⁻¹ * b.1) (b.2.1 + b.2.2)])
    (by dsimp only; rw [Rat.mul_add (3 : Rat)⁻¹ a.1 b.1, rat_add_add_swap a.2.1 a.2.2 b.2.1 b.2.2,
      rat_add_add_swap ((3 : Rat)⁻¹ * a.1) (a.2.1 + a.2.2) ((3 : Rat)⁻¹ * b.1) (b.2.1 + b.2.2)])
  map_smul := fun r a => Prod.ext
    (by dsimp only; rw [rat_mul_left_comm (3 : Rat)⁻¹ r a.1, ← Rat.mul_add r a.2.1 a.2.2,
      ← Rat.mul_add r ((3 : Rat)⁻¹ * a.1) (a.2.1 + a.2.2)])
    (by dsimp only; rw [rat_mul_left_comm (3 : Rat)⁻¹ r a.1, ← Rat.mul_add r a.2.1 a.2.2,
      ← Rat.mul_add r ((3 : Rat)⁻¹ * a.1) (a.2.1 + a.2.2)])

private def dgWitnessData : GenCyclicData where
  C := dgC
  b := fun n => match n with
    | 0 => qZeroHom qVecRat2 qVecRat
    | 1 => dgB1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  b' := fun n => match n with
    | 0 => dgB'0
    | 1 => dgB'1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  t := fun n => match n with
    | 0 => qIdHom qVecRat
    | 1 => dgT1
    | 2 => dgT2
    | _ + 3 => qIdHom qVecUnit
  norm := fun n => match n with
    | 0 => qIdHom qVecRat
    | 1 => dgN1
    | 2 => dgN2
    | _ + 3 => qIdHom qVecUnit
  lam := fun n => match n with
    | 0 => qIdHom qVecRat
    | 1 => qScaleHom qVecRat2 2
    | 2 => dgLam2
    | _ + 3 => qIdHom qVecUnit
  lamInv := fun n => match n with
    | 0 => qIdHom qVecRat
    | 1 => qScaleHom qVecRat2 (2 : Rat)⁻¹
    | 2 => dgLamInv2
    | _ + 3 => qIdHom qVecUnit
  sigma := fun n => match n with
    | 0 => qZeroHom qVecRat qVecRat
    | 1 => dgSigma1
    | 2 => dgSigma2
    | _ + 3 => qZeroHom qVecUnit qVecUnit
  b_sq := fun n x => by
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero =>
        dsimp only [dgB1, qZeroHom, dgC]
        exact Prod.ext (by rw [Rat.add_zero, Rat.add_zero]) (Rat.add_zero 0)
      | succ _ => rfl
  b'_sq := fun n x => by
    cases n with
    | zero =>
      dsimp only [dgB'0, dgB'1, dgC]
      rw [Rat.add_comm, Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        dsimp only [dgB'1, qZeroHom, dgC]
        have h0 : (3 : Rat)⁻¹ * 0 + (0 + 0) = 0 := by rw [Rat.mul_zero, Rat.add_zero, Rat.add_zero]
        exact Prod.ext h0 h0
      | succ _ => rfl
  one_sub_t_b' := fun n x => by
    cases n with
    | zero =>
      dsimp only [qSub, dgC, qIdHom, qZeroHom, dgB'0]
      rw [Rat.add_comm, Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨c, ⟨a, b⟩⟩
        dsimp only [qSub, dgC, dgB'1, dgB1, dgT1, dgT2]
        have hc0 : c + -c = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
        have hab : (a + -b) + (b + -a) = 0 := by
          rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b, Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_comm, Rat.neg_add_cancel]
        have hdiag : ((3 : Rat)⁻¹ * c + (a + b)) + -((3 : Rat)⁻¹ * c + (a + b)) = 0 := by
          rw [Rat.add_comm, Rat.neg_add_cancel]
        exact Prod.ext (by rw [hdiag, hc0, hab, Rat.zero_add]) (by rw [hdiag, hab])
      | succ n'' =>
        cases n'' with
        | zero =>
          dsimp only [qSub, dgC, qZeroHom, dgT2]
          have h0 : (0 : Rat) + -0 = 0 := by rw [Rat.zero_add, Rat.neg_zero]
          exact Prod.ext h0 (Prod.ext h0 h0)
        | succ _ => rfl
  b'_norm := fun n x => by
    cases n with
    | zero =>
      rcases x with ⟨u, v⟩
      dsimp only [dgC, dgB'0, dgN1, qZeroHom, qIdHom]
      rw [Rat.add_comm, Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨c, ⟨a, b⟩⟩
        dsimp only [dgC, dgB'1, dgB1, dgN1, dgN2]
        have h1 : (3 : Rat)⁻¹ * (3 * c) + ((a + b) + (a + b)) = (c + (a + b)) + (a + b) := by
          rw [rat_third_three, ← Rat.add_assoc]
        exact Prod.ext h1 h1
      | succ n'' =>
        cases n'' with
        | zero =>
          dsimp only [dgC, qZeroHom, dgN2]
          exact Prod.ext (Rat.mul_zero 3).symm (Prod.ext (Rat.add_zero 0).symm (Rat.add_zero 0).symm)
        | succ _ => rfl
  one_sub_t_norm := fun n x => by
    cases n with
    | zero =>
      dsimp only [qSub, dgC, qIdHom]
      rw [Rat.add_comm, Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [qSub, dgC, dgT1, dgN1]
        have h : (u + v) + -(u + v) = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
        exact Prod.ext h h
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [qSub, dgC, dgT2, dgN2]
          have h1 : 3 * c + -(3 * c) = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
          have h2 : (a + b) + -(a + b) = 0 := by rw [Rat.add_comm, Rat.neg_add_cancel]
          exact Prod.ext h1 (Prod.ext h2 h2)
        | succ _ => rfl
  norm_one_sub_t := fun n x => by
    cases n with
    | zero =>
      dsimp only [qSub, dgC, qIdHom]
      rw [Rat.add_comm, Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [qSub, dgC, dgT1, dgN1]
        have h : (u + -v) + (v + -u) = 0 := by
          rw [Rat.add_assoc u (-v), ← Rat.add_assoc (-v) v, Rat.neg_add_cancel, Rat.zero_add,
            Rat.add_comm, Rat.neg_add_cancel]
        exact Prod.ext h h
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [qSub, dgC, dgT2, dgN2]
          have h1 : 3 * (c + -c) = 0 := by rw [Rat.add_comm c (-c), Rat.neg_add_cancel, Rat.mul_zero]
          have h2 : (a + -b) + (b + -a) = 0 := by
            rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) b, Rat.neg_add_cancel, Rat.zero_add,
              Rat.add_comm, Rat.neg_add_cancel]
          exact Prod.ext h1 (Prod.ext h2 h2)
        | succ _ => rfl
  lam_lamInv := fun n x => by
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [dgC, qScaleHom]
        exact Prod.ext (rat_two_half u) (rat_two_half v)
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [dgC, dgLam2, dgLamInv2]
          exact Prod.ext (rat_three_third c) (Prod.ext (rat_two_half a) (rat_two_half b))
        | succ _ => rfl
  lamInv_lam := fun n x => by
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [dgC, qScaleHom]
        exact Prod.ext (rat_half_two u) (rat_half_two v)
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [dgC, dgLam2, dgLamInv2]
          exact Prod.ext (rat_third_three c) (Prod.ext (rat_half_two a) (rat_half_two b))
        | succ _ => rfl
  norm_lamInv_comm := fun n x => by
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [dgC, qScaleHom, dgN1]
        exact Prod.ext (Rat.mul_add (2 : Rat)⁻¹ u v).symm (Rat.mul_add (2 : Rat)⁻¹ u v).symm
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [dgC, dgN2, dgLamInv2]
          have h1 : 3 * ((3 : Rat)⁻¹ * c) = (3 : Rat)⁻¹ * (3 * c) := by
            rw [rat_three_third, rat_third_three]
          exact Prod.ext h1
            (Prod.ext (Rat.mul_add (2 : Rat)⁻¹ a b).symm (Rat.mul_add (2 : Rat)⁻¹ a b).symm)
        | succ _ => rfl
  one_sub_t_sigmaTilde := fun n x => by
    cases n with
    | zero =>
      dsimp only [qSub, dgC, qIdHom, qZeroHom]
      rw [Rat.zero_add, Rat.neg_zero, Rat.add_comm x (-x), Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [qSub, dgC, dgT1, dgN1, dgSigma1, qScaleHom]
        exact Prod.ext (rat_half_cancel u v) (by rw [Rat.add_comm u v]; exact rat_half_cancel v u)
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [qSub, dgC, dgT2, dgN2, dgSigma2, dgLamInv2]
          have hc : (3 : Rat)⁻¹ * 0 + -((3 : Rat)⁻¹ * 0) = c + -((3 : Rat)⁻¹ * (3 * c)) := by
            rw [rat_third_three, Rat.mul_zero, Rat.zero_add, Rat.neg_zero,
              Rat.add_comm c (-c), Rat.neg_add_cancel]
          exact Prod.ext hc
            (Prod.ext (rat_half_cancel a b) (by rw [Rat.add_comm a b]; exact rat_half_cancel b a))
        | succ _ => rfl
  sigmaTilde_one_sub_t := fun n x => by
    cases n with
    | zero =>
      dsimp only [qSub, dgC, qIdHom, qZeroHom]
      rw [Rat.add_comm x (-x), Rat.neg_add_cancel]
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨u, v⟩
        dsimp only [qSub, dgC, dgT1, dgN1, dgSigma1, qScaleHom]
        exact Prod.ext (rat_half_cancel2 u v) (by rw [Rat.add_comm u v]; exact rat_half_cancel2 v u)
      | succ n'' =>
        cases n'' with
        | zero =>
          rcases x with ⟨c, ⟨a, b⟩⟩
          dsimp only [qSub, dgC, dgT2, dgN2, dgSigma2, dgLamInv2]
          have hc : (3 : Rat)⁻¹ * 0 = c + -((3 : Rat)⁻¹ * (3 * c)) := by
            rw [rat_third_three, Rat.mul_zero, Rat.add_comm c (-c), Rat.neg_add_cancel]
          exact Prod.ext hc
            (Prod.ext (rat_half_cancel2 a b) (by rw [Rat.add_comm a b]; exact rat_half_cancel2 b a))
        | succ _ => rfl

private def dgWitnessSplitting : DifferentialSplitting dgWitnessData where
  bAlg := fun n => match n with
    | 0 => qZeroHom qVecRat2 qVecRat
    | 1 => dgBAlg1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  bHi := fun n => match n with
    | 0 => qZeroHom qVecRat2 qVecRat
    | 1 => dgBHi1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  b'Alg := fun n => match n with
    | 0 => dgB'0
    | 1 => dgB'Alg1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  b'Hi := fun n => match n with
    | 0 => qZeroHom qVecRat2 qVecRat
    | 1 => dgBHi1
    | k + 2 => qZeroHom (dgC (k + 3)) (dgC (k + 2))
  b_eq := fun n x => by
    cases n with
    | zero =>
      dsimp only [dgWitnessData, dgC, qZeroHom]
      exact (Rat.add_zero 0).symm
    | succ n' =>
      cases n' with
      | zero =>
        rcases x with ⟨c, ⟨a, b⟩⟩
        dsimp only [dgWitnessData, dgC, dgB1, dgBAlg1, dgBHi1]
        exact Prod.ext rfl (Rat.zero_add _).symm
      | succ n'' =>
        cases n'' with
        | zero =>
          dsimp only [dgWitnessData, dgC, qZeroHom]
          exact Prod.ext (Rat.add_zero 0).symm (Prod.ext (Rat.add_zero 0).symm (Rat.add_zero 0).symm)
        | succ _ => rfl
  b'_eq := fun n x => by
    cases n with
    | zero =>
      dsimp only [dgWitnessData, dgC, dgB'0, qZeroHom]
      exact (Rat.add_zero _).symm
    | succ n' =>
      cases n' with
      | zero => rfl
      | succ n'' =>
        cases n'' with
        | zero =>
          dsimp only [dgWitnessData, dgC, qZeroHom]
          exact Prod.ext (Rat.add_zero 0).symm (Prod.ext (Rat.add_zero 0).symm (Rat.add_zero 0).symm)
        | succ _ => rfl

private def dgWitnessXi : TotCC dgWitnessData 2 :=
  fun p q _ =>
    match p, q with
    | 0, 2 => ((2 : Rat), ((-1 : Rat), (0 : Rat)))
    | 1, 1 => ((-1 : Rat), (0 : Rat))
    | 2, 0 => (-1 : Rat)
    | _, q' => (dgWitnessData.C q').zero

private theorem dgWitnessXi_0_2 (h : 0 + 2 = 2) :
    dgWitnessXi 0 2 h = ((2 : Rat), ((-1 : Rat), (0 : Rat))) := rfl

private theorem dgWitnessXi_2_0 (h : 2 + 0 = 2) :
    dgWitnessXi 2 0 h = (-1 : Rat) := rfl

private theorem dg_witness_part5 :
    ∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl) := by
  refine ⟨dgWitnessData, dgWitnessSplitting, dgWitnessXi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨((0 : Rat), ((1 : Rat), (0 : Rat))), ?_⟩
    intro h
    have h1 : (1 : Rat) + 0 = 0 := congrArg Prod.fst h
    rw [Rat.add_zero] at h1
    exact rat_one_ne_zero h1
  · funext p q h
    cases p with
    | zero =>
      cases q with
      | zero => exact False.elim (Nat.zero_ne_one h)
      | succ q' =>
        cases q' with
        | zero =>
          dsimp only [deltaCC, totCCZero, dgWitnessXi, dgWitnessData, dgC, dgB1, oneSubT, qSub, dgT1]
          have h1 : (2 : Rat) + (-1 + 0) + (-1 + -0) = 0 := by
            rw [Rat.add_zero, Rat.neg_zero, Rat.add_zero, ← rat_one_add_one,
              Rat.add_assoc 1 1 (-1), Rat.add_comm 1 (-1), Rat.neg_add_cancel, Rat.add_zero,
              Rat.add_comm 1 (-1), Rat.neg_add_cancel]
          have h2 : (-1 : Rat) + 0 + (0 + -(-1)) = 0 := by
            rw [Rat.add_zero, Rat.zero_add, Rat.neg_neg, Rat.neg_add_cancel]
          exact Prod.ext h1 h2
        | succ q'' =>
          exact False.elim (Nat.noConfusion (Nat.succ.inj h))
    | succ p' =>
      cases p' with
      | zero =>
        cases q with
        | zero =>
          change -((-1 : Rat) + -(0 : Rat)) + (-1 : Rat) = (0 : Rat)
          rw [Rat.neg_zero, Rat.add_zero, Rat.neg_neg, Rat.add_comm 1 (-1), Rat.neg_add_cancel]
        | succ q' =>
          rw [Nat.succ_add] at h
          exact False.elim (Nat.noConfusion (Nat.succ.inj h))
      | succ p'' =>
        rw [Nat.succ_add, Nat.succ_add] at h
        exact False.elim (Nat.noConfusion (Nat.succ.inj h))
  · rintro ⟨_, v, huv⟩
    let vr : Rat := v
    change (-1 : Rat) = (0 : Rat) + (vr + -vr) at huv
    rw [Rat.zero_add, Rat.add_comm vr (-vr), Rat.neg_add_cancel] at huv
    exact rat_neg_one_ne_zero huv
  · dsimp only [explicitS, sigmaTilde, shiftCC]
    rw [dgWitnessXi_0_2, dgWitnessXi_2_0]
    dsimp only [dgWitnessData, dgC, dgB1, dgSigma1, qScaleHom, dgB'0, qIdHom]
    have h2m1 : (2 : Rat) + (-1 + 0) = 1 := by
      rw [Rat.add_zero, ← rat_one_add_one, Rat.add_assoc, Rat.add_comm 1 (-1),
        Rat.neg_add_cancel, Rat.add_zero]
    rw [h2m1, Rat.add_zero, Rat.neg_neg, Rat.mul_one, Rat.mul_neg, Rat.mul_one,
      Rat.neg_neg, rat_half_add_half]
  · intro w hw
    rcases w with ⟨u, v⟩
    rw [dgWitnessXi_0_2] at hw
    dsimp only [dgWitnessSplitting, dgWitnessData, dgBAlg1, oneSubT, qSub, dgT1, dgC] at hw
    have h1 : (2 : Rat) = u + -v := congrArg Prod.fst hw
    have h2 : (0 : Rat) = v + -u := congrArg Prod.snd hw
    have hsum : (2 : Rat) + 0 = (u + -v) + (v + -u) := by rw [h1, h2]
    have hzero : (u + -v) + (v + -u) = 0 := by
      rw [Rat.add_assoc u (-v), ← Rat.add_assoc (-v) v, Rat.neg_add_cancel, Rat.zero_add,
        Rat.add_comm, Rat.neg_add_cancel]
    rw [hzero, Rat.add_zero] at hsum
    exact rat_two_ne_zero hsum
  · rintro ⟨_, v, huv⟩
    let vr : Rat := v
    change -((-((-1 : Rat) + (0 : Rat))) + -(-((2 : Rat) + ((-1 : Rat) + (0 : Rat))))) + -(-1 : Rat) =
      (0 : Rat) + (vr + -vr) at huv
    rw [Rat.zero_add, Rat.add_comm vr (-vr), Rat.neg_add_cancel] at huv
    have h2m1 : (2 : Rat) + (-1 + 0) = 1 := by
      rw [Rat.add_zero, ← rat_one_add_one, Rat.add_assoc, Rat.add_comm 1 (-1),
        Rat.neg_add_cancel, Rat.add_zero]
    rw [h2m1, Rat.add_zero, Rat.neg_neg,
      Rat.neg_add, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at huv
    exact rat_neg_one_ne_zero huv

end Part5_DgWitness

end OMA.S_mo_303779

open OMA.S_mo_303779 in
theorem OMA.solution : type_of% @OMA.S_mo_303779.main :=
  ⟨fun D n =>
    ⟨deltaCC_add D n, deltaCC_smul D n, deltaCC_sq D n,
      shiftCC_add D n, shiftCC_smul D n, shiftCC_deltaCC D n⟩,
   fun D n =>
    ⟨explicitS_add D n, explicitS_smul D n,
      explicitS_preserves_cycle D n, explicitS_preserves_boundary D n⟩,
   fun D n xi hxi => bicomplex_cycle_agreement D n xi hxi,
   fun D n hlam x => loday_associative_specialization D n hlam x,
   fun D sp n x => explicitS_dg_splitting D sp n x,
   dg_witness_part5⟩

