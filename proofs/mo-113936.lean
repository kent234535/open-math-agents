import OMAStatements.S_mo_113936

namespace OMA.S_mo_113936

private lemma add_zero_r {R : Type} (ring : RingData R) (a : R) : ring.add a ring.zero = a := by
  rw [ring.add_comm, ring.zero_add]

private lemma neg_add_r {R : Type} (ring : RingData R) (a : R) : ring.add (ring.neg a) a = ring.zero := by
  rw [ring.add_comm, ring.add_neg]

private lemma add_left_cancel_r {R : Type} (ring : RingData R) {a b c : R}
    (h : ring.add a b = ring.add a c) : b = c := by
  calc b = ring.add ring.zero b := (ring.zero_add b).symm
    _ = ring.add (ring.add (ring.neg a) a) b := by rw [neg_add_r]
    _ = ring.add (ring.neg a) (ring.add a b) := ring.add_assoc _ _ _
    _ = ring.add (ring.neg a) (ring.add a c) := by rw [h]
    _ = ring.add (ring.add (ring.neg a) a) c := (ring.add_assoc _ _ _).symm
    _ = ring.add ring.zero c := by rw [neg_add_r]
    _ = c := ring.zero_add c

private lemma sub_eq_zero_imp {R : Type} (ring : RingData R) {a b : R}
    (h : ring.add a (ring.neg b) = ring.zero) : a = b := by
  calc a = ring.add a ring.zero := (add_zero_r ring a).symm
    _ = ring.add a (ring.add (ring.neg b) b) := by rw [neg_add_r]
    _ = ring.add (ring.add a (ring.neg b)) b := (ring.add_assoc _ _ _).symm
    _ = ring.add ring.zero b := by rw [h]
    _ = b := ring.zero_add b

private lemma telescope_sub {R : Type} (ring : RingData R) (a b c : R) :
    ring.add (ring.add a (ring.neg b)) (ring.add b (ring.neg c)) = ring.add a (ring.neg c) := by
  rw [ring.add_assoc, ← ring.add_assoc (ring.neg b) b (ring.neg c), neg_add_r, ring.zero_add]

private lemma zero_mul_r {R : Type} (ring : RingData R) (a : R) : ring.mul ring.zero a = ring.zero := by
  apply add_left_cancel_r ring (a := ring.mul ring.zero a)
  rw [← ring.right_distrib, ring.zero_add, add_zero_r]

private lemma tower_diff_le {R : Type} (ring : RingData R) (F : IdealFiltration ring)
    (t : AdicTower ring F) (n : Nat) :
    ∀ k : Nat, F.mem n (ring.add (t.seq (n + k)) (ring.neg (t.seq n)))
  | 0 => by
    rw [Nat.add_zero, ring.add_neg]
    exact F.mem_zero n
  | k + 1 => by
    have hstep : F.mem n (ring.add (t.seq (n + k + 1)) (ring.neg (t.seq (n + k)))) :=
      F.antitone n (n + k) _ (Nat.le_add_right n k) (t.compat (n + k))
    have hih := tower_diff_le ring F t n k
    have htel := telescope_sub ring (t.seq (n + k + 1)) (t.seq (n + k)) (t.seq n)
    rw [← Nat.add_assoc, ← htel]
    exact F.mem_add n _ _ hstep hih

private lemma tower_diff_of_le {R : Type} (ring : RingData R) (F : IdealFiltration ring)
    (t : AdicTower ring F) {n m : Nat} (hnm : n ≤ m) :
    F.mem n (ring.add (t.seq m) (ring.neg (t.seq n))) := by
  rcases Nat.exists_eq_add_of_le hnm with ⟨k, rfl⟩
  exact tower_diff_le ring F t n k

private lemma part1_cofinal {R : Type} (ring : RingData R) (F G : IdealFiltration ring) (N : Nat)
    (hN : 1 ≤ N)
    (hFG : ∀ n x, F.mem n x → G.mem n x)
    (hGF : ∀ n x, G.mem (N * n) x → F.mem n x) :
    ∃ (Φ : AdicTower ring F → AdicTower ring G) (Ψ : AdicTower ring G → AdicTower ring F),
      (∀ t, TowerEq ring F (Ψ (Φ t)) t) ∧ (∀ u, TowerEq ring G (Φ (Ψ u)) u) := by
  let Φ : AdicTower ring F → AdicTower ring G := fun t =>
    { seq := t.seq
      compat := fun n => hFG n _ (t.compat n) }
  let Ψ : AdicTower ring G → AdicTower ring F := fun u =>
    { seq := fun n => u.seq (N * n)
      compat := fun n => by
        apply hGF n
        have hle : N * n ≤ N * (n + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.le_add_right _ _
        exact tower_diff_of_le ring G u hle }
  refine ⟨Φ, Ψ, ?_, ?_⟩
  · intro t n
    have hle : n ≤ N * n := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ ≤ N * n := Nat.mul_le_mul_right n hN
    exact tower_diff_of_le ring F t hle
  · intro u n
    have hle : n ≤ N * n := by
      calc n = 1 * n := (Nat.one_mul n).symm
        _ ≤ N * n := Nat.mul_le_mul_right n hN
    exact tower_diff_of_le ring G u hle

private lemma part1_zero_const {R : Type} (ring : RingData R)
    (t : AdicTower ring (zeroFiltration ring)) : ∀ n : Nat, t.seq n = t.seq 0
  | 0 => rfl
  | k + 1 => by
    have hstep : t.seq (k + 1) = t.seq k := sub_eq_zero_imp ring (t.compat k)
    rw [hstep, part1_zero_const ring t k]

private lemma fpsSum_tail_zero {K : Type} (R : RingData K) (f : Nat → K) (k : Nat)
    (hz : ∀ j, k < j → f j = R.zero) : ∀ m, k ≤ m → fpsSum R m f = fpsSum R k f := by
  intro m hkm
  rcases Nat.exists_eq_add_of_le hkm with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    change R.add (fpsSum R (k + d) f) (f (k + d + 1)) = fpsSum R k f
    rw [ih (Nat.le_add_right k d), hz (k + d + 1) (Nat.lt_succ_of_le (Nat.le_add_right k d)), add_zero_r]

private lemma part2_mulX {K : Type} (R : RingData K) (f : FPS K) :
    fpsMul R (fpsX R) f = fpsShift R f := by
  funext n
  cases n with
  | zero =>
    unfold fpsMul fpsSum fpsX fpsShift
    exact zero_mul_r R (f 0)
  | succ k =>
    unfold fpsMul fpsShift
    have htail : fpsSum R (k + 1) (fun i => R.mul (fpsX R i) (f (k + 1 - i))) =
        fpsSum R 1 (fun i => R.mul (fpsX R i) (f (k + 1 - i))) := by
      apply fpsSum_tail_zero R _ 1
      · intro j hj
        cases j with
        | zero => cases hj
        | succ j1 =>
          cases j1 with
          | zero => cases hj with | step h => cases h
          | succ j2 =>
            unfold fpsX
            exact zero_mul_r R _
      · exact Nat.succ_le_succ (Nat.zero_le k)
    rw [htail]
    change R.add (R.mul R.zero (f (k + 1 - 0))) (R.mul R.one (f (k + 1 - 1))) = f k
    rw [zero_mul_r, R.zero_add, R.one_mul, Nat.add_sub_cancel]

private lemma part2_mulX_inj {K : Type} (R : RingData K) (f g : FPS K)
    (h : fpsMul R (fpsX R) f = fpsMul R (fpsX R) g) : f = g := by
  rw [part2_mulX, part2_mulX] at h
  funext k
  exact congrFun h (k + 1)

private lemma part2_exact0 {K : Type} (R : RingData K) (f : FPS K) :
    fpsEval0 f = R.zero ↔ ∃ g : FPS K, fpsMul R (fpsX R) g = f := by
  constructor
  · intro hf0
    let g : FPS K := fun k => f (k + 1)
    refine ⟨g, ?_⟩
    rw [part2_mulX]
    funext n
    cases n with
    | zero => exact hf0.symm
    | succ k => rfl
  · rintro ⟨g, rfl⟩
    rw [part2_mulX]
    rfl

private lemma part2_eval0_surj {K : Type} (R : RingData K) (c : K) :
    ∃ f : FPS K, fpsEval0 f = c :=
  ⟨fun n => match n with | 0 => c | _ + 1 => R.zero, rfl⟩

private lemma part3_ker_mulX (a : F2Dual) :
    f2DualMul f2DualX a = f2DualZero ↔ ∃ b : F2Dual, f2DualMul f2DualX b = a := by
  rcases a with ⟨a0, a1⟩
  constructor
  · intro h
    cases a0 with
    | false => exact ⟨⟨a1, false⟩, by cases a1 <;> rfl⟩
    | true => cases h
  · rintro ⟨⟨b0, b1⟩, hb⟩
    cases b0 <;> cases b1 <;> cases hb <;> rfl

private lemma part3_ker_eps (a : F2Dual) :
    f2DualEps a = false ↔ ∃ b : F2Dual, f2DualMul f2DualX b = a := by
  rcases a with ⟨a0, a1⟩
  constructor
  · intro h
    cases a0 with
    | false => exact ⟨⟨a1, false⟩, by cases a1 <;> rfl⟩
    | true => cases h
  · rintro ⟨⟨b0, b1⟩, hb⟩
    cases b0 <;> cases b1 <;> cases hb <;> rfl

private lemma part3_not_proj (m : Nat) (s : Bool → (Fin m → F2Dual))
    (r : (Fin m → F2Dual) → Bool)
    (hs : ∀ a c i, f2DualMul a (s c i) = s (f2DualEps a && c) i)
    (hr : ∀ a v, r (fun i => f2DualMul a (v i)) = (f2DualEps a && r v)) :
    r (s true) ≠ true := by
  have hs0 : ∀ i, s false i = f2DualZero := by
    intro i
    have h := hs f2DualZero true i
    exact h.symm
  have hfactor : s true = fun i => f2DualMul f2DualX ⟨(s true i).c1, false⟩ := by
    funext i
    have hx : f2DualMul f2DualX (s true i) = s false i := hs f2DualX true i
    rw [hs0 i] at hx
    rcases hsi : s true i with ⟨c0, c1⟩
    rw [hsi] at hx
    cases c0 with
    | false => cases c1 <;> rfl
    | true => cases hx
  rw [hfactor, hr f2DualX]
  intro h
  cases h

end OMA.S_mo_113936

theorem OMA.solution : type_of% @OMA.S_mo_113936.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun ring F G N hN hFG hGF => OMA.S_mo_113936.part1_cofinal ring F G N hN hFG hGF,
      fun ring t n => OMA.S_mo_113936.part1_zero_const ring t n⟩
  · intro K R
    exact ⟨OMA.S_mo_113936.part2_mulX R, OMA.S_mo_113936.part2_mulX_inj R,
      OMA.S_mo_113936.part2_exact0 R, OMA.S_mo_113936.part2_eval0_surj R⟩
  · refine ⟨rfl, OMA.S_mo_113936.part3_ker_mulX, OMA.S_mo_113936.part3_ker_eps,
      fun c => ⟨⟨c, false⟩, rfl⟩, fun _ => rfl, OMA.S_mo_113936.part3_not_proj⟩
