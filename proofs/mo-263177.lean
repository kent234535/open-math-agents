import OMAStatements.S_mo_263177

/-!
# Proof of MathOverflow 263177: Geometrical Meaning of the Atiyah-Bredon Exact Sequence

Purely constructive proof (zero `Classical.choice`) of all three parts of `OMA.S_mo_263177.main`:
1. General Atiyah-Bredon complex and higher-step codimension-torsion meaning.
2. Unconditional equivalence between Atiyah-Bredon exactness up to step `k` and step-by-step
   injectivity of `γ j (q + j)` for all `j ≤ k + 1` and all `q`.
3. Concrete `T = (ℂ*)^2` realization on `X = P^1 × P^1` over `R = K[t_1, t_2] = (K[t_2])[t_1]`.
-/

namespace OMA.P_mo_263177

open OMA.S_mo_263177

/-! ## General Ring and Module Lemmas -/

section BasicAlg

private theorem ring_add_zero (R : CommRingObj) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_left_cancel (R : CommRingObj) {c a b : R.carrier}
    (h : R.add c a = R.add c b) : a = b := by
  have h1 := congrArg (R.add (R.neg c)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_add_right_neg (R : CommRingObj) (a : R.carrier) :
    R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_right_distrib (R : CommRingObj) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CommRingObj) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero R]
  exact ring_add_left_cancel R h

private theorem ring_zero_mul (R : CommRingObj) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero R]

private theorem ring_neg_add (R : CommRingObj) (a b : R.carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_add_left_cancel R (c := R.add a b)
  rw [ring_add_right_neg R, R.add_assoc a b, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
    R.add_assoc (R.neg a) b, ring_add_right_neg R, ring_add_zero R, ring_add_right_neg R]

private theorem ring_neg_neg (R : CommRingObj) (a : R.carrier) : R.neg (R.neg a) = a := by
  apply ring_add_left_cancel R (c := R.neg a)
  rw [ring_add_right_neg R, R.add_left_neg]

private theorem ring_mul_neg (R : CommRingObj) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_left_cancel R (c := R.mul a b)
  rw [← R.left_distrib, ring_add_right_neg R, ring_mul_zero R, ring_add_right_neg R]

private theorem mod_add_zero {R : CommRingObj} (M : ModObj R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_left_cancel {R : CommRingObj} (M : ModObj R) {c x y : M.carrier}
    (h : M.add c x = M.add c y) : x = y := by
  have h1 := congrArg (M.add (M.neg c)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem modHom_map_zero {R : CommRingObj} {M N : ModObj R} (f : ModHom M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero N]
  exact mod_add_left_cancel N h

private theorem modHom_map_neg {R : CommRingObj} {M N : ModObj R} (f : ModHom M N)
    (x : M.carrier) : f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_add_left_cancel N (c := f.toFun x)
  rw [← f.map_add, M.add_comm, M.add_left_neg, modHom_map_zero f, N.add_comm, N.add_left_neg]

private theorem isInj_iff_ker_zero {R : CommRingObj} {M N : ModObj R} (f : ModHom M N) :
    IsInj f ↔ (∀ x, f.toFun x = N.zero → x = M.zero) := by
  constructor
  · intro hinj x hx
    exact hinj x M.zero (hx.trans (modHom_map_zero f).symm)
  · intro hker x y hxy
    have hd : f.toFun (M.add (M.neg y) x) = N.zero := by
      rw [f.map_add, modHom_map_neg f, hxy, N.add_left_neg]
    have h0 := hker _ hd
    have h1 := congrArg (M.add y) h0
    rw [← M.add_assoc, M.add_comm y (M.neg y), M.add_left_neg, M.zero_add, mod_add_zero M] at h1
    exact h1

end BasicAlg

/-! ## Parts 1 & 2: General Atiyah-Bredon Complex, Codimension-Torsion Meaning, and Exactness -/

section GeneralAB

private theorem inj_gamma_iff_beta_zero {R : CommRingObj} (F : OrbitFiltration R) (i q : Nat) :
    IsInj (F.γ i q) ↔ (∀ z, (F.β i q).toFun z = (F.H_pair i q).zero) := by
  rw [isInj_iff_ker_zero]
  constructor
  · intro hker z
    exact hker ((F.β i q).toFun z) ((F.exact_pair i q).1 z)
  · intro hβ x hx
    rcases (F.exact_pair i q).2 x hx with ⟨z, hz⟩
    rw [← hz, hβ z]

private theorem surj_delta_of_beta_zero {R : CommRingObj} (F : OrbitFiltration R) (i q : Nat)
    (hβ : ∀ z, (F.β i (q + 1)).toFun z = (F.H_pair i (q + 1)).zero) :
    IsSurj (F.δ i q) := fun u => (F.exact_conn i q).2 u (hβ u)

private theorem part2_equiv (R : CommRingObj) (F : OrbitFiltration R) (k : Nat) :
    (∀ j q, j ≤ k + 1 → IsInj (F.γ j (q + j))) ↔
    (∀ q, IsInj (F.γ 0 q) ∧
          IsExact (F.γ 0 q) (abDiff F 0 q) ∧
          (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1)))) := by
  constructor
  · intro hinj q
    refine ⟨hinj 0 q (Nat.zero_le _), ?_, ?_⟩
    · constructor
      · intro x
        change (F.γ 1 (q + 1)).toFun ((F.δ 0 q).toFun ((F.γ 0 q).toFun x)) = (F.H_rel 1 (q + 1)).zero
        rw [(F.exact_rel 0 q).1 x, modHom_map_zero (F.γ 1 (q + 1))]
      · intro y hy
        have hker1 := (isInj_iff_ker_zero (F.γ 1 (q + 1))).mp (hinj 1 q (Nat.succ_le_succ (Nat.zero_le k)))
        exact (F.exact_rel 0 q).2 y (hker1 _ hy)
    · intro i hi
      constructor
      · intro x
        change (F.γ (i + 2) (q + i + 2)).toFun
          ((F.δ (i + 1) (q + i + 1)).toFun ((F.γ (i + 1) (q + i + 1)).toFun ((F.δ i (q + i)).toFun x))) =
          (F.H_rel (i + 2) (q + i + 2)).zero
        rw [(F.exact_rel (i + 1) (q + i + 1)).1, modHom_map_zero (F.γ (i + 2) (q + i + 2))]
      · intro y hy
        have hi2 : i + 2 ≤ k + 1 := Nat.succ_le_succ (Nat.succ_le_of_lt hi)
        have hker2 := (isInj_iff_ker_zero (F.γ (i + 2) (q + (i + 2)))).mp (hinj (i + 2) q hi2)
        have hδy : (F.δ (i + 1) (q + i + 1)).toFun y = (F.H_pair (i + 2) (q + i + 2)).zero :=
          hker2 _ hy
        rcases (F.exact_rel (i + 1) (q + i + 1)).2 y hδy with ⟨u, hu⟩
        have hi0 : i ≤ k + 1 := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_succ k)
        have hβi : ∀ z, (F.β i (q + 1 + i)).toFun z = (F.H_pair i (q + 1 + i)).zero :=
          (inj_gamma_iff_beta_zero F i (q + 1 + i)).mp (hinj i (q + 1) hi0)
        have hβi' : ∀ z, (F.β i (q + i + 1)).toFun z = (F.H_pair i (q + i + 1)).zero := by
          have heq : q + 1 + i = q + i + 1 := by
            rw [Nat.add_assoc, Nat.add_comm 1 i, ← Nat.add_assoc]
          rw [← heq]
          exact hβi
        rcases surj_delta_of_beta_zero F i (q + i) hβi' u with ⟨x, hx⟩
        exact ⟨x, by change (F.γ (i + 1) (q + i + 1)).toFun ((F.δ i (q + i)).toFun x) = y; rw [hx, hu]⟩
  · intro hex
    have hstep : ∀ j, j ≤ k + 1 → ∀ q, IsInj (F.γ j (q + j)) := by
      intro j
      induction j with
      | zero =>
        intro _ q
        exact (hex q).1
      | succ m ih =>
        intro hm q
        rw [isInj_iff_ker_zero]
        intro u hu
        have hm0 : m ≤ k + 1 := Nat.le_trans (Nat.le_succ m) hm
        have hβm : ∀ z, (F.β m (q + 1 + m)).toFun z = (F.H_pair m (q + 1 + m)).zero :=
          (inj_gamma_iff_beta_zero F m (q + 1 + m)).mp (ih hm0 (q + 1))
        have hβm' : ∀ z, (F.β m (q + m + 1)).toFun z = (F.H_pair m (q + m + 1)).zero := by
          have heq : q + 1 + m = q + m + 1 := by
            rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]
          rw [← heq]
          exact hβm
        rcases surj_delta_of_beta_zero F m (q + m) hβm' u with ⟨y, hy⟩
        have hdy : (abDiff F m (q + m)).toFun y = (F.H_rel (m + 1) (q + m + 1)).zero := by
          change (F.γ (m + 1) (q + m + 1)).toFun ((F.δ m (q + m)).toFun y) = _
          rw [hy]
          exact hu
        cases m with
        | zero =>
          rcases (hex q).2.1.2 y hdy with ⟨x, hx⟩
          rw [← hy, ← hx]
          exact (F.exact_rel 0 q).1 x
        | succ i =>
          have hik : i < k := Nat.lt_of_succ_le (Nat.le_of_succ_le_succ hm)
          have hdy' : (abDiff F (i + 1) (q + i + 1)).toFun y = (F.H_rel (i + 2) (q + i + 2)).zero := hdy
          rcases ((hex q).2.2 i hik).2 y hdy' with ⟨x, hx⟩
          rw [← hy, ← hx]
          exact (F.exact_rel (i + 1) (q + i + 1)).1 ((F.δ i (q + i)).toFun x)
    exact fun j q hj => hstep j hj q

private theorem part1_general (R : CommRingObj) (C : CodimHierarchy R) (F : OrbitFiltration R) :
    (∀ k (M : ModObj R), SuppCodimGe C (k + 1) M → SuppCodimGe C k M) ∧
    (∀ i q x, (abDiff F (i + 1) (q + 1)).toFun ((abDiff F i q).toFun x) =
      (F.H_rel (i + 2) (q + 2)).zero) ∧
    (∀ i q, SuppCodimGe C i (F.H_pair (i + 1) q) →
            SuppCodimGe C i (F.H_pair (i + 1) (q + 1)) →
      ∀ S, C.locSet i S →
        (∀ x, (F.γ i q).toFun x = (F.H_rel i q).zero →
          ∃ s, S.mem s ∧ (F.H_pair i q).smul s x = (F.H_pair i q).zero) ∧
        (∀ y, ∃ s, S.mem s ∧ ∃ x, (F.γ i q).toFun x = (F.H_rel i q).smul s y)) ∧
    (∀ i q, SuppCodimGe C (i + 1) (F.H_pair (i + 2) (q + 1)) →
      ∀ S, C.locSet (i + 1) S →
        ∀ y, (abDiff F i q).toFun y = (F.H_rel (i + 1) (q + 1)).zero →
          ∃ s, S.mem s ∧ ∃ x, (F.γ i q).toFun x = (F.H_rel i q).smul s y) ∧
    (∀ k, (∀ j q, j ≤ k + 1 → SuppCodimGe C j (F.H_pair (j + 1) (q + j))) →
          (∀ j q, j ≤ k + 1 → NoCodimTorsion C j (F.H_pair j (q + j))) →
      ∀ q, IsInj (F.γ 0 q) ∧
           IsExact (F.γ 0 q) (abDiff F 0 q) ∧
           (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k M hM S hS
    exact hM S (C.mono k S hS)
  · intro i q x
    change (F.γ (i + 2) (q + 2)).toFun
      ((F.δ (i + 1) (q + 1)).toFun ((F.γ (i + 1) (q + 1)).toFun ((F.δ i q).toFun x))) =
      (F.H_rel (i + 2) (q + 2)).zero
    rw [(F.exact_rel (i + 1) (q + 1)).1, modHom_map_zero (F.γ (i + 2) (q + 2))]
  · intro i q hsupp0 hsupp1 S hS
    constructor
    · intro x hx
      rcases (F.exact_pair i q).2 x hx with ⟨z, hz⟩
      rcases hsupp0 S hS z with ⟨s, hs, hsz⟩
      refine ⟨s, hs, ?_⟩
      rw [← hz, ← (F.β i q).map_smul, hsz, modHom_map_zero (F.β i q)]
    · intro y
      rcases hsupp1 S hS ((F.δ i q).toFun y) with ⟨s, hs, hsδ⟩
      have hδsy : (F.δ i q).toFun ((F.H_rel i q).smul s y) = (F.H_pair (i + 1) (q + 1)).zero := by
        rw [(F.δ i q).map_smul, hsδ]
      rcases (F.exact_rel i q).2 _ hδsy with ⟨x, hx⟩
      exact ⟨s, hs, x, hx⟩
  · intro i q hsupp2 S hS y hdy
    rcases (F.exact_pair (i + 1) (q + 1)).2 ((F.δ i q).toFun y) hdy with ⟨w, hw⟩
    rcases hsupp2 S hS w with ⟨s, hs, hsw⟩
    have hδsy : (F.δ i q).toFun ((F.H_rel i q).smul s y) = (F.H_pair (i + 1) (q + 1)).zero := by
      rw [(F.δ i q).map_smul, ← hw, ← (F.β (i + 1) (q + 1)).map_smul, hsw,
        modHom_map_zero (F.β (i + 1) (q + 1))]
    rcases (F.exact_rel i q).2 _ hδsy with ⟨x, hx⟩
    exact ⟨s, hs, x, hx⟩
  · intro k hsupp hnotors
    have hinj : ∀ j q, j ≤ k + 1 → IsInj (F.γ j (q + j)) := fun j q hj =>
      (inj_gamma_iff_beta_zero F j (q + j)).mpr
        (hnotors j q hj (F.H_pair (j + 1) (q + j)) (F.β j (q + j)) (hsupp j q hj))
    exact (part2_equiv R F k).mp hinj

end GeneralAB

/-! ## Part 3: Concrete `T = (ℂ*)^2` Realization on `X = P^1 × P^1` over `R = K[t_1, t_2]` -/

section PolyRingGeneric

/-- Finite sum `∑_{i=0}^{n-1} f i` in any `CommRingObj A`. -/
private def rSum (A : CommRingObj) (f : Nat → A.carrier) : Nat → A.carrier
  | 0 => A.zero
  | n + 1 => A.add (rSum A f n) (f n)

private theorem rSum_zero (A : CommRingObj) (f : Nat → A.carrier) :
    ∀ n, (∀ i, i < n → f i = A.zero) → rSum A f n = A.zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rSum]
    rw [rSum_zero A f n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n), A.zero_add]

private theorem rSum_congr (A : CommRingObj) {f g : Nat → A.carrier} :
    ∀ n, (∀ i, i < n → f i = g i) → rSum A f n = rSum A g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [rSum]
    rw [rSum_congr A n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem rSum_add (A : CommRingObj) (f g : Nat → A.carrier) :
    ∀ n, rSum A (fun i => A.add (f i) (g i)) n = A.add (rSum A f n) (rSum A g n)
  | 0 => (A.zero_add A.zero).symm
  | n + 1 => by
    simp only [rSum, rSum_add A f g n]
    rw [A.add_assoc (rSum A f n), ← A.add_assoc (rSum A g n) (f n) (g n),
      A.add_comm (rSum A g n) (f n), A.add_assoc (f n) (rSum A g n) (g n),
      ← A.add_assoc (rSum A f n) (f n)]

private theorem rSum_mul_left (A : CommRingObj) (c : A.carrier) (f : Nat → A.carrier) :
    ∀ n, A.mul c (rSum A f n) = rSum A (fun i => A.mul c (f i)) n
  | 0 => ring_mul_zero A c
  | n + 1 => by simp only [rSum, A.left_distrib, rSum_mul_left A c f n]

private theorem rSum_mul_right (A : CommRingObj) (f : Nat → A.carrier) (c : A.carrier) :
    ∀ n, A.mul (rSum A f n) c = rSum A (fun i => A.mul (f i) c) n
  | 0 => ring_zero_mul A c
  | n + 1 => by simp only [rSum, ring_right_distrib A, rSum_mul_right A f c n]

private theorem rSum_shift (A : CommRingObj) (g : Nat → A.carrier) :
    ∀ m, rSum A g (m + 1) = A.add (g 0) (rSum A (fun i => g (i + 1)) m)
  | 0 => by simp only [rSum, A.zero_add, ring_add_zero A]
  | m + 1 => by
    change A.add (rSum A g (m + 1)) (g (m + 1)) =
      A.add (g 0) (A.add (rSum A (fun i => g (i + 1)) m) (g (m + 1)))
    rw [rSum_shift A g m, A.add_assoc]

private theorem rSum_reverse (A : CommRingObj) (f : Nat → A.carrier) :
    ∀ n, rSum A (fun i => f (n - i)) (n + 1) = rSum A f (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [rSum_shift A _ (n + 1)]
    have hsub : ∀ i, i < n + 1 → n + 1 - (i + 1) = n - i := fun i _ => Nat.succ_sub_succ n i
    rw [rSum_congr A (n + 1) (fun i hi => by rw [hsub i hi]), rSum_reverse A f n]
    simp only [Nat.sub_zero, rSum, A.add_comm]

private theorem rSum_swap_tri (A : CommRingObj) (f : Nat → Nat → A.carrier) :
    ∀ n, rSum A (fun i => rSum A (fun j => f i j) (n - i + 1)) (n + 1) =
         rSum A (fun k => rSum A (fun i => f i (k - i)) (k + 1)) (n + 1)
  | 0 => by simp only [rSum, Nat.sub_zero, A.zero_add]
  | n + 1 => by
    have hlast : rSum A (fun i => rSum A (fun j => f i j) (n + 1 - i + 1)) (n + 2) =
        A.add (rSum A (fun i => rSum A (fun j => f i j) (n + 1 - i + 1)) (n + 1))
              (rSum A (fun j => f (n + 1) j) (n + 1 - (n + 1) + 1)) := rfl
    have hstep : rSum A (fun i => rSum A (fun j => f i j) (n + 1 - i + 1)) (n + 1) =
        A.add (rSum A (fun i => rSum A (fun j => f i j) (n - i + 1)) (n + 1))
              (rSum A (fun i => f i (n + 1 - i)) (n + 1)) := by
      rw [← rSum_add A]
      apply rSum_congr A (n + 1)
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp hi
      have hsub : n + 1 - i = (n - i) + 1 := Nat.succ_sub hle
      rw [hsub]
      rfl
    have hz : rSum A (fun j => f (n + 1) j) (n + 1 - (n + 1) + 1) = f (n + 1) 0 := by
      rw [Nat.sub_self]; simp only [rSum, A.zero_add]
    have htail : rSum A (fun i => f i (n + 1 - i)) (n + 2) =
        A.add (rSum A (fun i => f i (n + 1 - i)) (n + 1)) (f (n + 1) 0) := by
      simp only [rSum, Nat.sub_self]
    rw [hlast, hstep, hz, A.add_assoc, ← htail, rSum_swap_tri A f n]
    rfl

/-- Univariate polynomial ring `A[X]` over any commutative ring `A`. -/
private structure Poly (A : CommRingObj) where
  coeff : Nat → A.carrier
  bound : ∃ N, ∀ n, N ≤ n → coeff n = A.zero

private theorem poly_ext (A : CommRingObj) {p q : Poly A}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p with
  | mk cp bp =>
    cases q with
    | mk cq bq =>
      have hc : cp = cq := funext h
      subst hc
      rfl

private def polyZero (A : CommRingObj) : Poly A :=
  ⟨fun _ => A.zero, ⟨0, fun _ _ => rfl⟩⟩

private def polyC (A : CommRingObj) (c : A.carrier) : Poly A :=
  ⟨fun n => match n with | 0 => c | _ + 1 => A.zero,
   ⟨1, fun n hn => by cases n with | zero => exact absurd hn (by decide) | succ _ => rfl⟩⟩

private def polyX (A : CommRingObj) : Poly A :=
  ⟨fun n => match n with | 1 => A.one | _ => A.zero,
   ⟨2, fun n hn => by
     cases n with
     | zero => exact absurd hn (by decide)
     | succ m =>
       cases m with
       | zero => exact absurd hn (by decide)
       | succ _ => rfl⟩⟩

private def polyAdd (A : CommRingObj) (p q : Poly A) : Poly A :=
  ⟨fun n => A.add (p.coeff n) (q.coeff n), by
    rcases p.bound with ⟨N1, h1⟩
    rcases q.bound with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun n hn => ?_⟩
    rw [h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn),
      h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn), A.zero_add]⟩

private def polyNeg (A : CommRingObj) (p : Poly A) : Poly A :=
  ⟨fun n => A.neg (p.coeff n), by
    rcases p.bound with ⟨N, hN⟩
    have hneg0 : A.neg A.zero = A.zero := by
      have h := A.add_left_neg A.zero
      rw [ring_add_zero A] at h
      exact h
    exact ⟨N, fun n hn => by rw [hN n hn, hneg0]⟩⟩

private def polyMul (A : CommRingObj) (p q : Poly A) : Poly A :=
  ⟨fun n => rSum A (fun i => A.mul (p.coeff i) (q.coeff (n - i))) (n + 1), by
    rcases p.bound with ⟨N1, h1⟩
    rcases q.bound with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun n hn => ?_⟩
    apply rSum_zero A
    intro i _
    cases Nat.lt_or_ge i N1 with
    | inl hlt =>
      have hle : N2 ≤ n - i := by
        have h1' : i + N2 ≤ N1 + N2 := Nat.add_le_add_right (Nat.le_of_lt hlt) N2
        have h2' : i + N2 ≤ n := Nat.le_trans h1' hn
        exact Nat.le_sub_of_add_le' h2'
      rw [h2 (n - i) hle, ring_mul_zero A]
    | inr hge =>
      rw [h1 i hge, ring_zero_mul A]⟩

private def polyRing (A : CommRingObj) : CommRingObj where
  carrier := Poly A
  zero := polyZero A
  one := polyC A A.one
  add := polyAdd A
  neg := polyNeg A
  mul := polyMul A
  add_assoc p q r := poly_ext A (fun _ => A.add_assoc _ _ _)
  add_comm p q := poly_ext A (fun _ => A.add_comm _ _)
  zero_add p := poly_ext A (fun _ => A.zero_add _)
  add_left_neg p := poly_ext A (fun _ => A.add_left_neg _)
  mul_assoc p q r := by
    apply poly_ext A
    intro n
    simp only [polyMul]
    have hL : rSum A (fun i => A.mul (rSum A (fun j => A.mul (p.coeff j) (q.coeff (i - j))) (i + 1)) (r.coeff (n - i))) (n + 1) =
        rSum A (fun i => rSum A (fun j => A.mul (A.mul (p.coeff j) (q.coeff (i - j))) (r.coeff (n - i))) (i + 1)) (n + 1) :=
      rSum_congr A (n + 1) (fun i _ => rSum_mul_right A _ _ (i + 1))
    have hR : rSum A (fun j => A.mul (p.coeff j) (rSum A (fun k => A.mul (q.coeff k) (r.coeff (n - j - k))) (n - j + 1))) (n + 1) =
        rSum A (fun j => rSum A (fun k => A.mul (p.coeff j) (A.mul (q.coeff k) (r.coeff (n - j - k)))) (n - j + 1)) (n + 1) :=
      rSum_congr A (n + 1) (fun j _ => rSum_mul_left A _ _ (n - j + 1))
    rw [hL, hR, rSum_swap_tri A (fun j k => A.mul (p.coeff j) (A.mul (q.coeff k) (r.coeff (n - j - k)))) n]
    apply rSum_congr A (n + 1)
    intro i _
    apply rSum_congr A (i + 1)
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp hj
    have hsub : n - j - (i - j) = n - i := by rw [Nat.sub_sub, Nat.add_sub_cancel' hji]
    rw [hsub, A.mul_assoc]
  mul_comm p q := by
    apply poly_ext A
    intro n
    simp only [polyMul]
    rw [← rSum_reverse A (fun i => A.mul (p.coeff i) (q.coeff (n - i))) n]
    apply rSum_congr A (n + 1)
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [Nat.sub_sub_self hin, A.mul_comm]
  one_mul p := by
    apply poly_ext A
    intro n
    simp only [polyMul, polyC]
    rw [rSum_shift A _ n]
    change A.add (A.mul A.one (p.coeff (n - 0)))
      (rSum A (fun i => A.mul A.zero (p.coeff (n - (i + 1)))) n) = p.coeff n
    rw [Nat.sub_zero, A.one_mul, rSum_zero A _ n (fun _ _ => ring_zero_mul A _), ring_add_zero A]
  left_distrib p q r := by
    apply poly_ext A
    intro n
    simp only [polyMul, polyAdd]
    rw [← rSum_add A]
    apply rSum_congr A (n + 1)
    intro _ _
    exact A.left_distrib _ _ _

private def polyShift (A : CommRingObj) (p : Poly A) : Poly A :=
  ⟨fun n => p.coeff (n + 1), by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + 1) (Nat.le_succ_of_le hn)⟩⟩

private theorem polyMul_C (A : CommRingObj) (c : A.carrier) (q : Poly A) (n : Nat) :
    (polyMul A (polyC A c) q).coeff n = A.mul c (q.coeff n) := by
  simp only [polyMul, polyC]
  rw [rSum_shift A _ n]
  change A.add (A.mul c (q.coeff (n - 0)))
    (rSum A (fun i => A.mul A.zero (q.coeff (n - (i + 1)))) n) = A.mul c (q.coeff n)
  rw [Nat.sub_zero, rSum_zero A _ n (fun _ _ => ring_zero_mul A _), ring_add_zero A]

private theorem polyMul_X (A : CommRingObj) (q : Poly A) :
    ∀ n, (polyMul A (polyX A) q).coeff n =
      match n with | 0 => A.zero | m + 1 => q.coeff m := by
  intro n
  simp only [polyMul, polyX]
  cases n with
  | zero => simp only [rSum, A.zero_add, ring_zero_mul A]
  | succ m =>
    rw [rSum_shift A _ (m + 1), rSum_shift A _ m]
    change A.add (A.mul A.zero (q.coeff (m + 1 - 0)))
      (A.add (A.mul A.one (q.coeff (m + 1 - 1)))
        (rSum A (fun i => A.mul A.zero (q.coeff (m + 1 - (i + 2)))) m)) = q.coeff m
    rw [ring_zero_mul A, A.zero_add, Nat.succ_sub_one, A.one_mul,
      rSum_zero A _ m (fun _ _ => ring_zero_mul A _), ring_add_zero A]

private theorem polyMul_X_inj (A : CommRingObj) (p : Poly A)
    (h : polyMul A (polyX A) p = polyZero A) : p = polyZero A := by
  apply poly_ext A
  intro n
  have hn := congrArg (fun r => r.coeff (n + 1)) h
  rw [polyMul_X A p (n + 1)] at hn
  exact hn

private theorem poly_eq_mul_X_of_coeff0 (A : CommRingObj) (p : Poly A) (h0 : p.coeff 0 = A.zero) :
    polyMul A (polyX A) (polyShift A p) = p := by
  apply poly_ext A
  intro n
  rw [polyMul_X A (polyShift A p) n]
  cases n with
  | zero => exact h0.symm
  | succ _ => rfl

private theorem polyMul_coeff0 (A : CommRingObj) (p q : Poly A) :
    (polyMul A p q).coeff 0 = A.mul (p.coeff 0) (q.coeff 0) := by
  simp only [polyMul, rSum, A.zero_add, Nat.sub_zero]

private def polyMap {A B : CommRingObj} (φ : A.carrier → B.carrier)
    (h0 : φ A.zero = B.zero) (p : Poly A) : Poly B :=
  ⟨fun n => φ (p.coeff n), by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [hN n hn, h0]⟩⟩

private theorem polyMap_add {A B : CommRingObj} (φ : A.carrier → B.carrier)
    (h0 : φ A.zero = B.zero) (hadd : ∀ a b, φ (A.add a b) = B.add (φ a) (φ b))
    (p q : Poly A) :
    polyMap φ h0 (polyAdd A p q) = polyAdd B (polyMap φ h0 p) (polyMap φ h0 q) :=
  poly_ext B (fun n => hadd (p.coeff n) (q.coeff n))

private theorem polyMap_mul {A B : CommRingObj} (φ : A.carrier → B.carrier)
    (h0 : φ A.zero = B.zero)
    (hadd : ∀ a b, φ (A.add a b) = B.add (φ a) (φ b))
    (hmul : ∀ a b, φ (A.mul a b) = B.mul (φ a) (φ b))
    (p q : Poly A) :
    polyMap φ h0 (polyMul A p q) = polyMul B (polyMap φ h0 p) (polyMap φ h0 q) := by
  apply poly_ext B
  intro n
  have hrSum : ∀ (f : Nat → A.carrier) m, φ (rSum A f m) = rSum B (fun i => φ (f i)) m := by
    intro f m
    induction m with
    | zero => exact h0
    | succ m ih => simp only [rSum, hadd, ih]
  change φ (rSum A (fun i => A.mul (p.coeff i) (q.coeff (n - i))) (n + 1)) =
    rSum B (fun i => B.mul (φ (p.coeff i)) (φ (q.coeff (n - i)))) (n + 1)
  rw [hrSum]
  apply rSum_congr B (n + 1)
  intro i _
  exact hmul (p.coeff i) (q.coeff (n - i))

end PolyRingGeneric

section ConcreteP1P1

/-!
For a base field `K`, we set:
- `K1 := polyRing K.toCommRingObj` (representing `K[t_2]`, with `t_2 = polyX K.toCommRingObj`),
- `R  := polyRing K1` (representing `K[t_1, t_2] = (K[t_2])[t_1]`),
- `t1 := polyX K1`, `t2 := polyC K1 (polyX K.toCommRingObj)`.
-/

private def ev1 (K : BaseField) (p : Poly (polyRing K.toCommRingObj)) : Poly K.toCommRingObj :=
  p.coeff 0

private def ev2 (K : BaseField) (p : Poly (polyRing K.toCommRingObj)) : Poly K.toCommRingObj :=
  polyMap (A := polyRing K.toCommRingObj) (B := K.toCommRingObj) (fun q => q.coeff 0) rfl p

private def ev0 (K : BaseField) (p : Poly (polyRing K.toCommRingObj)) : K.carrier :=
  (p.coeff 0).coeff 0

private theorem ev1_add (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev1 K (polyAdd (polyRing K.toCommRingObj) p q) =
      polyAdd K.toCommRingObj (ev1 K p) (ev1 K q) := rfl

private theorem ev1_mul (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev1 K (polyMul (polyRing K.toCommRingObj) p q) =
      polyMul K.toCommRingObj (ev1 K p) (ev1 K q) :=
  polyMul_coeff0 (polyRing K.toCommRingObj) p q

private theorem ev2_add (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev2 K (polyAdd (polyRing K.toCommRingObj) p q) =
      polyAdd K.toCommRingObj (ev2 K p) (ev2 K q) :=
  polyMap_add (A := polyRing K.toCommRingObj) (B := K.toCommRingObj)
    (fun r => r.coeff 0) rfl (fun _ _ => rfl) p q

private theorem ev2_mul (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev2 K (polyMul (polyRing K.toCommRingObj) p q) =
      polyMul K.toCommRingObj (ev2 K p) (ev2 K q) :=
  polyMap_mul (A := polyRing K.toCommRingObj) (B := K.toCommRingObj)
    (fun r => r.coeff 0) rfl (fun _ _ => rfl) (polyMul_coeff0 K.toCommRingObj) p q

private theorem ev0_add (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev0 K (polyAdd (polyRing K.toCommRingObj) p q) = K.add (ev0 K p) (ev0 K q) := rfl

private theorem ev0_mul (K : BaseField) (p q : Poly (polyRing K.toCommRingObj)) :
    ev0 K (polyMul (polyRing K.toCommRingObj) p q) = K.mul (ev0 K p) (ev0 K q) := by
  change ((polyMul (polyRing K.toCommRingObj) p q).coeff 0).coeff 0 = _
  rw [polyMul_coeff0 (polyRing K.toCommRingObj)]
  exact polyMul_coeff0 K.toCommRingObj (p.coeff 0) (q.coeff 0)

/-- `H1 = (R/(t1))^2 ⊕ (R/(t2))^2 ≅ K[t2]^2 ⊕ K[t1]^2` as an `R`-module. -/
private def h1Mod (K : BaseField) : ModObj (polyRing (polyRing K.toCommRingObj)) where
  carrier := Poly K.toCommRingObj × Poly K.toCommRingObj × Poly K.toCommRingObj × Poly K.toCommRingObj
  zero := (polyZero K.toCommRingObj, polyZero K.toCommRingObj, polyZero K.toCommRingObj, polyZero K.toCommRingObj)
  add x y := (polyAdd K.toCommRingObj x.1 y.1, polyAdd K.toCommRingObj x.2.1 y.2.1,
    polyAdd K.toCommRingObj x.2.2.1 y.2.2.1, polyAdd K.toCommRingObj x.2.2.2 y.2.2.2)
  neg x := (polyNeg K.toCommRingObj x.1, polyNeg K.toCommRingObj x.2.1,
    polyNeg K.toCommRingObj x.2.2.1, polyNeg K.toCommRingObj x.2.2.2)
  smul r x := (polyMul K.toCommRingObj (ev1 K r) x.1, polyMul K.toCommRingObj (ev1 K r) x.2.1,
    polyMul K.toCommRingObj (ev2 K r) x.2.2.1, polyMul K.toCommRingObj (ev2 K r) x.2.2.2)
  add_assoc x y z :=
    have h : ∀ a b c : Poly K.toCommRingObj,
        polyAdd K.toCommRingObj (polyAdd K.toCommRingObj a b) c =
        polyAdd K.toCommRingObj a (polyAdd K.toCommRingObj b c) :=
      (polyRing K.toCommRingObj).add_assoc
    Prod.ext (h _ _ _) (Prod.ext (h _ _ _) (Prod.ext (h _ _ _) (h _ _ _)))
  add_comm x y :=
    have h : ∀ a b : Poly K.toCommRingObj,
        polyAdd K.toCommRingObj a b = polyAdd K.toCommRingObj b a :=
      (polyRing K.toCommRingObj).add_comm
    Prod.ext (h _ _) (Prod.ext (h _ _) (Prod.ext (h _ _) (h _ _)))
  zero_add x :=
    have h : ∀ a : Poly K.toCommRingObj,
        polyAdd K.toCommRingObj (polyZero K.toCommRingObj) a = a :=
      (polyRing K.toCommRingObj).zero_add
    Prod.ext (h _) (Prod.ext (h _) (Prod.ext (h _) (h _)))
  add_left_neg x :=
    have h : ∀ a : Poly K.toCommRingObj,
        polyAdd K.toCommRingObj (polyNeg K.toCommRingObj a) a = polyZero K.toCommRingObj :=
      (polyRing K.toCommRingObj).add_left_neg
    Prod.ext (h _) (Prod.ext (h _) (Prod.ext (h _) (h _)))
  one_smul x := by
    have h1 : ev1 K (polyRing (polyRing K.toCommRingObj)).one =
        polyC K.toCommRingObj K.one := rfl
    have h2 : ev2 K (polyRing (polyRing K.toCommRingObj)).one =
        polyC K.toCommRingObj K.one :=
      poly_ext K.toCommRingObj (fun n => by cases n with | zero => rfl | succ _ => rfl)
    have ho : ∀ p : Poly K.toCommRingObj, polyMul K.toCommRingObj (polyC K.toCommRingObj K.one) p = p :=
      (polyRing K.toCommRingObj).one_mul
    exact Prod.ext (by change polyMul _ (ev1 K _) _ = _; rw [h1, ho])
      (Prod.ext (by change polyMul _ (ev1 K _) _ = _; rw [h1, ho])
        (Prod.ext (by change polyMul _ (ev2 K _) _ = _; rw [h2, ho])
          (by change polyMul _ (ev2 K _) _ = _; rw [h2, ho])))
  mul_smul r s x := by
    have ha : ∀ a b c : Poly K.toCommRingObj,
        polyMul K.toCommRingObj (polyMul K.toCommRingObj a b) c =
        polyMul K.toCommRingObj a (polyMul K.toCommRingObj b c) :=
      (polyRing K.toCommRingObj).mul_assoc
    exact Prod.ext (by change polyMul _ (ev1 K (polyMul _ r s)) _ = _; rw [ev1_mul K r s, ha])
      (Prod.ext (by change polyMul _ (ev1 K (polyMul _ r s)) _ = _; rw [ev1_mul K r s, ha])
        (Prod.ext (by change polyMul _ (ev2 K (polyMul _ r s)) _ = _; rw [ev2_mul K r s, ha])
          (by change polyMul _ (ev2 K (polyMul _ r s)) _ = _; rw [ev2_mul K r s, ha])))
  smul_add r x y := by
    have hd : ∀ a b c : Poly K.toCommRingObj,
        polyMul K.toCommRingObj a (polyAdd K.toCommRingObj b c) =
        polyAdd K.toCommRingObj (polyMul K.toCommRingObj a b) (polyMul K.toCommRingObj a c) :=
      (polyRing K.toCommRingObj).left_distrib
    simp only [hd]
  add_smul r s x := by
    have hrd : ∀ a b c : Poly K.toCommRingObj,
        polyMul K.toCommRingObj (polyAdd K.toCommRingObj a b) c =
        polyAdd K.toCommRingObj (polyMul K.toCommRingObj a c) (polyMul K.toCommRingObj b c) :=
      ring_right_distrib (polyRing K.toCommRingObj)
    change (polyMul K.toCommRingObj (ev1 K (polyAdd _ r s)) x.1,
      polyMul K.toCommRingObj (ev1 K (polyAdd _ r s)) x.2.1,
      polyMul K.toCommRingObj (ev2 K (polyAdd _ r s)) x.2.2.1,
      polyMul K.toCommRingObj (ev2 K (polyAdd _ r s)) x.2.2.2) = _
    rw [ev1_add K r s, ev2_add K r s, hrd, hrd, hrd, hrd]

/-- `H2 = R/(t1, t2) ≅ K` as an `R`-module. -/
private def h2Mod (K : BaseField) : ModObj (polyRing (polyRing K.toCommRingObj)) where
  carrier := K.carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul r c := K.mul (ev0 K r) c
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_left_neg := K.add_left_neg
  one_smul := K.one_mul
  mul_smul r s c := by
    change K.mul (ev0 K (polyMul (polyRing K.toCommRingObj) r s)) c =
      K.mul (ev0 K r) (K.mul (ev0 K s) c)
    rw [ev0_mul K r s, K.mul_assoc]
  smul_add r c1 c2 := K.left_distrib (ev0 K r) c1 c2
  add_smul r s c := by
    change K.mul (ev0 K (polyAdd (polyRing K.toCommRingObj) r s)) c =
      K.add (K.mul (ev0 K r) c) (K.mul (ev0 K s) c)
    rw [ev0_add K r s, ring_right_distrib K.toCommRingObj]

/-- Lift `K[t2]` into `R = (K[t2])[t1]` as constant polynomials in `t1`. -/
private def lift1 (K : BaseField) (u : Poly K.toCommRingObj) : Poly (polyRing K.toCommRingObj) :=
  polyC (polyRing K.toCommRingObj) u

/-- Lift `K[t1]` into `R = (K[t2])[t1]` as polynomials with constant `t2`-coefficients. -/
private def lift2 (K : BaseField) (v : Poly K.toCommRingObj) : Poly (polyRing K.toCommRingObj) :=
  polyMap (A := K.toCommRingObj) (B := polyRing K.toCommRingObj)
    (polyC K.toCommRingObj)
    (poly_ext K.toCommRingObj (fun n => by cases n with | zero => rfl | succ _ => rfl)) v

private theorem ev1_lift1 (K : BaseField) (u : Poly K.toCommRingObj) : ev1 K (lift1 K u) = u := rfl

private theorem ev2_lift1 (K : BaseField) (u : Poly K.toCommRingObj) :
    ev2 K (lift1 K u) = polyC K.toCommRingObj (u.coeff 0) :=
  poly_ext K.toCommRingObj (fun n => by cases n with | zero => rfl | succ _ => rfl)

private theorem ev1_lift2 (K : BaseField) (v : Poly K.toCommRingObj) :
    ev1 K (lift2 K v) = polyC K.toCommRingObj (v.coeff 0) := rfl

private theorem ev2_lift2 (K : BaseField) (v : Poly K.toCommRingObj) :
    ev2 K (lift2 K v) = v :=
  poly_ext K.toCommRingObj (fun _ => rfl)

private theorem part3_p1p1 (K : BaseField) :
    ∃ (R : CommRingObj) (t1 t2 : R.carrier)
      (HX H0 H1 H2 : ModObj R)
      (eFree : ModHom (freeMod4 R) HX) (eFreeInv : ModHom HX (freeMod4 R))
      (γ0 : ModHom HX H0) (d0 : ModHom H0 H1) (d1 : ModHom H1 H2),
      (∀ x, eFreeInv.toFun (eFree.toFun x) = x) ∧
      (∀ y, eFree.toFun (eFreeInv.toFun y) = y) ∧
      IsInj γ0 ∧
      IsExact γ0 d0 ∧
      IsExact d0 d1 ∧
      IsSurj d1 ∧
      (∀ y, H0.smul t1 y = H0.zero → y = H0.zero) ∧
      (∀ y, H0.smul t2 y = H0.zero → y = H0.zero) ∧
      (∀ y, H1.smul (R.mul t1 t2) y = H1.zero) ∧
      (∃ y, H1.smul t1 y ≠ H1.zero) ∧
      (∃ y, H1.smul t2 y ≠ H1.zero) ∧
      (∃ y, y ≠ H2.zero) ∧
      (∀ y, H2.smul t1 y = H2.zero) ∧
      (∀ y, H2.smul t2 y = H2.zero) := by
  let K1 := polyRing K.toCommRingObj
  let R := polyRing K1
  let t1 : R.carrier := polyX K1
  let t2 : R.carrier := polyC K1 (polyX K.toCommRingObj)
  let t12 : R.carrier := R.mul t1 t2
  have hev1_add : ∀ a b : R.carrier,
      ev1 K (R.add a b) = polyAdd K.toCommRingObj (ev1 K a) (ev1 K b) := ev1_add K
  have hev1_mul : ∀ a b : R.carrier,
      ev1 K (R.mul a b) = polyMul K.toCommRingObj (ev1 K a) (ev1 K b) := ev1_mul K
  have hev2_add : ∀ a b : R.carrier,
      ev2 K (R.add a b) = polyAdd K.toCommRingObj (ev2 K a) (ev2 K b) := ev2_add K
  have hev2_mul : ∀ a b : R.carrier,
      ev2 K (R.mul a b) = polyMul K.toCommRingObj (ev2 K a) (ev2 K b) := ev2_mul K
  have hsub_add : ∀ (a b c d : R.carrier),
      R.add (R.add a b) (R.neg (R.add c d)) =
      R.add (R.add a (R.neg c)) (R.add b (R.neg d)) := fun a b c d => by
    rw [ring_neg_add R c d, R.add_assoc a b, ← R.add_assoc b (R.neg c), R.add_comm b (R.neg c),
      R.add_assoc (R.neg c) b, ← R.add_assoc a (R.neg c)]
  have hsub_mul : ∀ (r a b : R.carrier),
      R.add (R.mul r a) (R.neg (R.mul r b)) =
      R.mul r (R.add a (R.neg b)) := fun r a b => by
    rw [R.left_distrib, ring_mul_neg R]
  have ht1_inj : ∀ p : R.carrier, R.mul t1 p = R.zero → p = R.zero :=
    polyMul_X_inj K1
  have ht2_inj : ∀ p : R.carrier, R.mul t2 p = R.zero → p = R.zero := by
    intro p hp
    apply poly_ext K1
    intro i
    have hi : (polyMul K1 (polyC K1 (polyX K.toCommRingObj)) p).coeff i = polyZero K.toCommRingObj :=
      congrArg (fun q : Poly K1 => q.coeff i) hp
    rw [polyMul_C K1 (polyX K.toCommRingObj) p i] at hi
    exact polyMul_X_inj K.toCommRingObj (p.coeff i) hi
  have hev1_t1 : ev1 K t1 = polyZero K.toCommRingObj := rfl
  have hev2_t2 : ev2 K t2 = polyZero K.toCommRingObj :=
    poly_ext K.toCommRingObj (fun n => by cases n with | zero => rfl | succ _ => rfl)
  have hev1_t2 : ev1 K t2 = polyX K.toCommRingObj := rfl
  have hev2_t1 : ev2 K t1 = polyX K.toCommRingObj :=
    poly_ext K.toCommRingObj (fun n => by
      cases n with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ _ => rfl)
  have hdiv_t2 : ∀ p : R.carrier, ev2 K p = polyZero K.toCommRingObj →
      ∃ q : R.carrier, R.mul t2 q = p := by
    intro p hp
    let q : Poly K1 := ⟨fun i => polyShift K.toCommRingObj (p.coeff i), by
      rcases p.bound with ⟨N, hN⟩
      exact ⟨N, fun i hi => by
        rw [hN i hi]
        exact poly_ext K.toCommRingObj (fun _ => rfl)⟩⟩
    refine ⟨q, poly_ext K1 (fun i => ?_)⟩
    change (polyMul K1 (polyC K1 (polyX K.toCommRingObj)) q).coeff i = p.coeff i
    rw [polyMul_C K1 (polyX K.toCommRingObj) q i]
    have hi0 : (p.coeff i).coeff 0 = K.zero := congrArg (fun r => r.coeff i) hp
    exact poly_eq_mul_X_of_coeff0 K.toCommRingObj (p.coeff i) hi0
  let id4 : ModHom (freeMod4 R) (freeMod4 R) := {
    toFun := fun x => x
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  -- γ0(p0, p1, p2, p3) = (p0, p0 + t1*p1, p0 + t2*p2, p0 + t1*p1 + t2*p2 + t1*t2*p3)
  let γ0 : ModHom (freeMod4 R) (freeMod4 R) := {
    toFun := fun p =>
      (p.1,
       R.add p.1 (R.mul t1 p.2.1),
       R.add p.1 (R.mul t2 p.2.2.1),
       R.add (R.add (R.add p.1 (R.mul t1 p.2.1)) (R.mul t2 p.2.2.1)) (R.mul t12 p.2.2.2))
    map_add := fun ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩ => by
      have h4 : ∀ (a1 a2 b1 b2 : R.carrier),
          R.add (R.add a1 a2) (R.add b1 b2) = R.add (R.add a1 b1) (R.add a2 b2) := fun a1 a2 b1 b2 => by
        rw [R.add_assoc a1 a2, ← R.add_assoc a2 b1, R.add_comm a2 b1, R.add_assoc b1 a2, ← R.add_assoc a1 b1]
      have c2 : R.add (R.add p1 q1) (R.mul t1 (R.add p2 q2)) =
          R.add (R.add p1 (R.mul t1 p2)) (R.add q1 (R.mul t1 q2)) := by
        rw [R.left_distrib, h4]
      have c3 : R.add (R.add p1 q1) (R.mul t2 (R.add p3 q3)) =
          R.add (R.add p1 (R.mul t2 p3)) (R.add q1 (R.mul t2 q3)) := by
        rw [R.left_distrib, h4]
      have c4 : R.add (R.add (R.add (R.add p1 q1) (R.mul t1 (R.add p2 q2)))
            (R.mul t2 (R.add p3 q3))) (R.mul t12 (R.add p4 q4)) =
          R.add (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4))
            (R.add (R.add (R.add q1 (R.mul t1 q2)) (R.mul t2 q3)) (R.mul t12 q4)) := by
        rw [c2, R.left_distrib t2, h4 (R.add p1 (R.mul t1 p2)) (R.add q1 (R.mul t1 q2)), R.left_distrib t12, h4]
      exact Prod.ext rfl (Prod.ext c2 (Prod.ext c3 c4))
    map_smul := fun r ⟨p1, p2, p3, p4⟩ => by
      have hm : ∀ (t a : R.carrier), R.mul t (R.mul r a) = R.mul r (R.mul t a) := fun t a => by
        rw [← R.mul_assoc, R.mul_comm t r, R.mul_assoc]
      have c2 : R.add (R.mul r p1) (R.mul t1 (R.mul r p2)) =
          R.mul r (R.add p1 (R.mul t1 p2)) := by rw [hm, R.left_distrib]
      have c3 : R.add (R.mul r p1) (R.mul t2 (R.mul r p3)) =
          R.mul r (R.add p1 (R.mul t2 p3)) := by rw [hm, R.left_distrib]
      have c4 : R.add (R.add (R.add (R.mul r p1) (R.mul t1 (R.mul r p2)))
            (R.mul t2 (R.mul r p3))) (R.mul t12 (R.mul r p4)) =
          R.mul r (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4)) := by
        rw [c2, hm t2, hm t12, ← R.left_distrib r, ← R.left_distrib r]
      exact Prod.ext rfl (Prod.ext c2 (Prod.ext c3 c4))
  }
  -- d0(a, b, c, d) = (ev1(a - b), ev1(c - d), ev2(a - c), ev2(b - d))
  let d0 : ModHom (freeMod4 R) (h1Mod K) := {
    toFun := fun x =>
      (ev1 K (R.add x.1 (R.neg x.2.1)),
       ev1 K (R.add x.2.2.1 (R.neg x.2.2.2)),
       ev2 K (R.add x.1 (R.neg x.2.2.1)),
       ev2 K (R.add x.2.1 (R.neg x.2.2.2)))
    map_add := fun ⟨x1, x2, x3, x4⟩ ⟨y1, y2, y3, y4⟩ =>
      Prod.ext (by change ev1 K (R.add (R.add x1 y1) (R.neg (R.add x2 y2))) = _; rw [hsub_add, hev1_add]; rfl)
        (Prod.ext (by change ev1 K (R.add (R.add x3 y3) (R.neg (R.add x4 y4))) = _; rw [hsub_add, hev1_add]; rfl)
          (Prod.ext (by change ev2 K (R.add (R.add x1 y1) (R.neg (R.add x3 y3))) = _; rw [hsub_add, hev2_add]; rfl)
            (by change ev2 K (R.add (R.add x2 y2) (R.neg (R.add x4 y4))) = _; rw [hsub_add, hev2_add]; rfl)))
    map_smul := fun r ⟨x1, x2, x3, x4⟩ =>
      Prod.ext (by change ev1 K (R.add (R.mul r x1) (R.neg (R.mul r x2))) = _; rw [hsub_mul, hev1_mul]; rfl)
        (Prod.ext (by change ev1 K (R.add (R.mul r x3) (R.neg (R.mul r x4))) = _; rw [hsub_mul, hev1_mul]; rfl)
          (Prod.ext (by change ev2 K (R.add (R.mul r x1) (R.neg (R.mul r x3))) = _; rw [hsub_mul, hev2_mul]; rfl)
            (by change ev2 K (R.add (R.mul r x2) (R.neg (R.mul r x4))) = _; rw [hsub_mul, hev2_mul]; rfl)))
  }
  -- d1(u1, u2, v1, v2) = (u1(0) - u2(0)) - (v1(0) - v2(0))
  let d1 : ModHom (h1Mod K) (h2Mod K) := {
    toFun := fun y =>
      K.add (K.add (y.1.coeff 0) (K.neg (y.2.1.coeff 0)))
        (K.neg (K.add (y.2.2.1.coeff 0) (K.neg (y.2.2.2.coeff 0))))
    map_add := fun x y => by
      have hsubK : ∀ a b c d : K.carrier,
          K.add (K.add a b) (K.neg (K.add c d)) =
          K.add (K.add a (K.neg c)) (K.add b (K.neg d)) := fun a b c d => by
        rw [ring_neg_add K.toCommRingObj c d, K.add_assoc a b, ← K.add_assoc b (K.neg c),
          K.add_comm b (K.neg c), K.add_assoc (K.neg c) b, ← K.add_assoc a (K.neg c)]
      change K.add (K.add (K.add (x.1.coeff 0) (y.1.coeff 0))
            (K.neg (K.add (x.2.1.coeff 0) (y.2.1.coeff 0))))
          (K.neg (K.add (K.add (x.2.2.1.coeff 0) (y.2.2.1.coeff 0))
            (K.neg (K.add (x.2.2.2.coeff 0) (y.2.2.2.coeff 0))))) = _
      rw [hsubK (x.1.coeff 0), hsubK (x.2.2.1.coeff 0), hsubK]
      rfl
    map_smul := fun r y => by
      change K.add (K.add ((polyMul K.toCommRingObj (ev1 K r) y.1).coeff 0)
            (K.neg ((polyMul K.toCommRingObj (ev1 K r) y.2.1).coeff 0)))
          (K.neg (K.add ((polyMul K.toCommRingObj (ev2 K r) y.2.2.1).coeff 0)
            (K.neg ((polyMul K.toCommRingObj (ev2 K r) y.2.2.2).coeff 0)))) = _
      rw [polyMul_coeff0 K.toCommRingObj, polyMul_coeff0 K.toCommRingObj,
        polyMul_coeff0 K.toCommRingObj, polyMul_coeff0 K.toCommRingObj]
      have he1 : (ev1 K r).coeff 0 = ev0 K r := rfl
      have he2 : (ev2 K r).coeff 0 = ev0 K r := rfl
      rw [he1, he2, ← ring_mul_neg K.toCommRingObj, ← ring_mul_neg K.toCommRingObj,
        ← K.left_distrib, ← K.left_distrib, ← ring_mul_neg K.toCommRingObj, ← K.left_distrib]
      rfl
  }
  refine ⟨R, t1, t2, freeMod4 R, freeMod4 R, h1Mod K, h2Mod K, id4, id4, γ0, d0, d1,
    (fun _ => rfl), (fun _ => rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsInj γ0
    rw [isInj_iff_ker_zero]
    intro ⟨p1, p2, p3, p4⟩ hp
    have h1 : p1 = R.zero := congrArg Prod.fst hp
    have h2 : R.add p1 (R.mul t1 p2) = R.zero := congrArg (fun z => z.2.1) hp
    have h3 : R.add p1 (R.mul t2 p3) = R.zero := congrArg (fun z => z.2.2.1) hp
    have h4 : R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4) =
        R.zero := congrArg (fun z => z.2.2.2) hp
    have hp2 : p2 = R.zero := by
      rw [h1, R.zero_add] at h2
      exact ht1_inj p2 h2
    have hp3 : p3 = R.zero := by
      rw [h1, R.zero_add] at h3
      exact ht2_inj p3 h3
    have hp4 : p4 = R.zero := by
      rw [h1, hp2, hp3, ring_mul_zero R, ring_mul_zero R, R.zero_add, R.zero_add, R.zero_add] at h4
      have h4' : R.mul t1 (R.mul t2 p4) = R.zero := (R.mul_assoc t1 t2 p4).symm.trans h4
      exact ht2_inj p4 (ht1_inj _ h4')
    exact Prod.ext h1 (Prod.ext hp2 (Prod.ext hp3 hp4))
  · -- IsExact γ0 d0
    constructor
    · intro ⟨p1, p2, p3, p4⟩
      have c1 : ev1 K (R.add p1 (R.neg (R.add p1 (R.mul t1 p2)))) = polyZero K.toCommRingObj := by
        have heq : R.add p1 (R.neg (R.add p1 (R.mul t1 p2))) = R.mul t1 (R.neg p2) := by
          rw [ring_neg_add R, ← R.add_assoc, ring_add_right_neg R, R.zero_add, ring_mul_neg R]
        rw [heq, hev1_mul, hev1_t1]; exact ring_zero_mul (polyRing K.toCommRingObj) _
      have c2 : ev1 K (R.add (R.add p1 (R.mul t2 p3))
          (R.neg (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4)))) =
          polyZero K.toCommRingObj := by
        have heq : R.add (R.add p1 (R.mul t2 p3))
            (R.neg (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4))) =
            R.mul t1 (R.neg (R.add p2 (R.mul t2 p4))) := by
          apply ring_add_left_cancel R (c := R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4))
          rw [R.add_comm _ (R.add (R.add p1 (R.mul t2 p3)) _), R.add_assoc,
            R.add_left_neg, ring_add_zero R, ring_mul_neg R, R.left_distrib,
            ← R.mul_assoc t1 t2 p4, ring_neg_add R]
          change R.add p1 (R.mul t2 p3) =
            R.add (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul (R.mul t1 t2) p4))
              (R.add (R.neg (R.mul t1 p2)) (R.neg (R.mul (R.mul t1 t2) p4)))
          rw [R.add_comm (R.neg (R.mul t1 p2)), ← R.add_assoc _ (R.neg (R.mul (R.mul t1 t2) p4)),
            R.add_assoc (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)),
            ring_add_right_neg R, ring_add_zero R,
            R.add_assoc (R.add p1 (R.mul t1 p2)), R.add_comm (R.mul t2 p3),
            ← R.add_assoc (R.add p1 (R.mul t1 p2)), R.add_assoc p1,
            ring_add_right_neg R, ring_add_zero R]
        rw [heq, hev1_mul, hev1_t1]; exact ring_zero_mul (polyRing K.toCommRingObj) _
      have c3 : ev2 K (R.add p1 (R.neg (R.add p1 (R.mul t2 p3)))) = polyZero K.toCommRingObj := by
        have heq : R.add p1 (R.neg (R.add p1 (R.mul t2 p3))) = R.mul t2 (R.neg p3) := by
          rw [ring_neg_add R, ← R.add_assoc, ring_add_right_neg R, R.zero_add, ring_mul_neg R]
        rw [heq, hev2_mul, hev2_t2]; exact ring_zero_mul (polyRing K.toCommRingObj) _
      have c4 : ev2 K (R.add (R.add p1 (R.mul t1 p2))
          (R.neg (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4)))) =
          polyZero K.toCommRingObj := by
        have heq : R.add (R.add p1 (R.mul t1 p2))
            (R.neg (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4))) =
            R.mul t2 (R.neg (R.add p3 (R.mul t1 p4))) := by
          apply ring_add_left_cancel R (c := R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul t12 p4))
          rw [R.add_comm _ (R.add (R.add p1 (R.mul t1 p2)) _), R.add_assoc,
            R.add_left_neg, ring_add_zero R, ring_mul_neg R, R.left_distrib,
            ← R.mul_assoc t2 t1 p4, R.mul_comm t2 t1, ring_neg_add R]
          change R.add p1 (R.mul t1 p2) =
            R.add (R.add (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)) (R.mul (R.mul t1 t2) p4))
              (R.add (R.neg (R.mul t2 p3)) (R.neg (R.mul (R.mul t1 t2) p4)))
          rw [R.add_comm (R.neg (R.mul t2 p3)), ← R.add_assoc _ (R.neg (R.mul (R.mul t1 t2) p4)),
            R.add_assoc (R.add (R.add p1 (R.mul t1 p2)) (R.mul t2 p3)),
            ring_add_right_neg R, ring_add_zero R,
            R.add_assoc (R.add p1 (R.mul t1 p2)), ring_add_right_neg R, ring_add_zero R]
        rw [heq, hev2_mul, hev2_t2]; exact ring_zero_mul (polyRing K.toCommRingObj) _
      exact Prod.ext c1 (Prod.ext c2 (Prod.ext c3 c4))
    · intro ⟨x1, x2, x3, x4⟩ hx
      have h1 : ev1 K (R.add x1 (R.neg x2)) = polyZero K.toCommRingObj := congrArg Prod.fst hx
      have h2 : ev1 K (R.add x3 (R.neg x4)) = polyZero K.toCommRingObj := congrArg (fun z => z.2.1) hx
      have h3 : ev2 K (R.add x1 (R.neg x3)) = polyZero K.toCommRingObj := congrArg (fun z => z.2.2.1) hx
      have h4 : ev2 K (R.add x2 (R.neg x4)) = polyZero K.toCommRingObj := congrArg (fun z => z.2.2.2) hx
      let ba : R.carrier := R.add x2 (R.neg x1)
      have hba0 : ev1 K ba = polyZero K.toCommRingObj := by
        have hneg : ba = R.neg (R.add x1 (R.neg x2)) := by
          rw [ring_neg_add R, ring_neg_neg R, R.add_comm]
        have hba1 : ev1 K (R.add (R.add x1 (R.neg x2)) ba) = polyZero K.toCommRingObj := by
          rw [hneg, ring_add_right_neg R]; rfl
        rw [hev1_add, h1] at hba1
        exact ((polyRing K.toCommRingObj).zero_add _).symm.trans hba1
      let p1 : R.carrier := polyShift K1 ba
      have hp1 : R.mul t1 p1 = ba := poly_eq_mul_X_of_coeff0 K1 ba hba0
      let ca : R.carrier := R.add x3 (R.neg x1)
      have hca0 : ev2 K ca = polyZero K.toCommRingObj := by
        have hneg : ca = R.neg (R.add x1 (R.neg x3)) := by
          rw [ring_neg_add R, ring_neg_neg R, R.add_comm]
        have hca1 : ev2 K (R.add (R.add x1 (R.neg x3)) ca) = polyZero K.toCommRingObj := by
          rw [hneg, ring_add_right_neg R]
          exact poly_ext K.toCommRingObj (fun _ => rfl)
        rw [hev2_add, h3] at hca1
        exact ((polyRing K.toCommRingObj).zero_add _).symm.trans hca1
      rcases hdiv_t2 ca hca0 with ⟨p2, hp2⟩
      let r : R.carrier := R.add x4 (R.neg (R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2)))
      have hb_eq : R.add x1 (R.mul t1 p1) = x2 := by
        rw [hp1, R.add_comm x1, R.add_assoc, R.add_left_neg, ring_add_zero R]
      have hc_eq : R.add x1 (R.mul t2 p2) = x3 := by
        rw [hp2, R.add_comm x1, R.add_assoc, R.add_left_neg, ring_add_zero R]
      have hr_add : R.add r (R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2)) = x4 := by
        show R.add (R.add x4 (R.neg (R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2))))
          (R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2)) = x4
        rw [R.add_assoc, R.add_left_neg, ring_add_zero R]
      have hr_ev1 : ev1 K r = polyZero K.toCommRingObj := by
        have hsum : R.add (R.add x3 (R.neg x4)) r = R.neg (R.mul t1 p1) := by
          apply ring_add_left_cancel R (c := R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2))
          rw [R.add_comm _ (R.add _ r), R.add_assoc, hr_add,
            R.add_comm x1 (R.mul t1 p1), R.add_assoc (R.mul t1 p1) x1, hc_eq,
            R.add_comm (R.mul t1 p1) x3, R.add_assoc x3, R.add_left_neg, ring_add_zero R,
            R.add_assoc x3, ring_add_right_neg R, ring_add_zero R]
        have hsum1 := congrArg (ev1 K) hsum
        have ht1p1_0 : ev1 K (R.neg (R.mul t1 p1)) = polyZero K.toCommRingObj := by
          rw [← ring_mul_neg R, hev1_mul, hev1_t1]; exact ring_zero_mul (polyRing K.toCommRingObj) _
        rw [hev1_add, h2, ht1p1_0] at hsum1
        exact ((polyRing K.toCommRingObj).zero_add _).symm.trans hsum1
      let r1 : R.carrier := polyShift K1 r
      have hr1 : R.mul t1 r1 = r := poly_eq_mul_X_of_coeff0 K1 r hr_ev1
      have hr_ev2 : ev2 K r = polyZero K.toCommRingObj := by
        have hsum : R.add (R.add x2 (R.neg x4)) r = R.neg (R.mul t2 p2) := by
          apply ring_add_left_cancel R (c := R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2))
          rw [R.add_comm _ (R.add _ r), R.add_assoc, hr_add,
            hb_eq, R.add_assoc x2, R.add_left_neg, ring_add_zero R,
            R.add_assoc x2, ring_add_right_neg R, ring_add_zero R]
        have hsum2 := congrArg (ev2 K) hsum
        have ht2p2_0 : ev2 K (R.neg (R.mul t2 p2)) = polyZero K.toCommRingObj := by
          rw [← ring_mul_neg R, hev2_mul, hev2_t2]; exact ring_zero_mul (polyRing K.toCommRingObj) _
        rw [hev2_add, h4, ht2p2_0] at hsum2
        exact ((polyRing K.toCommRingObj).zero_add _).symm.trans hsum2
      have hr1_ev2 : ev2 K r1 = polyZero K.toCommRingObj := by
        apply polyMul_X_inj K.toCommRingObj
        rw [← hev2_t1, ← hev2_mul, hr1, hr_ev2]
      rcases hdiv_t2 r1 hr1_ev2 with ⟨p3, hp3⟩
      have hd_eq : R.add (R.add (R.add x1 (R.mul t1 p1)) (R.mul t2 p2)) (R.mul t12 p3) = x4 := by
        have h12 : R.mul t12 p3 = r := by
          rw [R.mul_assoc t1 t2 p3, hp3, hr1]
        rw [h12, R.add_comm _ r, R.add_assoc, R.add_left_neg, ring_add_zero R]
      exact ⟨(x1, p1, p2, p3), Prod.ext rfl (Prod.ext hb_eq (Prod.ext hc_eq hd_eq))⟩
  · -- IsExact d0 d1
    constructor
    · intro ⟨x1, x2, x3, x4⟩
      have hsym : ∀ (p q r s : K.carrier),
          K.add (K.add p (K.neg q)) (K.neg (K.add r (K.neg s))) =
          K.add (K.add p (K.neg r)) (K.neg (K.add q (K.neg s))) := fun p q r s => by
        rw [ring_neg_add K.toCommRingObj, ring_neg_add K.toCommRingObj,
          ring_neg_neg K.toCommRingObj,
          K.add_assoc p, K.add_assoc p,
          ← K.add_assoc (K.neg q), ← K.add_assoc (K.neg r),
          K.add_comm (K.neg q) (K.neg r)]
      change K.add (K.add (K.add (ev0 K x1) (K.neg (ev0 K x2)))
            (K.neg (K.add (ev0 K x3) (K.neg (ev0 K x4)))))
          (K.neg (K.add (K.add (ev0 K x1) (K.neg (ev0 K x3)))
            (K.neg (K.add (ev0 K x2) (K.neg (ev0 K x4)))))) = K.zero
      rw [hsym (ev0 K x1) (ev0 K x2) (ev0 K x3) (ev0 K x4), ring_add_right_neg K.toCommRingObj]
    · intro y hy
      -- Given (u1(0) - u2(0)) - (v1(0) - v2(0)) = 0, construct (0, -u1~, -v1~, d)
      let u1 := y.1
      let u2 := y.2.1
      let v1 := y.2.2.1
      let v2 := y.2.2.2
      have hcompat : K.add (u1.coeff 0) (v2.coeff 0) = K.add (u2.coeff 0) (v1.coeff 0) := by
        have hy' : K.add (K.add (u1.coeff 0) (K.neg (u2.coeff 0)))
            (K.neg (K.add (v1.coeff 0) (K.neg (v2.coeff 0)))) = K.zero := hy
        have h1 := congrArg (K.add (K.add (u2.coeff 0) (v1.coeff 0))) hy'
        rw [ring_add_zero K.toCommRingObj, ring_neg_add K.toCommRingObj,
          ring_neg_neg K.toCommRingObj] at h1
        have h4 : ∀ (p q r s : K.carrier),
            K.add (K.add q r) (K.add (K.add p (K.neg q)) (K.add (K.neg r) s)) = K.add p s :=
          fun p q r s => by
            have hmid : K.add (K.add q r) (K.add (K.add p (K.neg q)) (K.add (K.neg r) s)) =
                K.add (K.add q (K.add p (K.neg q))) (K.add r (K.add (K.neg r) s)) := by
              rw [K.add_assoc q r, ← K.add_assoc r (K.add p (K.neg q)),
                K.add_comm r (K.add p (K.neg q)), K.add_assoc (K.add p (K.neg q)) r,
                ← K.add_assoc q (K.add p (K.neg q))]
            rw [hmid, K.add_comm p (K.neg q), ← K.add_assoc q (K.neg q),
              ring_add_right_neg K.toCommRingObj, K.zero_add,
              ← K.add_assoc r (K.neg r), ring_add_right_neg K.toCommRingObj, K.zero_add]
        have hsimp := h4 (u1.coeff 0) (u2.coeff 0) (v1.coeff 0) (v2.coeff 0)
        rw [hsimp] at h1
        exact h1
      let a : Poly K1 := polyZero K1
      let b : Poly K1 := R.neg (lift1 K u1)
      let c : Poly K1 := R.neg (lift2 K v1)
      -- Want ev1(d) = -C(v1(0)) - u2, ev2(d) = -C(u1(0)) - v2.
      -- Set f = -(u2 + C(v1(0))) in K[t2], g = -(v2 + C(u1(0))) in K[t1].
      -- Then f(0) = -(u2(0) + v1(0)) = -(u1(0) + v2(0)) = g(0)!
      -- So d' := lift1 f + lift2 g - const(f(0)) satisfies ev1(d') = f and ev2(d') = g!
      let f : Poly K.toCommRingObj :=
        polyNeg K.toCommRingObj (polyAdd K.toCommRingObj u2 (polyC K.toCommRingObj (v1.coeff 0)))
      let g : Poly K.toCommRingObj :=
        polyNeg K.toCommRingObj (polyAdd K.toCommRingObj v2 (polyC K.toCommRingObj (u1.coeff 0)))
      let d' : Poly K1 :=
        R.add (R.add (lift1 K f) (lift2 K g)) (R.neg (lift1 K (polyC K.toCommRingObj (f.coeff 0))))
      have hfg0 : f.coeff 0 = g.coeff 0 := by
        change K.neg (K.add (u2.coeff 0) (v1.coeff 0)) = K.neg (K.add (v2.coeff 0) (u1.coeff 0))
        rw [K.add_comm (v2.coeff 0) (u1.coeff 0), hcompat]
      have hev1_neg : ∀ p : Poly K1, ev1 K (polyNeg K1 p) = polyNeg K.toCommRingObj (ev1 K p) := fun _ => rfl
      have hev2_neg : ∀ p : Poly K1, ev2 K (polyNeg K1 p) = polyNeg K.toCommRingObj (ev2 K p) := fun _ => rfl
      have h0nn : ∀ x : R.carrier, R.add R.zero (R.neg (R.neg x)) = x := fun x => by
        rw [R.zero_add, ring_neg_neg R]
      have hc1 : ev1 K (R.add a (R.neg b)) = u1 :=
        Eq.trans (congrArg (ev1 K) (h0nn (lift1 K u1))) rfl
      have hc3 : ev2 K (R.add a (R.neg c)) = v1 :=
        Eq.trans (congrArg (ev2 K) (h0nn (lift2 K v1))) (ev2_lift2 K v1)
      have hadd_neg_r : ∀ (x y : K1.carrier), K1.add (K1.add x y) (K1.neg y) = x := fun x y => by
        rw [K1.add_assoc, ring_add_right_neg K1, ring_add_zero K1]
      have hadd_neg_l : ∀ (x y : K1.carrier), K1.add (K1.add y x) (K1.neg y) = x := fun x y => by
        rw [K1.add_comm y x, K1.add_assoc, ring_add_right_neg K1, ring_add_zero K1]
      have hev1_d' : ev1 K d' = f := by
        change polyAdd K.toCommRingObj
          (polyAdd K.toCommRingObj (ev1 K (lift1 K f)) (ev1 K (lift2 K g)))
          (ev1 K (polyNeg K1 (lift1 K (polyC K.toCommRingObj (f.coeff 0))))) = f
        rw [ev1_lift1 K, ev1_lift2 K, hev1_neg, ev1_lift1 K, hfg0]
        exact hadd_neg_r f (polyC K.toCommRingObj (g.coeff 0))
      have hev2_d' : ev2 K d' = g := by
        change ev2 K (polyAdd K1 (polyAdd K1 (lift1 K f) (lift2 K g))
          (polyNeg K1 (lift1 K (polyC K.toCommRingObj (f.coeff 0))))) = g
        rw [ev2_add K, ev2_add K, ev2_lift1 K, ev2_lift2 K, hev2_neg, ev2_lift1 K]
        exact hadd_neg_l g (polyC K.toCommRingObj (f.coeff 0))
      have hcancel : ∀ (x y : K1.carrier),
          K1.add (K1.neg y) (K1.neg (K1.neg (K1.add x y))) = x := fun x y => by
        rw [ring_neg_neg K1, K1.add_comm x y, ← K1.add_assoc, K1.add_left_neg, K1.zero_add]
      have hc2 : ev1 K (R.add c (R.neg d')) = u2 := by
        change ev1 K (polyAdd K1 (polyNeg K1 (lift2 K v1)) (polyNeg K1 d')) = u2
        rw [ev1_add K, hev1_neg, ev1_lift2 K, hev1_neg, hev1_d']
        exact hcancel u2 (polyC K.toCommRingObj (v1.coeff 0))
      have hc4 : ev2 K (R.add b (R.neg d')) = v2 := by
        change ev2 K (polyAdd K1 (polyNeg K1 (lift1 K u1)) (polyNeg K1 d')) = v2
        rw [ev2_add K, hev2_neg, ev2_lift1 K, hev2_neg, hev2_d']
        exact hcancel v2 (polyC K.toCommRingObj (u1.coeff 0))
      exact ⟨(a, b, c, d'), Prod.ext hc1 (Prod.ext hc2 (Prod.ext hc3 hc4))⟩
  · -- IsSurj d1
    intro c
    let c' : K.carrier := c
    refine ⟨(polyC K.toCommRingObj c', polyZero K.toCommRingObj,
      polyZero K.toCommRingObj, polyZero K.toCommRingObj), ?_⟩
    have hneg0 : K.neg K.zero = K.zero := by
      have h := K.add_left_neg K.zero
      rw [ring_add_zero K.toCommRingObj] at h
      exact h
    change K.add (K.add c' (K.neg K.zero)) (K.neg (K.add K.zero (K.neg K.zero))) = c'
    rw [hneg0, K.zero_add, hneg0, ring_add_zero K.toCommRingObj, ring_add_zero K.toCommRingObj]
  · -- H0 is t1-torsion-free
    intro y hy
    exact Prod.ext (ht1_inj y.1 (congrArg Prod.fst hy))
      (Prod.ext (ht1_inj y.2.1 (congrArg (fun z => z.2.1) hy))
        (Prod.ext (ht1_inj y.2.2.1 (congrArg (fun z => z.2.2.1) hy))
          (ht1_inj y.2.2.2 (congrArg (fun z => z.2.2.2) hy))))
  · -- H0 is t2-torsion-free
    intro y hy
    exact Prod.ext (ht2_inj y.1 (congrArg Prod.fst hy))
      (Prod.ext (ht2_inj y.2.1 (congrArg (fun z => z.2.1) hy))
        (Prod.ext (ht2_inj y.2.2.1 (congrArg (fun z => z.2.2.1) hy))
          (ht2_inj y.2.2.2 (congrArg (fun z => z.2.2.2) hy))))
  · -- H1 is annihilated by t1 * t2
    intro y
    have h1 : ev1 K t12 = polyZero K.toCommRingObj := by
      rw [hev1_mul, hev1_t1]
      exact ring_zero_mul (polyRing K.toCommRingObj) _
    have h2 : ev2 K t12 = polyZero K.toCommRingObj := by
      rw [hev2_mul, hev2_t2]
      exact ring_mul_zero (polyRing K.toCommRingObj) _
    change (polyMul K.toCommRingObj (ev1 K t12) y.1,
      polyMul K.toCommRingObj (ev1 K t12) y.2.1,
      polyMul K.toCommRingObj (ev2 K t12) y.2.2.1,
      polyMul K.toCommRingObj (ev2 K t12) y.2.2.2) = _
    rw [h1, h2]
    have hz : ∀ p : Poly K.toCommRingObj,
        polyMul K.toCommRingObj (polyZero K.toCommRingObj) p = polyZero K.toCommRingObj :=
      ring_zero_mul (polyRing K.toCommRingObj)
    rw [hz, hz, hz, hz]
    rfl
  · -- H1 is NOT annihilated by t1
    refine ⟨(polyZero K.toCommRingObj, polyZero K.toCommRingObj,
      polyC K.toCommRingObj K.one, polyZero K.toCommRingObj), ?_⟩
    intro h
    have h3 : polyMul K.toCommRingObj (ev2 K t1) (polyC K.toCommRingObj K.one) =
        polyZero K.toCommRingObj := congrArg (fun z => z.2.2.1) h
    rw [hev2_t1] at h3
    have hc1 := congrArg (fun p => p.coeff 1) h3
    rw [polyMul_X K.toCommRingObj (polyC K.toCommRingObj K.one) 1] at hc1
    exact K.zero_ne_one hc1.symm
  · -- H1 is NOT annihilated by t2
    refine ⟨(polyC K.toCommRingObj K.one, polyZero K.toCommRingObj,
      polyZero K.toCommRingObj, polyZero K.toCommRingObj), ?_⟩
    intro h
    have h1 : polyMul K.toCommRingObj (ev1 K t2) (polyC K.toCommRingObj K.one) =
        polyZero K.toCommRingObj := congrArg Prod.fst h
    rw [hev1_t2] at h1
    have hc1 := congrArg (fun p => p.coeff 1) h1
    rw [polyMul_X K.toCommRingObj (polyC K.toCommRingObj K.one) 1] at hc1
    exact K.zero_ne_one hc1.symm
  · -- H2 is nonzero
    exact ⟨K.one, K.zero_ne_one.symm⟩
  · -- H2 is annihilated by t1
    intro y
    exact ring_zero_mul K.toCommRingObj y
  · -- H2 is annihilated by t2
    intro y
    exact ring_zero_mul K.toCommRingObj y

end ConcreteP1P1

end OMA.P_mo_263177

theorem OMA.solution : type_of% @OMA.S_mo_263177.main :=
  ⟨OMA.P_mo_263177.part1_general, OMA.P_mo_263177.part2_equiv, OMA.P_mo_263177.part3_p1p1⟩
