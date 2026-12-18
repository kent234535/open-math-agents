import OMAStatements.S_mo_263746

open OMA.S_mo_263746

/-! ## Private Proof Helpers -/

private def f2Field : DiscreteField Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  decEq := inferInstance
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide

section FieldHelpers

variable {K : Type} (F : DiscreteField K)

private lemma add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private lemma mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private lemma right_distrib (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private lemma add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private lemma mul_zero (a : K) : F.mul a F.zero = F.zero := by
  apply add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, add_zero F]

private lemma zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero F]

private lemma add_right_comm (a b c : K) :
    F.add (F.add a b) c = F.add (F.add a c) b := by
  rw [F.add_assoc, F.add_comm b c, ← F.add_assoc]

private lemma add_add_add_comm (a b c d : K) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [← F.add_assoc, add_right_comm F a b c, F.add_assoc]

private lemma fieldFinSum_congr : ∀ {n : Nat} {f g : Fin n → K},
    (∀ i, f i = g i) → fieldFinSum F n f = fieldFinSum F n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [fieldFinSum]
      rw [fieldFinSum_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private lemma fieldFinSum_zero : ∀ (n : Nat), fieldFinSum F n (fun _ => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by
      simp only [fieldFinSum]
      rw [fieldFinSum_zero n, F.zero_add]

private lemma fieldFinSum_add : ∀ {n : Nat} (f g : Fin n → K),
    fieldFinSum F n (fun i => F.add (f i) (g i)) =
      F.add (fieldFinSum F n f) (fieldFinSum F n g)
  | 0, _, _ => by simp only [fieldFinSum, F.zero_add]
  | n + 1, f, g => by
      simp only [fieldFinSum]
      rw [fieldFinSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
      exact add_add_add_comm F _ _ _ _

private lemma fieldFinSum_mul_left : ∀ {n : Nat} (c : K) (f : Fin n → K),
    F.mul c (fieldFinSum F n f) = fieldFinSum F n (fun i => F.mul c (f i))
  | 0, c, _ => by simp only [fieldFinSum, mul_zero F]
  | n + 1, c, f => by
      simp only [fieldFinSum]
      rw [F.left_distrib, fieldFinSum_mul_left c (fun i => f i.castSucc)]

private lemma fieldFinSum_mul_right : ∀ {n : Nat} (f : Fin n → K) (c : K),
    F.mul (fieldFinSum F n f) c = fieldFinSum F n (fun i => F.mul (f i) c)
  | 0, _, c => by simp only [fieldFinSum, zero_mul F]
  | n + 1, f, c => by
      simp only [fieldFinSum]
      rw [right_distrib F, fieldFinSum_mul_right (fun i => f i.castSucc) c]

private lemma fieldFinSum_swap : ∀ {m n : Nat} (f : Fin m → Fin n → K),
    fieldFinSum F m (fun i => fieldFinSum F n (fun j => f i j)) =
      fieldFinSum F n (fun j => fieldFinSum F m (fun i => f i j))
  | 0, n, _ => by
      simp only [fieldFinSum]
      exact (fieldFinSum_zero F n).symm
  | m + 1, n, f => by
      simp only [fieldFinSum]
      rw [fieldFinSum_swap (fun i j => f i.castSucc j)]
      rw [← fieldFinSum_add F]

private lemma fieldFinSum_eq_single : ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → K),
    (∀ i : Fin n, i ≠ i₀ → f i = F.zero) → fieldFinSum F n f = f i₀
  | 0, i₀, _, _ => Fin.elim0 i₀
  | n + 1, i₀, f, h => by
      simp only [fieldFinSum]
      rcases Decidable.em (i₀.val = n) with hlast | hlast
      · have hi₀ : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
        subst hi₀
        have hz : fieldFinSum F n (fun i => f i.castSucc) = F.zero := by
          rw [fieldFinSum_congr F (g := fun _ => F.zero)]
          · exact fieldFinSum_zero F n
          · intro i
            apply h i.castSucc
            intro heq
            have : i.val = n := congrArg Fin.val heq
            omega
        rw [hz, F.zero_add]
      · have hlt : i₀.val < n := by omega
        let j₀ : Fin n := ⟨i₀.val, hlt⟩
        have hj₀ : j₀.castSucc = i₀ := Fin.ext rfl
        have hlast0 : f ⟨n, Nat.lt_succ_self n⟩ = F.zero := by
          apply h
          intro heq
          exact hlast (congrArg Fin.val heq).symm
        rw [hlast0, add_zero F]
        rw [fieldFinSum_eq_single j₀ (fun i => f i.castSucc)]
        · rw [hj₀]
        · intro i hi
          apply h i.castSucc
          intro heq
          apply hi
          exact Fin.ext (by simpa [j₀] using congrArg Fin.val heq)

/-- Natural-number indexed sum $\sum_{j=0}^{m-1} g(j)$. -/
private def natSum (g : Nat → K) : Nat → K
  | 0 => F.zero
  | m + 1 => F.add (natSum g m) (g m)

private lemma natSum_congr {g₁ g₂ : Nat → K} : ∀ {m : Nat},
    (∀ j, j < m → g₁ j = g₂ j) → natSum F g₁ m = natSum F g₂ m
  | 0, _ => rfl
  | m + 1, h => by
      simp only [natSum]
      rw [natSum_congr (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

private lemma natSum_add (g₁ g₂ : Nat → K) : ∀ (m : Nat),
    natSum F (fun j => F.add (g₁ j) (g₂ j)) m = F.add (natSum F g₁ m) (natSum F g₂ m)
  | 0 => by simp only [natSum, F.zero_add]
  | m + 1 => by
      simp only [natSum]
      rw [natSum_add g₁ g₂ m]
      exact add_add_add_comm F _ _ _ _

private lemma natSum_mul_left (c : K) (g : Nat → K) : ∀ (m : Nat),
    F.mul c (natSum F g m) = natSum F (fun j => F.mul c (g j)) m
  | 0 => by simp only [natSum, mul_zero F]
  | m + 1 => by
      simp only [natSum]
      rw [F.left_distrib, natSum_mul_left c g m]

private lemma natSum_mul_right (g : Nat → K) (c : K) : ∀ (m : Nat),
    F.mul (natSum F g m) c = natSum F (fun j => F.mul (g j) c) m
  | 0 => by simp only [natSum, zero_mul F]
  | m + 1 => by
      simp only [natSum]
      rw [right_distrib F, natSum_mul_right g c m]

/-- Triangular double-sum identity:
$\sum_{t=0}^{M} \sum_{i=0}^{t} T(i, t-i) = \sum_{i=0}^{M} \sum_{j=0}^{M-i} T(i, j)$. -/
private lemma natSum_tri_swap (T : Nat → Nat → K) : ∀ (M : Nat),
    natSum F (fun t => natSum F (fun i => T i (t - i)) (t + 1)) (M + 1) =
    natSum F (fun i => natSum F (fun j => T i j) (M - i + 1)) (M + 1)
  | 0 => by
      simp only [natSum, Nat.sub_self, F.zero_add]
  | M + 1 => by
      have ih := natSum_tri_swap T M
      change F.add (natSum F (fun t => natSum F (fun i => T i (t - i)) (t + 1)) (M + 1))
                   (natSum F (fun i => T i (M + 1 - i)) (M + 2)) =
             F.add (natSum F (fun i => natSum F (fun j => T i j) (M + 1 - i + 1)) (M + 1))
                   (natSum F (fun j => T (M + 1) j) (M + 1 - (M + 1) + 1))
      rw [ih]
      have hsplit : natSum F (fun i => natSum F (fun j => T i j) (M + 1 - i + 1)) (M + 1) =
          F.add (natSum F (fun i => natSum F (fun j => T i j) (M - i + 1)) (M + 1))
                (natSum F (fun i => T i (M + 1 - i)) (M + 1)) := by
        rw [← natSum_add F]
        apply natSum_congr F
        intro i hi
        have hstep : M + 1 - i + 1 = (M - i + 1) + 1 := by omega
        rw [hstep]
        simp only [natSum]
        have hidx : M - i + 1 = M + 1 - i := by omega
        rw [hidx]
      rw [hsplit]
      have hlast : natSum F (fun j => T (M + 1) j) (M + 1 - (M + 1) + 1) =
          T (M + 1) (M + 1 - (M + 1)) := by
        simp only [Nat.sub_self, natSum, F.zero_add]
      rw [hlast]
      have hstep : natSum F (fun i => T i (M + 1 - i)) (M + 2) =
          F.add (natSum F (fun i => T i (M + 1 - i)) (M + 1)) (T (M + 1) (M + 1 - (M + 1))) := rfl
      rw [hstep, F.add_assoc]

end FieldHelpers

/-! ### Part 1 Proofs: Schur's Lemma & Trivial Gauge Action -/

private lemma schur_scalar {K : Type} {F : DiscreteField K}
    (sys : BundleEndSystem K F) (hst : IsSlopeStable sys.bundle) :
    ∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd := by
  intro f
  obtain ⟨c, hni⟩ := sys.hasEigenvalue f
  rcases sys.endTrichotomy (sys.subEnd f (sys.smulEnd c sys.idEnd)) with
    hz | hiso | ⟨S₁, S₂, hrk, hdeg⟩
  · exact ⟨c, (sys.sub_zero_iff f (sys.smulEnd c sys.idEnd)).mp hz⟩
  · exact False.elim (hni hiso)
  · have h1 : (sys.bundle.subInv S₁).deg * (sys.bundle.inv.rk : Int) <
        sys.bundle.inv.deg * ((sys.bundle.subInv S₁).rk : Int) := hst S₁
    have h2 : (sys.bundle.subInv S₂).deg * (sys.bundle.inv.rk : Int) <
        sys.bundle.inv.deg * ((sys.bundle.subInv S₂).rk : Int) := hst S₂
    have hsum :
        ((sys.bundle.subInv S₁).deg + (sys.bundle.subInv S₂).deg) * (sys.bundle.inv.rk : Int) <
        sys.bundle.inv.deg * (((sys.bundle.subInv S₁).rk : Int) + ((sys.bundle.subInv S₂).rk : Int)) := by
      rw [Int.add_mul, Int.mul_add]
      omega
    have hrk' : ((sys.bundle.subInv S₁).rk : Int) + ((sys.bundle.subInv S₂).rk : Int) =
        (sys.bundle.inv.rk : Int) := by omega
    rw [hrk'] at hsum
    have hge :
        sys.bundle.inv.deg * (sys.bundle.inv.rk : Int) ≤
        ((sys.bundle.subInv S₁).deg + (sys.bundle.subInv S₂).deg) * (sys.bundle.inv.rk : Int) := by
      have hrpos : (0 : Int) ≤ (sys.bundle.inv.rk : Int) := by
        have := sys.bundle.inv.rk_pos
        omega
      exact Int.mul_le_mul_of_nonneg_right hdeg hrpos
    exact False.elim (by omega)

private lemma stable_gauge_equiv_iff {K : Type} {F : DiscreteField K}
    (sys : BundleEndSystem K F) (hst : IsSlopeStable sys.bundle)
    (Φ₁ Φ₂ : sys.HiggsSpace) :
    HiggsGaugeEquiv sys Φ₁ Φ₂ ↔ Φ₁ = Φ₂ := by
  constructor
  · rintro ⟨g, hg, hact⟩
    obtain ⟨c, rfl⟩ := schur_scalar sys hst g
    rw [sys.conj_scalar c hg Φ₁] at hact
    exact hact
  · intro heq
    subst heq
    exact ⟨sys.smulEnd F.one sys.idEnd, sys.one_isIso, sys.conj_scalar F.one sys.one_isIso Φ₁⟩

/-! ### Part 2 Proofs: Laurent Series Ring Laws & Gauge-Invariant Valuative Failure -/

section LaurentHelpers

variable {K : Type} (F : DiscreteField K)

private lemma lsEq_symm {f g : LaurentSeries K F} (h : LSEq f g) : LSEq g f :=
  fun n => (h n).symm

private lemma lsEq_trans {f g h : LaurentSeries K F} (h1 : LSEq f g) (h2 : LSEq g h) :
    LSEq f h :=
  fun n => (h1 n).trans (h2 n)

private lemma lsConvSum_eq_natSum (f g : LaurentSeries K F) (a n : Int) :
    ∀ m : Nat, lsConvSum f g a n m =
      natSum F (fun j => F.mul (f.coeff (a + (j : Int))) (g.coeff (n - (a + (j : Int))))) m
  | 0 => rfl
  | m + 1 => by
      simp only [lsConvSum, natSum]
      rw [lsConvSum_eq_natSum f g a n m]

private lemma lsConvSum_congr {f₁ f₂ g₁ g₂ : LaurentSeries K F}
    (hf : LSEq f₁ f₂) (hg : LSEq g₁ g₂) (a n : Int) :
    ∀ m : Nat, lsConvSum f₁ g₁ a n m = lsConvSum f₂ g₂ a n m
  | 0 => rfl
  | m + 1 => by
      simp only [lsConvSum]
      rw [lsConvSum_congr hf hg a n m, hf _, hg _]

private lemma lsConvSum_zero_head (f g : LaurentSeries K F) (a n : Int)
    (h0 : f.coeff a = F.zero) :
    ∀ m : Nat, lsConvSum f g a n (m + 1) = lsConvSum f g (a + 1) n m
  | 0 => by
      simp only [lsConvSum, Int.ofNat_zero, Int.add_zero, h0, zero_mul F, F.zero_add]
  | m + 1 => by
      change F.add (lsConvSum f g a n (m + 1))
          (F.mul (f.coeff (a + ((m + 1 : Nat) : Int))) (g.coeff (n - (a + ((m + 1 : Nat) : Int))))) =
        F.add (lsConvSum f g (a + 1) n m)
          (F.mul (f.coeff (a + 1 + (m : Int))) (g.coeff (n - (a + 1 + (m : Int)))))
      rw [lsConvSum_zero_head f g a n h0 m]
      have hidx : a + ((m + 1 : Nat) : Int) = a + 1 + (m : Int) := by omega
      rw [hidx]

private lemma lsConvSum_drop_head (f g : LaurentSeries K F) (a n : Int) :
    ∀ (k m : Nat), (∀ j : Nat, j < k → f.coeff (a + (j : Int)) = F.zero) →
      lsConvSum f g a n (m + k) = lsConvSum f g (a + (k : Int)) n m
  | 0, m, _ => by
      simp only [Nat.add_zero, Int.ofNat_zero, Int.add_zero]
  | k + 1, m, h => by
      have h0 : f.coeff a = F.zero := by
        simpa using h 0 (Nat.zero_lt_succ k)
      have hstep : lsConvSum f g a n (m + (k + 1)) = lsConvSum f g (a + 1) n (m + k) := by
        rw [← Nat.add_assoc]
        exact lsConvSum_zero_head F f g a n h0 (m + k)
      rw [hstep]
      have hrec := lsConvSum_drop_head f g (a + 1) n k m (fun j hj => by
        have h1 := h (j + 1) (Nat.succ_lt_succ hj)
        have hidx : a + ((j + 1 : Nat) : Int) = a + 1 + (j : Int) := by omega
        rwa [← hidx])
      rw [hrec]
      have hidx : a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) := by omega
      rw [hidx]

private lemma lsConvSum_drop_tail (f g : LaurentSeries K F) (a n : Int) :
    ∀ (m k : Nat), (∀ j : Nat, j < k → g.coeff (n - (a + ((m + j : Nat) : Int))) = F.zero) →
      lsConvSum f g a n (m + k) = lsConvSum f g a n m
  | m, 0, _ => by simp only [Nat.add_zero]
  | m, k + 1, h => by
      rw [← Nat.add_assoc]
      simp only [lsConvSum]
      have hlast : g.coeff (n - (a + ((m + k : Nat) : Int))) = F.zero :=
        h k (Nat.lt_succ_self k)
      rw [hlast, mul_zero F, add_zero F]
      exact lsConvSum_drop_tail f g a n m k (fun j hj => h j (Nat.lt_succ_of_lt hj))

private lemma lsMul_coeff_window (f g : LaurentSeries K F) (a b n : Int)
    (ha : a ≤ f.minDeg) (hb : b ≤ g.minDeg) (hab : a + b ≤ n) :
    (lsMul f g).coeff n = lsConvSum f g a n ((n - a - b).toNat + 1) := by
  simp only [lsMul]
  rcases Decidable.em (n < f.minDeg + g.minDeg) with hlt | hlt
  · simp only [hlt, ↓reduceIte]
    symm
    have hzero : ∀ (m : Nat),
        (∀ j : Nat, j < m →
          F.mul (f.coeff (a + (j : Int))) (g.coeff (n - (a + (j : Int)))) = F.zero) →
        lsConvSum f g a n m = F.zero := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [lsConvSum]
        rw [ih (fun j hj => hm j (Nat.lt_succ_of_lt hj)), hm m (Nat.lt_succ_self m), F.zero_add]
    apply hzero
    intro j _
    rcases Decidable.em (a + (j : Int) < f.minDeg) with h1 | h1
    · rw [f.vanish_below _ h1, zero_mul F]
    · have h2 : n - (a + (j : Int)) < g.minDeg := by omega
      rw [g.vanish_below _ h2, mul_zero F]
  · simp only [hlt, ↓reduceIte]
    let k1 : Nat := (f.minDeg - a).toNat
    let k2 : Nat := (g.minDeg - b).toNat
    let m0 : Nat := (n - f.minDeg - g.minDeg).toNat + 1
    have hlen : (n - a - b).toNat + 1 = (m0 + k2) + k1 := by omega
    rw [hlen]
    rw [lsConvSum_drop_head F f g a n k1 (m0 + k2) (fun j hj =>
      f.vanish_below _ (by omega))]
    have ha1 : a + (k1 : Int) = f.minDeg := by omega
    rw [ha1]
    rw [lsConvSum_drop_tail F f g f.minDeg n m0 k2 (fun j hj =>
      g.vanish_below _ (by omega))]

private lemma lsConvSum_rev (f g : LaurentSeries K F) (a b n : Int) :
    ∀ m : Nat, a + b + (m : Int) = n + 1 →
      lsConvSum f g a n m = lsConvSum g f b n m := by
  intro m
  induction m generalizing a b with
  | zero => intro _; rfl
  | succ m ih =>
    intro hsum
    have hsplit : ∀ (p q : LaurentSeries K F) (c : Int) (k : Nat),
        lsConvSum p q c n (k + 1) =
          F.add (F.mul (p.coeff c) (q.coeff (n - c))) (lsConvSum p q (c + 1) n k) := by
      intro p q c k
      induction k with
      | zero =>
        simp only [lsConvSum, Int.ofNat_zero, Int.add_zero, F.zero_add, add_zero F]
      | succ k ihk =>
        change F.add (lsConvSum p q c n (k + 1))
            (F.mul (p.coeff (c + ((k + 1 : Nat) : Int))) (q.coeff (n - (c + ((k + 1 : Nat) : Int))))) =
          F.add (F.mul (p.coeff c) (q.coeff (n - c)))
            (F.add (lsConvSum p q (c + 1) n k)
              (F.mul (p.coeff (c + 1 + (k : Int))) (q.coeff (n - (c + 1 + (k : Int))))))
        rw [ihk, F.add_assoc]
        have hidx : c + ((k + 1 : Nat) : Int) = c + 1 + (k : Int) := by omega
        rw [hidx]
    rw [hsplit g f b m]
    simp only [lsConvSum]
    rw [ih a (b + 1) (by omega), F.add_comm]
    have hidx1 : a + (m : Int) = n - b := by omega
    have hidx2 : n - (a + (m : Int)) = b := by omega
    rw [hidx2, hidx1, F.mul_comm]

private lemma lsMul_comm (f g : LaurentSeries K F) :
    LSEq (lsMul f g) (lsMul g f) := by
  intro n
  rcases Decidable.em (n < f.minDeg + g.minDeg) with hlt | hlt
  · have hlt' : n < g.minDeg + f.minDeg := by omega
    simp only [lsMul, hlt, hlt', ↓reduceIte]
  · have hge : f.minDeg + g.minDeg ≤ n := by omega
    have hge' : g.minDeg + f.minDeg ≤ n := by omega
    rw [lsMul_coeff_window F f g f.minDeg g.minDeg n (Int.le_refl _) (Int.le_refl _) hge]
    rw [lsMul_coeff_window F g f g.minDeg f.minDeg n (Int.le_refl _) (Int.le_refl _) hge']
    have hlen : (n - f.minDeg - g.minDeg).toNat + 1 = (n - g.minDeg - f.minDeg).toNat + 1 := by omega
    rw [← hlen]
    exact lsConvSum_rev F f g f.minDeg g.minDeg n ((n - f.minDeg - g.minDeg).toNat + 1) (by omega)

private lemma lsMul_congr {f₁ f₂ g₁ g₂ : LaurentSeries K F}
    (hf : LSEq f₁ f₂) (hg : LSEq g₁ g₂) :
    LSEq (lsMul f₁ g₁) (lsMul f₂ g₂) := by
  intro n
  let a := min f₁.minDeg f₂.minDeg
  let b := min g₁.minDeg g₂.minDeg
  rcases Decidable.em (a + b ≤ n) with hab | hab
  · rw [lsMul_coeff_window F f₁ g₁ a b n (by omega) (by omega) hab]
    rw [lsMul_coeff_window F f₂ g₂ a b n (by omega) (by omega) hab]
    exact lsConvSum_congr F hf hg a n _
  · have h1 : n < f₁.minDeg + g₁.minDeg := by omega
    have h2 : n < f₂.minDeg + g₂.minDeg := by omega
    simp only [lsMul, h1, h2, ↓reduceIte]

private lemma lsConvSum_add_right (f g₁ g₂ : LaurentSeries K F) (a n : Int) :
    ∀ m : Nat, lsConvSum f (lsAdd g₁ g₂) a n m =
      F.add (lsConvSum f g₁ a n m) (lsConvSum f g₂ a n m)
  | 0 => by simp only [lsConvSum, F.zero_add]
  | m + 1 => by
      change F.add (lsConvSum f (lsAdd g₁ g₂) a n m)
          (F.mul (f.coeff (a + (m : Int))) (F.add (g₁.coeff (n - (a + (m : Int)))) (g₂.coeff (n - (a + (m : Int)))))) =
        F.add (F.add (lsConvSum f g₁ a n m) (F.mul (f.coeff (a + (m : Int))) (g₁.coeff (n - (a + (m : Int))))))
          (F.add (lsConvSum f g₂ a n m) (F.mul (f.coeff (a + (m : Int))) (g₂.coeff (n - (a + (m : Int))))))
      rw [lsConvSum_add_right f g₁ g₂ a n m, F.left_distrib]
      exact add_add_add_comm F _ _ _ _

private lemma lsMul_add_left (f g₁ g₂ : LaurentSeries K F) :
    LSEq (lsMul f (lsAdd g₁ g₂)) (lsAdd (lsMul f g₁) (lsMul f g₂)) := by
  intro n
  let a := f.minDeg
  let b := min g₁.minDeg g₂.minDeg
  rcases Decidable.em (a + b ≤ n) with hab | hab
  · have h0 : (lsMul f (lsAdd g₁ g₂)).coeff n =
        lsConvSum f (lsAdd g₁ g₂) a n ((n - a - b).toNat + 1) :=
      lsMul_coeff_window F f (lsAdd g₁ g₂) a b n (Int.le_refl _) (by simp [lsAdd, b]) hab
    have h1 : (lsMul f g₁).coeff n = lsConvSum f g₁ a n ((n - a - b).toNat + 1) :=
      lsMul_coeff_window F f g₁ a b n (Int.le_refl _) (by omega) hab
    have h2 : (lsMul f g₂).coeff n = lsConvSum f g₂ a n ((n - a - b).toNat + 1) :=
      lsMul_coeff_window F f g₂ a b n (Int.le_refl _) (by omega) hab
    change (lsMul f (lsAdd g₁ g₂)).coeff n = F.add ((lsMul f g₁).coeff n) ((lsMul f g₂).coeff n)
    rw [h0, h1, h2]
    exact lsConvSum_add_right F f g₁ g₂ a n _
  · have h0 : n < f.minDeg + min g₁.minDeg g₂.minDeg := by omega
    have h1 : n < f.minDeg + g₁.minDeg := by omega
    have h2 : n < f.minDeg + g₂.minDeg := by omega
    simp only [lsAdd, lsMul, h0, h1, h2, ↓reduceIte, F.zero_add]

private lemma lsMul_add_right (f₁ f₂ g : LaurentSeries K F) :
    LSEq (lsMul (lsAdd f₁ f₂) g) (lsAdd (lsMul f₁ g) (lsMul f₂ g)) := by
  intro n
  calc (lsMul (lsAdd f₁ f₂) g).coeff n
      = (lsMul g (lsAdd f₁ f₂)).coeff n := lsMul_comm F _ _ n
    _ = (lsAdd (lsMul g f₁) (lsMul g f₂)).coeff n := lsMul_add_left F g f₁ f₂ n
    _ = F.add ((lsMul f₁ g).coeff n) ((lsMul f₂ g).coeff n) := by
          simp only [lsAdd]
          rw [lsMul_comm F g f₁ n, lsMul_comm F g f₂ n]

private lemma lsMul_zero_left (f : LaurentSeries K F) :
    LSEq (lsMul (lsZero F) f) (lsZero F) := by
  intro n
  change (if n < 0 + f.minDeg then F.zero else lsConvSum (lsZero F) f 0 n ((n - 0 - f.minDeg).toNat + 1)) = F.zero
  rcases Decidable.em (n < 0 + f.minDeg) with h | h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hconv : ∀ m : Nat, lsConvSum (lsZero F) f 0 n m = F.zero := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        change F.add (lsConvSum (lsZero F) f 0 n m) (F.mul F.zero _) = F.zero
        rw [ih, zero_mul F, F.zero_add]
    exact hconv _

private lemma lsMul_one_left (f : LaurentSeries K F) :
    LSEq (lsMul (lsConst F F.one) f) f := by
  intro n
  rcases Decidable.em (n < f.minDeg) with hlt | hlt
  · have h1 : n < (lsConst F F.one).minDeg + f.minDeg := by simp only [lsConst]; omega
    simp only [lsMul, h1, ↓reduceIte]
    exact (f.vanish_below n hlt).symm
  · have hge : (lsConst F F.one).minDeg + f.minDeg ≤ n := by simp only [lsConst]; omega
    rw [lsMul_coeff_window F (lsConst F F.one) f 0 f.minDeg n (by simp [lsConst]) (Int.le_refl _) hge]
    have hlen : (n - 0 - f.minDeg).toNat + 1 = 1 + (n - 0 - f.minDeg).toNat := by omega
    rw [hlen]
    have htail : ∀ (k : Nat),
        lsConvSum (lsConst F F.one) f 0 n (1 + k) =
          lsConvSum (lsConst F F.one) f 0 n 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc]
        simp only [lsConvSum, lsConst]
        have hne : (0 : Int) + ((1 + k : Nat) : Int) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, zero_mul F, add_zero F]
        exact ih
    rw [htail]
    simp only [lsConvSum, lsConst, Int.ofNat_zero, Int.add_zero, ↓reduceIte, Int.sub_zero,
      F.zero_add, F.one_mul]

private lemma lsMul_assoc (f g h : LaurentSeries K F) :
    LSEq (lsMul (lsMul f g) h) (lsMul f (lsMul g h)) := by
  intro n
  let a := f.minDeg
  let b := g.minDeg
  let c := h.minDeg
  rcases Decidable.em (n < a + b + c) with hlt | hlt
  · have h1 : n < f.minDeg + g.minDeg + h.minDeg := by omega
    have h2 : n < f.minDeg + (g.minDeg + h.minDeg) := by omega
    simp only [lsMul, h1, h2, ↓reduceIte]
  · let M : Nat := (n - a - b - c).toNat
    have hn : n = a + b + c + (M : Int) := by omega
    have h1 : (lsMul f g).minDeg + h.minDeg ≤ n := by simp only [lsMul]; omega
    have h2 : f.minDeg + (lsMul g h).minDeg ≤ n := by simp only [lsMul]; omega
    have hlhs : (lsMul (lsMul f g) h).coeff n =
        natSum F (fun t =>
          natSum F (fun i =>
            F.mul (F.mul (f.coeff (a + (i : Int))) (g.coeff (b + ((t - i : Nat) : Int))))
                  (h.coeff (c + ((M - t : Nat) : Int)))) (t + 1)) (M + 1) := by
      rw [lsMul_coeff_window F (lsMul f g) h (a + b) c n (by simp [lsMul, a, b]) (Int.le_refl _) (by omega)]
      have hlen : (n - (a + b) - c).toNat + 1 = M + 1 := by omega
      rw [hlen, lsConvSum_eq_natSum F]
      apply natSum_congr F
      intro t ht
      have ht_ge : a + b ≤ a + b + (t : Int) := by omega
      rw [lsMul_coeff_window F f g a b (a + b + (t : Int)) (Int.le_refl _) (Int.le_refl _) ht_ge]
      have hlen2 : (a + b + (t : Int) - a - b).toNat + 1 = t + 1 := by omega
      rw [hlen2, lsConvSum_eq_natSum F, natSum_mul_right F]
      apply natSum_congr F
      intro i hi
      have hi1 : a + b + (t : Int) - (a + (i : Int)) = b + ((t - i : Nat) : Int) := by omega
      have hi2 : n - (a + b + (t : Int)) = c + ((M - t : Nat) : Int) := by omega
      rw [hi1, hi2]
    have hrhs : (lsMul f (lsMul g h)).coeff n =
        natSum F (fun i =>
          natSum F (fun j =>
            F.mul (F.mul (f.coeff (a + (i : Int))) (g.coeff (b + (j : Int))))
                  (h.coeff (c + ((M - i - j : Nat) : Int)))) (M - i + 1)) (M + 1) := by
      rw [lsMul_coeff_window F f (lsMul g h) a (b + c) n (Int.le_refl _) (by simp [lsMul, b, c]) (by omega)]
      have hlen : (n - a - (b + c)).toNat + 1 = M + 1 := by omega
      rw [hlen, lsConvSum_eq_natSum F]
      apply natSum_congr F
      intro i hi
      have hi_ge : b + c ≤ n - (a + (i : Int)) := by omega
      rw [lsMul_coeff_window F g h b c (n - (a + (i : Int))) (Int.le_refl _) (Int.le_refl _) hi_ge]
      have hlen2 : (n - (a + (i : Int)) - b - c).toNat + 1 = M - i + 1 := by omega
      rw [hlen2, lsConvSum_eq_natSum F, natSum_mul_left F]
      apply natSum_congr F
      intro j hj
      have hj1 : n - (a + (i : Int)) - (b + (j : Int)) = c + ((M - i - j : Nat) : Int) := by omega
      rw [hj1, F.mul_assoc]
    rw [hlhs, hrhs]
    let T : Nat → Nat → K := fun i j =>
      F.mul (F.mul (f.coeff (a + (i : Int))) (g.coeff (b + (j : Int))))
            (h.coeff (c + ((M - (i + j) : Nat) : Int)))
    have hL : natSum F (fun t =>
          natSum F (fun i =>
            F.mul (F.mul (f.coeff (a + (i : Int))) (g.coeff (b + ((t - i : Nat) : Int))))
                  (h.coeff (c + ((M - t : Nat) : Int)))) (t + 1)) (M + 1) =
        natSum F (fun t => natSum F (fun i => T i (t - i)) (t + 1)) (M + 1) := by
      apply natSum_congr F
      intro t ht
      apply natSum_congr F
      intro i hi
      simp only [T]
      have hadd : i + (t - i) = t := by omega
      rw [hadd]
    have hR : natSum F (fun i =>
          natSum F (fun j =>
            F.mul (F.mul (f.coeff (a + (i : Int))) (g.coeff (b + (j : Int))))
                  (h.coeff (c + ((M - i - j : Nat) : Int)))) (M - i + 1)) (M + 1) =
        natSum F (fun i => natSum F (fun j => T i j) (M - i + 1)) (M + 1) := by
      apply natSum_congr F
      intro i hi
      apply natSum_congr F
      intro j hj
      simp only [T]
      have hsub : M - i - j = M - (i + j) := by omega
      rw [hsub]
    rw [hL, hR]
    exact natSum_tri_swap F T M

private lemma lsFinSum_coeff : ∀ {n : Nat} (f : Fin n → LaurentSeries K F) (d : Int),
    (lsFinSum F n f).coeff d = fieldFinSum F n (fun i => (f i).coeff d)
  | 0, _, _ => rfl
  | n + 1, f, d => by
      simp only [lsFinSum, lsAdd, fieldFinSum]
      rw [lsFinSum_coeff (fun i => f i.castSucc) d]

private lemma lsFinSum_congr {n : Nat} {f g : Fin n → LaurentSeries K F}
    (h : ∀ i, LSEq (f i) (g i)) : LSEq (lsFinSum F n f) (lsFinSum F n g) := by
  intro d
  rw [lsFinSum_coeff F f d, lsFinSum_coeff F g d]
  exact fieldFinSum_congr F (fun i => h i d)

private lemma lsFinSum_mul_left : ∀ {n : Nat} (c : LaurentSeries K F)
    (f : Fin n → LaurentSeries K F),
    LSEq (lsMul c (lsFinSum F n f)) (lsFinSum F n (fun i => lsMul c (f i)))
  | 0, c, _ => by
      simp only [lsFinSum]
      exact lsEq_trans F (lsMul_comm F c (lsZero F)) (lsMul_zero_left F c)
  | n + 1, c, f => by
      simp only [lsFinSum]
      intro d
      rw [lsMul_add_left F c _ _ d]
      simp only [lsAdd]
      rw [lsFinSum_mul_left c (fun i => f i.castSucc) d]

private lemma lsFinSum_mul_right : ∀ {n : Nat} (f : Fin n → LaurentSeries K F)
    (c : LaurentSeries K F),
    LSEq (lsMul (lsFinSum F n f) c) (lsFinSum F n (fun i => lsMul (f i) c))
  | 0, _, c => by
      simp only [lsFinSum]
      exact lsMul_zero_left F c
  | n + 1, f, c => by
      simp only [lsFinSum]
      intro d
      rw [lsMul_add_right F _ _ c d]
      simp only [lsAdd]
      rw [lsFinSum_mul_right (fun i => f i.castSucc) c d]

private lemma lsFinSum_swap {m n : Nat} (f : Fin m → Fin n → LaurentSeries K F) :
    LSEq (lsFinSum F m (fun i => lsFinSum F n (fun j => f i j)))
         (lsFinSum F n (fun j => lsFinSum F m (fun i => f i j))) := by
  intro d
  rw [lsFinSum_coeff F, lsFinSum_coeff F]
  have h1 : fieldFinSum F m (fun i => (lsFinSum F n (fun j => f i j)).coeff d) =
      fieldFinSum F m (fun i => fieldFinSum F n (fun j => (f i j).coeff d)) :=
    fieldFinSum_congr F (fun i => lsFinSum_coeff F (fun j => f i j) d)
  have h2 : fieldFinSum F n (fun j => (lsFinSum F m (fun i => f i j)).coeff d) =
      fieldFinSum F n (fun j => fieldFinSum F m (fun i => (f i j).coeff d)) :=
    fieldFinSum_congr F (fun j => lsFinSum_coeff F (fun i => f i j) d)
  rw [h1, h2]
  exact fieldFinSum_swap F (fun i j => (f i j).coeff d)

private def matTraceLS {r : Nat} (A : Mat r (LaurentSeries K F)) : LaurentSeries K F :=
  lsFinSum F r (fun i => A i i)

private lemma matTraceLS_congr {r : Nat} {A B : Mat r (LaurentSeries K F)}
    (h : MatLSEq A B) : LSEq (matTraceLS F A) (matTraceLS F B) :=
  lsFinSum_congr F (fun i => h i i)

private lemma matMulLS_congr {r : Nat} {A₁ A₂ B₁ B₂ : Mat r (LaurentSeries K F)}
    (hA : MatLSEq A₁ A₂) (hB : MatLSEq B₁ B₂) :
    MatLSEq (matMulLS F A₁ B₁) (matMulLS F A₂ B₂) :=
  fun i j => lsFinSum_congr F (fun k => lsMul_congr F (hA i k) (hB k j))

private lemma matMulLS_assoc {r : Nat} (A B C : Mat r (LaurentSeries K F)) :
    MatLSEq (matMulLS F (matMulLS F A B) C) (matMulLS F A (matMulLS F B C)) := by
  intro i j
  simp only [matMulLS]
  apply lsEq_trans F (lsFinSum_congr F (fun l => lsFinSum_mul_right F (fun k => lsMul (A i k) (B k l)) (C l j)))
  apply lsEq_trans F (lsFinSum_swap F (fun l k => lsMul (lsMul (A i k) (B k l)) (C l j)))
  apply lsEq_trans F (lsFinSum_congr F (fun k => lsFinSum_congr F (fun l => lsMul_assoc F (A i k) (B k l) (C l j))))
  exact lsEq_symm F (lsFinSum_congr F (fun k => lsFinSum_mul_left F (A i k) (fun l => lsMul (B k l) (C l j))))

private lemma matMulLS_id_left {r : Nat} (A : Mat r (LaurentSeries K F)) :
    MatLSEq (matMulLS F (matIdLS F r) A) A := by
  intro i j d
  simp only [matMulLS, matIdLS]
  rw [lsFinSum_coeff F]
  rw [fieldFinSum_eq_single F i]
  · simp only [↓reduceIte]
    exact lsMul_one_left F (A i j) d
  · intro k hk
    have hne : i ≠ k := Ne.symm hk
    simp only [hne, ↓reduceIte]
    exact lsMul_zero_left F (A k j) d

private lemma matTraceLS_mul_comm {r : Nat} (A B : Mat r (LaurentSeries K F)) :
    LSEq (matTraceLS F (matMulLS F A B)) (matTraceLS F (matMulLS F B A)) := by
  simp only [matTraceLS, matMulLS]
  apply lsEq_trans F (lsFinSum_swap F (fun i k => lsMul (A i k) (B k i)))
  exact lsFinSum_congr F (fun k => lsFinSum_congr F (fun i => lsMul_comm F (A i k) (B k i)))

private lemma matTraceLS_regular {r : Nat} (A : Mat r (LaurentSeries K F))
    (hreg : MatRegular A) : IsRegular (matTraceLS F A) := by
  intro d hd
  simp only [matTraceLS]
  rw [lsFinSum_coeff F]
  rw [fieldFinSum_congr F (g := fun _ => F.zero)]
  · exact fieldFinSum_zero F r
  · intro i
    exact hreg i i d hd

private lemma matTraceLS_uInv_E00 {r : Nat} (hr : 0 < r) :
    (matTraceLS F (matUInvScale F (matE00 F r))).coeff (-1) = F.one := by
  simp only [matTraceLS, matUInvScale, matE00]
  rw [lsFinSum_coeff F]
  rw [fieldFinSum_eq_single F ⟨0, hr⟩]
  · simp only [lsShift, lsConst]
    have h0 : (-1 : Int) - (-1) = 0 := by omega
    simp [h0]
  · intro i hi
    have hne : i.val ≠ 0 := by
      intro hv
      exact hi (Fin.ext hv)
    simp only [lsShift, lsConst, hne, false_and, ↓reduceIte]
    split <;> rfl

/-- Full gauge-invariant failure of the valuative criterion for $u^{-1} E_{00}$ in every rank $r \ge 1$. -/
private lemma valuative_failure_gauge_invariant (r : Nat) (hr : 0 < r) :
    ¬ ∃ (Φ_R G Ginv : Mat r (LaurentSeries K F)),
        MatRegular Φ_R ∧
        MatLSEq (matMulLS F G Ginv) (matIdLS F r) ∧
        MatLSEq (matMulLS F Ginv G) (matIdLS F r) ∧
        MatLSEq Φ_R (matMulLS F (matMulLS F G (matUInvScale F (matE00 F r))) Ginv) := by
  rintro ⟨Φ_R, G, Ginv, hreg, _, hGinvG, hconj⟩
  let E := matUInvScale F (matE00 F r)
  have htr : LSEq (matTraceLS F Φ_R) (matTraceLS F E) := by
    apply lsEq_trans F (matTraceLS_congr F hconj)
    apply lsEq_trans F (matTraceLS_mul_comm F (matMulLS F G E) Ginv)
    apply lsEq_trans F (matTraceLS_congr F (fun i j => lsEq_symm F (matMulLS_assoc F Ginv G E i j)))
    apply lsEq_trans F (matTraceLS_congr F (matMulLS_congr F hGinvG (fun i j => fun _ => rfl)))
    exact matTraceLS_congr F (matMulLS_id_left F E)
  have h0 : (matTraceLS F Φ_R).coeff (-1) = F.zero :=
    matTraceLS_regular F Φ_R hreg (-1) (by omega)
  have h1 : (matTraceLS F E).coeff (-1) = F.one := matTraceLS_uInv_E00 F hr
  have hEq : F.zero = F.one := by rw [← h0, htr (-1), h1]
  exact F.zero_ne_one hEq

end LaurentHelpers

/-! ### Part 3 Proofs: Hitchin Fibration & Global-Function Rigidity -/

section MatrixKHelpers

variable {K : Type} (F : DiscreteField K)

private lemma matMulK_assoc {r : Nat} (A B C : Mat r K) :
    matMulK F (matMulK F A B) C = matMulK F A (matMulK F B C) := by
  funext i j
  simp only [matMulK]
  rw [fieldFinSum_congr F (fun l => fieldFinSum_mul_right F (fun k => F.mul (A i k) (B k l)) (C l j))]
  rw [fieldFinSum_swap F]
  rw [fieldFinSum_congr F (fun k => fieldFinSum_congr F (fun l => F.mul_assoc (A i k) (B k l) (C l j)))]
  rw [fieldFinSum_congr F (fun k => (fieldFinSum_mul_left F (A i k) (fun l => F.mul (B k l) (C l j))).symm)]

private lemma matMulK_id_left {r : Nat} (A : Mat r K) :
    matMulK F (matIdK F r) A = A := by
  funext i j
  simp only [matMulK, matIdK]
  rw [fieldFinSum_eq_single F i]
  · simp only [↓reduceIte, F.one_mul]
  · intro k hk
    have hne : i ≠ k := Ne.symm hk
    simp only [hne, ↓reduceIte, zero_mul F]

private lemma matMulK_id_right {r : Nat} (A : Mat r K) :
    matMulK F A (matIdK F r) = A := by
  funext i j
  simp only [matMulK, matIdK]
  rw [fieldFinSum_eq_single F j]
  · simp only [↓reduceIte, mul_one F]
  · intro k hk
    simp only [hk, ↓reduceIte, mul_zero F]

private lemma matTraceK_mul_comm {r : Nat} (A B : Mat r K) :
    matTraceK F (matMulK F A B) = matTraceK F (matMulK F B A) := by
  simp only [matTraceK, matMulK]
  rw [fieldFinSum_swap F]
  exact fieldFinSum_congr F (fun k => fieldFinSum_congr F (fun i => F.mul_comm (A i k) (B k i)))

private lemma matPowK_conj {r : Nat} (Φ G Ginv : Mat r K)
    (hGGinv : matMulK F G Ginv = matIdK F r)
    (hGinvG : matMulK F Ginv G = matIdK F r) :
    ∀ m : Nat, matPowK F (matMulK F (matMulK F G Φ) Ginv) (m + 1) =
      matMulK F (matMulK F G (matPowK F Φ (m + 1))) Ginv
  | 0 => by
      simp only [matPowK, matMulK_id_right F]
  | m + 1 => by
      change matMulK F (matMulK F (matMulK F G Φ) Ginv)
          (matPowK F (matMulK F (matMulK F G Φ) Ginv) (m + 1)) =
        matMulK F (matMulK F G (matMulK F Φ (matPowK F Φ (m + 1)))) Ginv
      rw [matPowK_conj Φ G Ginv hGGinv hGinvG m]
      calc matMulK F (matMulK F (matMulK F G Φ) Ginv)
               (matMulK F (matMulK F G (matPowK F Φ (m + 1))) Ginv)
          = matMulK F (matMulK F (matMulK F (matMulK F G Φ) Ginv)
                (matMulK F G (matPowK F Φ (m + 1)))) Ginv := by
              rw [← matMulK_assoc F]
        _ = matMulK F (matMulK F (matMulK F G Φ)
                (matMulK F Ginv (matMulK F G (matPowK F Φ (m + 1))))) Ginv := by
              rw [matMulK_assoc F (matMulK F G Φ) Ginv]
        _ = matMulK F (matMulK F (matMulK F G Φ)
                (matMulK F (matMulK F Ginv G) (matPowK F Φ (m + 1)))) Ginv := by
              rw [← matMulK_assoc F Ginv G]
        _ = matMulK F (matMulK F (matMulK F G Φ) (matPowK F Φ (m + 1))) Ginv := by
              rw [hGinvG, matMulK_id_left F]
        _ = matMulK F (matMulK F G (matMulK F Φ (matPowK F Φ (m + 1)))) Ginv := by
              rw [matMulK_assoc F G Φ]

private lemma hitchinMap_gauge_inv {r : Nat} (Φ G Ginv : Mat r K)
    (hGGinv : matMulK F G Ginv = matIdK F r)
    (hGinvG : matMulK F Ginv G = matIdK F r) (m : Fin r) :
    hitchinMap F r (matMulK F (matMulK F G Φ) Ginv) m = hitchinMap F r Φ m := by
  simp only [hitchinMap]
  rw [matPowK_conj F Φ G Ginv hGGinv hGinvG m.val]
  rw [matTraceK_mul_comm F (matMulK F G (matPowK F Φ (m.val + 1))) Ginv]
  rw [← matMulK_assoc F Ginv G (matPowK F Φ (m.val + 1)), hGinvG, matMulK_id_left F]

private lemma matMulK_smul_left {r : Nat} (c : K) (A B : Mat r K) :
    matMulK F (matSmulK F c A) B = matSmulK F c (matMulK F A B) := by
  funext i j
  simp only [matMulK, matSmulK]
  rw [fieldFinSum_mul_left F]
  exact fieldFinSum_congr F (fun k => F.mul_assoc c (A i k) (B k j))

private lemma matMulK_smul_right {r : Nat} (c : K) (A B : Mat r K) :
    matMulK F A (matSmulK F c B) = matSmulK F c (matMulK F A B) := by
  funext i j
  simp only [matMulK, matSmulK]
  rw [fieldFinSum_mul_left F]
  apply fieldFinSum_congr F
  intro k
  rw [← F.mul_assoc, F.mul_comm (A i k) c, F.mul_assoc]

private lemma matSmulK_smul {r : Nat} (a b : K) (A : Mat r K) :
    matSmulK F a (matSmulK F b A) = matSmulK F (F.mul a b) A := by
  funext i j
  simp only [matSmulK]
  rw [← F.mul_assoc]

private lemma matPowK_smul {r : Nat} (t : K) (Φ : Mat r K) :
    ∀ m : Nat, matPowK F (matSmulK F t Φ) m = matSmulK F (fieldPow F t m) (matPowK F Φ m)
  | 0 => by
      funext i j
      simp only [matPowK, fieldPow, matSmulK, F.one_mul]
  | m + 1 => by
      simp only [matPowK, fieldPow]
      rw [matPowK_smul t Φ m, matMulK_smul_left F, matMulK_smul_right F, matSmulK_smul F]

private lemma hitchinMap_smul {r : Nat} (t : K) (Φ : Mat r K) (m : Fin r) :
    hitchinMap F r (matSmulK F t Φ) m = F.mul (fieldPow F t (m.val + 1)) (hitchinMap F r Φ m) := by
  simp only [hitchinMap, matTraceK]
  rw [matPowK_smul F t Φ (m.val + 1)]
  simp only [matSmulK]
  exact (fieldFinSum_mul_left F _ _).symm

private lemma hitchinMap_E00 {r : Nat} (hr : 0 < r) :
    hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one := by
  simp only [hitchinMap, matPowK, matMulK_id_right F, matTraceK, matE00]
  rw [fieldFinSum_eq_single F ⟨0, hr⟩]
  · simp
  · intro i hi
    have hne : i.val ≠ 0 := by
      intro hv
      exact hi (Fin.ext hv)
    simp [hne]

private lemma hitchinMap_zero {r : Nat} (hr : 0 < r) :
    hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero := by
  simp only [hitchinMap, matPowK, matMulK_id_right F, matTraceK, matZeroK]
  exact fieldFinSum_zero F r

end MatrixKHelpers

/-! ### Part 4 Proofs: Coprime Criterion & Openness of Strictly Stable Locus -/

private lemma coprime_semistable_iff_stable (E : FilteredBundle)
    (hcop : Nat.gcd E.inv.rk E.inv.deg.natAbs = 1) :
    IsSlopeSemistable E ↔ IsSlopeStable E := by
  constructor
  · intro hss S
    have hle : (E.subInv S).deg * (E.inv.rk : Int) ≤ E.inv.deg * ((E.subInv S).rk : Int) := hss S
    rcases Decidable.em ((E.subInv S).deg * (E.inv.rk : Int) < E.inv.deg * ((E.subInv S).rk : Int)) with hlt | hlt
    · exact hlt
    · exfalso
      have heq : (E.subInv S).deg * (E.inv.rk : Int) = E.inv.deg * ((E.subInv S).rk : Int) := by
        omega
      have habs : (E.subInv S).deg.natAbs * E.inv.rk = E.inv.deg.natAbs * (E.subInv S).rk := by
        have h1 := congrArg Int.natAbs heq
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1
      have hdvd : E.inv.rk ∣ E.inv.deg.natAbs * (E.subInv S).rk :=
        ⟨(E.subInv S).deg.natAbs, by rw [Nat.mul_comm E.inv.rk, habs]⟩
      have hdvd_r' : E.inv.rk ∣ (E.subInv S).rk :=
        Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
      have hr'_pos : 0 < (E.subInv S).rk := (E.subInv S).rk_pos
      have hr_le : E.inv.rk ≤ (E.subInv S).rk := Nat.le_of_dvd hr'_pos hdvd_r'
      have hr'_lt : (E.subInv S).rk < E.inv.rk := E.sub_rk_lt S
      omega
  · intro hst S
    have hlt := hst S
    exact Int.le_of_lt hlt

/-! ### Part 5 Proofs: Projective Completion & Constructive Valuative Properness -/

section ProjHelpers

variable {K : Type} (F : DiscreteField K)

private def minPhiDeg : (N : Nat) → (Fin N → LaurentSeries K F) → Int → Int
  | 0, _, acc => acc
  | N + 1, phi, acc =>
      minPhiDeg N (fun i => phi i.castSucc) (min acc (phi ⟨N, Nat.lt_succ_self N⟩).minDeg)

private lemma minPhiDeg_le_acc : ∀ (N : Nat) (phi : Fin N → LaurentSeries K F) (acc : Int),
    minPhiDeg F N phi acc ≤ acc
  | 0, _, _ => Int.le_refl _
  | N + 1, phi, acc => by
      simp only [minPhiDeg]
      have h1 := minPhiDeg_le_acc N (fun i => phi i.castSucc)
        (min acc (phi ⟨N, Nat.lt_succ_self N⟩).minDeg)
      omega

private lemma minPhiDeg_le_entry : ∀ (N : Nat) (phi : Fin N → LaurentSeries K F) (acc : Int)
    (i : Fin N), minPhiDeg F N phi acc ≤ (phi i).minDeg
  | 0, _, _, i => Fin.elim0 i
  | N + 1, phi, acc, i => by
      simp only [minPhiDeg]
      rcases Decidable.em (i.val = N) with hlast | hlast
      · have hi : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hlast
        subst hi
        have h1 := minPhiDeg_le_acc F N (fun j => phi j.castSucc)
          (min acc (phi ⟨N, Nat.lt_succ_self N⟩).minDeg)
        omega
      · have hlt : i.val < N := by omega
        let j : Fin N := ⟨i.val, hlt⟩
        have hj : j.castSucc = i := Fin.ext rfl
        have h1 := minPhiDeg_le_entry N (fun k => phi k.castSucc)
          (min acc (phi ⟨N, Nat.lt_succ_self N⟩).minDeg) j
        simpa [hj] using h1

private def anyPhiNonzero (d : Int) : (N : Nat) → (Fin N → LaurentSeries K F) → Bool
  | 0, _ => false
  | N + 1, phi =>
      letI := F.decEq
      if (phi ⟨N, Nat.lt_succ_self N⟩).coeff d ≠ F.zero then true
      else anyPhiNonzero d N (fun i => phi i.castSucc)

private lemma anyPhiNonzero_true_iff (d : Int) :
    ∀ (N : Nat) (phi : Fin N → LaurentSeries K F),
      anyPhiNonzero F d N phi = true ↔ ∃ i : Fin N, (phi i).coeff d ≠ F.zero
  | 0, _ => by
      constructor
      · intro h; cases h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | N + 1, phi => by
      simp only [anyPhiNonzero]
      constructor
      · intro h
        cases hlast : F.decEq ((phi ⟨N, Nat.lt_succ_self N⟩).coeff d) F.zero with
        | isFalse hne => exact ⟨⟨N, Nat.lt_succ_self N⟩, hne⟩
        | isTrue heq =>
          simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at h
          obtain ⟨j, hj⟩ := (anyPhiNonzero_true_iff d N (fun i => phi i.castSucc)).mp h
          exact ⟨j.castSucc, hj⟩
      · rintro ⟨i, hi⟩
        cases hlast : F.decEq ((phi ⟨N, Nat.lt_succ_self N⟩).coeff d) F.zero with
        | isFalse hne => simp [hne]
        | isTrue heq =>
          simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte]
          have hne : i.val ≠ N := by
            intro hv
            have hfi : i = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hv
            subst hfi
            exact hi heq
          have hlt : i.val < N := by omega
          apply (anyPhiNonzero_true_iff d N (fun k => phi k.castSucc)).mpr
          exact ⟨⟨i.val, hlt⟩, hi⟩

private def coordNonzero {N : Nat} (p : ProjHiggsPoint N K F) (d : Int) : Bool :=
  letI := F.decEq
  if p.lam.coeff d ≠ F.zero then true else anyPhiNonzero F d N p.phi

private lemma coordNonzero_true_iff {N : Nat} (p : ProjHiggsPoint N K F) (d : Int) :
    coordNonzero F p d = true ↔
      (p.lam.coeff d ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff d ≠ F.zero) := by
  simp only [coordNonzero]
  cases h : F.decEq (p.lam.coeff d) F.zero with
  | isFalse hne => simp [hne]
  | isTrue heq => simp [heq, anyPhiNonzero_true_iff F d N p.phi]

private lemma coordNonzero_false_iff {N : Nat} (p : ProjHiggsPoint N K F) (d : Int) :
    coordNonzero F p d = false ↔
      (p.lam.coeff d = F.zero ∧ ∀ i : Fin N, (p.phi i).coeff d = F.zero) := by
  constructor
  · intro hf
    have hnt : ¬ (coordNonzero F p d = true) := by simp [hf]
    rw [coordNonzero_true_iff F] at hnt
    constructor
    · cases F.decEq (p.lam.coeff d) F.zero with
      | isTrue hl => exact hl
      | isFalse hl => exact False.elim (hnt (Or.inl hl))
    · intro i
      cases F.decEq ((p.phi i).coeff d) F.zero with
      | isTrue hi => exact hi
      | isFalse hi => exact False.elim (hnt (Or.inr ⟨i, hi⟩))
  · rintro ⟨hl, hphi⟩
    cases h : coordNonzero F p d with
    | false => rfl
    | true =>
      rcases (coordNonzero_true_iff F p d).mp h with h1 | ⟨i, hi⟩
      · exact False.elim (h1 hl)
      · exact False.elim (hi (hphi i))

/-- Constructive search for the smallest degree `m ≥ start` at which `p` has a nonzero coordinate. -/
private def findMinDeg {N : Nat} (p : ProjHiggsPoint N K F) (start : Int) : Nat → Int
  | 0 => start
  | steps + 1 =>
      if coordNonzero F p start = true then start
      else findMinDeg p (start + 1) steps

private lemma findMinDeg_spec {N : Nat} (p : ProjHiggsPoint N K F) :
    ∀ (steps : Nat) (start : Int),
      (∃ j : Nat, j ≤ steps ∧ coordNonzero F p (start + (j : Int)) = true) →
      let m := findMinDeg F p start steps
      start ≤ m ∧
      coordNonzero F p m = true ∧
      (∀ d : Int, start ≤ d → d < m → coordNonzero F p d = false)
  | 0, start, ⟨j, hj, hnz⟩ => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [findMinDeg, Int.ofNat_zero, Int.add_zero] at hnz ⊢
      exact ⟨Int.le_refl _, hnz, fun d h1 h2 => False.elim (by omega)⟩
  | steps + 1, start, ⟨j, hj, hnz⟩ => by
      simp only [findMinDeg]
      cases h0 : coordNonzero F p start with
      | true =>
        simp only [↓reduceIte]
        exact ⟨Int.le_refl _, h0, fun d h1 h2 => False.elim (by omega)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hjpos : 0 < j := by
          rcases Decidable.em (j = 0) with hjz | hjz
          · subst hjz
            simp only [Int.ofNat_zero, Int.add_zero] at hnz
            rw [h0] at hnz
            cases hnz
          · omega
        have hex : ∃ j' : Nat, j' ≤ steps ∧ coordNonzero F p (start + 1 + (j' : Int)) = true := by
          refine ⟨j - 1, by omega, ?_⟩
          have hidx : start + 1 + ((j - 1 : Nat) : Int) = start + (j : Int) := by omega
          rw [hidx]
          exact hnz
        obtain ⟨hle, htrue, hbelow⟩ := findMinDeg_spec p steps (start + 1) hex
        refine ⟨by omega, htrue, ?_⟩
        intro d hd1 hd2
        rcases Decidable.em (d = start) with hdeq | hdeq
        · rw [hdeq]; exact h0
        · exact hbelow d (by omega) hd2

/-- Constructive valuative criterion of properness for $\mathbb{P}(K \oplus V_E)$:
every $K((u))$-valued point is shift-equivalent to a regular $K[[u]]$-valued point with
non-vanishing special fiber. -/
private lemma proj_valuative_proper {N : Nat} (p : ProjHiggsPoint N K F) :
    ∃ q : ProjHiggsPoint N K F, ProjShiftEquiv p q ∧ IsProjRegular q := by
  let M : Int := minPhiDeg F N p.phi p.lam.minDeg
  have hM_lam : M ≤ p.lam.minDeg := minPhiDeg_le_acc F N p.phi p.lam.minDeg
  have hM_phi : ∀ i : Fin N, M ≤ (p.phi i).minDeg :=
    fun i => minPhiDeg_le_entry F N p.phi p.lam.minDeg i
  have hM_le_wit : M ≤ p.witDeg := by
    rcases Decidable.em (M ≤ p.witDeg) with h | h
    · exact h
    · exfalso
      rcases p.wit_nonzero with hl | ⟨i, hi⟩
      · exact hl (p.lam.vanish_below p.witDeg (by omega))
      · have hMi := hM_phi i
        exact hi ((p.phi i).vanish_below p.witDeg (by omega))
  let steps : Nat := (p.witDeg - M).toNat
  have hex : ∃ j : Nat, j ≤ steps ∧ coordNonzero F p (M + (j : Int)) = true := by
    refine ⟨steps, Nat.le_refl _, ?_⟩
    have hidx : M + (steps : Int) = p.witDeg := by omega
    rw [hidx]
    exact (coordNonzero_true_iff F p p.witDeg).mpr p.wit_nonzero
  let m : Int := findMinDeg F p M steps
  obtain ⟨hM_le_m, hm_true, hbelow⟩ := findMinDeg_spec F p steps M hex
  have hm_nz : p.lam.coeff m ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff m ≠ F.zero :=
    (coordNonzero_true_iff F p m).mp hm_true
  have hall_below_zero : ∀ d : Int, d < m →
      p.lam.coeff d = F.zero ∧ ∀ i : Fin N, (p.phi i).coeff d = F.zero := by
    intro d hd
    rcases Decidable.em (d < M) with hdM | hdM
    · exact ⟨p.lam.vanish_below d (by omega), fun i => (p.phi i).vanish_below d (by have := hM_phi i; omega)⟩
    · exact (coordNonzero_false_iff F p d).mp (hbelow d (by omega) hd)
  let q : ProjHiggsPoint N K F := {
    lam := lsShift (-m) p.lam
    phi := fun i => lsShift (-m) (p.phi i)
    witDeg := 0
    wit_nonzero := by
      simp only [lsShift]
      have h0 : (0 : Int) - (-m) = m := by omega
      rw [h0]
      exact hm_nz
  }
  refine ⟨q, ⟨-m, fun _ => rfl, fun _ _ => rfl⟩, ?_, ?_, q.wit_nonzero⟩
  · intro d hd
    simp only [q, lsShift]
    exact (hall_below_zero (d - (-m)) (by omega)).1
  · intro i d hd
    simp only [q, lsShift]
    exact (hall_below_zero (d - (-m)) (by omega)).2 i

end ProjHelpers

/-! ## Main Proof (`mo-263746`) -/

theorem OMA.solution : type_of% @OMA.S_mo_263746.main := by
  refine ⟨⟨Bool, ⟨f2Field⟩⟩, ?_⟩
  intro K F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Schur simplicity & trivial gauge action
  · intro sys hst
    exact ⟨schur_scalar sys hst, stable_gauge_equiv_iff sys hst⟩
  -- (2a) Fiber-level valuative failure
  · intro N Φ₀ ⟨i, hi⟩ ⟨Φ_R, hreg, heq⟩
    have h0 : (Φ_R i).coeff (-1) = F.zero := hreg i (-1) (by omega)
    have h1 : (Φ_R i).coeff (-1) = Φ₀ i := by
      have h := heq i (-1)
      simp only [lsShift, lsConst] at h
      have hz : (-1 : Int) - (-1) = 0 := by omega
      simpa [hz] using h
    exact hi (h1.symm.trans h0)
  -- (2b) Full gauge-invariant valuative failure
  · exact valuative_failure_gauge_invariant F
  -- (3) Hitchin fibration
  · intro r hr
    refine ⟨hitchinMap_gauge_inv F, hitchinMap_smul F, ⟨hitchinMap_E00 F hr, hitchinMap_zero F hr⟩, ?_⟩
    intro hrig
    have heq := hrig (fun Φ => hitchinMap F r Φ ⟨0, hr⟩) rfl (matZeroK F r) (matE00 F r)
    rw [hitchinMap_zero F hr, hitchinMap_E00 F hr] at heq
    exact F.zero_ne_one heq
  -- (4) Openness of stable-bundle locus
  · refine ⟨coprime_semistable_iff_stable, ?_, ?_⟩
    · intro m k hm
      refine ⟨{
        inv := ⟨2 * m, 2 * k, by omega⟩
        Subbundle := Unit
        subInv := fun _ => ⟨m, k, hm⟩
        sub_rk_lt := fun _ => by dsimp; omega
      }, rfl, rfl, ?_, ?_⟩
      · intro _
        show k * ((2 * m : Nat) : Int) ≤ (2 * k) * (m : Int)
        have h : k * ((2 * m : Nat) : Int) = (2 * k) * (m : Int) := by
          have hm' : ((2 * m : Nat) : Int) = 2 * (m : Int) := by omega
          rw [hm', ← Int.mul_assoc, Int.mul_comm k 2]
        exact Int.le_of_eq h
      · intro hst
        have hlt : k * ((2 * m : Nat) : Int) < (2 * k) * (m : Int) := hst ()
        have h : k * ((2 * m : Nat) : Int) = (2 * k) * (m : Int) := by
          have hm' : ((2 * m : Nat) : Int) = 2 * (m : Int) := by omega
          rw [hm', ← Int.mul_assoc, Int.mul_comm k 2]
        omega
    · refine ⟨{
        d₁ := 1
        d₂ := 0
        Φ := fun i j => if i = j then F.zero else F.one
      }, ?_, ?_⟩
      · show (1 + 0) * (1 : Int) < 1 * (2 : Int)
        omega
      · intro hinv
        have hne : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by decide
        simp only [IsL1HiggsInvariant, hne, ↓reduceIte] at hinv
        exact F.zero_ne_one hinv.symm
  -- (5) Projective completion & spectral limit at infinity
  · refine ⟨?_, fun N p => proj_valuative_proper F p⟩
    intro N Φ₀ ⟨i₀, hi₀⟩
    let q : ProjHiggsPoint N K F := {
      lam := lsShift 1 (lsConst F F.one)
      phi := fun i => lsConst F (Φ₀ i)
      witDeg := 0
      wit_nonzero := Or.inr ⟨i₀, by simp [lsConst, hi₀]⟩
    }
    refine ⟨q, ⟨1, fun _ => rfl, ?_⟩, ⟨?_, ?_, q.wit_nonzero⟩, ?_⟩
    · intro i d
      simp only [q, affineOrbitPoint, lsShift, lsConst]
      have hd : d - 1 - (-1) = d := by omega
      rw [hd]
    · intro d hd
      simp only [q, lsShift, lsConst]
      have hne : d - 1 ≠ 0 := by omega
      simp [hne]
    · intro i d hd
      simp only [q, lsConst]
      have hne : d ≠ 0 := by omega
      simp [hne]
    · simp [LimitAtInfinity, q, lsShift, lsConst]

