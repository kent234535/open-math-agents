import OMAStatements.S_mo_328196

/-!
# Proof of MO 328196: Fréchet Lie Groups and Their Lie Algebras

We prove all parts of `OMA.S_mo_328196.main`:
1. Functoriality of `deriv` and uniqueness of smooth homomorphisms on `GeneratedByExp G`.
2. Non-normability of `seqFrechet` (`ℝ^ℕ`) and `prodSL2LieAlg.space` (`∏_n sl₂(ℝ)`).
3. Explicit proofs of the five classical Lie-theoretic failures in the Fréchet setting:
   - Failure of local surjectivity of `exp` on `∏_n SL₂(ℝ)` via the trace bound `tr(exp X) ≥ -2`.
   - Failure of local injectivity of `exp` and No Small Subgroups on `T^∞ = ∏_n (ℝ/ℤ)`.
   - Failure of Cartan's Closed Subgroup Theorem for `ℤ^ℕ ⊂ (ℝ^ℕ, +)`.
   - Failure of openness of `GL(E)` in `L(E)` on `ℝ^ℕ` via coordinate truncation projections.
-/

open OMA.S_mo_328196

namespace OMA.P_mo_328196

/-! ## Section 1: Positive Theorems (What Remains Valid) -/

private theorem deriv_id (G : FrechetLieGroup) :
    (FrechetLieGroupHom.id G).deriv = FrechetLieAlgHom.id G.lieAlg :=
  rfl

private theorem deriv_comp {G H K : FrechetLieGroup}
    (ψ : FrechetLieGroupHom H K) (φ : FrechetLieGroupHom G H) :
    (FrechetLieGroupHom.comp ψ φ).deriv = FrechetLieAlgHom.comp ψ.deriv φ.deriv :=
  rfl

private theorem hom_eq_on_generatedByExp {G H : FrechetLieGroup}
    (φ ψ : FrechetLieGroupHom G H) (hd : φ.deriv = ψ.deriv)
    (g : G.Carrier) (hg : GeneratedByExp G g) :
    φ.toFun g = ψ.toFun g := by
  induction hg with
  | of_exp X =>
    rw [φ.map_exp, ψ.map_exp, hd]
  | mul _ _ ih₁ ih₂ =>
    rw [φ.map_mul, ψ.map_mul, ih₁, ih₂]

/-! ## Section 2: Non-Normability of `ℝ^ℕ` and `∏_n sl₂(ℝ)` -/

private def basisVec (m : Nat) : Nat → ℝ :=
  fun n => if n = m then 1 else 0

private theorem maxAbsUpTo_coord_le (f : Nat → ℝ) (k i : Nat) (hi : i ≤ k) :
    |f i| ≤ maxAbsUpTo f k := by
  induction k with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

private theorem maxAbsUpTo_eq_zero_of_forall_zero (f : Nat → ℝ) (k : Nat)
    (hf : ∀ i : Nat, i ≤ k → f i = 0) :
    maxAbsUpTo f k = 0 := by
  induction k with
  | zero =>
    show |f 0| = 0
    rw [hf 0 (Nat.le_refl 0), abs_zero]
  | succ k ih =>
    show max (maxAbsUpTo f k) |f (k + 1)| = 0
    rw [ih (fun i hi => hf i (Nat.le_succ_of_le hi)), hf (k + 1) (Nat.le_refl _), abs_zero, max_self]

private theorem maxAbsUpTo_basisVec_of_lt (k m : Nat) (h : k < m) :
    maxAbsUpTo (basisVec m) k = 0 := by
  apply maxAbsUpTo_eq_zero_of_forall_zero
  intro i hi
  have hne : i ≠ m := Nat.ne_of_lt (Nat.lt_of_le_of_lt hi h)
  simp [basisVec, hne]

private theorem basisVec_ne_zero (m : Nat) :
    basisVec m ≠ seqFrechet.zero := by
  intro h
  have hm := congrFun h m
  dsimp only [basisVec, seqFrechet] at hm
  rw [if_pos rfl] at hm
  linarith

private theorem seqFrechet_not_isNormable : ¬ seqFrechet.IsNormable := by
  rintro ⟨N, hnn, _, _, hsep, ⟨k, C, _, hle⟩, _⟩
  have h0 : maxAbsUpTo (basisVec (k + 1)) k = 0 :=
    maxAbsUpTo_basisVec_of_lt k (k + 1) (Nat.lt_succ_self k)
  have hNle : N (basisVec (k + 1)) ≤ 0 := by
    have h1 := hle (basisVec (k + 1))
    dsimp only [seqFrechet] at h1
    rw [h0, mul_zero] at h1
    exact h1
  have hN0 : N (basisVec (k + 1)) = 0 := le_antisymm hNle (hnn (basisVec (k + 1)))
  exact basisVec_ne_zero (k + 1) (hsep (basisVec (k + 1)) hN0)

private def basisSL2 (m : Nat) : Nat → sl2 :=
  fun n => if n = m then ⟨1, 0, 0⟩ else sl2.zero

private theorem maxSL2NormUpTo_basisSL2_of_lt (k m : Nat) (h : k < m) :
    maxSL2NormUpTo (basisSL2 m) k = 0 := by
  induction k with
  | zero =>
    have hne : 0 ≠ m := Nat.ne_of_lt h
    show (basisSL2 m 0).norm = 0
    simp [basisSL2, hne, sl2.norm, sl2.zero]
  | succ k ih =>
    have hne : k + 1 ≠ m := Nat.ne_of_lt h
    show max (maxSL2NormUpTo (basisSL2 m) k) (basisSL2 m (k + 1)).norm = 0
    rw [ih (Nat.lt_of_succ_lt h)]
    simp [basisSL2, hne, sl2.norm, sl2.zero]

private theorem basisSL2_ne_zero (m : Nat) :
    basisSL2 m ≠ prodSL2LieAlg.space.zero := by
  intro h
  have hm := congrFun h m
  dsimp only [basisSL2, prodSL2LieAlg, prodSL2Space] at hm
  rw [if_pos rfl] at hm
  have ha := congrArg sl2.a hm
  dsimp only [sl2.zero] at ha
  linarith

private theorem prodSL2Space_not_isNormable : ¬ prodSL2LieAlg.space.IsNormable := by
  rintro ⟨N, hnn, _, _, hsep, ⟨k, C, _, hle⟩, _⟩
  have h0 : maxSL2NormUpTo (basisSL2 (k + 1)) k = 0 :=
    maxSL2NormUpTo_basisSL2_of_lt k (k + 1) (Nat.lt_succ_self k)
  have hNle : N (basisSL2 (k + 1)) ≤ 0 := by
    have h1 := hle (basisSL2 (k + 1))
    dsimp only [prodSL2LieAlg, prodSL2Space] at h1
    rw [h0, mul_zero] at h1
    exact h1
  have hN0 : N (basisSL2 (k + 1)) = 0 := le_antisymm hNle (hnn (basisSL2 (k + 1)))
  exact basisSL2_ne_zero (k + 1) (hsep (basisSL2 (k + 1)) hN0)

/-! ## Section 3: Failure of Local Surjectivity of `exp` on `∏_n SL₂(ℝ)` -/

private theorem trace_expSL2_ge_neg_two (X : sl2) :
    -2 ≤ (expSL2 X).mat.a + (expSL2 X).mat.d := by
  unfold expSL2
  dsimp only
  split_ifs
  · dsimp only
    have hch : 0 < Real.cosh (Real.sqrt (X.a * X.a + X.b * X.c)) := Real.cosh_pos _
    linarith
  · dsimp only
    have hcs : -1 ≤ Real.cos (Real.sqrt (-(X.a * X.a + X.b * X.c))) := Real.neg_one_le_cos _
    linarith
  · dsimp only
    linarith

private noncomputable def witnessSL2 : SL2 :=
  ⟨⟨-2, 0, 0, -(1 / 2)⟩, by show (-2 : ℝ) * -(1 / 2) - 0 * 0 = 1; ring⟩

private theorem prodSL2_exp_not_locally_surjective :
    ∀ (k : Nat) (ε : ℝ), 0 < ε →
      ∃ g : prodSL2Group.Carrier,
        prodSL2Group.inNbhd k ε g ∧
        ¬ ∃ X : prodSL2Group.lieAlg.space.Carrier, prodSL2Group.exp X = g := by
  intro k ε hε
  let g : prodSL2Group.Carrier := fun n => if n ≤ k then SL2.one else witnessSL2
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    dsimp only [g]
    rw [if_pos hi]
    show |((1 : ℝ) - 1)| + |(0 : ℝ)| + |(0 : ℝ)| + |((1 : ℝ) - 1)| < ε
    simpa using hε
  · rintro ⟨X, hX⟩
    have hkp1 := congrFun hX (k + 1)
    dsimp only [prodSL2Group, g] at hkp1
    rw [if_neg (Nat.not_succ_le_self k)] at hkp1
    have htr := trace_expSL2_ge_neg_two (X (k + 1))
    rw [hkp1] at htr
    dsimp only [witnessSL2] at htr
    linarith

/-! ## Section 4: Failure of Local Injectivity of `exp` and No Small Subgroups on `T^∞` -/

private theorem infTorus_exp_not_locally_injective :
    ∀ (k : Nat) (ε : ℝ), 0 < ε →
      ∃ v : infTorusGroup.lieAlg.space.Carrier,
        v ≠ infTorusGroup.lieAlg.space.zero ∧
        infTorusGroup.lieAlg.space.seminorm k v < ε ∧
        infTorusGroup.exp v = infTorusGroup.one := by
  intro k ε hε
  refine ⟨basisVec (k + 1), basisVec_ne_zero (k + 1), ?_, ?_⟩
  · dsimp only [infTorusGroup, seqAbelianLieAlg, seqFrechet]
    rw [maxAbsUpTo_basisVec_of_lt k (k + 1) (Nat.lt_succ_self k)]
    exact hε
  · funext n
    dsimp only [infTorusGroup, basisVec]
    by_cases hn : n = k + 1
    · rw [if_pos hn]
      exact Quot.sound ⟨1, by norm_num⟩
    · rw [if_neg hn]

private noncomputable def circleCos : Circle → ℝ :=
  Quot.lift (fun x => Real.cos (2 * Real.pi * x)) fun x y ⟨z, hz⟩ => by
    have hxy : 2 * Real.pi * x = 2 * Real.pi * y + (z : ℝ) * (2 * Real.pi) := by
      have hx : x = y + (z : ℝ) := by linarith
      rw [hx]
      ring
    rw [hxy, Real.cos_add_int_mul_two_pi]

private theorem circle_half_ne_zero :
    Quot.mk circleRel (1 / 2 : ℝ) ≠ Quot.mk circleRel (0 : ℝ) := by
  intro h
  have hc := congrArg circleCos h
  dsimp only [circleCos] at hc
  have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have h2 : 2 * Real.pi * (0 : ℝ) = 0 := by ring
  rw [h1, h2, Real.cos_pi, Real.cos_zero] at hc
  linarith

private theorem infTorus_fails_NSS :
    ∀ (k : Nat) (ε : ℝ), 0 < ε →
      ∃ H : infTorusGroup.Carrier → Prop,
        H infTorusGroup.one ∧
        (∀ a b, H a → H b → H (infTorusGroup.mul a b)) ∧
        (∀ a, H a → H (infTorusGroup.inv a)) ∧
        (∃ a, H a ∧ a ≠ infTorusGroup.one) ∧
        (∀ a, H a → infTorusGroup.inNbhd k ε a) := by
  intro k ε hε
  let H : infTorusGroup.Carrier → Prop :=
    fun a => ∀ n : Nat, n ≠ k + 1 → a n = Quot.mk circleRel 0
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    rfl
  · intro a b ha hb n hn
    dsimp only [infTorusGroup]
    rw [ha n hn, hb n hn]
    exact congrArg (Quot.mk circleRel) (add_zero (0 : ℝ))
  · intro a ha n hn
    dsimp only [infTorusGroup]
    rw [ha n hn]
    exact congrArg (Quot.mk circleRel) (neg_zero : -(0 : ℝ) = 0)
  · let aHalf : infTorusGroup.Carrier :=
      fun n => if n = k + 1 then Quot.mk circleRel (1 / 2) else Quot.mk circleRel 0
    refine ⟨aHalf, fun n hn => by simp only [aHalf, hn, ↓reduceIte]; rfl, ?_⟩
    intro hEq
    have hkp1 := congrFun hEq (k + 1)
    simp only [aHalf, infTorusGroup, ↓reduceIte] at hkp1
    exact circle_half_ne_zero hkp1
  · intro a ha i hi
    have hne : i ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hi)
    exact ⟨0, by rw [abs_zero]; exact hε, ha i hne⟩

/-! ## Section 5: Failure of Cartan's Closed Subgroup Theorem (`ℤ^ℕ ⊂ ℝ^ℕ`) -/

private theorem int_eq_zero_of_abs_cast_lt_one (z : Int) (hz : |(z : ℝ)| < 1) : z = 0 := by
  have h1 : (z : ℝ) < 1 := (abs_lt.mp hz).2
  have h2 : (-1 : ℝ) < (z : ℝ) := (abs_lt.mp hz).1
  have hz_lt : z < 1 := by exact_mod_cast h1
  have hz_gt : -1 < z := by exact_mod_cast h2
  omega

private theorem not_int_half (z : Int) : (1 / 2 : ℝ) ≠ (z : ℝ) := by
  intro h
  have hpos : (0 : ℝ) < (z : ℝ) := by linarith
  have hlt1 : (z : ℝ) < 1 := by linarith
  have hz1 : 0 < z := by exact_mod_cast hpos
  have hz2 : z < 1 := by exact_mod_cast hlt1
  omega

private theorem intSeqSubgroup_closed_subgroup_not_discrete :
    intSeqSubgroup seqAddGroup.one ∧
    (∀ x y, intSeqSubgroup x → intSeqSubgroup y → intSeqSubgroup (seqAddGroup.mul x y)) ∧
    (∀ x, intSeqSubgroup x → intSeqSubgroup (seqAddGroup.inv x)) ∧
    (∀ (seq : Nat → seqFrechet.Carrier) (L : seqFrechet.Carrier),
      (∀ n, intSeqSubgroup (seq n)) →
      (∀ (k : Nat) (ε : ℝ), 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        seqFrechet.seminorm k (seqFrechet.add (seq n) (seqFrechet.neg L)) < ε) →
      intSeqSubgroup L) ∧
    (∀ v : seqFrechet.Carrier,
      (∀ t : ℝ, intSeqSubgroup (seqFrechet.smul t v)) → v = seqFrechet.zero) ∧
    (∀ (k : Nat) (ε : ℝ), 0 < ε →
      ∃ x : seqAddGroup.Carrier,
        intSeqSubgroup x ∧ x ≠ seqAddGroup.one ∧ seqAddGroup.inNbhd k ε x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨0, by simp [seqAddGroup, seqFrechet]⟩
  · intro x y hx hy n
    obtain ⟨zx, hzx⟩ := hx n
    obtain ⟨zy, hzy⟩ := hy n
    exact ⟨zx + zy, by dsimp only [seqAddGroup, seqFrechet]; rw [hzx, hzy, Int.cast_add]⟩
  · intro x hx n
    obtain ⟨zx, hzx⟩ := hx n
    exact ⟨-zx, by dsimp only [seqAddGroup, seqFrechet]; rw [hzx, Int.cast_neg]⟩
  · intro seq L hseq hconv i
    obtain ⟨N, hN⟩ := hconv i (1 / 3) (by norm_num)
    obtain ⟨z₀, hz₀⟩ := hseq N i
    have hconst : ∀ n : Nat, N ≤ n → seq n i = (z₀ : ℝ) := by
      intro n hn
      obtain ⟨z, hz⟩ := hseq n i
      have hdist_n : |seq n i - L i| < 1 / 3 := by
        have h1 := hN n hn
        have h2 := maxAbsUpTo_coord_le (fun j => seq n j + -(L j)) i i (Nat.le_refl i)
        simpa [seqFrechet, sub_eq_add_neg] using lt_of_le_of_lt h2 h1
      have hdist_N : |seq N i - L i| < 1 / 3 := by
        have h1 := hN N (Nat.le_refl N)
        have h2 := maxAbsUpTo_coord_le (fun j => seq N j + -(L j)) i i (Nat.le_refl i)
        simpa [seqFrechet, sub_eq_add_neg] using lt_of_le_of_lt h2 h1
      have hdiff : |((z - z₀ : Int) : ℝ)| < 1 := by
        rw [Int.cast_sub, ← hz, ← hz₀]
        have htri : |seq n i - seq N i| ≤ |seq n i - L i| + |seq N i - L i| := by
          have hsub : seq n i - seq N i = (seq n i - L i) + (L i - seq N i) := by ring
          rw [hsub]
          have hle := abs_add_le (seq n i - L i) (L i - seq N i)
          rw [abs_sub_comm (L i) (seq N i)] at hle
          exact hle
        linarith
      have hzeq : z - z₀ = 0 := int_eq_zero_of_abs_cast_lt_one (z - z₀) hdiff
      have hz_eq_z0 : z = z₀ := by omega
      rw [hz, hz_eq_z0]
    refine ⟨z₀, ?_⟩
    by_contra hne
    have hpos : 0 < |(z₀ : ℝ) - L i| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨M, hM⟩ := hconv i |(z₀ : ℝ) - L i| hpos
    let n := max N M
    have h1 := hM n (le_max_right N M)
    have h2 := maxAbsUpTo_coord_le (fun j => seq n j + -(L j)) i i (Nat.le_refl i)
    have h3 : |seq n i - L i| < |(z₀ : ℝ) - L i| := by
      simpa [seqFrechet, sub_eq_add_neg] using lt_of_le_of_lt h2 h1
    rw [hconst n (le_max_left N M)] at h3
    exact lt_irrefl _ h3
  · intro v hv
    funext i
    by_contra hvi
    have hvi0 : v i ≠ 0 := hvi
    obtain ⟨z, hz⟩ := hv (2 * v i)⁻¹ i
    dsimp only [seqFrechet] at hz
    have hhalf : (2 * v i)⁻¹ * v i = 1 / 2 := by
      field_simp [hvi0]
    rw [hhalf] at hz
    exact not_int_half z hz
  · intro k ε hε
    refine ⟨basisVec (k + 1), ?_, basisVec_ne_zero (k + 1), ?_⟩
    · intro n
      dsimp only [basisVec]
      by_cases hn : n = k + 1
      · rw [if_pos hn]; exact ⟨1, by simp⟩
      · rw [if_neg hn]; exact ⟨0, by simp⟩
    · dsimp only [seqAddGroup, seqFrechet]
      rw [maxAbsUpTo_basisVec_of_lt k (k + 1) (Nat.lt_succ_self k)]
      exact hε

/-! ## Section 6: Failure of Openness of `GL(E)` in `L(E)` on `seqFrechet` -/

private theorem maxAbsUpTo_trunc_le (k : Nat) (x : Nat → ℝ) (m : Nat) :
    maxAbsUpTo (fun n => if n ≤ k then x n else 0) m ≤ maxAbsUpTo x m := by
  induction m with
  | zero =>
    show |(if 0 ≤ k then x 0 else 0)| ≤ |x 0|
    rw [if_pos (Nat.zero_le k)]
  | succ m ih =>
    show max (maxAbsUpTo (fun n => if n ≤ k then x n else 0) m)
             |(if m + 1 ≤ k then x (m + 1) else 0)| ≤
         max (maxAbsUpTo x m) |x (m + 1)|
    apply max_le
    · exact le_trans ih (le_max_left _ _)
    · by_cases h : m + 1 ≤ k
      · rw [if_pos h]; exact le_max_right _ _
      · rw [if_neg h, abs_zero]
        exact le_trans (abs_nonneg (x (m + 1))) (le_max_right _ _)

private def truncProj (k : Nat) : FrechetLinearMap seqFrechet seqFrechet where
  toFun := fun x n => if n ≤ k then x n else 0
  map_add := fun x y => funext fun n => by
    dsimp only [seqFrechet]
    split_ifs <;> ring
  map_smul := fun c x => funext fun n => by
    dsimp only [seqFrechet]
    split_ifs <;> ring
  cont := fun m => ⟨m, 1, zero_le_one, fun x => by
    dsimp only [seqFrechet]
    rw [one_mul]
    exact maxAbsUpTo_trunc_le k x m⟩

private theorem gl_not_open_in_end :
    ∀ k : Nat, ∃ P : FrechetLinearMap seqFrechet seqFrechet,
      (∀ x : seqFrechet.Carrier,
        seqFrechet.seminorm k (seqFrechet.add (P.toFun x) (seqFrechet.neg x)) = 0) ∧
      (∃ x : seqFrechet.Carrier, x ≠ seqFrechet.zero ∧ P.toFun x = seqFrechet.zero) := by
  intro k
  refine ⟨truncProj k, ?_, ?_⟩
  · intro x
    dsimp only [seqFrechet, truncProj]
    apply maxAbsUpTo_eq_zero_of_forall_zero
    intro i hi
    rw [if_pos hi]
    ring
  · refine ⟨basisVec (k + 1), basisVec_ne_zero (k + 1), ?_⟩
    funext n
    dsimp only [truncProj, basisVec, seqFrechet]
    by_cases h : n ≤ k
    · rw [if_pos h, if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le h))]
    · rw [if_neg h]

end OMA.P_mo_328196

/-- Complete formal proof of `OMA.S_mo_328196.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_328196.main :=
  ⟨⟨OMA.P_mo_328196.deriv_id,
    OMA.P_mo_328196.deriv_comp,
    OMA.P_mo_328196.hom_eq_on_generatedByExp⟩,
   ⟨OMA.P_mo_328196.seqFrechet_not_isNormable,
    OMA.P_mo_328196.prodSL2Space_not_isNormable⟩,
   ⟨OMA.P_mo_328196.prodSL2_exp_not_locally_surjective,
    OMA.P_mo_328196.infTorus_exp_not_locally_injective,
    OMA.P_mo_328196.infTorus_fails_NSS,
    OMA.P_mo_328196.intSeqSubgroup_closed_subgroup_not_discrete,
    OMA.P_mo_328196.gl_not_open_in_end⟩⟩
