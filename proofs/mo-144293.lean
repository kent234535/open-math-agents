import OMAStatements.S_mo_144293

/-!
# Proof of MathOverflow 144293: Injective Dimension of a Balanced Dualizing Complex

This proof is 100% constructive (`[propext, Quot.sound]`, zero `Classical.choice`) and
uses zero extra imports beyond `OMAStatements.S_mo_144293`.

Structure:
- Section 1: Dependent-cast, arithmetic, and module helpers (`residueMod`, `zeroGrMod`, `grHomId`, `grHomZero`).
- Section 2: Part 1 — Affirmative answer ($\operatorname{id}_A R = \operatorname{id}_{A^{\mathrm{op}}} R = 0$)
  and uniqueness of injective dimension.
- Section 3: Parts 2 & 3 — Minimal complex top-degree = injective dimension, bottom-degree = $\inf H^\bullet$,
  and left-right symmetry of minimal injective resolutions ($d_L = d_R = 0$, $a_L = a_R$, $d_L - a_L = d_R - a_R$).
- Section 4: Part 4 — Explicit $1$-dimensional polynomial algebra $k[x]$ (via constructive quotient `Poly k`),
  Laurent modules $k[x, x^{-1}]$ and $k[x, x^{-1}]/k[x]$, and the minimal injective resolution `polyRes k`.
- Section 5: `OMA.solution`.
-/

namespace OMA.P_mo_144293

open OMA.S_mo_144293

/-! ## Section 1: Dependent-Cast, Arithmetic, and Module Helpers -/

private theorem cast_dep_eq {α : Int → Type} (z : ∀ i, α i) {i j : Int} (h : i = j) :
    cast (congrArg α h) (z i) = z j := by
  subst h; rfl

private theorem cast_inj {α β : Type} (h : α = β) {x y : α}
    (hxy : cast h x = cast h y) : x = y := by
  subst h; exact hxy

private theorem cast_act_eq {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (X : GrComplex A) {i j : Int} (h : i = j) (a : C) (x : (X.obj i).carrier) :
    cast (congrArg (fun t => (X.obj t).carrier) h) ((X.obj i).act a x) =
      (X.obj j).act a (cast (congrArg (fun t => (X.obj t).carrier) h) x) := by
  subst h; rfl

private theorem field_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne k
  apply hxy
  calc x = 1 * x := (one_mul x).symm
       _ = 0 * x := by rw [h]
       _ = 0 := zero_mul x
       _ = 0 * y := (zero_mul y).symm
       _ = 1 * y := by rw [h]
       _ = y := one_mul y

private theorem int_neg_lt_zero {n : Int} (h : 0 < n) : -n < 0 := by
  have h1 := Int.neg_lt_neg h
  rw [Int.neg_zero] at h1
  exact h1

private theorem int_lt_add_one (d : Int) : d < d + 1 := by
  have h : d + 0 < d + 1 := Int.add_lt_add_left (by decide : (0 : Int) < 1) d
  rw [Int.add_zero] at h
  exact h

private def zeroGrMod {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) : GrMod A where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  act := fun _ _ => PUnit.unit
  isHom := fun _ _ => True
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_zero_right := fun _ => rfl
  act_zero_right := fun _ => rfl
  act_add_right := fun _ _ _ => rfl
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  isHom_zero := fun _ => trivial
  isHom_act := fun _ _ _ _ _ _ => trivial

private def residueMod {k C : Type} [Field k] [AddCommGroup C] (A : ConnGradedAlg k C) : GrMod A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  act := fun a x => A.aug a * x
  isHom := fun n x => n = 0 ∨ x = 0
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := fun _ => mul_zero _
  act_zero_right := fun _ => mul_zero _
  act_add_right := fun _ _ _ => mul_add _ _ _
  act_one := fun x => by rw [A.aug_one, one_mul]
  act_mul := fun a b x => by rw [A.aug_mul, mul_assoc]
  isHom_zero := fun _ => Or.inr rfl
  isHom_act := fun m n a x ha hx => by
    cases m with
    | zero =>
      cases hx with
      | inl hn => left; subst hn; rfl
      | inr hx0 => right; rw [hx0, mul_zero]
    | succ m' =>
      right
      rw [A.aug_pos (m' + 1) a (Nat.succ_le_succ (Nat.zero_le m')) ha, zero_mul]

private def grHomId {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M : GrMod A) : GrHom M M where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_act := fun _ _ => rfl
  map_hom := fun _ _ h => h

private def grHomZero {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M N : GrMod A) : GrHom M N where
  fn := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun c _ => (N.smul_zero_right c).symm
  map_act := fun a _ => (N.act_zero_right a).symm
  map_hom := fun n _ _ => N.isHom_zero n

/-! ## Section 2: Affirmative Answer for Balanced Dualizing Complexes -/

private theorem residueMod_one_torsion {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) :
    IsTorsion A (residueMod A) (1 : k) := by
  refine ⟨1, fun m a hm ha => ?_⟩
  dsimp [residueMod]
  rw [A.aug_pos m a hm ha, zero_mul]

private theorem kZeroCohom_of_trivial {k : Type} [Field k] (T : KComplex k) (j : Int)
    (h : ∀ x : T.obj j, x = T.zero j) : KZeroCohom T j := by
  intro x _
  refine ⟨T.zero (j - 1), ?_⟩
  rw [T.d_zero (j - 1), h x]
  exact (cast_dep_eq T.zero (Int.sub_add_cancel j 1).symm).symm

private theorem extZero_not_nonzero {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (M : GrMod A) (I : GrComplex A) (i : Int)
    (hz : ExtZero M I i) (hnz : ExtNonzero M I i) : False := by
  rcases hnz with ⟨f, hf, hnot⟩
  rcases hz f hf with ⟨g, hg⟩
  rcases hnot g with ⟨x, hx⟩
  exact hx (hg x)

private theorem hasInjDim_unique {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (I : GrComplex A) {d₁ d₂ : Int} (h₁ : HasInjDim I d₁) (h₂ : HasInjDim I d₂) :
    d₁ = d₂ := by
  rcases Int.lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · rcases h₂.2 with ⟨M, hM⟩
    exact False.elim (extZero_not_nonzero M I d₂ (h₁.1 M d₂ hlt) hM)
  · exact heq
  · rcases h₁.2 with ⟨M, hM⟩
    exact False.elim (extZero_not_nonzero M I d₁ (h₂.1 M d₁ hgt) hM)

private theorem balanced_hasInjDim_left {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (R : BimodComplex A) (B : BalancedDualizingComplex A R) :
    HasInjDim B.resL 0 := by
  constructor
  · intro M i hi
    rw [B.localDualityL_zero M i]
    apply kZeroCohom_of_trivial
    exact B.locL.concentrated_nonneg M (-i) (int_neg_lt_zero hi)
  · refine ⟨residueMod A, ?_⟩
    rw [B.localDualityL_nonzero (residueMod A) 0]
    exact B.locL.h0_detects_torsion (residueMod A) (1 : k)
      (residueMod_one_torsion A) (@field_one_ne_zero k _)

private theorem balanced_hasInjDim_right {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (R : BimodComplex A) (B : BalancedDualizingComplex A R) :
    HasInjDim B.resR 0 := by
  constructor
  · intro N i hi
    rw [B.localDualityR_zero N i]
    apply kZeroCohom_of_trivial
    exact B.locR.concentrated_nonneg N (-i) (int_neg_lt_zero hi)
  · refine ⟨residueMod A.op, ?_⟩
    rw [B.localDualityR_nonzero (residueMod A.op) 0]
    exact B.locR.h0_detects_torsion (residueMod A.op) (1 : k)
      (residueMod_one_torsion A.op) (@field_one_ne_zero k _)

/-! ## Section 3: Minimal Complex Top/Bottom Degree Theorems & Left-Right Symmetry -/

private theorem minimal_hasTopDeg_hasInjDim {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (I : GrComplex A) (d : Int)
    (hmin : IsMinimalComplex I) (htop : HasTopDeg I d) :
    HasInjDim I d := by
  constructor
  · intro M i hi f _
    refine ⟨grHomZero M (I.obj (i - 1)), fun x => ?_⟩
    dsimp [grHomZero]
    rw [(I.d (i - 1)).map_zero, htop.1 i hi (f.fn x)]
    exact (cast_dep_eq (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm).symm
  · refine ⟨I.obj d, grHomId (I.obj d), ?_, ?_⟩
    · intro x
      exact htop.1 (d + 1) (int_lt_add_one d) ((I.d d).fn x)
    · intro g
      rcases htop.2 with ⟨n, x, hx_hom, hx_ne⟩
      refine ⟨x, fun heq => ?_⟩
      dsimp [grHomId] at heq
      -- Show `g.fn x ≠ zero`
      have hgx_ne : g.fn x ≠ (I.obj (d - 1)).zero := by
        intro hgx0
        rw [hgx0, (I.d (d - 1)).map_zero] at heq
        have hzero : (I.obj (d - 1 + 1)).zero =
            cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel d 1).symm) (I.obj d).zero :=
          (cast_dep_eq (fun j => (I.obj j).zero) (Int.sub_add_cancel d 1).symm).symm
        rw [hzero] at heq
        exact hx_ne (cast_inj _ heq).symm
      -- Apply essentiality of `ker(d^{d-1}) ⊆ I^{d-1}` to `g.fn x`
      have hgx_hom : (I.obj (d - 1)).isHom n (g.fn x) := g.map_hom n x hx_hom
      rcases hmin (d - 1) n (g.fn x) hgx_hom hgx_ne with ⟨m, a, _ha_hom, hact_ne, hker⟩
      -- Compute `a · x = 0` from `d^{d-1}(a · g(x)) = 0`
      have hact_cast : (I.obj (d - 1 + 1)).act a
          (cast (congrArg (fun j => (I.obj j).carrier) (Int.sub_add_cancel d 1).symm) x) =
          (I.obj (d - 1 + 1)).zero := by
        rw [← heq, ← (I.d (d - 1)).map_act a (g.fn x)]
        exact hker
      rw [← cast_act_eq I (Int.sub_add_cancel d 1).symm a x,
          ← cast_dep_eq (fun j => (I.obj j).zero) (Int.sub_add_cancel d 1).symm] at hact_cast
      have hax0 : (I.obj d).act a x = (I.obj d).zero := cast_inj _ hact_cast
      -- Contradiction: `a · g(x) = g(a · x) = g(0) = 0`
      apply hact_ne
      rw [← g.map_act a x, hax0, g.map_zero]

private theorem minimal_hasBottomDeg_cohom {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (I : GrComplex A) (a : Int)
    (hmin : IsMinimalComplex I) (hbot : HasBottomDeg I a) :
    HasNonzeroCohom I a ∧ (∀ i : Int, i < a → HasZeroCohom I i) := by
  constructor
  · rcases hbot.2 with ⟨n, x, hx_hom, hx_ne⟩
    rcases hmin a n x hx_hom hx_ne with ⟨m, r, _hr_hom, hrx_ne, hrx_ker⟩
    refine ⟨(I.obj a).act r x, hrx_ker, fun y hy => ?_⟩
    have hy0 : y = (I.obj (a - 1)).zero := hbot.1 (a - 1) (Int.sub_lt_self a (by decide)) y
    rw [hy0, (I.d (a - 1)).map_zero,
        ← cast_dep_eq (fun j => (I.obj j).zero) (Int.sub_add_cancel a 1).symm] at hy
    exact hrx_ne (cast_inj _ hy).symm
  · intro i hi x _
    refine ⟨(I.obj (i - 1)).zero, ?_⟩
    rw [(I.d (i - 1)).map_zero, hbot.1 i hi x]
    exact (cast_dep_eq (fun j => (I.obj j).zero) (Int.sub_add_cancel i 1).symm).symm

private theorem hasZeroCohom_not_nonzero {k C : Type} [Field k] [AddCommGroup C]
    {A : ConnGradedAlg k C} (X : GrComplex A) (i : Int)
    (hz : HasZeroCohom X i) (hnz : HasNonzeroCohom X i) : False := by
  rcases hnz with ⟨x, hx, hnot⟩
  rcases hz x hx with ⟨y, hy⟩
  exact hnot y hy

private theorem bimod_cohom_zero_iff {k C : Type} [Field k] [AddCommGroup C]
    {A : ConnGradedAlg k C} (R : BimodComplex A) (i : Int) :
    HasZeroCohom R.leftComplex i ↔ HasZeroCohom R.rightComplex i :=
  Iff.rfl

private theorem balanced_support_symmetry {k C : Type} [Field k] [AddCommGroup C]
    (A : ConnGradedAlg k C) (R : BimodComplex A) (B : BalancedDualizingComplex A R)
    (aL dL aR dR : Int)
    (hbotL : HasBottomDeg B.resL aL) (htopL : HasTopDeg B.resL dL)
    (hbotR : HasBottomDeg B.resR aR) (htopR : HasTopDeg B.resR dR) :
    dL = dR ∧ dL = 0 ∧ aL = aR ∧ dL - aL = dR - aR := by
  have hdL0 : dL = 0 :=
    hasInjDim_unique B.resL (minimal_hasTopDeg_hasInjDim A B.resL dL B.minL htopL)
      (balanced_hasInjDim_left A R B)
  have hdR0 : dR = 0 :=
    hasInjDim_unique B.resR (minimal_hasTopDeg_hasInjDim A.op B.resR dR B.minR htopR)
      (balanced_hasInjDim_right A R B)
  have hdLR : dL = dR := hdL0.trans hdR0.symm
  have ⟨hncL, hzcL⟩ := minimal_hasBottomDeg_cohom A B.resL aL B.minL hbotL
  have ⟨hncR, hzcR⟩ := minimal_hasBottomDeg_cohom A.op B.resR aR B.minR hbotR
  have haLR : aL = aR := by
    rcases Int.lt_trichotomy aL aR with hlt | heq | hgt
    · have hzR : HasZeroCohom R.rightComplex aL := (B.qisR_zero aL).mp (hzcR aL hlt)
      have hzL : HasZeroCohom R.leftComplex aL := (bimod_cohom_zero_iff R aL).mpr hzR
      have hnL : HasNonzeroCohom R.leftComplex aL := (B.qisL_nonzero aL).mp hncL
      exact False.elim (hasZeroCohom_not_nonzero R.leftComplex aL hzL hnL)
    · exact heq
    · have hzL : HasZeroCohom R.leftComplex aR := (B.qisL_zero aR).mp (hzcL aR hgt)
      have hzR : HasZeroCohom R.rightComplex aR := (bimod_cohom_zero_iff R aR).mp hzL
      have hnR : HasNonzeroCohom R.rightComplex aR := (B.qisR_nonzero aR).mp hncR
      exact False.elim (hasZeroCohom_not_nonzero R.rightComplex aR hzR hnR)
  exact ⟨hdLR, hdL0, haLR, by rw [hdLR, haLR]⟩

/-! ## Section 4: Explicit 1-Dimensional Witness $A = k[x]$ and $0 \to k[x, x^{-1}] \to k[x, x^{-1}]/k[x] \to 0$ -/

private def finSum {k : Type} [Field k] : Nat → (Nat → k) → k
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

private theorem finSum_congr {k : Type} [Field k] (m : Nat) (f g : Nat → k)
    (h : ∀ i, i < m → f i = g i) : finSum m f = finSum m g := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r)]

private theorem finSum_zero {k : Type} [Field k] (m : Nat) (f : Nat → k)
    (h : ∀ i, i < m → f i = 0) : finSum m f = 0 := by
  induction m with
  | zero => rfl
  | succ r ih =>
    dsimp [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h r (Nat.lt_succ_self r), add_zero]

private theorem finSum_add {k : Type} [Field k] (m : Nat) (f g : Nat → k) :
    finSum m (fun i => f i + g i) = finSum m f + finSum m g := by
  induction m with
  | zero => dsimp [finSum]; exact (add_zero 0).symm
  | succ r ih =>
    dsimp [finSum]
    rw [ih, add_assoc, ← add_assoc (finSum r g), add_comm (finSum r g) (f r),
        add_assoc (f r), ← add_assoc]

private theorem finSum_mul_left {k : Type} [Field k] (m : Nat) (c : k) (f : Nat → k) :
    finSum m (fun i => c * f i) = c * finSum m f := by
  induction m with
  | zero => dsimp [finSum]; exact (mul_zero c).symm
  | succ r ih => dsimp [finSum]; rw [ih, mul_add]

private theorem finSum_mul_right {k : Type} [Field k] (m : Nat) (f : Nat → k) (c : k) :
    finSum m (fun i => f i * c) = finSum m f * c := by
  induction m with
  | zero => dsimp [finSum]; exact (zero_mul c).symm
  | succ r ih => dsimp [finSum]; rw [ih, add_mul]

private theorem finSum_extend {k : Type} [Field k] (m d : Nat) (f : Nat → k)
    (h : ∀ i, m ≤ i → f i = 0) : finSum (m + d) f = finSum m f := by
  induction d with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_succ]
    dsimp [finSum]
    rw [ih, h (m + r) (Nat.le_add_right m r), add_zero]

private theorem finSum_eq_single {k : Type} [Field k] (m j : Nat) (f : Nat → k)
    (hj : j < m) (h0 : ∀ i, i < m → i ≠ j → f i = 0) :
    finSum m f = f j := by
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    dsimp [finSum]
    by_cases hr : r = j
    · subst hr
      rw [finSum_zero r f (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), zero_add]
    · have hjr : j < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun h => hr h.symm)
      rw [ih hjr (fun i hi => h0 i (Nat.lt_succ_of_lt hi)),
          h0 r (Nat.lt_succ_self r) hr, add_zero]

private theorem finSum_swap {k : Type} [Field k] (m n : Nat) (f : Nat → Nat → k) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finSum]
    exact (finSum_zero n _ (fun _ _ => rfl)).symm
  | succ r ih =>
    dsimp [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_cauchy_assoc {k : Type} [Field k] (a b c : Nat → k) (n : Nat) :
    finSum (n + 1) (fun i => finSum (i + 1) (fun j => a j * b (i - j)) * c (n - i)) =
    finSum (n + 1) (fun j => a j * finSum (n - j + 1) (fun t => b t * c (n - j - t))) := by
  have h1 : finSum (n + 1) (fun i => finSum (i + 1) (fun j => a j * b (i - j)) * c (n - i)) =
      finSum (n + 1) (fun i => finSum (n + 1) (fun j => if j ≤ i then a j * b (i - j) * c (n - i) else 0)) := by
    apply finSum_congr; intro i hi
    rw [← finSum_mul_right]
    have hsplit : n + 1 = (i + 1) + (n - i) := by
      have : i ≤ n := Nat.le_of_lt_succ hi
      rw [Nat.add_comm i 1, Nat.add_assoc, Nat.add_sub_of_le this, Nat.add_comm]
    rw [hsplit, finSum_extend (i + 1) (n - i) _ (fun j hj => if_neg (Nat.not_le_of_gt hj))]
    apply finSum_congr; intro j hj
    exact (if_pos (Nat.le_of_lt_succ hj)).symm
  rw [h1, finSum_swap]
  apply finSum_congr; intro j hj
  rw [← finSum_mul_left]
  have hshift : ∀ m, finSum m (fun i => if j ≤ i then a j * b (i - j) * c (n - i) else 0) =
      if j < m then finSum (m - j) (fun t => a j * (b t * c (n - j - t))) else 0 := by
    intro m
    induction m with
    | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
    | succ r ih =>
      dsimp [finSum]; rw [ih]
      by_cases hjr : j < r
      · have hjr1 : j < r + 1 := Nat.lt_succ_of_lt hjr
        have hsub : r + 1 - j = (r - j) + 1 := Nat.succ_sub (Nat.le_of_lt hjr)
        rw [if_pos hjr, if_pos (Nat.le_of_lt hjr), if_pos hjr1, hsub]
        dsimp [finSum]
        have hsub2 : n - j - (r - j) = n - r := by
          rw [Nat.sub_sub, Nat.add_sub_of_le (Nat.le_of_lt hjr)]
        rw [hsub2, mul_assoc]
      · by_cases heq : j = r
        · subst heq
          rw [if_neg (Nat.lt_irrefl j), zero_add, if_pos (Nat.le_refl j), if_pos (Nat.lt_succ_self j)]
          have hsub1 : j + 1 - j = 1 := by rw [Nat.add_comm, Nat.add_sub_cancel]
          rw [hsub1]; dsimp [finSum]
          rw [zero_add, Nat.sub_self, mul_assoc]
        · have hgt : r < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjr) (fun h => heq h.symm)
          rw [if_neg hjr, if_neg (Nat.not_le_of_gt hgt), add_zero, if_neg (Nat.not_lt_of_ge hgt)]
  rw [hshift (n + 1), if_pos hj, Nat.succ_sub (Nat.le_of_lt_succ hj)]

/-! ### Constructive Polynomial Algebra $k[x]$ via Quotient -/

private structure PolyRaw (k : Type) [Field k] where
  coeff : Nat → k
  bound : Nat
  van : ∀ n, bound ≤ n → coeff n = 0

private abbrev Poly (k : Type) [Field k] : Type :=
  Quot (fun p q : PolyRaw k => p.coeff = q.coeff)

private abbrev polyMk {k : Type} [Field k] (r : PolyRaw k) : Poly k := Quot.mk _ r

private def polyCoeff {k : Type} [Field k] (p : Poly k) (n : Nat) : k :=
  Quot.lift (fun r : PolyRaw k => r.coeff n) (fun _ _ h => congrFun h n) p

private theorem poly_ext {k : Type} [Field k] {p q : Poly k}
    (h : ∀ n, polyCoeff p n = polyCoeff q n) : p = q := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  exact Quot.sound (funext h)

private def polyZero {k : Type} [Field k] : Poly k :=
  polyMk ⟨fun _ => 0, 0, fun _ _ => rfl⟩

private def polyOne {k : Type} [Field k] : Poly k :=
  polyMk ⟨fun | 0 => 1 | _ + 1 => 0, 1, fun n hn => by
    cases n with | zero => exact absurd hn (by decide) | succ _ => rfl⟩

private def polyMonom {k : Type} [Field k] (d : Nat) : Poly k :=
  polyMk ⟨fun n => if n = d then 1 else 0, d + 1, fun _ hn =>
    if_neg (Nat.ne_of_gt hn)⟩

private def polyAdd {k : Type} [Field k] : Poly k → Poly k → Poly k :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => polyMk ⟨fun n => p.coeff n + q.coeff n, p.bound + q.bound, fun n hn => by
        rw [p.van n (Nat.le_trans (Nat.le_add_right p.bound q.bound) hn),
            q.van n (Nat.le_trans (Nat.le_add_left q.bound p.bound) hn), add_zero]⟩)
      (fun q₁ q₂ hq => poly_ext (fun n => by dsimp [polyCoeff]; rw [congrFun hq n])))
    (fun p₁ p₂ hp => funext (fun q => by
      induction q using Quot.ind with | _ rq =>
      exact poly_ext (fun n => by dsimp [polyCoeff]; rw [congrFun hp n])))

private def polyNeg {k : Type} [Field k] : Poly k → Poly k :=
  Quot.lift
    (fun p => polyMk ⟨fun n => -(p.coeff n), p.bound, fun n hn => by rw [p.van n hn, neg_zero]⟩)
    (fun p₁ p₂ hp => poly_ext (fun n => by dsimp [polyCoeff]; rw [congrFun hp n]))

private def polySmul {k : Type} [Field k] (c : k) : Poly k → Poly k :=
  Quot.lift
    (fun p => polyMk ⟨fun n => c * p.coeff n, p.bound, fun n hn => by rw [p.van n hn, mul_zero]⟩)
    (fun p₁ p₂ hp => poly_ext (fun n => by dsimp [polyCoeff]; rw [congrFun hp n]))

private def polyMul {k : Type} [Field k] : Poly k → Poly k → Poly k :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => polyMk ⟨fun n => finSum (n + 1) (fun i => p.coeff i * q.coeff (n - i)),
        p.bound + q.bound, fun n hn => by
          apply finSum_zero; intro i _
          by_cases hi : p.bound ≤ i
          · rw [p.van i hi, zero_mul]
          · have hi' : i < p.bound := Nat.lt_of_not_ge hi
            have hsub : q.bound ≤ n - i := by
              have h1 : q.bound + i ≤ n :=
                Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hi') q.bound)
                  (by rw [Nat.add_comm]; exact hn)
              exact Nat.le_sub_of_add_le h1
            rw [q.van (n - i) hsub, mul_zero]⟩)
      (fun q₁ q₂ hq => poly_ext (fun n => by
        dsimp [polyCoeff]
        apply finSum_congr; intro i _; rw [congrFun hq (n - i)])))
    (fun p₁ p₂ hp => funext (fun q => by
      induction q using Quot.ind with | _ rq =>
      exact poly_ext (fun n => by
        dsimp [polyCoeff]
        apply finSum_congr; intro i _; rw [congrFun hp i])))

private theorem polyCoeff_zero {k : Type} [Field k] (n : Nat) :
    polyCoeff (polyZero (k := k)) n = 0 := rfl

private theorem polyCoeff_add {k : Type} [Field k] (p q : Poly k) (n : Nat) :
    polyCoeff (polyAdd p q) n = polyCoeff p n + polyCoeff q n := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq => rfl

private theorem polyCoeff_neg {k : Type} [Field k] (p : Poly k) (n : Nat) :
    polyCoeff (polyNeg p) n = -(polyCoeff p n) := by
  induction p using Quot.ind with | _ rp => rfl

private theorem polyCoeff_smul {k : Type} [Field k] (c : k) (p : Poly k) (n : Nat) :
    polyCoeff (polySmul c p) n = c * polyCoeff p n := by
  induction p using Quot.ind with | _ rp => rfl

private theorem polyCoeff_mul {k : Type} [Field k] (p q : Poly k) (n : Nat) :
    polyCoeff (polyMul p q) n = finSum (n + 1) (fun i => polyCoeff p i * polyCoeff q (n - i)) := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq => rfl

private def polyNsmul {k : Type} [Field k] : Nat → Poly k → Poly k
  | 0, _ => polyZero
  | n + 1, p => polyAdd (polyNsmul n p) p

private def polyZsmul {k : Type} [Field k] : Int → Poly k → Poly k
  | Int.ofNat n, p => polyNsmul n p
  | Int.negSucc n, p => polyNeg (polyNsmul (n + 1) p)

local instance polyAddCommGroup (k : Type) [Field k] : AddCommGroup (Poly k) where
  add := polyAdd
  add_assoc := fun a b c => poly_ext (fun n => by
    change polyCoeff (polyAdd (polyAdd a b) c) n = polyCoeff (polyAdd a (polyAdd b c)) n
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, add_assoc])
  zero := polyZero
  zero_add := fun a => poly_ext (fun n => by
    change polyCoeff (polyAdd polyZero a) n = polyCoeff a n
    rw [polyCoeff_add, polyCoeff_zero, zero_add])
  add_zero := fun a => poly_ext (fun n => by
    change polyCoeff (polyAdd a polyZero) n = polyCoeff a n
    rw [polyCoeff_add, polyCoeff_zero, add_zero])
  nsmul := polyNsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := polyNeg
  zsmul := polyZsmul
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := fun a => poly_ext (fun n => by
    change polyCoeff (polyAdd (polyNeg a) a) n = polyCoeff polyZero n
    rw [polyCoeff_add, polyCoeff_neg, polyCoeff_zero, neg_add_cancel])
  add_comm := fun a b => poly_ext (fun n => by
    change polyCoeff (polyAdd a b) n = polyCoeff (polyAdd b a) n
    rw [polyCoeff_add, polyCoeff_add, add_comm])

private def polyAlg (k : Type) [Field k] : @ConnGradedAlg k (Poly k) _ (polyAddCommGroup k) :=
  letI := polyAddCommGroup k
  { smul := polySmul
    one := polyOne
    mul := polyMul
    isHom := fun d p => ∀ n, n ≠ d → polyCoeff p n = 0
    aug := fun p => polyCoeff p 0
    mul_assoc := fun a b c => poly_ext (fun n => by
      simp only [polyCoeff_mul]
      exact finSum_cauchy_assoc (polyCoeff a) (polyCoeff b) (polyCoeff c) n)
    one_mul := fun a => poly_ext (fun n => by
      rw [polyCoeff_mul]
      rw [finSum_eq_single (n + 1) 0 _ (Nat.zero_lt_succ n) (fun i _ hi => by
        cases i with | zero => exact absurd rfl hi | succ _ => exact zero_mul _)]
      change 1 * polyCoeff a (n - 0) = polyCoeff a n
      rw [one_mul, Nat.sub_zero])
    mul_one := fun a => poly_ext (fun n => by
      rw [polyCoeff_mul]
      rw [finSum_eq_single (n + 1) n _ (Nat.lt_succ_self n) (fun i hi hne => by
        have hpos : 0 < n - i := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hne)
        cases hsub : n - i with
        | zero => rw [hsub] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        | succ _ => exact mul_zero _)]
      rw [Nat.sub_self]; exact mul_one _)
    mul_add_left := fun a b c => poly_ext (fun n => by
      change polyCoeff (polyMul (polyAdd a b) c) n = polyCoeff (polyAdd (polyMul a c) (polyMul b c)) n
      rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← finSum_add]
      apply finSum_congr; intro i _; rw [polyCoeff_add, add_mul])
    mul_add_right := fun a b c => poly_ext (fun n => by
      change polyCoeff (polyMul a (polyAdd b c)) n = polyCoeff (polyAdd (polyMul a b) (polyMul a c)) n
      rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← finSum_add]
      apply finSum_congr; intro i _; rw [polyCoeff_add, mul_add])
    smul_one := fun a => poly_ext (fun n => by rw [polyCoeff_smul, one_mul])
    smul_zero := fun a => poly_ext (fun n => by rw [polyCoeff_smul, zero_mul]; rfl)
    smul_add := fun c a b => poly_ext (fun n => by
      change polyCoeff (polySmul c (polyAdd a b)) n = polyCoeff (polyAdd (polySmul c a) (polySmul c b)) n
      rw [polyCoeff_smul, polyCoeff_add, polyCoeff_add, polyCoeff_smul, polyCoeff_smul, mul_add])
    smul_mul_left := fun c a b => poly_ext (fun n => by
      rw [polyCoeff_mul, polyCoeff_smul, polyCoeff_mul, ← finSum_mul_left]
      apply finSum_congr; intro i _; rw [polyCoeff_smul, mul_assoc])
    smul_mul_right := fun c a b => poly_ext (fun n => by
      rw [polyCoeff_mul, polyCoeff_smul, polyCoeff_mul, ← finSum_mul_left]
      apply finSum_congr; intro i _
      rw [polyCoeff_smul, ← mul_assoc, mul_comm (polyCoeff a i) c, mul_assoc])
    isHom_zero := fun _ _ _ => rfl
    isHom_one := fun n hn => by cases n with | zero => exact absurd rfl hn | succ _ => rfl
    isHom_mul := fun m n a b ha hb r hr => by
      rw [polyCoeff_mul]
      apply finSum_zero; intro i hi
      by_cases him : i = m
      · subst him
        have hne : r - i ≠ n := by
          intro heq
          exact hr (by rw [← heq, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)])
        rw [hb (r - i) hne, mul_zero]
      · rw [ha i him, zero_mul]
    aug_one := rfl
    aug_add := fun a b => polyCoeff_add a b 0
    aug_mul := fun a b => by rw [polyCoeff_mul]; dsimp [finSum]; rw [zero_add]
    aug_pos := fun n a hn ha => ha 0 (Nat.ne_of_lt hn) }

/-! ### Constructive Laurent Module $k[x, x^{-1}]$ and Quotient $k[x, x^{-1}]/k[x]$ -/

private structure LaurentRaw (k : Type) [Field k] where
  coeff : Int → k
  lo : Int
  hi : Int
  van : ∀ n : Int, (n < lo ∨ hi < n) → coeff n = 0

private abbrev Laurent (k : Type) [Field k] : Type :=
  Quot (fun f g : LaurentRaw k => f.coeff = g.coeff)

private abbrev laurentMk {k : Type} [Field k] (r : LaurentRaw k) : Laurent k := Quot.mk _ r

private def laurentCoeff {k : Type} [Field k] (f : Laurent k) (n : Int) : k :=
  Quot.lift (fun r : LaurentRaw k => r.coeff n) (fun _ _ h => congrFun h n) f

private theorem laurent_ext {k : Type} [Field k] {f g : Laurent k}
    (h : ∀ n, laurentCoeff f n = laurentCoeff g n) : f = g := by
  induction f using Quot.ind with | _ rf =>
  induction g using Quot.ind with | _ rg =>
  exact Quot.sound (funext h)

private def laurentZero {k : Type} [Field k] : Laurent k :=
  laurentMk ⟨fun _ => 0, 0, -1, fun _ _ => rfl⟩

private def laurentMonom0 {k : Type} [Field k] : Laurent k :=
  laurentMk ⟨fun n => if n = 0 then 1 else 0, 0, 0, fun n hn => by
    cases hn with
    | inl h => exact if_neg (Int.ne_of_lt h)
    | inr h => exact if_neg (Int.ne_of_gt h)⟩

private def laurentAdd {k : Type} [Field k] : Laurent k → Laurent k → Laurent k :=
  Quot.lift
    (fun f => Quot.lift
      (fun g => laurentMk ⟨fun n => f.coeff n + g.coeff n,
        min f.lo g.lo, max f.hi g.hi, fun n hn => by
          cases hn with
          | inl h =>
            rw [f.van n (Or.inl (Int.lt_of_lt_of_le h (Int.min_le_left _ _))),
                g.van n (Or.inl (Int.lt_of_lt_of_le h (Int.min_le_right _ _))), add_zero]
          | inr h =>
            rw [f.van n (Or.inr (Int.lt_of_le_of_lt (Int.le_max_left _ _) h)),
                g.van n (Or.inr (Int.lt_of_le_of_lt (Int.le_max_right _ _) h)), add_zero]⟩)
      (fun g₁ g₂ hg => laurent_ext (fun n => by dsimp [laurentCoeff]; rw [congrFun hg n])))
    (fun f₁ f₂ hf => funext (fun g => by
      induction g using Quot.ind with | _ rg =>
      exact laurent_ext (fun n => by dsimp [laurentCoeff]; rw [congrFun hf n])))

private def laurentNeg {k : Type} [Field k] : Laurent k → Laurent k :=
  Quot.lift
    (fun f => laurentMk ⟨fun n => -(f.coeff n), f.lo, f.hi, fun n hn => by rw [f.van n hn, neg_zero]⟩)
    (fun f₁ f₂ hf => laurent_ext (fun n => by dsimp [laurentCoeff]; rw [congrFun hf n]))

private def laurentSmul {k : Type} [Field k] (c : k) : Laurent k → Laurent k :=
  Quot.lift
    (fun f => laurentMk ⟨fun n => c * f.coeff n, f.lo, f.hi, fun n hn => by rw [f.van n hn, mul_zero]⟩)
    (fun f₁ f₂ hf => laurent_ext (fun n => by dsimp [laurentCoeff]; rw [congrFun hf n]))

private theorem finSum_bound_indep {k : Type} [Field k] (b₁ b₂ : Nat) (f g : Nat → k)
    (hfg : ∀ i, f i = g i) (hf : ∀ i, b₁ ≤ i → f i = 0) (hg : ∀ i, b₂ ≤ i → g i = 0) :
    finSum b₁ f = finSum b₂ g := by
  have h1 : finSum (b₁ + b₂) f = finSum b₁ f := finSum_extend b₁ b₂ f hf
  have h2 : finSum (b₂ + b₁) g = finSum b₂ g := finSum_extend b₂ b₁ g hg
  rw [← h1, ← h2, Nat.add_comm b₁ b₂]
  exact finSum_congr (b₂ + b₁) f g (fun i _ => hfg i)

private def laurentAct {k : Type} [Field k] : Poly k → Laurent k → Laurent k :=
  Quot.lift
    (fun p => Quot.lift
      (fun f => laurentMk
        ⟨fun n => finSum p.bound (fun i => p.coeff i * f.coeff (n - (i : Int))),
         f.lo, f.hi + (p.bound : Int), fun n hn => by
           apply finSum_zero; intro i hi
           cases hn with
           | inl hlt =>
             have h1 : n - (i : Int) < f.lo := by
               have hle : n - (i : Int) ≤ n := Int.sub_le_self n (Int.natCast_nonneg i)
               exact Int.lt_of_le_of_lt hle hlt
             rw [f.van _ (Or.inl h1), mul_zero]
           | inr hgt =>
             have hi_le : (i : Int) ≤ (p.bound : Int) := Int.ofNat_le.mpr (Nat.le_of_lt hi)
             have h1 : f.hi < n - (i : Int) := by
               have h2 : f.hi + (i : Int) < n := Int.lt_of_le_of_lt (Int.add_le_add_left hi_le f.hi) hgt
               exact Int.lt_sub_right_of_add_lt h2
             rw [f.van _ (Or.inr h1), mul_zero]⟩)
      (fun f₁ f₂ hf => laurent_ext (fun n => by
        dsimp [laurentCoeff]
        apply finSum_congr; intro i _; rw [congrFun hf (n - (i : Int))])))
    (fun p₁ p₂ hp => funext (fun f => by
      induction f using Quot.ind with | _ rf =>
      exact laurent_ext (fun n => by
        dsimp [laurentCoeff]
        exact finSum_bound_indep p₁.bound p₂.bound _ _
          (fun i => by rw [congrFun hp i])
          (fun i hi => by rw [p₁.van i hi, zero_mul])
          (fun i hi => by rw [p₂.van i hi, zero_mul]))))

private theorem laurentCoeff_act_mk {k : Type} [Field k] (rp : PolyRaw k) (f : Laurent k) (n : Int) :
    laurentCoeff (laurentAct (polyMk rp) f) n =
      finSum rp.bound (fun i => rp.coeff i * laurentCoeff f (n - (i : Int))) := by
  induction f using Quot.ind with | _ rf => rfl

private theorem laurentAct_mul {k : Type} [Field k] (p q : Poly k) (f : Laurent k) :
    laurentAct (polyMul p q) f = laurentAct p (laurentAct q f) := by
  induction p using Quot.ind with | _ rp =>
  induction q using Quot.ind with | _ rq =>
  apply laurent_ext; intro n
  have hL : laurentCoeff (laurentAct (polyMul (polyMk rp) (polyMk rq)) f) n =
      finSum (rp.bound + rq.bound)
        (fun r => finSum (r + 1) (fun i => rp.coeff i * rq.coeff (r - i)) * laurentCoeff f (n - (r : Int))) := by
    induction f using Quot.ind with | _ rf => rfl
  rw [hL, laurentCoeff_act_mk]
  have hR : finSum rp.bound (fun i => rp.coeff i * laurentCoeff (laurentAct (polyMk rq) f) (n - (i : Int))) =
      finSum rp.bound (fun i => finSum rq.bound
        (fun j => rp.coeff i * rq.coeff j * laurentCoeff f (n - ((i + j : Nat) : Int)))) := by
    apply finSum_congr; intro i _
    rw [laurentCoeff_act_mk, ← finSum_mul_left]
    apply finSum_congr; intro j _
    rw [← mul_assoc]
    congr 1; congr 1
    rw [Int.natCast_add, Int.sub_sub]
  rw [hR]
  have hL1 : finSum (rp.bound + rq.bound)
      (fun r => finSum (r + 1) (fun i => rp.coeff i * rq.coeff (r - i)) * laurentCoeff f (n - (r : Int))) =
      finSum (rp.bound + rq.bound)
        (fun r => finSum rp.bound (fun i =>
          if i ≤ r then rp.coeff i * rq.coeff (r - i) * laurentCoeff f (n - (r : Int)) else 0)) := by
    apply finSum_congr; intro r _
    rw [← finSum_mul_right]
    by_cases hr : r + 1 ≤ rp.bound
    · have hsp : rp.bound = (r + 1) + (rp.bound - (r + 1)) := (Nat.add_sub_of_le hr).symm
      rw [hsp, finSum_extend (r + 1) (rp.bound - (r + 1)) _ (fun i hi => if_neg (Nat.not_le_of_gt hi))]
      apply finSum_congr; intro i hi
      exact (if_pos (Nat.le_of_lt_succ hi)).symm
    · have hsp : r + 1 = rp.bound + (r + 1 - rp.bound) := (Nat.add_sub_of_le (Nat.le_of_not_ge hr)).symm
      rw [hsp, finSum_extend rp.bound (r + 1 - rp.bound) _ (fun i hi => by rw [rp.van i hi, zero_mul, zero_mul])]
      apply finSum_congr; intro i hi
      have hir : i ≤ r := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi (Nat.le_of_not_ge hr))
      exact (if_pos hir).symm
  rw [hL1, finSum_swap]
  apply finSum_congr; intro i hi
  have hshift : ∀ m, finSum m (fun r => if i ≤ r then rp.coeff i * rq.coeff (r - i) * laurentCoeff f (n - (r : Int)) else 0) =
      if i < m then finSum (m - i) (fun j => rp.coeff i * rq.coeff j * laurentCoeff f (n - ((i + j : Nat) : Int))) else 0 := by
    intro m
    induction m with
    | zero => rw [if_neg (Nat.not_lt_zero _)]; rfl
    | succ s ih =>
      dsimp [finSum]; rw [ih]
      by_cases his : i < s
      · have hsub : s + 1 - i = (s - i) + 1 := Nat.succ_sub (Nat.le_of_lt his)
        rw [if_pos his, if_pos (Nat.le_of_lt his), if_pos (Nat.lt_succ_of_lt his), hsub]
        dsimp [finSum]
        rw [← Int.natCast_add, Nat.add_sub_of_le (Nat.le_of_lt his)]
      · by_cases heq : i = s
        · subst heq
          rw [if_neg (Nat.lt_irrefl i), zero_add, if_pos (Nat.le_refl i), if_pos (Nat.lt_succ_self i)]
          have hsub1 : i + 1 - i = 1 := by rw [Nat.add_comm, Nat.add_sub_cancel]
          rw [hsub1]; dsimp [finSum]; rw [zero_add, Nat.sub_self, Int.add_zero]
        · have hgt : s < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt his) (fun h => heq h.symm)
          rw [if_neg his, if_neg (Nat.not_le_of_gt hgt), add_zero, if_neg (Nat.not_lt_of_ge hgt)]
  have hi_lt : i < rp.bound + rq.bound := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [hshift (rp.bound + rq.bound), if_pos hi_lt]
  have hge : rq.bound ≤ rp.bound + rq.bound - i := by
    have h1 : rq.bound + i ≤ rp.bound + rq.bound := by
      rw [Nat.add_comm rq.bound i]
      exact Nat.add_le_add_right (Nat.le_of_lt hi) rq.bound
    exact Nat.le_sub_of_add_le h1
  have hsp : rp.bound + rq.bound - i = rq.bound + (rp.bound + rq.bound - i - rq.bound) :=
    (Nat.add_sub_of_le hge).symm
  rw [hsp, finSum_extend rq.bound _ _ (fun j hj => by rw [rq.van j hj, mul_zero, zero_mul])]

private def laurentMod (k : Type) [Field k] :
    @GrMod k (Poly k) _ (polyAddCommGroup k) (polyAlg k) :=
  letI := polyAddCommGroup k
  { carrier := Laurent k
    zero := laurentZero
    add := laurentAdd
    neg := laurentNeg
    smul := laurentSmul
    act := laurentAct
    isHom := fun d f => ∀ n, n ≠ d → laurentCoeff f n = 0
    add_assoc := fun x y z => laurent_ext (fun n => by
      induction x using Quot.ind; induction y using Quot.ind; induction z using Quot.ind
      exact add_assoc _ _ _)
    zero_add := fun x => laurent_ext (fun n => by
      induction x using Quot.ind; exact zero_add _)
    add_zero := fun x => laurent_ext (fun n => by
      induction x using Quot.ind; exact add_zero _)
    neg_add_cancel := fun x => laurent_ext (fun n => by
      induction x using Quot.ind; exact neg_add_cancel _)
    add_comm := fun x y => laurent_ext (fun n => by
      induction x using Quot.ind; induction y using Quot.ind; exact add_comm _ _)
    smul_zero_right := fun c => laurent_ext (fun n => by
      dsimp [laurentSmul, laurentZero, laurentCoeff]; exact mul_zero c)
    act_zero_right := fun p => laurent_ext (fun n => by
      induction p using Quot.ind with | _ rp =>
      rw [laurentCoeff_act_mk]
      exact finSum_zero rp.bound _ (fun i _ => mul_zero _))
    act_add_right := fun p x y => laurent_ext (fun n => by
      induction p using Quot.ind with | _ rp =>
      induction x using Quot.ind with | _ rx =>
      induction y using Quot.ind with | _ ry =>
      dsimp [laurentAct, laurentAdd, laurentCoeff]
      rw [← finSum_add]
      apply finSum_congr; intro i _; exact mul_add _ _ _)
    act_one := fun x => laurent_ext (fun n => by
      change laurentCoeff (laurentAct polyOne x) n = laurentCoeff x n
      rw [polyOne, laurentCoeff_act_mk]
      dsimp [finSum]
      rw [zero_add, one_mul, Int.sub_zero])
    act_mul := fun p q x => laurentAct_mul p q x
    isHom_zero := fun _ _ _ => rfl
    isHom_act := fun m d p x hp hx r hr => by
      induction p using Quot.ind with | _ rp =>
      rw [laurentCoeff_act_mk]
      apply finSum_zero; intro i _
      by_cases him : i = m
      · subst him
        have hne : r - (i : Int) ≠ d := by
          intro heq
          exact hr (by rw [← heq, Int.sub_add_cancel])
        rw [hx (r - (i : Int)) hne, mul_zero]
      · have hp0 : rp.coeff i = 0 := hp i him
        rw [hp0, zero_mul] }

/-- Quotient module $k[x, x^{-1}]/k[x]$ represented constructively via quotient of
finitely supported sequences $\mathbb{N} \to k$ (index $j$ corresponds to $x^{-(j+1)}$). -/
private abbrev LaurentQuot (k : Type) [Field k] : Type := Poly k

private abbrev lqCoeff {k : Type} [Field k] (q : LaurentQuot k) (j : Nat) : k := polyCoeff q j

private def lqMonom0 {k : Type} [Field k] : LaurentQuot k := polyOne

private def lqAct {k : Type} [Field k] : Poly k → LaurentQuot k → LaurentQuot k :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => polyMk ⟨fun j => finSum p.bound (fun i => p.coeff i * q.coeff (j + i)),
        q.bound, fun j hj => by
          apply finSum_zero; intro i _
          rw [q.van (j + i) (Nat.le_trans hj (Nat.le_add_right j i)), mul_zero]⟩)
      (fun q₁ q₂ hq => poly_ext (fun j => by
        dsimp [polyCoeff]
        apply finSum_congr; intro i _; rw [congrFun hq (j + i)])))
    (fun p₁ p₂ hp => funext (fun q => by
      induction q using Quot.ind with | _ rq =>
      exact poly_ext (fun j => by
        dsimp [polyCoeff]
        exact finSum_bound_indep p₁.bound p₂.bound _ _
          (fun i => by rw [congrFun hp i])
          (fun i hi => by rw [p₁.van i hi, zero_mul])
          (fun i hi => by rw [p₂.van i hi, zero_mul]))))

private def laurentProj {k : Type} [Field k] : Laurent k → LaurentQuot k :=
  Quot.lift
    (fun f => polyMk ⟨fun j => f.coeff (-(j + 1 : Int)), (-f.lo).toNat, fun j hj => by
      apply f.van; left
      have h1 : (-f.lo) ≤ (j : Int) := by
        have h2 : (-f.lo) ≤ ((-f.lo).toNat : Int) := Int.self_le_toNat (-f.lo)
        exact Int.le_trans h2 (Int.ofNat_le.mpr hj)
      have h3 : -(j : Int) ≤ f.lo := by
        have := Int.neg_le_neg h1
        rw [Int.neg_neg] at this; exact this
      have h4 : -((j : Int) + 1) < -(j : Int) := by
        rw [Int.neg_add]
        exact Int.add_lt_of_lt_sub_left (by rw [Int.sub_self]; decide)
      exact Int.lt_of_lt_of_le h4 h3⟩)
    (fun f₁ f₂ hf => poly_ext (fun j => by dsimp [polyCoeff]; rw [congrFun hf _]))

private def laurentLift {k : Type} [Field k] : LaurentQuot k → Laurent k :=
  Quot.lift
    (fun q => laurentMk
      ⟨fun n => match n with | Int.ofNat _ => 0 | Int.negSucc j => q.coeff j,
       -(q.bound : Int), 0, fun n hn => by
         cases n with
         | ofNat _ => rfl
         | negSucc j =>
           cases hn with
           | inl hlt =>
             have hge : q.bound ≤ j := by
               have h1 : -((j : Int) + 1) < -(q.bound : Int) := hlt
               have h2 : (q.bound : Int) < (j : Int) + 1 := Int.lt_of_neg_lt_neg h1
               exact Nat.le_of_lt_succ (Int.ofNat_lt.mp h2)
             exact q.van j hge
           | inr hgt => exact absurd hgt (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero j)))⟩)
    (fun q₁ q₂ hq => laurent_ext (fun n => by
      cases n with
      | ofNat _ => rfl
      | negSucc j => exact congrFun hq j))

private theorem laurentProj_lift {k : Type} [Field k] (q : LaurentQuot k) :
    laurentProj (laurentLift q) = q := by
  induction q using Quot.ind with | _ rq =>
  exact poly_ext (fun _ => rfl)

private theorem laurentProj_act {k : Type} [Field k] (p : Poly k) (f : Laurent k) :
    laurentProj (laurentAct p f) = lqAct p (laurentProj f) := by
  induction p using Quot.ind with | _ rp =>
  induction f using Quot.ind with | _ rf =>
  apply poly_ext; intro j
  dsimp [laurentProj, laurentAct, lqAct, polyCoeff]
  apply finSum_congr; intro i _
  congr 1; congr 1
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_add,
      Int.add_assoc (-(j : Int)), Int.add_comm (-1 : Int) (-(i : Int)), ← Int.add_assoc]

private theorem lqAct_mul {k : Type} [Field k] (p q : Poly k) (x : LaurentQuot k) :
    lqAct (polyMul p q) x = lqAct p (lqAct q x) := by
  have hx : x = laurentProj (laurentLift x) := (laurentProj_lift x).symm
  rw [hx, ← laurentProj_act (polyMul p q), laurentAct_mul p q,
      laurentProj_act p, laurentProj_act q]

private def laurentQuotMod (k : Type) [Field k] :
    @GrMod k (Poly k) _ (polyAddCommGroup k) (polyAlg k) :=
  letI := polyAddCommGroup k
  { carrier := LaurentQuot k
    zero := polyZero
    add := polyAdd
    neg := polyNeg
    smul := polySmul
    act := lqAct
    isHom := fun d q => ∀ j : Nat, (-(j + 1 : Int)) ≠ d → lqCoeff q j = 0
    add_assoc := (polyAddCommGroup k).add_assoc
    zero_add := (polyAddCommGroup k).zero_add
    add_zero := (polyAddCommGroup k).add_zero
    neg_add_cancel := (polyAddCommGroup k).neg_add_cancel
    add_comm := (polyAddCommGroup k).add_comm
    smul_zero_right := fun c => poly_ext (fun j => by rw [polyCoeff_smul, polyCoeff_zero, mul_zero])
    act_zero_right := fun p => poly_ext (fun j => by
      induction p using Quot.ind with | _ rp =>
      dsimp [lqAct, polyZero, polyCoeff]
      exact finSum_zero rp.bound _ (fun i _ => mul_zero _))
    act_add_right := fun p x y => poly_ext (fun j => by
      induction p using Quot.ind with | _ rp =>
      induction x using Quot.ind with | _ rx =>
      induction y using Quot.ind with | _ ry =>
      dsimp [lqAct, polyAdd, polyCoeff]
      rw [← finSum_add]
      apply finSum_congr; intro i _; exact mul_add _ _ _)
    act_one := fun x => poly_ext (fun j => by
      induction x using Quot.ind with | _ rx =>
      change finSum 1 (fun i => (match i with | 0 => (1 : k) | _ + 1 => 0) * rx.coeff (j + i)) = rx.coeff j
      dsimp [finSum]
      rw [zero_add, one_mul])
    act_mul := lqAct_mul
    isHom_zero := fun _ _ _ => rfl
    isHom_act := fun m d p q hp hq j hj => by
      induction p using Quot.ind with | _ rp =>
      induction q using Quot.ind with | _ rq =>
      dsimp [lqAct, polyCoeff]
      apply finSum_zero; intro i _
      by_cases him : i = m
      · subst him
        have hne : -((j + i : Nat) + 1 : Int) ≠ d := by
          intro heq
          apply hj
          rw [← heq, Int.natCast_add, Int.neg_add, Int.neg_add, Int.neg_add,
              Int.add_assoc (-(j : Int)), Int.add_comm (-(i : Int)) (-1 : Int),
              ← Int.add_assoc, Int.add_assoc (-(j : Int) + -1), Int.add_left_neg, Int.add_zero]
        have hq0 : rq.coeff (j + i) = 0 := hq (j + i) hne
        rw [hq0, mul_zero]
      · have hp0 : rp.coeff i = 0 := hp i him
        rw [hp0, zero_mul] }

private def laurentProjHom (k : Type) [Field k] :
    @GrHom k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (laurentMod k) (laurentQuotMod k) :=
  letI := polyAddCommGroup k
  { fn := laurentProj
    map_zero := poly_ext (fun _ => rfl)
    map_add := fun x y => by
      induction x using Quot.ind; induction y using Quot.ind
      exact poly_ext (fun _ => rfl)
    map_smul := fun c x => by
      induction x using Quot.ind
      exact poly_ext (fun _ => rfl)
    map_act := laurentProj_act
    map_hom := fun d x hx j hj => by
      induction x using Quot.ind with | _ rx =>
      exact hx (-(j + 1 : Int)) hj }

/-- The explicit minimal injective resolution $0 \to k[x, x^{-1}] \xrightarrow{d^{-1}} k[x, x^{-1}]/k[x] \to 0$
in cohomological degrees $\{-1, 0\}$. -/
private def polyResObj (k : Type) [Field k] :
    Int → @GrMod k (Poly k) _ (polyAddCommGroup k) (polyAlg k)
  | Int.negSucc 0 => laurentMod k
  | Int.ofNat 0 => laurentQuotMod k
  | _ => @zeroGrMod k (Poly k) _ (polyAddCommGroup k) (polyAlg k)

private def polyResD (k : Type) [Field k] :
    ∀ i : Int, @GrHom k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyResObj k i) (polyResObj k (i + 1))
  | Int.negSucc 0 => laurentProjHom k
  | Int.negSucc (_ + 1) => @grHomZero k (Poly k) _ (polyAddCommGroup k) (polyAlg k) _ _
  | Int.ofNat _ => @grHomZero k (Poly k) _ (polyAddCommGroup k) (polyAlg k) _ _

private def polyRes (k : Type) [Field k] :
    @GrComplex k (Poly k) _ (polyAddCommGroup k) (polyAlg k) :=
  letI := polyAddCommGroup k
  { obj := polyResObj k
    d := polyResD k
    d_comp := fun i x => by
      cases i with
      | ofNat n => rfl
      | negSucc n =>
        cases n with
        | zero => rfl
        | succ m =>
          cases m with
          | zero =>
            change laurentProj laurentZero = polyZero
            exact poly_ext (fun _ => rfl)
          | succ _ => rfl }

private theorem polyRes_minimal (k : Type) [Field k] :
    @IsMinimalComplex k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) := by
  intro i
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      intro d (x : LaurentQuot k) _ hx
      refine ⟨0, polyOne, (polyAlg k).isHom_one, ?_, rfl⟩
      change lqAct polyOne x ≠ polyZero
      have hact : lqAct polyOne x = x := (laurentQuotMod k).act_one x
      rw [hact]
      exact hx
    | succ _ =>
      intro _ x _ hx
      exact absurd rfl hx
  | negSucc n =>
    cases n with
    | zero =>
      intro d (x : Laurent k) hx_hom hx_ne
      change ∀ n, n ≠ d → laurentCoeff x n = 0 at hx_hom
      change x ≠ laurentZero at hx_ne
      have hxd_ne : laurentCoeff x d ≠ 0 := by
        intro h0
        apply hx_ne
        apply laurent_ext; intro r
        by_cases hrd : r = d
        · subst hrd; exact h0
        · exact hx_hom r hrd
      cases d with
      | ofNat m =>
        have hact : laurentAct polyOne x = x := (laurentMod k).act_one x
        refine ⟨0, polyOne, (polyAlg k).isHom_one, ?_, ?_⟩
        · change laurentAct polyOne x ≠ laurentZero
          rw [hact]; exact hx_ne
        · change laurentProj (laurentAct polyOne x) = polyZero
          rw [hact]
          apply poly_ext; intro j
          induction x using Quot.ind with | _ rx =>
          have hne : -((j : Int) + 1) ≠ Int.ofNat m :=
            Int.ne_of_lt (Int.lt_of_lt_of_le (int_neg_lt_zero (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg j) (by decide))) (Int.natCast_nonneg m))
          exact hx_hom (-(j + 1 : Int)) hne
      | negSucc m =>
        refine ⟨m + 1, polyMonom (m + 1), ?_, ?_, ?_⟩
        · intro r hr; exact if_neg hr
        · intro h0
          have hc0 : laurentCoeff (laurentAct (polyMonom (m + 1)) x) 0 = 0 :=
            congrArg (fun f => laurentCoeff f 0) h0
          rw [polyMonom, laurentCoeff_act_mk] at hc0
          dsimp only at hc0
          rw [finSum_eq_single (m + 1 + 1) (m + 1) _ (Nat.lt_succ_self _)
            (fun r _ hr => by rw [if_neg hr, zero_mul])] at hc0
          rw [if_pos rfl, one_mul] at hc0
          exact hxd_ne hc0
        · apply poly_ext; intro j
          have h1 : polyCoeff (laurentProj (laurentAct (polyMonom (m + 1)) x)) j =
              laurentCoeff (laurentAct (polyMonom (m + 1)) x) (-(j + 1 : Int)) := by
            induction (laurentAct (polyMonom (m + 1)) x) using Quot.ind; rfl
          change polyCoeff (laurentProj (laurentAct (polyMonom (m + 1)) x)) j = 0
          rw [h1, polyMonom, laurentCoeff_act_mk]
          dsimp only
          rw [finSum_eq_single (m + 1 + 1) (m + 1) _ (Nat.lt_succ_self _)
            (fun r _ hr => by rw [if_neg hr, zero_mul])]
          rw [if_pos rfl, one_mul]
          have hne : -((j : Int) + 1) - ((m + 1 : Nat) : Int) ≠ Int.negSucc m := by
            intro heq
            have hlt : -((j : Int) + 1) - ((m + 1 : Nat) : Int) < Int.negSucc m := by
              change -((j : Int) + 1) - ((m : Int) + 1) < -((m : Int) + 1)
              rw [Int.sub_eq_add_neg]
              have hneg : -((j : Int) + 1) < 0 :=
                int_neg_lt_zero (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg j) (by decide))
              have hadd := Int.add_lt_add_right hneg (-((m : Int) + 1))
              rw [Int.zero_add] at hadd; exact hadd
            rw [heq] at hlt
            exact Int.lt_irrefl _ hlt
          exact hx_hom _ hne
    | succ _ =>
      intro _ x _ hx
      exact absurd rfl hx

private theorem polyRes_hasBottomDeg (k : Type) [Field k] :
    @HasBottomDeg k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) (-1) := by
  constructor
  · intro i hi x
    cases i with
    | ofNat m =>
      exact absurd hi (Int.not_lt_of_ge (Int.le_trans (by decide : (-1 : Int) ≤ 0) (Int.natCast_nonneg m)))
    | negSucc n =>
      cases n with
      | zero => exact absurd hi (by decide)
      | succ _ => rfl
  · refine ⟨0, laurentMonom0, ?_, ?_⟩
    · intro n hn; exact if_neg hn
    · intro h0
      have hc := congrArg (fun f => laurentCoeff f 0) h0
      exact field_one_ne_zero hc

private theorem polyRes_hasTopDeg (k : Type) [Field k] :
    @HasTopDeg k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) 0 := by
  constructor
  · intro i hi x
    cases i with
    | ofNat n =>
      cases n with
      | zero => exact absurd hi (by decide)
      | succ _ => rfl
    | negSucc m =>
      exact absurd hi (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero m)))
  · refine ⟨-1, lqMonom0, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact absurd rfl hj
      | succ _ => rfl
    · intro h0
      have hc := congrArg (fun q => polyCoeff q 0) h0
      exact field_one_ne_zero hc

private theorem polyRes_cohom_neg1 (k : Type) [Field k] :
    @HasNonzeroCohom k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) (-1) := by
  refine ⟨laurentMonom0, ?_, ?_⟩
  · apply poly_ext; intro j
    change (if -((j : Int) + 1) = 0 then (1 : k) else 0) = 0
    have hlt : -((j : Int) + 1) < 0 :=
      int_neg_lt_zero (Int.add_pos_of_nonneg_of_pos (Int.natCast_nonneg j) (by decide))
    exact if_neg (Int.ne_of_lt hlt)
  · intro y hy
    have h0 : laurentZero = laurentMonom0 := hy
    have hc := congrArg (fun f => laurentCoeff f 0) h0
    exact field_one_ne_zero hc.symm

private theorem polyRes_cohom_zero (k : Type) [Field k] (i : Int) (hi : i ≠ -1) :
    @HasZeroCohom k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      intro q _
      exact ⟨laurentLift q, laurentProj_lift q⟩
    | succ m =>
      intro x _
      refine ⟨((polyRes k).obj (Int.ofNat (m + 1) - 1)).zero, ?_⟩
      rw [((polyRes k).d (Int.ofNat (m + 1) - 1)).map_zero]
      cases x
      exact (cast_dep_eq (fun j => ((polyRes k).obj j).zero) (Int.sub_add_cancel _ 1).symm).symm
  | negSucc n =>
    cases n with
    | zero => exact absurd rfl hi
    | succ m =>
      intro x _
      refine ⟨((polyRes k).obj (Int.negSucc (m + 1) - 1)).zero, ?_⟩
      rw [((polyRes k).d (Int.negSucc (m + 1) - 1)).map_zero]
      cases x
      exact (cast_dep_eq (fun j => ((polyRes k).obj j).zero) (Int.sub_add_cancel _ 1).symm).symm

end OMA.P_mo_144293

/-! ## Section 5: Main Theorem Verification -/

open OMA.S_mo_144293
open OMA.P_mo_144293

theorem OMA.solution : type_of% @OMA.S_mo_144293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k C _ _ A R B
    have hL := balanced_hasInjDim_left A R B
    have hR := balanced_hasInjDim_right A R B
    refine ⟨hL, hR, fun dL dR hdL hdR => ?_⟩
    have h1 := hasInjDim_unique B.resL hdL hL
    have h2 := hasInjDim_unique B.resR hdR hR
    exact ⟨h1.trans h2.symm, h1⟩
  · intro k C _ _ A I d hmin htop
    exact minimal_hasTopDeg_hasInjDim A I d hmin htop
  · intro k C _ _ A R B aL dL aR dR hbotL htopL hbotR htopR
    exact balanced_support_symmetry A R B aL dL aR dR hbotL htopL hbotR htopR
  · intro k _
    have hmin := polyRes_minimal k
    have hbot := polyRes_hasBottomDeg k
    have htop := polyRes_hasTopDeg k
    exact ⟨Poly k, polyAddCommGroup k, polyAlg k, polyRes k,
      hmin, hbot, htop, polyRes_cohom_neg1 k, polyRes_cohom_zero k,
      @minimal_hasTopDeg_hasInjDim k (Poly k) _ (polyAddCommGroup k) (polyAlg k) (polyRes k) 0 hmin htop⟩
