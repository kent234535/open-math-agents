import OMAStatements.S_mo_272197
import Mathlib.Init

/-!
# Proof for MathOverflow 272197: Analytic Vectors of $p$-adic Analytic Groups

Complete first-principles proof of `OMA.S_mo_272197.main` (Emerton Prop. 2.1.23,
Thm. 3.3.16, Prop. 3.3.23 first part, and concrete 2-adic Mahler realization).
-/

namespace OMA.P_mo_272197

open OMA.S_mo_272197

/-! ### 1. Basic Locally Convex Space & Convergence Lemmas -/

private theorem lck_add_right_neg {K : FieldData} (V : LCKSpace K) (x : V.Carrier) :
    V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem lck_neg_eq_of_add_eq_zero {K : FieldData} (V : LCKSpace K) {x y : V.Carrier}
    (h : V.add x y = V.zero) : x = V.neg y := by
  have h1 := congrArg (fun z => V.add z (V.neg y)) h
  rw [V.add_assoc, lck_add_right_neg, V.add_zero, V.zero_add] at h1
  exact h1

private theorem lck_neg_neg {K : FieldData} (V : LCKSpace K) (x : V.Carrier) :
    V.neg (V.neg x) = x := by
  symm
  exact lck_neg_eq_of_add_eq_zero V (lck_add_right_neg V x)

private theorem lck_neg_add {K : FieldData} (V : LCKSpace K) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  symm
  apply lck_neg_eq_of_add_eq_zero
  rw [V.add_assoc, ← V.add_assoc (V.neg y) x y, V.add_comm (V.neg y) x,
    V.add_assoc x (V.neg y) y, V.add_left_neg, V.add_zero, V.add_left_neg]

private theorem evalLinComb_val {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    (ops : List (K.Carrier × G.Carrier)) (h : G.Carrier → (subspaceLC W).Carrier) :
    (evalLinComb (subspaceLC W) ops h).val = evalLinComb V ops (fun g => (h g).val) := by
  induction ops with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨c, g⟩
    change V.add (V.smul c (h g).val) (evalLinComb (subspaceLC W) rest h).val =
      V.add (V.smul c (h g).val) (evalLinComb V rest (fun g => (h g).val))
    rw [ih]

private theorem partialSum_val {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} {A : LCAction G V} (W : ClosedGSubspace A)
    (cW : Nat → (subspaceLC W).Carrier) (g : G.Carrier) (N : Nat) :
    (partialSum S (subspaceLC W) cW g N).val = partialSum S V (fun n => (cW n).val) g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    change V.add (partialSum S (subspaceLC W) cW g k).val (V.smul (S.basis k g) (cW k).val) =
      V.add (partialSum S V (fun n => (cW n).val) g k) (V.smul (S.basis k g) (cW k).val)
    rw [ih]

private theorem evalLinComb_mem {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    (ops : List (K.Carrier × G.Carrier)) {f : G.Carrier → V.Carrier}
    (hf : TakesValuesIn W f) : W.mem (evalLinComb V ops f) := by
  induction ops with
  | nil => exact W.zero_mem
  | cons pair rest ih =>
    rcases pair with ⟨c, g⟩
    exact W.add_mem _ _ (W.smul_mem c (f g) (hf g)) ih

private theorem closed_of_tendsto {K : FieldData} {G : GroupData} {V : LCKSpace K}
    {A : LCAction G V} (W : ClosedGSubspace A)
    {seq : Nat → V.Carrier} {lim : V.Carrier}
    (hmem : ∀ m, W.mem (seq m)) (htend : Tendsto V seq lim) : W.mem lim := by
  apply W.is_closed lim
  intro α
  rcases htend α with ⟨N, hN⟩
  refine ⟨seq N, hmem N, ?_⟩
  have h1 : V.inNbhd α (V.add (seq N) (V.neg lim)) := hN N (Nat.le_refl N)
  have h2 := V.nbhd_neg α _ h1
  rw [lck_neg_add, lck_neg_neg, V.add_comm] at h2
  exact h2

/-! ### 2. Part 1: Emerton Proposition 2.1.23 -/

private theorem prop_2_1_23 {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} {A : LCAction G V} (W : ClosedGSubspace A)
    (f : G.Carrier → V.Carrier) :
    (TakesValuesIn W f ∧ IsGAnalytic S V f) ↔
      (∃ h : G.Carrier → (subspaceLC W).Carrier,
        (∀ g, (h g).val = f g) ∧ IsGAnalytic S (subspaceLC W) h) := by
  constructor
  · rintro ⟨hW, ⟨c, hc0, hps, happ⟩⟩
    have hcW : ∀ n, W.mem (c n) := by
      intro n
      exact closed_of_tendsto W (fun m => evalLinComb_mem W (S.approxOps n m) hW) (happ n)
    let h : G.Carrier → (subspaceLC W).Carrier := fun g => ⟨f g, hW g⟩
    let cW : Nat → (subspaceLC W).Carrier := fun n => ⟨c n, hcW n⟩
    refine ⟨h, fun _ => rfl, cW, hc0, ?_, ?_⟩
    · intro g α
      rcases hps g α with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      change V.inNbhd α (V.add (partialSum S (subspaceLC W) cW g n).val (V.neg (h g).val))
      rw [partialSum_val]
      exact hN n hn
    · intro n α
      rcases happ n α with ⟨N, hN⟩
      refine ⟨N, fun m hm => ?_⟩
      change V.inNbhd α (V.add (evalLinComb (subspaceLC W) (S.approxOps n m) h).val (V.neg (cW n).val))
      rw [evalLinComb_val]
      exact hN m hm
  · rintro ⟨h, hval, ⟨cW, hc0, hps, happ⟩⟩
    refine ⟨?_, ?_⟩
    · intro g
      rw [← hval g]
      exact (h g).property
    · refine ⟨fun n => (cW n).val, hc0, ?_, ?_⟩
      · intro g α
        rcases hps g α with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        have h1 : V.inNbhd α (V.add (partialSum S (subspaceLC W) cW g n).val (V.neg (h g).val)) :=
          hN n hn
        rw [partialSum_val, hval g] at h1
        exact h1
      · intro n α
        rcases happ n α with ⟨N, hN⟩
        refine ⟨N, fun m hm => ?_⟩
        have h1 : V.inNbhd α
            (V.add (evalLinComb (subspaceLC W) (S.approxOps n m) h).val (V.neg (cW n).val)) :=
          hN m hm
        rw [evalLinComb_val] at h1
        have heq : (fun g => (h g).val) = f := funext hval
        rw [heq] at h1
        exact h1

/-! ### 3. Part 2: Emerton Theorem 3.3.16 & Proposition 3.3.23 (First Part) -/

private theorem orbitEmbed_inj {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) :
    ∀ x y : AnalyticVectors S A, orbitEmbed S A x = orbitEmbed S A y → x = y := by
  intro x y h
  have hfun : orbitMap A x.val = orbitMap A y.val := congrArg Subtype.val h
  have h1 : A.act G.one x.val = A.act G.one y.val := congrFun hfun G.one
  rw [A.act_one, A.act_one] at h1
  exact Subtype.ext h1

private theorem prop_3_3_23 {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) (W : ClosedGSubspace A) :
    ∃ φ : AnalyticVectors S (subspaceAction W) → W1 S W,
      (∀ w, (φ w).val.val = w.val.val) ∧
      (∀ w₁ w₂, φ w₁ = φ w₂ → w₁ = w₂) ∧
      (∀ y : W1 S W, ∃ w, φ w = y) ∧
      (∀ α : V.Idx, ∀ w : AnalyticVectors S (subspaceAction W),
        AnalyticNbhd S (subspaceAction W) α w ↔ AnalyticNbhd S A α (φ w).val) := by
  have hlift : ∀ w : AnalyticVectors S (subspaceAction W),
      IsGAnalytic S V (orbitMap A w.val.val) := by
    intro w
    exact ((prop_2_1_23 S W (orbitMap A w.val.val)).mpr
      ⟨orbitMap (subspaceAction W) w.val, fun _ => rfl, w.property⟩).2
  let φ : AnalyticVectors S (subspaceAction W) → W1 S W :=
    fun w => ⟨⟨w.val.val, hlift w⟩, w.val.property⟩
  refine ⟨φ, fun _ => rfl, ?_, ?_, ?_⟩
  · intro w₁ w₂ hEq
    have hval : w₁.val.val = w₂.val.val := congrArg (fun z : W1 S W => z.val.val) hEq
    exact Subtype.ext (Subtype.ext hval)
  · intro y
    have hinv : TakesValuesIn W (orbitMap A y.val.val) := fun g => W.g_inv g y.val.val y.property
    rcases (prop_2_1_23 S W (orbitMap A y.val.val)).mp ⟨hinv, y.val.property⟩ with ⟨h, hval, han⟩
    have hh : h = orbitMap (subspaceAction W) ⟨y.val.val, y.property⟩ := by
      funext g
      exact Subtype.ext (hval g)
    rw [hh] at han
    refine ⟨⟨⟨y.val.val, y.property⟩, han⟩, ?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  · intro α w
    constructor
    · intro hWnbhd c hc n
      have hinv : TakesValuesIn W (orbitMap A w.val.val) :=
        fun g => W.g_inv g w.val.val w.val.property
      have hcW : ∀ m, W.mem (c m) :=
        fun m => closed_of_tendsto W (fun k => evalLinComb_mem W (S.approxOps m k) hinv) (hc m)
      let cW : Nat → (subspaceLC W).Carrier := fun m => ⟨c m, hcW m⟩
      have hcW_tend : ∀ m, Tendsto (subspaceLC W)
          (fun k => evalLinComb (subspaceLC W) (S.approxOps m k) (orbitMap (subspaceAction W) w.val))
          (cW m) := by
        intro m β
        rcases hc m β with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        change V.inNbhd β
          (V.add (evalLinComb (subspaceLC W) (S.approxOps m k) (orbitMap (subspaceAction W) w.val)).val
            (V.neg (cW m).val))
        rw [evalLinComb_val]
        exact hN k hk
      exact hWnbhd cW hcW_tend n
    · intro hVnbhd cW hcW n
      have hc_tend : ∀ m, Tendsto V
          (fun k => evalLinComb V (S.approxOps m k) (orbitMap A w.val.val)) (cW m).val := by
        intro m β
        rcases hcW m β with ⟨N, hN⟩
        refine ⟨N, fun k hk => ?_⟩
        have h1 : V.inNbhd β
            (V.add (evalLinComb (subspaceLC W) (S.approxOps m k) (orbitMap (subspaceAction W) w.val)).val
              (V.neg (cW m).val)) := hN k hk
        rw [evalLinComb_val] at h1
        exact h1
      exact hVnbhd (fun m => (cW m).val) hc_tend n

/-! ### 4. Part 3: Concrete `2`-Adic Mahler Realization -/

private theorem natChoose_gt (n k : Nat) (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [natChoose]
      rw [ih j (by omega), ih (j + 1) (by omega)]
      rfl

private theorem altSign_neg (a : Nat) :
    (if (a + 1) % 2 = 0 then (1 : Int) else -1) = -(if a % 2 = 0 then (1 : Int) else -1) := by
  omega

/-- Alternating sum `∑_{k=0}^{r-1} (-1)^{n-k} C(n, k)` as an integer. -/
private def altChooseSum (n : Nat) : Nat → Int
  | 0 => 0
  | r + 1 =>
    (if (n - r) % 2 = 0 then (1 : Int) else -1) * natChoose n r + altChooseSum n r

/-- Telescoping closed form for `altChooseSum (m + 1) r`. -/
private theorem altChooseSum_succ (m r : Nat) (hr : r ≤ m + 1) :
    altChooseSum (m + 1) r =
      match r with
      | 0 => 0
      | k + 1 => (if (m + 1 - k) % 2 = 0 then (1 : Int) else -1) * natChoose m k := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [altChooseSum]
    cases k with
    | zero =>
      simp only [altChooseSum, natChoose, Int.add_zero]
    | succ j =>
      have hih : altChooseSum (m + 1) (j + 1) =
          (if (m + 1 - j) % 2 = 0 then (1 : Int) else -1) * natChoose m j := ih (by omega)
      change (if (m + 1 - (j + 1)) % 2 = 0 then (1 : Int) else -1) * natChoose (m + 1) (j + 1) +
          altChooseSum (m + 1) (j + 1) =
        (if (m + 1 - (j + 1)) % 2 = 0 then (1 : Int) else -1) * natChoose m (j + 1)
      rw [hih]
      have hsub : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
      have hsign : (if (m + 1 - j) % 2 = 0 then (1 : Int) else -1) =
          -(if (m + 1 - (j + 1)) % 2 = 0 then (1 : Int) else -1) := by
        rw [hsub]
        exact altSign_neg (m + 1 - (j + 1))
      rw [hsign]
      have hrec : natChoose (m + 1) (j + 1) = natChoose m j + natChoose m (j + 1) := rfl
      rw [hrec]
      have hdist : ∀ (s a b : Int), s * (a + b) + -s * a = s * b := by
        intro s a b
        rw [Int.mul_add, Int.neg_mul, Int.add_comm (s * a) (s * b), Int.add_assoc,
          Int.add_right_neg, Int.add_zero]
      exact hdist _ _ _

private theorem altChooseSum_full (m : Nat) : altChooseSum (m + 1) (m + 2) = 0 := by
  change (if (m + 1 - (m + 1)) % 2 = 0 then (1 : Int) else -1) * natChoose (m + 1) (m + 1) +
      altChooseSum (m + 1) (m + 1) = 0
  rw [altChooseSum_succ m (m + 1) (Nat.le_refl _)]
  dsimp only
  have h0 : m + 1 - (m + 1) = 0 := by omega
  have h1 : m + 1 - m = 1 := by omega
  rw [h0, h1]
  have hdiag : ∀ n : Nat, natChoose n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [natChoose]
      rw [ih, natChoose_gt k (k + 1) (by omega), Int.add_zero]
  rw [hdiag (m + 1), hdiag m]
  rfl

/-- Weighted alternating sum `∑_{k=0}^{r-1} (-1)^{n-k} C(n, k) * k` as an integer. -/
private def altChooseWeightedSum (n : Nat) : Nat → Int
  | 0 => 0
  | r + 1 =>
    (if (n - r) % 2 = 0 then (1 : Int) else -1) * natChoose n r * (r : Int) +
      altChooseWeightedSum n r

private theorem absorption_choose : ∀ (n k : Nat),
    natChoose (n + 1) (k + 1) * ((k + 1 : Nat) : Int) = ((n + 1 : Nat) : Int) * natChoose n k := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      simp only [natChoose, Int.zero_add, Int.zero_mul, Int.mul_zero]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      simp only [natChoose]
      have h1 : ∀ a : Nat, natChoose a 1 = (a : Int) := by
        intro a
        induction a with
        | zero => rfl
        | succ b ihb =>
          simp only [natChoose]
          rw [ihb]
          omega
      rw [h1 m]
      omega
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      have hrec0 : natChoose (m + 2) (j + 2) = natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 2) := rfl
      have hrec1 : natChoose (m + 1) (j + 1) = natChoose m j + natChoose m (j + 1) := rfl
      have hstep : (natChoose (m + 1) (j + 1) + natChoose (m + 1) (j + 2)) * ((j + 2 : Nat) : Int) =
          natChoose (m + 1) (j + 1) * ((j + 1 : Nat) : Int) +
          natChoose (m + 1) (j + 1) +
          natChoose (m + 1) (j + 2) * ((j + 2 : Nat) : Int) := by
        rw [Int.add_mul]
        have hj : ((j + 2 : Nat) : Int) = ((j + 1 : Nat) : Int) + 1 := by omega
        conv => lhs; arg 1; rw [hj, Int.mul_add, Int.mul_one]
      change natChoose (m + 2) (j + 2) * ((j + 2 : Nat) : Int) =
        ((m + 2 : Nat) : Int) * natChoose (m + 1) (j + 1)
      rw [hrec0, hstep, h1, h2]
      have hm : ((m + 2 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
      rw [hm, Int.add_mul, Int.one_mul, hrec1, Int.mul_add]
      omega

private theorem altChooseWeightedSum_eq (m r : Nat) :
    altChooseWeightedSum (m + 1) (r + 1) = ((m + 1 : Nat) : Int) * altChooseSum m r := by
  induction r with
  | zero =>
    change (if (m + 1 - 0) % 2 = 0 then (1 : Int) else -1) * natChoose (m + 1) 0 * (0 : Int) + 0 =
      ((m + 1 : Nat) : Int) * 0
    rw [Int.mul_zero, Int.add_zero, Int.mul_zero]
  | succ j ih =>
    change (if (m + 1 - (j + 1)) % 2 = 0 then (1 : Int) else -1) * natChoose (m + 1) (j + 1) * ((j + 1 : Nat) : Int) +
        altChooseWeightedSum (m + 1) (j + 1) =
      ((m + 1 : Nat) : Int) * ((if (m - j) % 2 = 0 then (1 : Int) else -1) * natChoose m j + altChooseSum m j)
    rw [ih]
    have hsub : m + 1 - (j + 1) = m - j := by omega
    rw [hsub, Int.mul_assoc, absorption_choose m j, Int.mul_add]
    rw [← Int.mul_assoc, Int.mul_comm _ ((m + 1 : Nat) : Int), Int.mul_assoc]

private theorem altChooseWeightedSum_full (m : Nat) :
    altChooseWeightedSum (m + 2) (m + 3) = 0 := by
  rw [altChooseWeightedSum_eq (m + 1) (m + 2), altChooseSum_full m, Int.mul_zero]

private theorem evalLinComb_mahlerDiffAux (n r : Nat) (v : Rat × Rat) :
    evalLinComb (G := zGroup) q2Space (mahlerDiffAux n r) (orbitMap unipotentAction v) =
      ((altChooseSum n r : Rat) * v.1 + (altChooseWeightedSum n r : Rat) * ((2 : Rat) * v.2),
       (altChooseSum n r : Rat) * v.2) := by
  induction r with
  | zero =>
    simp only [altChooseSum, altChooseWeightedSum]
    apply Prod.ext
    · change (0 : Rat) = (0 : Rat) * v.1 + (0 : Rat) * ((2 : Rat) * v.2)
      rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
    · change (0 : Rat) = (0 : Rat) * v.2
      rw [Rat.zero_mul]
  | succ k ih =>
    have hstep :
        evalLinComb (G := zGroup) q2Space (mahlerDiffAux n (k + 1)) (orbitMap unipotentAction v) =
          q2Space.add
            (q2Space.smul ((((if (n - k) % 2 = 0 then (1 : Int) else -1) * natChoose n k : Int) : Rat))
              (orbitMap unipotentAction v (k : Int)))
            (evalLinComb (G := zGroup) q2Space (mahlerDiffAux n k) (orbitMap unipotentAction v)) := rfl
    rw [hstep, ih]
    simp only [altChooseSum, altChooseWeightedSum]
    let c : Int := (if (n - k) % 2 = 0 then (1 : Int) else -1) * natChoose n k
    apply Prod.ext
    · change (c : Rat) * (v.1 + ((2 * (k : Int) : Int) : Rat) * v.2) +
          ((altChooseSum n k : Rat) * v.1 + (altChooseWeightedSum n k : Rat) * ((2 : Rat) * v.2)) =
        (((c + altChooseSum n k : Int) : Rat) * v.1 +
          ((c * (k : Int) + altChooseWeightedSum n k : Int) : Rat) * ((2 : Rat) * v.2))
      have h2k : ((2 * (k : Int) : Int) : Rat) * v.2 = (k : Rat) * ((2 : Rat) * v.2) := by
        rw [Rat.intCast_mul, Rat.mul_comm ((2 : Int) : Rat), Rat.mul_assoc]
        rfl
      rw [h2k, Rat.mul_add, Rat.intCast_add, Rat.intCast_add,
        Rat.add_mul, Rat.add_mul]
      have hck : (c : Rat) * ((k : Rat) * ((2 : Rat) * v.2)) =
          (((c * (k : Int) : Int) : Rat)) * ((2 : Rat) * v.2) := by
        have hk' : ((k : Nat) : Rat) = ((k : Int) : Rat) := rfl
        rw [hk', ← Rat.mul_assoc, ← Rat.intCast_mul]
      rw [hck]
      rw [Rat.add_assoc, ← Rat.add_assoc (((c * (k : Int) : Int) : Rat) * ((2 : Rat) * v.2)),
        Rat.add_comm (((c * (k : Int) : Int) : Rat) * ((2 : Rat) * v.2)) ((altChooseSum n k : Rat) * v.1),
        Rat.add_assoc ((altChooseSum n k : Rat) * v.1), ← Rat.add_assoc]
    · change (c : Rat) * v.2 + (altChooseSum n k : Rat) * v.2 =
        ((c + altChooseSum n k : Int) : Rat) * v.2
      rw [Rat.intCast_add, Rat.add_mul]

private theorem unipotent_orbit_analytic (v : q2Space.Carrier) :
    IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v) := by
  let c : Nat → q2Space.Carrier := fun n =>
    match n with
    | 0 => v
    | 1 => ((2 : Rat) * v.2, 0)
    | _ + 2 => (0, 0)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k
    refine ⟨2, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ r => exact q2Space.nbhd_zero k
  · intro (g : Int) k
    refine ⟨2, fun n hn => ?_⟩
    have hps : ∀ m : Nat, 2 ≤ m → partialSum mahlerScheme q2Space c g m = orbitMap unipotentAction v g := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => omega
        | succ s =>
          cases s with
          | zero =>
            have hinv1 : (1 : Rat)⁻¹ = 1 := by
              have h11 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 ratField.one_ne_zero
              rw [Rat.one_mul] at h11
              exact h11
            have h0 : mahlerBinom g 0 = 1 := by
              unfold mahlerBinom fallingFact ratFact
              rw [Rat.div_def, Rat.one_mul, hinv1]
            have h1 : mahlerBinom g 1 = (g : Rat) := by
              change (1 : Rat) * ((g : Rat) - (0 : Rat)) / ((1 : Rat) * (1 : Rat)) = (g : Rat)
              have hsz : (g : Rat) - (0 : Rat) = (g : Rat) := by rw [Rat.sub_eq_add_neg]; exact Rat.add_zero (g : Rat)
              rw [Rat.one_mul, Rat.one_mul, hsz, Rat.div_def, hinv1, Rat.mul_one]
            change q2Space.add
                (q2Space.add q2Space.zero (q2Space.smul (mahlerBinom g 0) v))
                (q2Space.smul (mahlerBinom g 1) ((2 : Rat) * v.2, 0)) =
              orbitMap unipotentAction v g
            rw [h0, h1]
            apply Prod.ext
            · change ((0 : Rat) + (1 : Rat) * v.1) + (g : Rat) * ((2 : Rat) * v.2) =
                v.1 + ((2 * g : Int) : Rat) * v.2
              rw [Rat.one_mul, Rat.zero_add, ← Rat.mul_assoc, Rat.mul_comm (g : Rat) (2 : Rat),
                Rat.intCast_mul]
              rfl
            · change ((0 : Rat) + (1 : Rat) * v.2) + (g : Rat) * (0 : Rat) = v.2
              rw [Rat.one_mul, Rat.zero_add, Rat.mul_zero, Rat.add_zero]
          | succ t =>
            change q2Space.add (partialSum mahlerScheme q2Space c g (t + 2))
                (q2Space.smul (mahlerScheme.basis (t + 2) g) (c (t + 2))) =
              orbitMap unipotentAction v g
            rw [ih (by omega)]
            have hc0 : c (t + 2) = q2Space.zero := rfl
            rw [hc0, q2Space.smul_zero, q2Space.add_zero]
    rw [hps n hn, lck_add_right_neg]
    exact q2Space.nbhd_zero k
  · intro n k
    refine ⟨0, fun _ _ => ?_⟩
    have heval : evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v) = c n := by
      unfold mahlerDiffList
      rw [evalLinComb_mahlerDiffAux n (n + 1) v]
      cases n with
      | zero =>
        simp only [altChooseSum, altChooseWeightedSum, natChoose, c]
        apply Prod.ext
        · change ((1 : Rat) * v.1 + (0 : Rat) * ((2 : Rat) * v.2)) = v.1
          rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero]
        · change (1 : Rat) * v.2 = v.2
          rw [Rat.one_mul]
      | succ m =>
        cases m with
        | zero =>
          simp only [altChooseSum, altChooseWeightedSum, natChoose, c]
          apply Prod.ext
          · change (((0 : Int) : Rat) * v.1 + ((1 : Int) : Rat) * ((2 : Rat) * v.2)) = (2 : Rat) * v.2
            have h0 : ((0 : Int) : Rat) = 0 := rfl
            have h1 : ((1 : Int) : Rat) = 1 := rfl
            rw [h0, h1, Rat.zero_mul, Rat.one_mul, Rat.zero_add]
          · change ((0 : Int) : Rat) * v.2 = 0
            have h0 : ((0 : Int) : Rat) = 0 := rfl
            rw [h0, Rat.zero_mul]
        | succ r =>
          rw [altChooseSum_full (r + 1), altChooseWeightedSum_full r]
          apply Prod.ext
          · change ((0 : Rat) * v.1 + (0 : Rat) * ((2 : Rat) * v.2)) = (0 : Rat)
            rw [Rat.zero_mul, Rat.zero_mul, Rat.add_zero]
          · change (0 : Rat) * v.2 = (0 : Rat)
            rw [Rat.zero_mul]
    change q2Space.inNbhd k (q2Space.add (evalLinComb (G := zGroup) q2Space (mahlerDiffList n) (orbitMap unipotentAction v)) (q2Space.neg (c n)))
    rw [heval, lck_add_right_neg]
    exact q2Space.nbhd_zero k

end OMA.P_mo_272197

theorem OMA.solution : type_of% @OMA.S_mo_272197.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K G S V A W f
    exact OMA.P_mo_272197.prop_2_1_23 S W f
  · intro K G S V A W
    refine ⟨OMA.P_mo_272197.orbitEmbed_inj S A,
      OMA.P_mo_272197.orbitEmbed_inj S (OMA.S_mo_272197.subspaceAction W),
      fun _ _ h => Subtype.ext h,
      OMA.P_mo_272197.prop_3_3_23 S A W⟩
  · refine ⟨rfl, ?_, ?_, OMA.P_mo_272197.unipotent_orbit_analytic, ?_, ?_⟩
    · intro h
      have h0 : ((1 : Int) : Rat) = ((0 : Int) : Rat) := h
      have h1 : (1 : Int) = 0 := (Rat.intCast_inj).mp h0
      omega
    · intro h
      have h1 : ((0 : Rat) + ((2 * (1 : Int) : Int) : Rat) * (1 : Rat)) = (0 : Rat) :=
        congrArg Prod.fst h
      rw [Rat.zero_add, Rat.mul_one] at h1
      have h0 : ((2 : Int) : Rat) = ((0 : Int) : Rat) := h1
      have h2 : (2 : Int) = 0 := (Rat.intCast_inj).mp h0
      omega
    · have h0 := OMA.P_mo_272197.unipotent_orbit_analytic (1, 0)
      have hw : OMA.S_mo_272197.axisSubspace.mem (1, 0) := rfl
      have h1 : OMA.S_mo_272197.W1 OMA.S_mo_272197.mahlerScheme OMA.S_mo_272197.axisSubspace :=
        ⟨⟨(1, 0), h0⟩, hw⟩
      rcases OMA.P_mo_272197.prop_3_3_23 OMA.S_mo_272197.mahlerScheme
          OMA.S_mo_272197.unipotentAction OMA.S_mo_272197.axisSubspace with
        ⟨φ, _, _, hsurj, _⟩
      rcases hsurj h1 with ⟨w, _⟩
      exact ⟨w⟩
    · exact ⟨⟨⟨(1, 0), OMA.P_mo_272197.unipotent_orbit_analytic (1, 0)⟩, rfl⟩⟩
