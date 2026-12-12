import OMAStatements.S_mo_127290
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace OMA.P_mo_127290

open OMA.S_mo_127290

/-! ### Section 1: Proof of `Part1` (Deligne–Mumford Theorem 1.2) -/

private theorem natSum_ext {n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem natSum_add {n : ℕ} (f g : Fin n → ℕ) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    omega

private theorem natSum_const (n c : ℕ) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum, ih]
    ring

private theorem natSum_single {n : ℕ} (a : Fin n) :
    natSum n (fun i => if a = i then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [natSum]
    by_cases ha : a.1 = n
    · have ha_eq : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext ha
      rw [if_pos ha_eq]
      have h0 : natSum n (fun i : Fin n => if a = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then 1 else 0) = 0 := by
        rw [natSum_ext (g := fun _ => 0) (fun i => by
          rw [if_neg]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
        rw [natSum_const]; rfl
      rw [h0]
    · have hlt : a.1 < n := by omega
      have hne : a ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => ha (congrArg Fin.val h)
      rw [if_neg hne]
      have hsub := ih ⟨a.1, hlt⟩
      have heq : natSum n (fun i : Fin n => if a = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ then 1 else 0) =
          natSum n (fun i : Fin n => if (⟨a.1, hlt⟩ : Fin n) = i then 1 else 0) := by
        apply natSum_ext; intro i
        by_cases h : a.1 = i.1
        · rw [if_pos (Fin.ext h), if_pos (Fin.ext h)]
        · rw [if_neg (fun he => h (congrArg Fin.val he)),
              if_neg (fun he => h (congrArg Fin.val he))]
      rw [heq, hsub]

private theorem natSum_swap (m n : ℕ) (f : Fin m → Fin n → ℕ) :
    natSum m (fun i => natSum n (fun j => f i j)) =
      natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [natSum]
    symm
    rw [natSum_ext (g := fun _ => 0) (fun _ => rfl), natSum_const]
    rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← natSum_add]

private theorem sum_branchDeg {r δ : ℕ} (src dst : Fin δ → Fin r) :
    natSum r (branchDeg src dst) = 2 * δ := by
  unfold branchDeg
  rw [natSum_swap]
  have hterm : ∀ e : Fin δ,
      natSum r (fun i => (if src e = i then 1 else 0) + (if dst e = i then 1 else 0)) = 2 := by
    intro e
    rw [natSum_add, natSum_single (src e), natSum_single (dst e)]
  rw [natSum_ext hterm, natSum_const]
  ring

private theorem intSum_ext {n : ℕ} {f g : Fin n → ℤ} (h : ∀ i, f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem intSum_add {n : ℕ} (f g : Fin n → ℤ) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    ring

private theorem intSum_sub {n : ℕ} (f g : Fin n → ℤ) :
    intSum n (fun i => f i - g i) = intSum n f - intSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    ring

private theorem intSum_const (n : ℕ) (c : ℤ) : intSum n (fun _ => c) = (n : ℤ) * c := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    push_cast
    ring

private theorem intSum_nat {n : ℕ} (f : Fin n → ℕ) :
    intSum n (fun i => (f i : ℤ)) = (natSum n f : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, natSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    push_cast
    rfl

private theorem intSum_mul_left {n : ℕ} (c : ℤ) (f : Fin n → ℤ) :
    intSum n (fun i => c * f i) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    ring

private theorem intSum_ge_of_ge {n : ℕ} {f : Fin n → ℤ} (h : ∀ i, 1 ≤ f i) :
    (n : ℤ) ≤ intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    have h1 := ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have h2 := h ⟨n, Nat.lt_succ_self n⟩
    omega

private theorem dualizingDeg_pos (C : StableNodalCurve) (i : Fin C.r) :
    1 ≤ dualizingDeg C i := by
  unfold dualizingDeg
  have h := C.stable i
  omega

private theorem sum_dualizingDeg (C : StableNodalCurve) :
    intSum C.r (dualizingDeg C) = 2 * arithGenus C - 2 := by
  unfold dualizingDeg arithGenus
  rw [intSum_add, intSum_sub, intSum_mul_left, intSum_nat, intSum_const, intSum_nat, sum_branchDeg]
  push_cast
  ring

private theorem arithGenus_ge_two (C : StableNodalCurve) : 2 ≤ arithGenus C := by
  have hsum := sum_dualizingDeg C
  have hge : (C.r : ℤ) ≤ intSum C.r (dualizingDeg C) := intSum_ge_of_ge (dualizingDeg_pos C)
  have hr : (1 : ℤ) ≤ (C.r : ℤ) := by exact_mod_cast C.hr
  omega

/-- Parity lemma: if `branchDeg src dst p` is odd, then there is an edge `e`
    connecting `p` to a strictly distinct component `j ≠ p`. -/
private theorem odd_branchDeg_has_neighbor {r δ : ℕ} (src dst : Fin δ → Fin r)
    (p : Fin r) (hodd : branchDeg src dst p % 2 = 1) :
    ∃ (e : Fin δ) (j : Fin r), j ≠ p ∧ ((src e = p ∧ dst e = j) ∨ (src e = j ∧ dst e = p)) := by
  have haux : ∀ (m : ℕ) (s d : Fin m → Fin r),
      (∀ e : Fin m, (s e = p → d e = p) ∧ (d e = p → s e = p)) →
      natSum m (fun e => (if s e = p then 1 else 0) + (if d e = p then 1 else 0)) % 2 = 0 := by
    intro m s d hloop
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [natSum]
      have h1 := ih (fun e => s ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
                    (fun e => d ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
                    (fun e => hloop ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
      have hlast := hloop ⟨m, Nat.lt_succ_self m⟩
      by_cases hs : s ⟨m, Nat.lt_succ_self m⟩ = p
      · have hd : d ⟨m, Nat.lt_succ_self m⟩ = p := hlast.1 hs
        rw [if_pos hs, if_pos hd]; omega
      · have hd : d ⟨m, Nat.lt_succ_self m⟩ ≠ p := fun h => hs (hlast.2 h)
        rw [if_neg hs, if_neg hd]; omega
  -- Constructively find the first edge witnessing a neighbor of p by induction on δ
  have hfind : ∀ (m : ℕ) (s d : Fin m → Fin r),
      natSum m (fun e => (if s e = p then 1 else 0) + (if d e = p then 1 else 0)) % 2 = 1 →
      ∃ (e : Fin m) (j : Fin r), j ≠ p ∧ ((s e = p ∧ d e = j) ∨ (s e = j ∧ d e = p)) := by
    intro m s d hm
    induction m with
    | zero => simp [natSum] at hm
    | succ m ih =>
      simp only [natSum] at hm
      let eLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      by_cases hs : s eLast = p
      · by_cases hd : d eLast = p
        · rw [if_pos hs, if_pos hd] at hm
          rcases ih (fun e => s ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
                    (fun e => d ⟨e.1, Nat.lt_succ_of_lt e.2⟩) (by omega) with ⟨e, j, hjp, he⟩
          exact ⟨⟨e.1, Nat.lt_succ_of_lt e.2⟩, j, hjp, he⟩
        · exact ⟨eLast, d eLast, hd, Or.inl ⟨hs, rfl⟩⟩
      · by_cases hd : d eLast = p
        · exact ⟨eLast, s eLast, hs, Or.inr ⟨rfl, hd⟩⟩
        · rw [if_neg hs, if_neg hd] at hm
          rcases ih (fun e => s ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
                    (fun e => d ⟨e.1, Nat.lt_succ_of_lt e.2⟩) (by omega) with ⟨e, j, hjp, he⟩
          exact ⟨⟨e.1, Nat.lt_succ_of_lt e.2⟩, j, hjp, he⟩
  exact hfind δ src dst hodd

/-- General vanishing criterion when every component except possibly `p` has negative degree,
    and whenever `deg p = 0` component `p` meets some `j ≠ p` along an active node. -/
private theorem vanishes_of_single_nonneg (C : StableNodalCurve) (active : Fin C.δ → Bool)
    (deg : Fin C.r → ℤ) (p : Fin C.r)
    (hneg : ∀ j : Fin C.r, j ≠ p → deg j < 0)
    (hple : deg p ≤ 0)
    (hzero : deg p = 0 → ∃ j : Fin C.r, j ≠ p ∧ DualAdj C.src C.dst active p j) :
    VanishesGlobally C active deg := by
  intro supp hsupp i
  by_cases hip : i = p
  · subst hip
    by_cases h0 : deg i = 0
    · rcases hzero h0 with ⟨j, hjp, hadj⟩
      have hsuppj : supp j = false := hsupp.1 j (hneg j hjp)
      exact hsupp.2 i j h0 hadj hsuppj
    · exact hsupp.1 i (by omega)
  · exact hsupp.1 i (hneg i hip)

private theorem part1_proof : Part1 := by
  intro C
  refine ⟨⟨arithGenus_ge_two C, sum_dualizingDeg C⟩, ?_, ?_⟩
  · -- H^1(C, ω^n) = 0 for all n ≥ 2
    intro n hn supp hsupp i
    apply hsupp.1 i
    have hd := dualizingDeg_pos C i
    nlinarith
  · -- Very ampleness Serre-duality vanishing for all n ≥ 3 across all 5 configurations
    intro n hn
    have hcase_p2 : ∀ p : Fin C.r,
        VanishesGlobally C (fun _ => true)
          (fun i => (1 - n) * dualizingDeg C i + (if i = p then 2 else 0)) := by
      intro p
      apply vanishes_of_single_nonneg C (fun _ => true) _ p
      · intro j hjp
        rw [if_neg hjp]
        have hd := dualizingDeg_pos C j
        nlinarith
      · rw [if_pos rfl]
        have hd := dualizingDeg_pos C p
        nlinarith
      · intro h0
        rw [if_pos rfl] at h0
        have hd := dualizingDeg_pos C p
        have hd1 : dualizingDeg C p = 1 := by nlinarith
        have hodd : branchDeg C.src C.dst p % 2 = 1 := by
          unfold dualizingDeg at hd1; omega
        rcases odd_branchDeg_has_neighbor C.src C.dst p hodd with ⟨e, j, hjp, he⟩
        exact ⟨j, hjp, e, rfl, he⟩
    refine ⟨?_, hcase_p2, ?_, ?_, ?_⟩
    · -- (a) Two smooth points p, q
      intro p q
      by_cases hpq : p = q
      · subst hpq
        intro supp hsupp i
        apply hcase_p2 p supp
        · refine ⟨fun k hk => hsupp.1 k ?_, fun k j hk hadj hj => hsupp.2 k j ?_ hadj hj⟩
          · by_cases hkp : k = p <;> (simp only [hkp, ↓reduceIte] at hk ⊢; omega)
          · by_cases hkp : k = p <;> (simp only [hkp, ↓reduceIte] at hk ⊢; omega)
      · intro supp hsupp i
        apply hsupp.1 i
        dsimp only
        have hd := dualizingDeg_pos C i
        by_cases hip : i = p
        · have hiq : i ≠ q := fun h => hpq (hip.symm.trans h)
          rw [if_pos hip, if_neg hiq]; nlinarith
        · by_cases hiq : i = q
          · rw [if_neg hip, if_pos hiq]; nlinarith
          · rw [if_neg hip, if_neg hiq]; nlinarith
    · -- (c) One smooth point p and one node e
      intro p e supp hsupp i
      apply hsupp.1 i
      dsimp only
      have hd := dualizingDeg_pos C i
      by_cases hip : i = p
      · rw [if_pos hip]; nlinarith
      · rw [if_neg hip]; nlinarith
    · -- (d) Two distinct nodes e1 ≠ e2
      intro e1 e2 _ supp hsupp i
      apply hsupp.1 i
      have hd := dualizingDeg_pos C i
      nlinarith
    · -- (e) Zariski tangent space m_e^2 at node e
      intro e
      by_cases hself : C.src e = C.dst e
      · apply vanishes_of_single_nonneg C (fun e' => decide (e' ≠ e)) _ (C.src e)
        · intro j hj
          have hj2 : j ≠ C.dst e := fun h => hj (h.trans hself.symm)
          rw [if_neg hj, if_neg hj2]
          have hd := dualizingDeg_pos C j
          nlinarith
        · rw [if_pos rfl, if_pos hself]
          have hd := dualizingDeg_pos C (C.src e)
          nlinarith
        · intro h0
          rw [if_pos rfl, if_pos hself] at h0
          have hd := dualizingDeg_pos C (C.src e)
          have hd1 : dualizingDeg C (C.src e) = 1 := by nlinarith
          have hodd : branchDeg C.src C.dst (C.src e) % 2 = 1 := by
            unfold dualizingDeg at hd1; omega
          rcases odd_branchDeg_has_neighbor C.src C.dst (C.src e) hodd with ⟨e', j, hjp, he'⟩
          have hne : e' ≠ e := by
            intro heq; subst heq
            rcases he' with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hjp (h2.symm.trans hself.symm)
            · exact hjp h1.symm
          exact ⟨j, hjp, e', decide_eq_true hne, he'⟩
      · intro supp hsupp i
        apply hsupp.1 i
        dsimp only
        have hd := dualizingDeg_pos C i
        by_cases h1 : i = C.src e
        · have h2 : i ≠ C.dst e := fun h => hself (h1.symm.trans h)
          rw [if_pos h1, if_neg h2]; nlinarith
        · by_cases h2 : i = C.dst e
          · rw [if_neg h1, if_pos h2]; nlinarith
          · rw [if_neg h1, if_neg h2]; nlinarith

/-! ### Section 2: Proof of `Part2` (Local Nodal Algebra `Q[[x,y]]/(xy)`) -/

private def xSeries : FPS := fun n => if n = 1 then 1 else 0

private def zeroSeries : FPS := fun _ => 0

private theorem fpsMul_zero_left (g : FPS) : fpsMul zeroSeries g = zeroSeries := by
  funext n
  cases n with
  | zero => unfold fpsMul zeroSeries; ring
  | succ k =>
    cases k with
    | zero => unfold fpsMul zeroSeries; ring
    | succ k =>
      unfold fpsMul
      dsimp only
      suffices h : ∀ m : ℕ, fpsMul.loop zeroSeries g k m = 0 from h (k + 2)
      intro m
      induction m with
      | zero => unfold fpsMul.loop zeroSeries; ring
      | succ m ih => unfold fpsMul.loop; rw [ih]; unfold zeroSeries; ring

private theorem fpsMul_xSeries (g : FPS) (n : ℕ) :
    fpsMul xSeries g n = match n with | 0 => 0 | k + 1 => g k := by
  cases n with
  | zero => unfold fpsMul xSeries; dsimp; ring
  | succ k =>
    cases k with
    | zero => unfold fpsMul xSeries; dsimp; ring
    | succ k =>
      unfold fpsMul
      dsimp only
      have hloop : ∀ m : ℕ, fpsMul.loop xSeries g k m = if 1 ≤ m then g (k + 1) else 0 := by
        intro m
        induction m with
        | zero => unfold fpsMul.loop xSeries; dsimp; ring
        | succ m ih =>
          unfold fpsMul.loop
          rw [ih]
          cases m with
          | zero =>
            unfold xSeries; dsimp; ring
          | succ m =>
            rw [if_pos (by omega), if_pos (by omega)]
            unfold xSeries
            rw [if_neg (by omega)]
            ring
      rw [hloop (k + 2), if_pos (by omega)]

private theorem part2_proof : Part2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) InConductor u ↔ InNodeMax u
    intro u
    constructor
    · intro hcond
      have h1 := hcond (fun _ => 1, fun _ => 0)
      have h2 := hcond (fun _ => 0, fun _ => 1)
      unfold InNodeRing normMul fpsMul at h1 h2
      dsimp at h1 h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu1, hu2⟩ v
      unfold InNodeRing normMul fpsMul
      dsimp only
      rw [hu1, hu2]; ring
  · -- (2) InNodeMaxSq u ↔ u.1 0 = 0 ∧ u.1 1 = 0 ∧ u.2 0 = 0 ∧ u.2 1 = 0
    intro u
    constructor
    · rintro ⟨a1, b1, a2, b2, ⟨ha11, ha12⟩, ⟨hb11, hb12⟩, ⟨ha21, ha22⟩, ⟨hb21, hb22⟩, hu⟩
      rw [hu]
      unfold normAdd normMul fpsAdd fpsMul
      dsimp only
      rw [ha11, ha12, hb11, hb12, ha21, ha22, hb21, hb22]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · rintro ⟨h10, h11, h20, h21⟩
      let g1 : FPS := fun n => u.1 (n + 1)
      let g2 : FPS := fun n => u.2 (n + 1)
      refine ⟨(xSeries, zeroSeries), (g1, zeroSeries),
              (zeroSeries, xSeries), (zeroSeries, g2),
              ⟨rfl, rfl⟩, ⟨h11, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h21⟩, ?_⟩
      apply Prod.ext
      · funext n
        unfold normAdd normMul fpsAdd
        dsimp only
        rw [fpsMul_zero_left, fpsMul_xSeries]
        cases n with
        | zero => unfold zeroSeries; rw [h10]; ring
        | succ k => unfold g1 zeroSeries; ring
      · funext n
        unfold normAdd normMul fpsAdd
        dsimp only
        rw [fpsMul_zero_left, fpsMul_xSeries]
        cases n with
        | zero => unfold zeroSeries; rw [h20]; ring
        | succ k => unfold g2 zeroSeries; ring
  · -- (3) Surjectivity of u ↦ (u.1 1, u.2 1) on m_0
    intro c1 c2
    refine ⟨(fun n => if n = 1 then c1 else 0, fun n => if n = 1 then c2 else 0),
            ⟨rfl, rfl⟩, rfl, rfl⟩
  · -- (4) Kernel of cotangent map on m_0 equals m_0^2
    intro u ⟨hu1, hu2⟩
    constructor
    · rintro ⟨h11, h21⟩
      let g1 : FPS := fun n => u.1 (n + 1)
      let g2 : FPS := fun n => u.2 (n + 1)
      refine ⟨(xSeries, zeroSeries), (g1, zeroSeries),
              (zeroSeries, xSeries), (zeroSeries, g2),
              ⟨rfl, rfl⟩, ⟨h11, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, h21⟩, ?_⟩
      apply Prod.ext
      · funext n
        unfold normAdd normMul fpsAdd
        dsimp only
        rw [fpsMul_zero_left, fpsMul_xSeries]
        cases n with
        | zero => unfold zeroSeries; rw [hu1]; ring
        | succ k => unfold g1 zeroSeries; ring
      · funext n
        unfold normAdd normMul fpsAdd
        dsimp only
        rw [fpsMul_zero_left, fpsMul_xSeries]
        cases n with
        | zero => unfold zeroSeries; rw [hu2]; ring
        | succ k => unfold g2 zeroSeries; ring
    · rintro ⟨a1, b1, a2, b2, ⟨ha11, ha12⟩, ⟨hb11, hb12⟩, ⟨ha21, ha22⟩, ⟨hb21, hb22⟩, hu⟩
      rw [hu]
      unfold normAdd normMul fpsAdd fpsMul
      dsimp only
      rw [ha11, ha12, hb11, hb12, ha21, ha22, hb21, hb22]
      exact ⟨by ring, by ring⟩

/-! ### Section 3: Proof of `Part3` (Concrete Genus-2 Nodal Curve `C = P¹ / (0 ~ ∞, 1 ~ -1)`) -/

private theorem sq_sub_one_ne_zero {t : ℚ} (h1 : t ≠ 1) (hm1 : t ≠ -1) : t ^ 2 - 1 ≠ 0 := by
  intro h
  have hfac : (t - 1) * (t + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h' | h'
  · exact h1 (by linarith)
  · exact hm1 (by linarith)

private theorem div_sq_le {a b M : ℚ} (hb : 0 < b ^ 2) (h : a ^ 2 ≤ M * b ^ 2) :
    (a / b) ^ 2 ≤ M := by
  rw [div_pow]
  exact (div_le_iff₀ hb).mpr h

private theorem part3_proof : Part3 := by
  have hphi2_sym : ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ≠ -1 →
      ProjEq (phi2Smooth t) (phi2Smooth (-1 / t)) := by
    intro t ht0 ht1 htm1
    have hden : t ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht1 htm1
    have h1mt : 1 - t ^ 2 ≠ 0 := by intro h; exact hden (by linarith)
    have hden' : (-1 / t) ^ 2 - 1 ≠ 0 := by
      have : (-1 / t) ^ 2 - 1 = (1 - t ^ 2) / t ^ 2 := by field_simp
      rw [this]
      exact div_ne_zero h1mt (pow_ne_zero 2 ht0)
    refine ⟨1, one_ne_zero, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => unfold phi2Smooth; ring
    | ⟨1, _⟩ => unfold phi2Smooth; field_simp [ht0, hden, hden', h1mt]; ring
    | ⟨2, _⟩ => unfold phi2Smooth; field_simp [ht0, hden, hden', h1mt]; ring
  refine ⟨hphi2_sym, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Explicit witness t1 = 2, t2 = -1/2 for non-injectivity of Φ_2
    refine ⟨2, -1 / 2, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num,
            hphi2_sym 2 (by norm_num) (by norm_num) (by norm_num)⟩
  · -- (3) Injectivity of Φ_3 on smooth points via t = (2 x_4 + x_1) / x_2
    intro t1 t2 ht10 ht11 ht1m1 ht20 ht21 ht2m1 ⟨c, _, hc⟩
    have hc0 := hc ⟨0, by omega⟩
    unfold phi3Smooth at hc0
    have hc1 : c = 1 := by linarith
    have h1 := hc ⟨1, by omega⟩
    have h2 := hc ⟨2, by omega⟩
    have h4 := hc ⟨4, by omega⟩
    rw [hc1, one_mul] at h1 h2 h4
    have hden1 : t1 ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht11 ht1m1
    have hden2 : t2 ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht21 ht2m1
    have hid : ∀ t : ℚ, t ^ 2 - 1 ≠ 0 →
        2 * phi3Smooth t ⟨4, by omega⟩ + phi3Smooth t ⟨1, by omega⟩ =
          t * phi3Smooth t ⟨2, by omega⟩ := by
      intro t hd
      unfold phi3Smooth
      field_simp [hd]
      ring
    have hx2_ne : phi3Smooth t1 ⟨2, by omega⟩ ≠ 0 := by
      unfold phi3Smooth
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht10)) (pow_ne_zero 2 hden1)
    have heq : t1 * phi3Smooth t1 ⟨2, by omega⟩ = t2 * phi3Smooth t1 ⟨2, by omega⟩ := by
      calc t1 * phi3Smooth t1 ⟨2, by omega⟩
          = 2 * phi3Smooth t1 ⟨4, by omega⟩ + phi3Smooth t1 ⟨1, by omega⟩ := (hid t1 hden1).symm
        _ = 2 * phi3Smooth t2 ⟨4, by omega⟩ + phi3Smooth t2 ⟨1, by omega⟩ := by rw [h4, h1]
        _ = t2 * phi3Smooth t2 ⟨2, by omega⟩ := hid t2 hden2
        _ = t2 * phi3Smooth t1 ⟨2, by omega⟩ := by rw [h2]
    exact mul_right_cancel₀ hx2_ne heq
  · -- (4) Φ_3 separates smooth points from both nodes
    intro t ht0 ht1 htm1
    have hden : t ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht1 htm1
    constructor
    · rintro ⟨c, _, hc⟩
      have h1 := hc ⟨1, by omega⟩
      change (2 * t) / (t ^ 2 - 1) = c * 0 at h1
      have hne : (2 * t) / (t ^ 2 - 1) ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) ht0) hden
      exact hne (by linarith)
    · rintro ⟨c, _, hc⟩
      have h0 := hc ⟨0, by omega⟩
      change (1 : ℚ) = c * 0 at h0
      linarith
  · -- (5) Φ_3 separates node p_1 from node p_2
    rintro ⟨c, _, hc⟩
    have h0 := hc ⟨0, by omega⟩
    change (1 : ℚ) = c * 0 at h0
    linarith
  · -- (6) Smooth tangent vectors: HasBranchTangent for x_1(t+u) - x_1(t) with v1 ≠ 0
    intro t _ ht1 htm1
    have hden : t ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht1 htm1
    let v1 : ℚ := (-2 * (t ^ 2 + 1)) / (t ^ 2 - 1) ^ 2
    refine ⟨v1, ?_, ?_⟩
    · exact div_ne_zero (by nlinarith) (pow_ne_zero 2 hden)
    · let a1 : ℚ := if 0 ≤ t - 1 then t - 1 else -(t - 1)
      let a2 : ℚ := if 0 ≤ t + 1 then t + 1 else -(t + 1)
      have ha1 : 0 < a1 := by
        dsimp only [a1]; split_ifs with h
        · exact lt_of_le_of_ne h (Ne.symm (sub_ne_zero.mpr ht1))
        · linarith
      have ha2 : 0 < a2 := by
        dsimp only [a2]; split_ifs with h
        · exact lt_of_le_of_ne h (by intro heq; exact htm1 (by linarith))
        · linarith
      let δ : ℚ := (if a1 ≤ a2 then a1 else a2) / 2
      have hδ : 0 < δ := by dsimp only [δ]; split_ifs <;> linarith
      have hδ1 : 2 * δ ≤ a1 := by dsimp only [δ]; split_ifs <;> linarith
      have hδ2 : 2 * δ ≤ a2 := by dsimp only [δ]; split_ifs <;> linarith
      let N : ℚ := 8 * ((t ^ 3 + 3 * t) ^ 2 + (t ^ 2 + 1) ^ 2 * δ ^ 2)
      let D : ℚ := (t ^ 2 - 1) ^ 4 * δ ^ 4
      have hDpos : 0 < D := mul_pos (by positivity) (by positivity)
      refine ⟨δ, N / D, hδ, div_nonneg (by positivity) (le_of_lt hDpos), ?_⟩
      intro u _ hlo hhi
      have htu1_sq : δ ^ 2 ≤ (t + u - 1) ^ 2 := by
        dsimp only [a1] at hδ1
        split_ifs at hδ1 <;> nlinarith
      have htu2_sq : δ ^ 2 ≤ (t + u + 1) ^ 2 := by
        dsimp only [a2] at hδ2
        split_ifs at hδ2 <;> nlinarith
      have htu_den_sq : δ ^ 4 ≤ ((t + u) ^ 2 - 1) ^ 2 := by
        have hfac : ((t + u) ^ 2 - 1) ^ 2 = (t + u - 1) ^ 2 * (t + u + 1) ^ 2 := by ring
        rw [hfac]
        nlinarith [sq_nonneg δ]
      have htu_den : (t + u) ^ 2 - 1 ≠ 0 := by
        intro h0; rw [h0] at htu_den_sq; nlinarith [pow_pos hδ 4]
      have hdiff : phi3Smooth (t + u) 1 - phi3Smooth t 1 - v1 * u =
          (2 * u ^ 2 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u)) /
            ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) := by
        change (2 * (t + u)) / ((t + u) ^ 2 - 1) - (2 * t) / (t ^ 2 - 1) - v1 * u = _
        dsimp only [v1]
        field_simp [hden, htu_den]
        ring
      dsimp only; rw [hdiff]
      have hden_pos : 0 < ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 := by
        have : ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 =
            (t ^ 2 - 1) ^ 4 * ((t + u) ^ 2 - 1) ^ 2 := by ring
        rw [this]
        exact mul_pos (by positivity) (lt_of_lt_of_le (pow_pos hδ 4) htu_den_sq)
      apply div_sq_le hden_pos
      have hD_le : D ≤ ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 := by
        dsimp only [D]
        have : ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 =
            (t ^ 2 - 1) ^ 4 * ((t + u) ^ 2 - 1) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left htu_den_sq (by positivity)
      have hnum_le : (2 * u ^ 2 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u)) ^ 2 ≤ N * u ^ 4 := by
        dsimp only [N]
        have hu2 : u ^ 2 ≤ δ ^ 2 := by nlinarith
        have hcs : (t ^ 3 + 3 * t + (t ^ 2 + 1) * u) ^ 2 ≤
            2 * (t ^ 3 + 3 * t) ^ 2 + 2 * (t ^ 2 + 1) ^ 2 * u ^ 2 := by
          have hs : 0 ≤ (t ^ 3 + 3 * t - (t ^ 2 + 1) * u) ^ 2 := sq_nonneg _
          linarith [show (t ^ 3 + 3 * t + (t ^ 2 + 1) * u) ^ 2 + (t ^ 3 + 3 * t - (t ^ 2 + 1) * u) ^ 2 =
            2 * (t ^ 3 + 3 * t) ^ 2 + 2 * (t ^ 2 + 1) ^ 2 * u ^ 2 by ring]
        have hcs2 : 2 * (t ^ 3 + 3 * t) ^ 2 + 2 * (t ^ 2 + 1) ^ 2 * u ^ 2 ≤
            2 * (t ^ 3 + 3 * t) ^ 2 + 2 * (t ^ 2 + 1) ^ 2 * δ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hu2 (show (0 : ℚ) ≤ 2 * (t ^ 2 + 1) ^ 2 by positivity)
          linarith
        have hbound : 4 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u) ^ 2 ≤
            8 * ((t ^ 3 + 3 * t) ^ 2 + (t ^ 2 + 1) ^ 2 * δ ^ 2) := by linarith
        have h4 : (2 * u ^ 2 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u)) ^ 2 =
            4 * (t ^ 3 + 3 * t + (t ^ 2 + 1) * u) ^ 2 * u ^ 4 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_right hbound (by positivity)
      have hND : N * u ^ 4 ≤ (N / D * u ^ 4) * ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 := by
        have hrew : (N / D * u ^ 4) * ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 =
            (N * u ^ 4) * (((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 / D) := by
          field_simp [ne_of_gt hDpos]
        rw [hrew]
        have hge1 : 1 ≤ ((t ^ 2 - 1) ^ 2 * ((t + u) ^ 2 - 1)) ^ 2 / D :=
          (one_le_div hDpos).mpr hD_le
        have hNu : 0 ≤ N * u ^ 4 := mul_nonneg (by positivity) (by positivity)
        have hm := mul_le_mul_of_nonneg_left hge1 hNu
        linarith
      exact le_trans hnum_le hND
  · -- (7) Node p_1 (0 ~ ∞): branch 0 gives (-2, 1), branch ∞ gives (2, 1), det = -4 ≠ 0
    refine ⟨-2, 1, 2, 1, ?_, ?_, ?_, ?_, by norm_num⟩
    · -- Branch 0, x_1(u) = 2u / (u^2 - 1)
      refine ⟨1 / 2, 16, by norm_num, by norm_num, fun u _ hlo hhi => ?_⟩
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hden : u ^ 2 - 1 ≠ 0 := by linarith
      have hdiff : phi3Smooth u 1 - (-2) * u = (2 * u ^ 3) / (u ^ 2 - 1) := by
        change (2 * u) / (u ^ 2 - 1) - (-2) * u = _; field_simp [hden]; ring
      dsimp only; rw [hdiff]
      apply div_sq_le (by nlinarith)
      have h1 : (3 / 4 : ℚ) ^ 2 ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
      have h2 : u ^ 6 ≤ (1 / 4) * u ^ 4 := by nlinarith [pow_nonneg (sq_nonneg u) 2]
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch 0, x_4(u) = u(u^2 + 1) / (u^2 - 1)^2
      refine ⟨1 / 2, 64, by norm_num, by norm_num, fun u _ hlo hhi => ?_⟩
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hden : u ^ 2 - 1 ≠ 0 := by linarith
      have hdiff : phi3Smooth u 4 - 1 * u = (u ^ 3 * (3 - u ^ 2)) / (u ^ 2 - 1) ^ 2 := by
        change (u * (u ^ 2 + 1)) / (u ^ 2 - 1) ^ 2 - 1 * u = _; field_simp [hden]; ring
      dsimp only; rw [hdiff]
      have h0 : (9 / 16 : ℚ) ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
      apply div_sq_le (by nlinarith)
      have h1 : (9 / 16 : ℚ) ^ 2 ≤ ((u ^ 2 - 1) ^ 2) ^ 2 := by nlinarith
      have h2 : (3 - u ^ 2) ^ 2 ≤ 9 := by nlinarith
      have h3 : (u ^ 3 * (3 - u ^ 2)) ^ 2 = u ^ 2 * (3 - u ^ 2) ^ 2 * u ^ 4 := by ring
      rw [h3]
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch ∞, x_1(1/u) = 2u / (1 - u^2)
      refine ⟨1 / 2, 16, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hden1 : (1 / u) ^ 2 - 1 ≠ 0 := by
        have : (1 / u) ^ 2 - 1 = (1 - u ^ 2) / u ^ 2 := by field_simp [hu0]
        rw [this]; exact div_ne_zero (by linarith) (pow_ne_zero 2 hu0)
      have hden2 : 1 - u ^ 2 ≠ 0 := by linarith
      have hdiff : phi3Smooth (1 / u) 1 - 2 * u = (2 * u ^ 3) / (1 - u ^ 2) := by
        change (2 * (1 / u)) / ((1 / u) ^ 2 - 1) - 2 * u = _; field_simp [hu0, hden1, hden2]; ring
      dsimp only; rw [hdiff]
      apply div_sq_le (by nlinarith)
      have h1 : (3 / 4 : ℚ) ^ 2 ≤ (1 - u ^ 2) ^ 2 := by nlinarith
      have h2 : u ^ 6 ≤ (1 / 4) * u ^ 4 := by nlinarith [pow_nonneg (sq_nonneg u) 2]
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch ∞, x_4(1/u) = u(1 + u^2) / (1 - u^2)^2
      refine ⟨1 / 2, 64, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hden1 : (1 / u) ^ 2 - 1 ≠ 0 := by
        have : (1 / u) ^ 2 - 1 = (1 - u ^ 2) / u ^ 2 := by field_simp [hu0]
        rw [this]; exact div_ne_zero (by linarith) (pow_ne_zero 2 hu0)
      have hden2 : 1 - u ^ 2 ≠ 0 := by linarith
      have hdiff : phi3Smooth (1 / u) 4 - 1 * u = (u ^ 3 * (3 - u ^ 2)) / (1 - u ^ 2) ^ 2 := by
        change ((1 / u) * ((1 / u) ^ 2 + 1)) / ((1 / u) ^ 2 - 1) ^ 2 - 1 * u = _
        field_simp [hu0, hden1, hden2]; ring
      dsimp only; rw [hdiff]
      have h0 : (9 / 16 : ℚ) ≤ (1 - u ^ 2) ^ 2 := by nlinarith
      apply div_sq_le (by nlinarith)
      have h1 : (9 / 16 : ℚ) ^ 2 ≤ ((1 - u ^ 2) ^ 2) ^ 2 := by nlinarith
      have h2 : (3 - u ^ 2) ^ 2 ≤ 9 := by nlinarith
      have h3 : (u ^ 3 * (3 - u ^ 2)) ^ 2 = u ^ 2 * (3 - u ^ 2) ^ 2 * u ^ 4 := by ring
      rw [h3]
      nlinarith [pow_nonneg (sq_nonneg u) 2]
  · -- (8) Node p_2 (1 ~ -1): branch 1 gives (1, 1/2), branch -1 gives (1, -1/2), det = -1 ≠ 0
    refine ⟨1, 1 / 2, 1, -1 / 2, ?_, ?_, ?_, ?_, by norm_num⟩
    · -- Branch 1, y_2(1+u) = ((1+u)^2 - 1) / (2*(1+u))
      refine ⟨1 / 2, 4, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have ht0 : 1 + u ≠ 0 := by linarith
      have hden : (1 + u) ^ 2 - 1 ≠ 0 := by
        have : (1 + u) ^ 2 - 1 = u * (2 + u) := by ring
        rw [this]; exact mul_ne_zero hu0 (by linarith)
      have hdiff : phi3Smooth (1 + u) 2 / phi3Smooth (1 + u) 3 - 1 * u =
          (-u ^ 2) / (2 * (1 + u)) := by
        change ((4 * (1 + u) ^ 2) / ((1 + u) ^ 2 - 1) ^ 2) / ((8 * (1 + u) ^ 3) / ((1 + u) ^ 2 - 1) ^ 3) - 1 * u = _
        field_simp [ht0, hden]; ring
      dsimp only; rw [hdiff]
      apply div_sq_le (by nlinarith)
      have h1 : (1 : ℚ) ≤ (2 * (1 + u)) ^ 2 := by nlinarith
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch 1, y_4(1+u) = ((1+u)^2 + 1)((1+u)^2 - 1) / (8*(1+u)^2)
      refine ⟨1 / 2, 16, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have ht0 : 1 + u ≠ 0 := by linarith
      have hden : (1 + u) ^ 2 - 1 ≠ 0 := by
        have : (1 + u) ^ 2 - 1 = u * (2 + u) := by ring
        rw [this]; exact mul_ne_zero hu0 (by linarith)
      have hdiff : phi3Smooth (1 + u) 4 / phi3Smooth (1 + u) 3 - (1 / 2) * u =
          (u ^ 2 * (u ^ 2 - 2)) / (8 * (1 + u) ^ 2) := by
        change (((1 + u) * ((1 + u) ^ 2 + 1)) / ((1 + u) ^ 2 - 1) ^ 2) /
          ((8 * (1 + u) ^ 3) / ((1 + u) ^ 2 - 1) ^ 3) - (1 / 2) * u = _
        field_simp [ht0, hden]; ring
      dsimp only; rw [hdiff]
      have h0 : (1 / 4 : ℚ) ≤ (1 + u) ^ 2 := by nlinarith
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      apply div_sq_le (by nlinarith)
      have h1 : (4 : ℚ) ≤ (8 * (1 + u) ^ 2) ^ 2 := by nlinarith
      have h2 : (u ^ 2 - 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u]
      have h3 : (u ^ 2 * (u ^ 2 - 2)) ^ 2 = (u ^ 2 - 2) ^ 2 * u ^ 4 := by ring
      rw [h3]
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch -1, y_2(-1+u) = ((-1+u)^2 - 1) / (2*(-1+u))
      refine ⟨1 / 2, 4, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have ht0 : -1 + u ≠ 0 := by linarith
      have hden : (-1 + u) ^ 2 - 1 ≠ 0 := by
        have : (-1 + u) ^ 2 - 1 = u * (u - 2) := by ring
        rw [this]; exact mul_ne_zero hu0 (by linarith)
      have hdiff : phi3Smooth (-1 + u) 2 / phi3Smooth (-1 + u) 3 - 1 * u =
          (-u ^ 2) / (2 * (-1 + u)) := by
        change ((4 * (-1 + u) ^ 2) / ((-1 + u) ^ 2 - 1) ^ 2) / ((8 * (-1 + u) ^ 3) / ((-1 + u) ^ 2 - 1) ^ 3) - 1 * u = _
        field_simp [ht0, hden]; ring
      dsimp only; rw [hdiff]
      apply div_sq_le (by nlinarith)
      have h1 : (1 : ℚ) ≤ (2 * (-1 + u)) ^ 2 := by nlinarith
      nlinarith [pow_nonneg (sq_nonneg u) 2]
    · -- Branch -1, y_4(-1+u) = ((-1+u)^2 + 1)((-1+u)^2 - 1) / (8*(-1+u)^2)
      refine ⟨1 / 2, 16, by norm_num, by norm_num, fun u hu0 hlo hhi => ?_⟩
      have ht0 : -1 + u ≠ 0 := by linarith
      have hden : (-1 + u) ^ 2 - 1 ≠ 0 := by
        have : (-1 + u) ^ 2 - 1 = u * (u - 2) := by ring
        rw [this]; exact mul_ne_zero hu0 (by linarith)
      have hdiff : phi3Smooth (-1 + u) 4 / phi3Smooth (-1 + u) 3 - (-1 / 2) * u =
          (u ^ 2 * (u ^ 2 - 2)) / (8 * (-1 + u) ^ 2) := by
        change (((-1 + u) * ((-1 + u) ^ 2 + 1)) / ((-1 + u) ^ 2 - 1) ^ 2) /
          ((8 * (-1 + u) ^ 3) / ((-1 + u) ^ 2 - 1) ^ 3) - (-1 / 2) * u = _
        field_simp [ht0, hden]; ring
      dsimp only; rw [hdiff]
      have h0 : (1 / 4 : ℚ) ≤ (-1 + u) ^ 2 := by nlinarith
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      apply div_sq_le (by nlinarith)
      have h1 : (4 : ℚ) ≤ (8 * (-1 + u) ^ 2) ^ 2 := by nlinarith
      have h2 : (u ^ 2 - 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u]
      have h3 : (u ^ 2 * (u ^ 2 - 2)) ^ 2 = (u ^ 2 - 2) ^ 2 * u ^ 4 := by ring
      rw [h3]
      nlinarith [pow_nonneg (sq_nonneg u) 2]

end OMA.P_mo_127290

theorem OMA.solution : type_of% @OMA.S_mo_127290.main :=
  ⟨OMA.P_mo_127290.part1_proof, OMA.P_mo_127290.part2_proof, OMA.P_mo_127290.part3_proof⟩
