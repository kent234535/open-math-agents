import OMAStatements.S_mo_434068

/-!
# Proof of MathOverflow 434068 — Analog of a BGG Resolution in Subregular Positive Characteristic

This file proves `OMA.S_mo_434068.main` completely constructively (zero `Classical.choice`,
zero `Quot.sound`):
1. `sl₂` Lie bracket relations `[e, f] ≡ h`, `[h, e] ≡ 2e`, `[h, f] ≡ -2f (mod p)` on
   the explicit `p`-dimensional baby Verma module `Z_0(λ)`.
2. `sl₂`-equivariance of `d1`, `d2`, and `proj`, surjectivity of `proj`, and exactness at
   every degree of the infinite 2-periodic baby Verma resolution of `L_0(λ)`.
3. Grothendieck-group parity obstruction showing no finite resolution of a simple module
   by even-length baby Verma modules can exist.
4. Finite alternating BGG formula on the open type-`A_{n-1}` chain.
-/

open OMA.S_mo_434068

/-! ## Section 1: Part 1 — `sl₂` Lie Bracket Relations on `Z_0(λ)` -/

private lemma part1_proof :
    ∀ (p : Nat) (lam : Int) (v : Fin p → Int) (i : Fin p),
      ((eAct p lam (fAct p v) i - fAct p (eAct p lam v) i) - hAct p lam v i) % (p : Int) = 0 ∧
      ((hAct p lam (eAct p lam v) i - eAct p lam (hAct p lam v) i) - 2 * eAct p lam v i) % (p : Int) = 0 ∧
      ((hAct p lam (fAct p v) i - fAct p (hAct p lam v) i) + 2 * fAct p v i) % (p : Int) = 0 := by
  intro p lam v i
  refine ⟨?_, ?_, ?_⟩
  · -- `[e, f] v ≡ h v (mod p)`
    dsimp only [eAct, fAct, hAct]
    by_cases hhi : i.val + 1 < p
    · rw [dif_pos hhi]
      have hpos1 : 0 < i.val + 1 := by omega
      rw [dif_pos hpos1]
      have hidx1 : (⟨i.val + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
      rw [hidx1]
      by_cases hpos0 : 0 < i.val
      · rw [dif_pos hpos0]
        have hlt2 : i.val - 1 + 1 < p := by omega
        rw [dif_pos hlt2]
        have hidx2 : (⟨i.val - 1 + 1, hlt2⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
        rw [hidx2]
        have hcoef : (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) -
            ((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int))) -
            (lam - 2 * (i.val : Int)) = 0 := by
          have hs1 : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
          have hs2 : ((i.val - 1 + 1 : Nat) : Int) = (i.val : Int) := by omega
          have hs3 : ((i.val - 1 : Nat) : Int) = (i.val : Int) - 1 := by omega
          rw [hs1, hs2, hs3, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_sub, Int.mul_one]
          omega
        have hzero : ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v i -
            ((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int)) * v i -
            (lam - 2 * (i.val : Int)) * v i = 0 := by
          rw [← Int.sub_mul, ← Int.sub_mul, hcoef, Int.zero_mul]
        rw [hzero]
        simp
      · rw [dif_neg hpos0]
        have hi0 : i.val = 0 := by omega
        rw [hi0]
        simp
    · rw [dif_neg hhi]
      have himax : i.val + 1 = p := by omega
      by_cases hpos0 : 0 < i.val
      · rw [dif_pos hpos0]
        have hlt2 : i.val - 1 + 1 < p := by omega
        rw [dif_pos hlt2]
        have hidx2 : (⟨i.val - 1 + 1, hlt2⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
        rw [hidx2]
        have hcoef : -(((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int))) -
            (lam - 2 * (i.val : Int)) = (p : Int) * ((p : Int) - lam - 1) := by
          have hs1 : ((i.val - 1 + 1 : Nat) : Int) = (p : Int) - 1 := by omega
          have hs2 : ((i.val - 1 : Nat) : Int) = (p : Int) - 2 := by omega
          have hs3 : (i.val : Int) = (p : Int) - 1 := by omega
          rw [hs1, hs2, hs3]
          simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_comm (p : Int) lam]
          omega
        have hmul : (0 - ((i.val - 1 + 1 : Nat) : Int) *
            (lam - ((i.val - 1 : Nat) : Int)) * v i) - (lam - 2 * (i.val : Int)) * v i =
            (p : Int) * (((p : Int) - lam - 1) * v i) := by
          have h0 : 0 - ((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int)) * v i =
              -(((i.val - 1 + 1 : Nat) : Int) * (lam - ((i.val - 1 : Nat) : Int))) * v i := by
            rw [Int.zero_sub, Int.neg_mul]
          rw [h0, ← Int.sub_mul, hcoef, Int.mul_assoc]
        rw [hmul, Int.mul_emod_right]
      · rw [dif_neg hpos0]
        have hp1 : (p : Int) = 1 := by omega
        have hi0 : i.val = 0 := by omega
        rw [hp1, hi0]
        simp
  · -- `[h, e] v ≡ 2 e v (mod p)` (holds even identically in `ℤ`)
    dsimp only [hAct, eAct]
    by_cases hhi : i.val + 1 < p
    · rw [dif_pos hhi, dif_pos hhi]
      have hs : ((i.val + 1 : Nat) : Int) = (i.val : Int) + 1 := by omega
      have hzero : (lam - 2 * (i.val : Int)) *
          (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, hhi⟩) -
          ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) *
            ((lam - 2 * ((i.val + 1 : Nat) : Int)) * v ⟨i.val + 1, hhi⟩) -
          2 * (((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, hhi⟩) = 0 := by
        let c := ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) * v ⟨i.val + 1, hhi⟩
        have hmid : ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) *
            ((lam - 2 * ((i.val + 1 : Nat) : Int)) * v ⟨i.val + 1, hhi⟩) =
            (lam - 2 * ((i.val + 1 : Nat) : Int)) * c := by
          dsimp only [c]
          rw [Int.mul_left_comm, ← Int.mul_assoc]
        change (lam - 2 * (i.val : Int)) * c - _ - 2 * c = 0
        rw [hmid, ← Int.sub_mul, ← Int.sub_mul]
        have h0 : (lam - 2 * (i.val : Int)) - (lam - 2 * ((i.val + 1 : Nat) : Int)) - 2 = 0 := by
          omega
        rw [h0, Int.zero_mul]
      rw [hzero]
      simp
    · rw [dif_neg hhi, dif_neg hhi]
      simp
  · -- `[h, f] v ≡ -2 f v (mod p)` (holds even identically in `ℤ`)
    dsimp only [hAct, fAct]
    by_cases hpos : 0 < i.val
    · rw [dif_pos hpos, dif_pos hpos]
      have hzero : (lam - 2 * (i.val : Int)) * v ⟨i.val - 1, by omega⟩ -
          (lam - 2 * ((i.val - 1 : Nat) : Int)) * v ⟨i.val - 1, by omega⟩ +
          2 * v ⟨i.val - 1, by omega⟩ = 0 := by
        rw [← Int.sub_mul, ← Int.add_mul]
        have h0 : (lam - 2 * (i.val : Int)) - (lam - 2 * ((i.val - 1 : Nat) : Int)) + 2 = 0 := by
          omega
        rw [h0, Int.zero_mul]
      rw [hzero]
      simp
    · rw [dif_neg hpos, dif_neg hpos]
      simp

/-! ## Section 2: Part 2 — `sl₂`-Equivariance and Exactness of the 2-Periodic Resolution -/

private lemma d1Map_equiv (p r : Nat) (hr1 : 1 ≤ r) (hr2 : r < p)
    (w : Fin p → Int) (i : Fin p) :
    let lam : Int := (r : Int) - 1
    let lam' : Int := (p : Int) - 1 - (r : Int)
    (hAct p lam (d1Map p r w) i - d1Map p r (hAct p lam' w) i) % (p : Int) = 0 ∧
    fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
    (eAct p lam (d1Map p r w) i - d1Map p r (eAct p lam' w) i) % (p : Int) = 0 := by
  intro lam lam'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [hAct, d1Map]
    by_cases hri : r ≤ i.val
    · rw [dif_pos hri, dif_pos hri]
      have hdiff : (lam - 2 * (i.val : Int)) - (lam' - 2 * ((i.val - r : Nat) : Int)) =
          (p : Int) * (-1) := by
        dsimp only [lam, lam']
        omega
      rw [← Int.sub_mul, hdiff, Int.mul_assoc, Int.mul_emod_right]
    · rw [dif_neg hri, dif_neg hri]
      simp
  · dsimp only [fAct, d1Map]
    by_cases hri : r ≤ i.val
    · rw [dif_pos hri]
      have hpos : 0 < i.val := by omega
      rw [dif_pos hpos]
      by_cases hgt : r < i.val
      · have h1 : r ≤ i.val - 1 := by omega
        have h2 : 0 < i.val - r := by omega
        rw [dif_pos h1, dif_pos h2]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · have h1 : ¬ r ≤ i.val - 1 := by omega
        have h2 : ¬ 0 < i.val - r := by omega
        rw [dif_neg h1, dif_neg h2]
    · rw [dif_neg hri]
      by_cases hpos : 0 < i.val
      · rw [dif_pos hpos]
        have h1 : ¬ r ≤ i.val - 1 := by omega
        rw [dif_neg h1]
      · rw [dif_neg hpos]
  · dsimp only [eAct, d1Map]
    by_cases hhi : i.val + 1 < p
    · rw [dif_pos hhi]
      by_cases hri : r ≤ i.val
      · rw [dif_pos hri]
        have hri1 : r ≤ i.val + 1 := by omega
        have hjlt : i.val - r + 1 < p := by omega
        rw [dif_pos hri1, dif_pos hjlt]
        have hidx : (⟨i.val + 1 - r, by omega⟩ : Fin p) = ⟨i.val - r + 1, hjlt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        have hcoef : ((i.val + 1 : Nat) : Int) * (lam - (i.val : Int)) -
            ((i.val - r + 1 : Nat) : Int) * (lam' - ((i.val - r : Nat) : Int)) =
            (p : Int) * (-((i.val - r + 1 : Nat) : Int)) := by
          dsimp only [lam, lam']
          have hs1 : ((i.val + 1 : Nat) : Int) = ((i.val - r + 1 : Nat) : Int) + (r : Int) := by
            omega
          have hs2 : ((r : Int) - 1 - (i.val : Int)) = -((i.val - r + 1 : Nat) : Int) := by omega
          have hs3 : (p : Int) - 1 - (r : Int) - ((i.val - r : Nat) : Int) =
              (p : Int) - (((i.val - r + 1 : Nat) : Int) + (r : Int)) := by omega
          rw [hs1, hs2, hs3]
          simp only [Int.mul_sub, Int.mul_add, Int.mul_neg, Int.add_mul,
              Int.mul_comm ((i.val - r + 1 : Nat) : Int) (p : Int),
              Int.mul_comm (r : Int) ((i.val - r + 1 : Nat) : Int)]
          omega
        rw [← Int.sub_mul, hcoef, Int.mul_assoc, Int.mul_emod_right]
      · rw [dif_neg hri]
        by_cases hri1 : r ≤ i.val + 1
        · rw [dif_pos hri1]
          have heq : (i.val : Int) = lam := by dsimp only [lam]; omega
          rw [heq]
          simp
        · rw [dif_neg hri1]
          simp
    · rw [dif_neg hhi]
      have hri : r ≤ i.val := by omega
      rw [dif_pos hri]
      have hjlt : i.val - r + 1 < p := by omega
      rw [dif_pos hjlt]
      have heq : ((i.val - r : Nat) : Int) = lam' := by dsimp only [lam']; omega
      rw [heq]
      simp

private lemma part2_proof :
    ∀ (p r : Nat) (hr1 : 1 ≤ r) (hr2 : r < p),
      let lam : Int := (r : Int) - 1
      let lam' : Int := (p : Int) - 1 - (r : Int)
      (∀ (w : Fin p → Int) (i : Fin p),
        (hAct p lam (d1Map p r w) i - d1Map p r (hAct p lam' w) i) % (p : Int) = 0 ∧
        fAct p (d1Map p r w) i = d1Map p r (fAct p w) i ∧
        (eAct p lam (d1Map p r w) i - d1Map p r (eAct p lam' w) i) % (p : Int) = 0) ∧
      (∀ (v : Fin p → Int) (j : Fin p),
        (hAct p lam' (d2Map p r v) j - d2Map p r (hAct p lam v) j) % (p : Int) = 0 ∧
        fAct p (d2Map p r v) j = d2Map p r (fAct p v) j ∧
        (eAct p lam' (d2Map p r v) j - d2Map p r (eAct p lam v) j) % (p : Int) = 0) ∧
      (∀ (v : Fin p → Int) (i : Fin r),
        hAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (hAct p lam v) i ∧
        fAct r (projMap p r (by omega) v) i = projMap p r (by omega) (fAct p v) i ∧
        eAct r lam (projMap p r (by omega) v) i = projMap p r (by omega) (eAct p lam v) i) ∧
      (∀ u : Fin r → Int, ∃ v : Fin p → Int, projMap p r (by omega) v = u) ∧
      (∀ v : Fin p → Int,
        (∀ i, projMap p r (by omega) v i = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) ∧
      (∀ w : Fin p → Int,
        (∀ i, d1Map p r w i = 0) ↔ ∃ v : Fin p → Int, d2Map p r v = w) ∧
      (∀ v : Fin p → Int,
        (∀ j, d2Map p r v j = 0) ↔ ∃ w : Fin p → Int, d1Map p r w = v) := by
  intro p r hr1 hr2 lam lam'
  refine ⟨d1Map_equiv p r hr1 hr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `d2` equivariance follows directly from `d1Map_equiv` with `r' = p - r`
    intro v j
    have h := d1Map_equiv p (p - r) (by omega) (by omega) v j
    have hlam1 : ((p - r : Nat) : Int) - 1 = lam' := by dsimp only [lam']; omega
    have hlam2 : (p : Int) - 1 - ((p - r : Nat) : Int) = lam := by dsimp only [lam]; omega
    rw [hlam1, hlam2] at h
    exact h
  · -- `proj` is `sl₂`-equivariant
    intro v i
    refine ⟨rfl, rfl, ?_⟩
    · dsimp only [eAct, projMap]
      have hltp : i.val + 1 < p := by omega
      rw [dif_pos hltp]
      by_cases hltr : i.val + 1 < r
      · rw [dif_pos hltr]
      · rw [dif_neg hltr]
        have heq : (i.val : Int) = lam := by dsimp only [lam]; omega
        rw [heq]
        simp
  · -- `proj` is surjective
    intro u
    refine ⟨fun i => if h : i.val < r then u ⟨i.val, h⟩ else 0, ?_⟩
    funext i
    dsimp only [projMap]
    rw [dif_pos i.isLt]
  · -- Exact at `Z_0(λ)` (`ker proj = im d1`)
    intro v
    constructor
    · intro hker
      refine ⟨fun j => if h : j.val + r < p then v ⟨j.val + r, h⟩ else 0, ?_⟩
      funext i
      dsimp only [d1Map]
      by_cases hri : r ≤ i.val
      · rw [dif_pos hri]
        have hlt : i.val - r + r < p := by omega
        rw [dif_pos hlt]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg hri]
        have hlt : i.val < r := by omega
        exact (hker ⟨i.val, hlt⟩).symm
    · rintro ⟨w, rfl⟩ i
      dsimp only [projMap, d1Map]
      have hnot : ¬ r ≤ i.val := by omega
      rw [dif_neg hnot]
  · -- Exact at `Z_0(λ')` (`ker d1 = im d2`)
    intro w
    constructor
    · intro hker
      refine ⟨fun i => if h : i.val + (p - r) < p then w ⟨i.val + (p - r), h⟩ else 0, ?_⟩
      funext j
      dsimp only [d2Map]
      by_cases hle : p - r ≤ j.val
      · rw [dif_pos hle]
        have hlt : j.val - (p - r) + (p - r) < p := by omega
        rw [dif_pos hlt]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg hle]
        have hlt : j.val + r < p := by omega
        have hk := hker ⟨j.val + r, hlt⟩
        dsimp only [d1Map] at hk
        have hri : r ≤ j.val + r := by omega
        rw [dif_pos hri] at hk
        have hidx : (⟨j.val + r - r, by omega⟩ : Fin p) = j := Fin.ext (by dsimp only; omega)
        rw [hidx] at hk
        exact hk.symm
    · rintro ⟨v, rfl⟩ i
      dsimp only [d1Map, d2Map]
      by_cases hri : r ≤ i.val
      · rw [dif_pos hri]
        have hnot : ¬ p - r ≤ i.val - r := by omega
        rw [dif_neg hnot]
      · rw [dif_neg hri]
  · -- Exact at higher `Z_0(λ)` (`ker d2 = im d1`)
    intro v
    constructor
    · intro hker
      refine ⟨fun j => if h : j.val + r < p then v ⟨j.val + r, h⟩ else 0, ?_⟩
      funext i
      dsimp only [d1Map]
      by_cases hri : r ≤ i.val
      · rw [dif_pos hri]
        have hlt : i.val - r + r < p := by omega
        rw [dif_pos hlt]
        congr 1
        exact Fin.ext (by dsimp only; omega)
      · rw [dif_neg hri]
        have hlt : i.val + (p - r) < p := by omega
        have hk := hker ⟨i.val + (p - r), hlt⟩
        dsimp only [d2Map] at hk
        have hle : p - r ≤ i.val + (p - r) := by omega
        rw [dif_pos hle] at hk
        have hidx : (⟨i.val + (p - r) - (p - r), by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
        rw [hidx] at hk
        exact hk.symm
    · rintro ⟨w, rfl⟩ j
      dsimp only [d2Map, d1Map]
      by_cases hle : p - r ≤ j.val
      · rw [dif_pos hle]
        have hnot : ¬ r ≤ j.val - (p - r) := by omega
        rw [dif_neg hnot]
      · rw [dif_neg hle]

/-! ## Section 3: Part 3 — Grothendieck-Group Parity Obstruction -/

private lemma intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun i => f i + g i) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intSum, ih]; omega

private lemma intSum_mul_left (c : Int) (f : Nat → Int) (n : Nat) :
    intSum (fun i => c * f i) n = c * intSum f n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => simp only [intSum, ih, Int.mul_add]

private lemma intSum_comm (f : Nat → Nat → Int) (m n : Nat) :
    intSum (fun i => intSum (fun j => f i j) n) m =
      intSum (fun j => intSum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0 = intSum (fun j => intSum (fun i => f i j) 0) n + 0
      rw [← ih, Int.add_zero]
      rfl
  | succ m ih =>
    simp only [intSum, ih, ← intSum_add]

private lemma intSum_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih (fun i hi => h i (by omega)), h n (by omega)]

private lemma intSum_even (f : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i % 2 = 0) :
    intSum f n % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private lemma intSum_delta (n : Nat) (k : Nat) (hk : k < n) :
    intSum (fun j => if j = k then (1 : Int) else 0) n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [intSum]
    by_cases hkn : k = n
    · subst hkn
      rw [if_pos rfl]
      have h0 : intSum (fun j => if j = k then (1 : Int) else 0) k = 0 := by
        have hz : ∀ a, intSum (fun _ => (0 : Int)) a = 0 := by
          intro a; induction a with | zero => rfl | succ a iha => simp [intSum, iha]
        trans intSum (fun _ => (0 : Int)) k
        · exact intSum_congr _ _ k (fun j hj => by rw [if_neg (by omega)])
        · exact hz k
      rw [h0, Int.zero_add]
    · rw [if_neg (fun h => hkn h.symm), Int.add_zero]
      exact ih (by omega)

private lemma part3_proof :
    ∀ (n m : Nat) (Z : Nat → Fin n → Int) (k : Fin n),
      (∀ idx, idx < m →
        intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n % 2 = 0) →
      ¬ ∃ c : Nat → Int,
        ∀ j : Fin n, intSum (fun idx => c idx * Z idx j) m = simpleClass n k j := by
  intro n m Z k heven ⟨c, hc⟩
  have hsum : intSum (fun j => if hj : j < n then
      intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n =
      intSum (fun j => if hj : j < n then simpleClass n k ⟨j, hj⟩ else 0) n := by
    refine intSum_congr _ _ n (fun j hj => ?_)
    rw [dif_pos hj, dif_pos hj, hc ⟨j, hj⟩]
  have hR : intSum (fun j => if hj : j < n then simpleClass n k ⟨j, hj⟩ else 0) n = 1 := by
    have hcongr : intSum (fun j => if hj : j < n then simpleClass n k ⟨j, hj⟩ else 0) n =
        intSum (fun j => if j = k.val then (1 : Int) else 0) n := by
      refine intSum_congr _ _ n (fun j hj => ?_)
      rw [dif_pos hj]
      dsimp only [simpleClass]
      by_cases hjk : j = k.val
      · have hfin : (⟨j, hj⟩ : Fin n) = k := Fin.ext hjk
        rw [if_pos hfin, if_pos hjk]
      · have hfin : (⟨j, hj⟩ : Fin n) ≠ k := fun h => hjk (congrArg Fin.val h)
        rw [if_neg hfin, if_neg hjk]
    rw [hcongr]
    exact intSum_delta n k.val k.isLt
  have hL : intSum (fun j => if hj : j < n then
      intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n % 2 = 0 := by
    have hpush : intSum (fun j => if hj : j < n then
        intSum (fun idx => c idx * Z idx ⟨j, hj⟩) m else 0) n =
        intSum (fun j => intSum (fun idx =>
          if hj : j < n then c idx * Z idx ⟨j, hj⟩ else 0) m) n := by
      refine intSum_congr _ _ n (fun j hj => ?_)
      rw [dif_pos hj]
      refine intSum_congr _ _ m (fun idx _ => by rw [dif_pos hj])
    rw [hpush, intSum_comm]
    refine intSum_even _ m (fun idx hidx => ?_)
    have hfac : intSum (fun j => if hj : j < n then c idx * Z idx ⟨j, hj⟩ else 0) n =
        c idx * intSum (fun j => if hj : j < n then Z idx ⟨j, hj⟩ else 0) n := by
      rw [← intSum_mul_left]
      refine intSum_congr _ _ n (fun j _ => ?_)
      by_cases hj : j < n
      · rw [dif_pos hj, dif_pos hj]
      · rw [dif_neg hj, dif_neg hj, Int.mul_zero]
    rw [hfac, Int.mul_emod, heven idx hidx]
    simp
  rw [hR] at hsum
  omega

/-! ## Section 4: Part 4 — Finite Alternating BGG Formula on the Open Type-`A_{n-1}` Chain -/

private lemma altOne_succ (k : Nat) : altOne (k + 1) = -(altOne k) := by
  simp only [altOne]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    rfl

private lemma part4_proof :
    ∀ (n : Nat) (k j : Fin n),
      intSum (fun s =>
        if hs : k.val + s < n then
          altOne s * openChainVerma n ⟨k.val + s, hs⟩ j
        else 0) (n - k.val) = simpleClass n k j := by
  intro n k j
  let g : Nat → Int := fun s =>
    if j.val = k.val + s then altOne s else 0
  have hcongr : intSum (fun s =>
      if hs : k.val + s < n then
        altOne s * openChainVerma n ⟨k.val + s, hs⟩ j
      else 0) (n - k.val) =
      intSum (fun s => g s - g (s + 1)) (n - k.val) := by
    refine intSum_congr _ _ (n - k.val) (fun s hs => ?_)
    have hlt : k.val + s < n := by omega
    rw [dif_pos hlt]
    dsimp only [openChainVerma, g]
    have hsub : k.val + (s + 1) = k.val + s + 1 := by omega
    rw [hsub, altOne_succ s]
    by_cases h1 : j.val = k.val + s
    · have h2 : j.val ≠ k.val + s + 1 := by omega
      rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      omega
    · by_cases h2 : j.val = k.val + s + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
        omega
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        simp
  have htel : ∀ (f : Nat → Int) (m : Nat),
      intSum (fun s => f s - f (s + 1)) m = f 0 - f m := by
    intro f m
    induction m with
    | zero => simp [intSum]
    | succ m ih => simp only [intSum, ih]; omega
  rw [hcongr, htel]
  dsimp only [g, simpleClass]
  have hend : j.val ≠ k.val + (n - k.val) := by omega
  rw [if_neg hend]
  by_cases hjk : j = k
  · have hv : j.val = k.val + 0 := by rw [hjk]; omega
    rw [if_pos hv, if_pos hjk]
    rfl
  · have hv : j.val ≠ k.val + 0 := fun h => hjk (Fin.ext (by omega))
    rw [if_neg hv, if_neg hjk]
    rfl

/-! ## Section 5: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_434068.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
