import OMAStatements.S_mo_95082

/-!
# Proof of `OMA.S_mo_95082.main`

We prove all six parts of `OMA.S_mo_95082.main` from first principles:
1. Any involution `conj : Fin N → Fin N` preserves `countFin`, proved by induction on `N`
   splitting on whether the last element is fixed or swapped with some `k < n`. Applying
   this to `i ↦ decide (i.val < (conj i).val)` yields the Frobenius-Schur pairing identity
   `realTypeCount + quatTypeCount + 2 * complexPairCount = N`.
2. Direct evaluation of `borelRealFactorRank` and `borelComplexFactorRank` modulo `4` gives
   the exact 4-periodic formula for `kTheoryRankGroupRing` and the sum identity `N`.
3. Specializing to `N = 1`, `conj = id`, `isReal = fun _ => true` recovers Borel's theorem
   for `ℤ` (`rank K_{4k+3}(ℤ) = 0`).
4. Any real self-dual character witnesses `1 ≤ realTypeCount`, forcing `complexPairCount < N`.
5. `countFin N p = 0 ↔ ∀ i, p i = false` yields the vanishing criterion for `K_{4k+3}`.
6. The 3-element involution swapping `1` and `2` while fixing `0` (`G = C_3`) realizes
   `rank K_{4k+1} = 2` and `rank K_{4k+3} = 1`.
-/

namespace OMA.S_mo_95082.Proof

open OMA.S_mo_95082

private lemma countFin_congr : ∀ {n : Nat} {p q : Fin n → Bool},
    (∀ i, p i = q i) → countFin n p = countFin n q
  | 0, _, _, _ => rfl
  | n + 1, p, q, h => by
    simp only [countFin]
    rw [h ⟨n, Nat.lt_succ_self n⟩,
      countFin_congr (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private lemma countFin_true : ∀ n : Nat, countFin n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by
    simp only [countFin, ↓reduceIte]
    rw [countFin_true n]
    omega

private lemma countFin_add_disjoint : ∀ {n : Nat} (p q : Fin n → Bool),
    (∀ i, p i = true → q i = false) →
    countFin n p + countFin n q = countFin n (fun i => p i || q i)
  | 0, _, _, _ => rfl
  | n + 1, p, q, h => by
    simp only [countFin]
    have ih := countFin_add_disjoint
      (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i : Fin n => q ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hp : p ⟨n, Nat.lt_succ_self n⟩ = true
    · have hq : q ⟨n, Nat.lt_succ_self n⟩ = false := h ⟨n, Nat.lt_succ_self n⟩ hp
      simp only [hp, hq, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hpf : p ⟨n, Nat.lt_succ_self n⟩ = false := by
        cases hb : p ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · exact False.elim (hp hb)
      simp only [hpf, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      omega

private lemma countFin_pos_of_true : ∀ {n : Nat} {p : Fin n → Bool} (i : Fin n),
    p i = true → 1 ≤ countFin n p
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, p, i, hi => by
    simp only [countFin]
    by_cases hlast : i.val = n
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      rw [heq] at hi
      rw [hi]
      simp only [↓reduceIte]
      omega
    · have hlt : i.val < n := by omega
      have ih := countFin_pos_of_true (p := fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        ⟨i.val, hlt⟩ hi
      omega

private lemma countFin_eq_zero_iff : ∀ {n : Nat} (p : Fin n → Bool),
    countFin n p = 0 ↔ ∀ i : Fin n, p i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    simp only [countFin]
    have ih := countFin_eq_zero_iff (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    constructor
    · intro h0 i
      have h1 : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) = 0 := by omega
      have h2 : countFin n (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 := by omega
      by_cases hlast : i.val = n
      · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
        rw [heq]
        cases hp : p ⟨n, Nat.lt_succ_self n⟩
        · rfl
        · rw [hp] at h1
          simp only [↓reduceIte] at h1
          omega
      · have hlt : i.val < n := by omega
        exact ih.mp h2 ⟨i.val, hlt⟩
    · intro hall
      have hlast : p ⟨n, Nat.lt_succ_self n⟩ = false := hall ⟨n, Nat.lt_succ_self n⟩
      have hrest : countFin n (fun j : Fin n => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = 0 :=
        ih.mpr (fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      rw [hlast, hrest]
      rfl

private lemma countFin_clear : ∀ {n : Nat} (p : Fin n → Bool) (k : Fin n),
    countFin n p = (if p k = true then 1 else 0) +
      countFin n (fun i => if i = k then false else p i)
  | 0, _, k => Fin.elim0 k
  | n + 1, p, k => by
    simp only [countFin]
    by_cases hlast : k.val = n
    · have hk : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
      subst hk
      simp only [↓reduceIte, Bool.false_eq_true]
      have hrest : countFin n (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩
          then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin n (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h
          have hv : i.val = n := congrArg Fin.val h
          omega
        simp only [hne, ↓reduceIte]
      rw [hrest]
      omega
    · have hlt : k.val < n := by omega
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have hv : n = k.val := congrArg Fin.val h
        omega
      simp only [hne_last, ↓reduceIte]
      have ih := countFin_clear
        (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨k.val, hlt⟩
      have hk_eq : (⟨(⟨k.val, hlt⟩ : Fin n).val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k :=
        Fin.ext rfl
      rw [hk_eq] at ih
      have hrest : countFin n (fun i : Fin n =>
          if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k
          then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          countFin n (fun i : Fin n =>
          if i = ⟨k.val, hlt⟩ then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        apply countFin_congr
        intro i
        by_cases hik : i = ⟨k.val, hlt⟩
        · subst hik
          have heq : (⟨k.val, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = k := Fin.ext rfl
          simp only [heq, ↓reduceIte]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ k := by
            intro h
            have hv : i.val = k.val := congrArg Fin.val h
            exact hik (Fin.ext hv)
          simp only [hik, hne, ↓reduceIte]
      rw [hrest]
      omega

private lemma countFin_comp_involution : ∀ {N : Nat} (f : Fin N → Fin N),
    (∀ i, f (f i) = i) → ∀ p : Fin N → Bool,
    countFin N (fun i => p (f i)) = countFin N p
  | 0, _, _, _ => rfl
  | n + 1, f, hinv, p => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hfix : f last = last
    · have hlt : ∀ i : Fin n, (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hne : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg f heq
          rw [hinv, hfix] at h1
          have hv : i.val = n := congrArg Fin.val h1
          omega
        have hle : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≤ n :=
          Nat.le_of_lt_succ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hvn : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := by
          intro hv
          exact hne (Fin.ext hv)
        omega
      let g : Fin n → Fin n := fun i => ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt i⟩
      have hg_inv : ∀ i : Fin n, g (g i) = i := by
        intro i
        apply Fin.ext
        show (f ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, Nat.lt_succ_of_lt (hlt i)⟩).val = i.val
        have hfi : (⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, Nat.lt_succ_of_lt (hlt i)⟩ :
            Fin (n + 1)) = f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext rfl
        rw [hfi, hinv]
      simp only [countFin]
      change (if p (f last) = true then 1 else 0) +
        countFin n (fun i : Fin n => p (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        (if p last = true then 1 else 0) +
        countFin n (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      rw [hfix]
      have ih := countFin_comp_involution g hg_inv
        (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hcongr : countFin n (fun i : Fin n => p (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
          countFin n (fun i : Fin n => p ⟨(g i).val, Nat.lt_succ_of_lt (g i).isLt⟩) := by
        apply countFin_congr
        intro i
        have hfi : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
            ⟨(g i).val, Nat.lt_succ_of_lt (g i).isLt⟩ := Fin.ext rfl
        rw [hfi]
      rw [hcongr, ih]
    · have hk_lt : (f last).val < n := by
        have hle : (f last).val ≤ n := Nat.le_of_lt_succ (f last).isLt
        have hvn : (f last).val ≠ n := fun hv => hfix (Fin.ext hv)
        omega
      let k : Fin n := ⟨(f last).val, hk_lt⟩
      let k' : Fin (n + 1) := f last
      have hfk' : f k' = last := hinv last
      have hlt_other : ∀ i : Fin n, i ≠ k → (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i hik
        have hne_last : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ last := by
          intro heq
          have h1 := congrArg f heq
          rw [hinv] at h1
          have hv : i.val = (f last).val := congrArg (Fin.val (n := n + 1)) h1
          exact hik (Fin.ext hv)
        have hle : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≤ n :=
          Nat.le_of_lt_succ (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hvn : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun hv => hne_last (Fin.ext hv)
        omega
      let g : Fin n → Fin n := fun i =>
        if hik : i = k then k else ⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_other i hik⟩
      have hg_inv : ∀ i : Fin n, g (g i) = i := by
        intro i
        by_cases hik : i = k
        · subst hik
          simp only [g, ↓reduceDIte]
        · have hgi_ne : g i ≠ k := by
            intro heq
            have h1 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = k.val := by
              have hval := congrArg Fin.val heq
              simpa [g, hik] using hval
            have h2 : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last := Fin.ext h1
            have h3 := congrArg f h2
            rw [hinv, hinv] at h3
            have hv : i.val = n := congrArg Fin.val h3
            omega
          apply Fin.ext
          simp only [g, hik, ↓reduceDIte]
          have hgi_ne' : (⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_other i hik⟩ : Fin n) ≠ k := by
            simpa [g, hik] using hgi_ne
          simp only [hgi_ne', ↓reduceDIte]
          have hfi : (⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val,
              Nat.lt_succ_of_lt (hlt_other i hik)⟩ : Fin (n + 1)) =
              f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := Fin.ext rfl
          rw [hfi, hinv]
      let p0 : Fin n → Bool := fun i =>
        if i = k then false else p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have ih := countFin_comp_involution g hg_inv p0
      have hL : countFin (n + 1) (fun i => p (f i)) =
          (if p k' = true then 1 else 0) +
          ((if p last = true then 1 else 0) + countFin n (fun i => p0 (g i))) := by
        simp only [countFin]
        change (if p k' = true then 1 else 0) +
          countFin n (fun i : Fin n => p (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) = _
        have hclr := countFin_clear
          (fun i : Fin n => p (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) k
        have hfk_eq : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k' := Fin.ext rfl
        rw [hclr, hfk_eq, hfk']
        congr 1
        congr 1
        apply countFin_congr
        intro i
        by_cases hik : i = k
        · subst hik
          simp only [p0, g, ↓reduceIte, ↓reduceDIte]
        · have hgi_ne : g i ≠ k := by
            intro heq
            have h1 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val = k.val := by
              have hval := congrArg Fin.val heq
              simpa [g, hik] using hval
            have h2 : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last := Fin.ext h1
            have h3 := congrArg f h2
            rw [hinv, hinv] at h3
            have hv : i.val = n := congrArg Fin.val h3
            omega
          have hgi_ne' : (⟨(f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt_other i hik⟩ : Fin n) ≠ k := by
            simpa [g, hik] using hgi_ne
          simp only [p0, hik, g, ↓reduceIte, ↓reduceDIte, hgi_ne']
      have hR : countFin (n + 1) p =
          (if p last = true then 1 else 0) +
          ((if p k' = true then 1 else 0) + countFin n p0) := by
        simp only [countFin]
        change (if p last = true then 1 else 0) +
          countFin n (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = _
        have hclr := countFin_clear (fun i : Fin n => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) k
        have hk_eq : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (n + 1)) = k' := Fin.ext rfl
        rw [hclr, hk_eq]
      rw [hL, hR, ih]
      omega

private lemma part1_pairing_identity {N : Nat} (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (hinv : ∀ i : Fin N, conj (conj i) = i) :
    realTypeCount N conj isReal + quatTypeCount N conj isReal +
      2 * complexPairCount N conj = N := by
  let pR : Fin N → Bool := fun i => decide (conj i = i) && isReal i
  let pQ : Fin N → Bool := fun i => decide (conj i = i) && !(isReal i)
  let pLt : Fin N → Bool := fun i => decide (i.val < (conj i).val)
  let pGt : Fin N → Bool := fun i => decide ((conj i).val < i.val)
  have hGt_eq : countFin N pGt = countFin N pLt := by
    have h1 : countFin N (fun i => pLt (conj i)) = countFin N pLt :=
      countFin_comp_involution conj hinv pLt
    have h2 : countFin N pGt = countFin N (fun i => pLt (conj i)) := by
      apply countFin_congr
      intro i
      simp only [pGt, pLt, hinv i]
    rw [h2, h1]
  have hRQ : countFin N pR + countFin N pQ = countFin N (fun i => decide (conj i = i)) := by
    rw [countFin_add_disjoint pR pQ]
    · apply countFin_congr
      intro i
      simp only [pR, pQ]
      cases h1 : decide (conj i = i) <;> cases h2 : isReal i <;> rfl
    · intro i hi
      simp only [pR, pQ] at hi ⊢
      cases h1 : decide (conj i = i) <;> cases h2 : isReal i <;> simp_all
  have hLtGt : countFin N pLt + countFin N pGt = countFin N (fun i => decide (conj i ≠ i)) := by
    rw [countFin_add_disjoint pLt pGt]
    · apply countFin_congr
      intro i
      by_cases heq : conj i = i
      · have hne : ¬ (conj i ≠ i) := fun h => h heq
        have hlt1 : ¬ (i.val < (conj i).val) := by rw [heq]; omega
        have hlt2 : ¬ ((conj i).val < i.val) := by rw [heq]; omega
        simp only [pLt, pGt, decide_eq_false hlt1, decide_eq_false hlt2, decide_eq_false hne,
          Bool.false_or]
      · have hvne : i.val ≠ (conj i).val := fun hv => heq (Fin.ext hv).symm
        by_cases hlt : i.val < (conj i).val
        · simp only [pLt, pGt, decide_eq_true hlt, decide_eq_true heq, Bool.true_or]
        · have hgt : (conj i).val < i.val := by omega
          simp only [pLt, pGt, decide_eq_false hlt, decide_eq_true hgt, decide_eq_true heq,
            Bool.false_or]
    · intro i hi
      simp only [pLt, pGt, decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢
      omega
  have hAll : countFin N (fun i => decide (conj i = i)) +
      countFin N (fun i => decide (conj i ≠ i)) = N := by
    rw [countFin_add_disjoint]
    · have htrue : countFin N (fun i => decide (conj i = i) || decide (conj i ≠ i)) =
          countFin N (fun _ => true) := by
        apply countFin_congr
        intro i
        by_cases heq : conj i = i
        · simp only [decide_eq_true heq, Bool.true_or]
        · simp only [decide_eq_false heq, decide_eq_true heq, Bool.false_or]
      rw [htrue, countFin_true]
    · intro i hi
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi ⊢
      exact fun h => h hi
  change countFin N pR + countFin N pQ + 2 * countFin N pLt = N
  omega

private lemma part2_periodic_and_sum {N : Nat} (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (hinv : ∀ i : Fin N, conj (conj i) = i) :
    (∀ n : Nat, 2 ≤ n →
      (n % 4 = 0 → kTheoryRankGroupRing N conj isReal n = 0) ∧
      (n % 4 = 1 →
        kTheoryRankGroupRing N conj isReal n =
          realTypeCount N conj isReal + quatTypeCount N conj isReal +
            complexPairCount N conj) ∧
      (n % 4 = 2 → kTheoryRankGroupRing N conj isReal n = 0) ∧
      (n % 4 = 3 → kTheoryRankGroupRing N conj isReal n = complexPairCount N conj)) ∧
    (∀ k : Nat, 1 ≤ k →
      kTheoryRankGroupRing N conj isReal (4 * k + 1) +
        kTheoryRankGroupRing N conj isReal (4 * k + 3) = N) := by
  have hpair := part1_pairing_identity conj isReal hinv
  have hper : ∀ n : Nat, 2 ≤ n →
      (n % 4 = 0 → kTheoryRankGroupRing N conj isReal n = 0) ∧
      (n % 4 = 1 →
        kTheoryRankGroupRing N conj isReal n =
          realTypeCount N conj isReal + quatTypeCount N conj isReal +
            complexPairCount N conj) ∧
      (n % 4 = 2 → kTheoryRankGroupRing N conj isReal n = 0) ∧
      (n % 4 = 3 → kTheoryRankGroupRing N conj isReal n = complexPairCount N conj) := by
    intro n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0
      simp only [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h0]
      simp
    · intro h1
      simp only [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h1]
      simp
    · intro h2
      simp only [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, h2]
      simp
    · intro h3
      simp only [kTheoryRankGroupRing, borelRealFactorRank, borelComplexFactorRank, hn, h3]
      simp
  refine ⟨hper, ?_⟩
  intro k hk
  have h1 := (hper (4 * k + 1) (by omega)).2.1 (by omega)
  have h3 := (hper (4 * k + 3) (by omega)).2.2.2 (by omega)
  omega

private lemma part3_borel_trivial_group (n : Nat) (hn : 2 ≤ n) :
    kTheoryRankGroupRing 1 id (fun _ => true) n = (if n % 4 = 1 then 1 else 0) := by
  have hr : realTypeCount 1 id (fun _ => true) = 1 := rfl
  have hq : quatTypeCount 1 id (fun _ => true) = 0 := rfl
  have hc : complexPairCount 1 id = 0 := rfl
  simp only [kTheoryRankGroupRing, hr, hq, hc, borelRealFactorRank, hn, true_and]
  omega

private lemma part4_strict_impossibility {N : Nat} (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (k : Nat) (hinv : ∀ i : Fin N, conj (conj i) = i)
    (htriv : ∃ i₀ : Fin N, conj i₀ = i₀ ∧ isReal i₀ = true) :
    kTheoryRankGroupRing N conj isReal (4 * k + 3) < N := by
  have hpair := part1_pairing_identity conj isReal hinv
  have h3 := (part2_periodic_and_sum conj isReal hinv).1 (4 * k + 3) (by omega) |>.2.2.2 (by omega)
  rcases htriv with ⟨i₀, hfix, hreal⟩
  have hpos : 1 ≤ realTypeCount N conj isReal := by
    apply countFin_pos_of_true i₀
    simp only [decide_eq_true hfix, hreal, Bool.and_self]
  omega

private lemma part5_vanishing_iff {N : Nat} (conj : Fin N → Fin N) (isReal : Fin N → Bool)
    (k : Nat) (hinv : ∀ i : Fin N, conj (conj i) = i) :
    kTheoryRankGroupRing N conj isReal (4 * k + 3) = 0 ↔ ∀ i : Fin N, conj i = i := by
  have h3 := (part2_periodic_and_sum conj isReal hinv).1 (4 * k + 3) (by omega) |>.2.2.2 (by omega)
  rw [h3, complexPairCount, countFin_eq_zero_iff]
  constructor
  · intro hall i
    by_cases heq : conj i = i
    · exact heq
    · have hvne : i.val ≠ (conj i).val := fun hv => heq (Fin.ext hv).symm
      by_cases hlt : i.val < (conj i).val
      · have h0 := hall i
        simp only [decide_eq_true hlt] at h0
        cases h0
      · have hgt : (conj i).val < i.val := by omega
        have h0 := hall (conj i)
        rw [hinv i] at h0
        simp only [decide_eq_true hgt] at h0
        cases h0
  · intro hfix i
    rw [hfix i]
    simp only [decide_eq_false_iff_not]
    omega

private lemma part6_c3_example :
    ∃ (conj : Fin 3 → Fin 3) (isReal : Fin 3 → Bool),
      (∀ i : Fin 3, conj (conj i) = i) ∧
      (∃ i₀ : Fin 3, conj i₀ = i₀ ∧ isReal i₀ = true) ∧
      ∀ k : Nat, 1 ≤ k →
        kTheoryRankGroupRing 3 conj isReal (4 * k + 1) = 2 ∧
        kTheoryRankGroupRing 3 conj isReal (4 * k + 3) = 1 := by
  let conj : Fin 3 → Fin 3
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
  let isReal : Fin 3 → Bool
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => false
  have hinv : ∀ i : Fin 3, conj (conj i) = i := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  refine ⟨conj, isReal, hinv, ⟨⟨0, by decide⟩, rfl, rfl⟩, ?_⟩
  intro k hk
  have hr : realTypeCount 3 conj isReal = 1 := rfl
  have hq : quatTypeCount 3 conj isReal = 0 := rfl
  have hc : complexPairCount 3 conj = 1 := rfl
  have hper := (part2_periodic_and_sum conj isReal hinv).1
  have h1 := (hper (4 * k + 1) (by omega)).2.1 (by omega)
  have h3 := (hper (4 * k + 3) (by omega)).2.2.2 (by omega)
  rw [hr, hq, hc] at h1
  rw [hc] at h3
  exact ⟨h1, h3⟩

end OMA.S_mo_95082.Proof

theorem OMA.solution : type_of% @OMA.S_mo_95082.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N conj isReal hinv
    exact OMA.S_mo_95082.Proof.part1_pairing_identity conj isReal hinv
  · intro N conj isReal hinv
    exact OMA.S_mo_95082.Proof.part2_periodic_and_sum conj isReal hinv
  · intro n hn
    exact OMA.S_mo_95082.Proof.part3_borel_trivial_group n hn
  · intro N conj isReal k hinv htriv
    exact OMA.S_mo_95082.Proof.part4_strict_impossibility conj isReal k hinv htriv
  · intro N conj isReal k hinv
    exact OMA.S_mo_95082.Proof.part5_vanishing_iff conj isReal k hinv
  · exact OMA.S_mo_95082.Proof.part6_c3_example
