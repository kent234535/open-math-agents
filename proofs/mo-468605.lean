import OMAStatements.S_mo_468605

namespace OMA.S_mo_468605.Proof

open OMA.S_mo_468605

private lemma altSign_invol {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign p (altSign p x) = x := by
  unfold altSign
  split_ifs <;> simp

private lemma altSign_succ {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign (p + 1) x = -altSign p x := by
  unfold altSign
  by_cases h : p % 2 = 0
  · have h1 : (p + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (p + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma altSign_zero {G : Type} [AddCommGroup G] (x : G) :
    altSign 0 x = x := by
  unfold altSign
  simp

private lemma altSign_map {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (p : ℕ) (x : G) :
    altSign p (f x) = f (altSign p x) := by
  unfold altSign
  split_ifs
  · rfl
  · exact (map_neg f x).symm

private lemma altSign_neg {G : Type} [AddCommGroup G] (p : ℕ) (x : G) :
    altSign p (-x) = -altSign p x := by
  unfold altSign
  split_ifs <;> simp

private lemma altSign_sub {G : Type} [AddCommGroup G] (p : ℕ) (x y : G) :
    altSign p (x - y) = altSign p x - altSign p y := by
  unfold altSign
  split_ifs
  · rfl
  · rw [neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]

private lemma tot_acyclic
    (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q)
    (dv : ∀ p q, A p (q + 1) →+ A p q)
    (c : ℕ)
    (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hvert : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) :
    IsAcyclicAt (Tot A) (dTot A dh dv) n := by
  intro x hx
  suffices hstep : ∀ k : ℕ, k ≤ n + 1 →
      ∃ y : Tot A (n + 1), ∀ pq : { pq : ℕ × ℕ // pq.1 + pq.2 = n },
        n + 1 - k ≤ pq.1.1 → dTot A dh dv n y pq = x pq by
    obtain ⟨y, hy⟩ := hstep (n + 1) (le_refl _)
    refine ⟨y, ?_⟩
    funext pq
    exact hy pq (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, ?_⟩
    intro pq hp
    have := pq.2
    omega
  | succ k ih =>
    intro hk
    obtain ⟨y, hy⟩ := ih (by omega)
    let p0 : ℕ := n - k
    let q0 : ℕ := k
    have hpq0 : p0 + q0 = n := by omega
    let z : A p0 q0 :=
      altSign p0 (x ⟨(p0, q0), hpq0⟩ - dh p0 q0 (y ⟨(p0 + 1, q0), by omega⟩))
    have hz_cyc : IsCycleAt (A p0) (dv p0) q0 z := by
      have hgen : ∀ (q1 : ℕ) (hq1 : q1 = k) (hsum : p0 + q1 = n),
          IsCycleAt (A p0) (dv p0) q1
            (altSign p0 (x ⟨(p0, q1), hsum⟩ - dh p0 q1 (y ⟨(p0 + 1, q1), by omega⟩))) := by
        intro q1 hq1 hsum
        cases q1 with
        | zero => trivial
        | succ q' =>
          have htot_eq :
              dh p0 q' (x ⟨(p0 + 1, q'), by omega⟩) +
              altSign p0 (dv p0 q' (x ⟨(p0, q' + 1), by omega⟩)) = 0 := by
            have hgen_n : ∀ (n' : ℕ) (x' : Tot A n') (hx' : IsCycleAt (Tot A) (dTot A dh dv) n' x')
                (hn' : p0 + (q' + 1) = n'),
                dh p0 q' (x' ⟨(p0 + 1, q'), by omega⟩) +
                altSign p0 (dv p0 q' (x' ⟨(p0, q' + 1), by omega⟩)) = 0 := by
              intro n' x' hx' hn'
              cases n' with
              | zero => omega
              | succ m =>
                have h1 := congrFun hx' ⟨(p0, q'), by omega⟩
                change dh p0 q' (x' ⟨(p0 + 1, q'), by omega⟩) +
                  altSign p0 (dv p0 q' (x' ⟨(p0, q' + 1), by omega⟩)) = 0 at h1
                exact h1
            exact hgen_n n x hx hsum
          have hih_eq :
              dh (p0 + 1) q' (y ⟨(p0 + 2, q'), by omega⟩) +
              altSign (p0 + 1) (dv (p0 + 1) q' (y ⟨(p0 + 1, q' + 1), by omega⟩)) =
              x ⟨(p0 + 1, q'), by omega⟩ :=
            hy ⟨(p0 + 1, q'), by omega⟩ (by dsimp; omega)
          have hdh_ih :
              altSign (p0 + 1) (dh p0 q' (dv (p0 + 1) q' (y ⟨(p0 + 1, q' + 1), by omega⟩))) =
              dh p0 q' (x ⟨(p0 + 1, q'), by omega⟩) := by
            have h3 := congrArg (dh p0 q') hih_eq
            rw [map_add, hdh, zero_add, ← altSign_map] at h3
            exact h3
          have hdv_x :
              altSign p0 (dv p0 q' (x ⟨(p0, q' + 1), by omega⟩)) =
              -dh p0 q' (x ⟨(p0 + 1, q'), by omega⟩) :=
            eq_neg_of_add_eq_zero_right htot_eq
          have hdv_y :
              altSign p0 (dv p0 q' (dh p0 (q' + 1) (y ⟨(p0 + 1, q' + 1), by omega⟩))) =
              -dh p0 q' (x ⟨(p0 + 1, q'), by omega⟩) := by
            rw [← hcomm, ← neg_inj, ← altSign_succ, neg_neg]
            exact hdh_ih
          dsimp only [IsCycleAt]
          rw [← altSign_map, map_sub, altSign_sub, hdv_x, hdv_y, sub_self]
      exact hgen q0 rfl hpq0
    obtain ⟨w, hw⟩ := hvert p0 q0 (by omega) z hz_cyc
    let y' : Tot A (n + 1) := fun pq =>
      if h : pq.1 = (p0, q0 + 1) then
        cast (by rw [h]) w
      else
        y pq
    refine ⟨y', ?_⟩
    intro pq hp
    have hsum : pq.1.1 + pq.1.2 = n := pq.2
    by_cases hgt : n + 1 - k ≤ pq.1.1
    · have hne1 : (pq.1.1 + 1, pq.1.2) ≠ (p0, q0 + 1) := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      have hne2 : (pq.1.1, pq.1.2 + 1) ≠ (p0, q0 + 1) := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      change dh pq.1.1 pq.1.2 (y' ⟨(pq.1.1 + 1, pq.1.2), by omega⟩) +
          altSign pq.1.1 (dv pq.1.1 pq.1.2 (y' ⟨(pq.1.1, pq.1.2 + 1), by omega⟩)) = x pq
      dsimp only [y']
      rw [dif_neg hne1, dif_neg hne2]
      exact hy pq hgt
    · have hp_eq : pq.1.1 = p0 := by omega
      have hq_eq : pq.1.2 = q0 := by omega
      have hpq_eq : pq = ⟨(p0, q0), hpq0⟩ := by
        apply Subtype.ext
        exact Prod.ext hp_eq hq_eq
      rw [hpq_eq]
      change dh p0 q0 (y' ⟨(p0 + 1, q0), by omega⟩) +
          altSign p0 (dv p0 q0 (y' ⟨(p0, q0 + 1), by omega⟩)) = x ⟨(p0, q0), hpq0⟩
      have hne1 : (p0 + 1, q0) ≠ (p0, q0 + 1) := by
        intro h; have := congrArg Prod.fst h; dsimp at this; omega
      dsimp only [y']
      rw [dif_neg hne1, dif_pos rfl]
      change dh p0 q0 (y ⟨(p0 + 1, q0), by omega⟩) + altSign p0 (dv p0 q0 w) =
        x ⟨(p0, q0), hpq0⟩
      rw [hw]
      dsimp only [z]
      rw [altSign_invol, add_sub_cancel]

private lemma target_acyclic
    (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q)
    (dv : ∀ p q, A p (q + 1) →+ A p q)
    (B : ℕ → Type) [∀ q, AddCommGroup (B q)]
    (dB : ∀ q, B (q + 1) →+ B q)
    (ε : ∀ q, A 0 q →+ B q)
    (c : ℕ)
    (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hεv : ∀ q (x : A 0 (q + 1)), ε q (dv 0 q x) = dB q (ε (q + 1) x))
    (hrow : IsAugmentedRowExact A dh B ε)
    (hvert : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) :
    IsAcyclicAt B dB n := by
  intro b hb
  -- Step 1: Lift b to a total n-cycle x : Tot A n with ε n (x (0, n)) = b
  have hlift : ∃ x : Tot A n,
      ε n (x ⟨(0, n), by omega⟩) = b ∧
      IsCycleAt (Tot A) (dTot A dh dv) n x := by
    revert b hb hn
    cases n with
    | zero =>
      intro _ b _
      obtain ⟨a0, ha0⟩ := hrow.1 0 b
      let x : Tot A 0 := fun pq =>
        cast (by
          have hp0 : pq.1.1 = 0 := by have := pq.2; omega
          have hq0 : pq.1.2 = 0 := by have := pq.2; omega
          rw [hp0, hq0]) a0
      refine ⟨x, ?_, trivial⟩
      exact ha0
    | succ m =>
      intro hn b hb
      suffices hstep : ∀ k : ℕ, k ≤ m + 1 →
          ∃ x : Tot A (m + 1),
            ε (m + 1) (x ⟨(0, m + 1), by omega⟩) = b ∧
            ∀ pq : { pq : ℕ × ℕ // pq.1 + pq.2 = m },
              pq.1.1 < k → dTot A dh dv m x pq = 0 by
        obtain ⟨x, hxε, hxd⟩ := hstep (m + 1) (le_refl _)
        refine ⟨x, hxε, ?_⟩
        funext pq
        exact hxd pq (by have := pq.2; omega)
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨a0, ha0⟩ := hrow.1 (m + 1) b
        let x : Tot A (m + 1) := fun pq =>
          if h : pq.1 = (0, m + 1) then cast (by rw [h]) a0 else 0
        refine ⟨x, ?_, ?_⟩
        · dsimp only [x]
          rw [dif_pos rfl]
          exact ha0
        · intro pq hp; omega
      | succ k ih =>
        intro hk
        obtain ⟨x, hxε, hxd⟩ := ih (by omega)
        let p0 : ℕ := k
        let q0 : ℕ := m - k
        have hpq0 : p0 + q0 = m := by omega
        let t : A p0 q0 := -altSign p0 (dv p0 q0 (x ⟨(p0, q0 + 1), by omega⟩))
        have hw_ex : ∃ w : A (p0 + 1) q0, dh p0 q0 w = t := by
          have hgen : ∀ (p1 q1 : ℕ) (hp1 : p1 = k) (hsum : p1 + q1 = m),
              ∃ w : A (p1 + 1) q1,
                dh p1 q1 w = -altSign p1 (dv p1 q1 (x ⟨(p1, q1 + 1), by omega⟩)) := by
            intro p1 q1 hp1 hsum
            cases p1 with
            | zero =>
              have hq1 : q1 = m := by omega
              subst hq1
              have hker : ε q1 (-altSign 0 (dv 0 q1 (x ⟨(0, q1 + 1), by omega⟩))) = 0 := by
                rw [altSign_zero, map_neg, hεv, hxε, hb, neg_zero]
              exact hrow.2.2.1 q1 _ hker
            | succ p' =>
              have hker : dh p' q1
                  (-altSign (p' + 1) (dv (p' + 1) q1 (x ⟨(p' + 1, q1 + 1), by omega⟩))) = 0 := by
                rw [map_neg, ← altSign_map, hcomm]
                have hprev :
                    dh p' (q1 + 1) (x ⟨(p' + 1, q1 + 1), by omega⟩) +
                    altSign p' (dv p' (q1 + 1) (x ⟨(p', q1 + 2), by omega⟩)) = 0 :=
                  hxd ⟨(p', q1 + 1), by omega⟩ (by dsimp; omega)
                have hdh_eq :
                    dh p' (q1 + 1) (x ⟨(p' + 1, q1 + 1), by omega⟩) =
                    -altSign p' (dv p' (q1 + 1) (x ⟨(p', q1 + 2), by omega⟩)) :=
                  eq_neg_of_add_eq_zero_left hprev
                rw [hdh_eq, map_neg, ← altSign_map, hdv]
                unfold altSign
                split_ifs <;> simp
              exact hrow.2.2.2 p' q1 _ hker
          exact hgen p0 q0 rfl hpq0
        obtain ⟨w, hw⟩ := hw_ex
        let x' : Tot A (m + 1) := fun pq =>
          if h : pq.1 = (p0 + 1, q0) then cast (by rw [h]) w else x pq
        refine ⟨x', ?_, ?_⟩
        · have hne0 : (0, m + 1) ≠ (p0 + 1, q0) := by
            intro h; have := congrArg Prod.fst h; dsimp at this; omega
          dsimp only [x']
          rw [dif_neg hne0]
          exact hxε
        · intro pq hp
          have hsum : pq.1.1 + pq.1.2 = m := pq.2
          by_cases hlt : pq.1.1 < k
          · have hne1 : (pq.1.1 + 1, pq.1.2) ≠ (p0 + 1, q0) := by
              intro h; have := congrArg Prod.fst h; dsimp at this; omega
            have hne2 : (pq.1.1, pq.1.2 + 1) ≠ (p0 + 1, q0) := by
              intro h; have := congrArg Prod.fst h; dsimp at this; omega
            change dh pq.1.1 pq.1.2 (x' ⟨(pq.1.1 + 1, pq.1.2), by omega⟩) +
              altSign pq.1.1 (dv pq.1.1 pq.1.2 (x' ⟨(pq.1.1, pq.1.2 + 1), by omega⟩)) = 0
            dsimp only [x']
            rw [dif_neg hne1, dif_neg hne2]
            exact hxd pq hlt
          · have hp_eq : pq.1.1 = p0 := by omega
            have hq_eq : pq.1.2 = q0 := by omega
            have hpq_eq : pq = ⟨(p0, q0), hpq0⟩ := Subtype.ext (Prod.ext hp_eq hq_eq)
            rw [hpq_eq]
            change dh p0 q0 (x' ⟨(p0 + 1, q0), by omega⟩) +
              altSign p0 (dv p0 q0 (x' ⟨(p0, q0 + 1), by omega⟩)) = 0
            have hne2 : (p0, q0 + 1) ≠ (p0 + 1, q0) := by
              intro h; have := congrArg Prod.fst h; dsimp at this; omega
            dsimp only [x']
            rw [dif_pos rfl, dif_neg hne2]
            change dh p0 q0 w + altSign p0 (dv p0 q0 (x ⟨(p0, q0 + 1), by omega⟩)) = 0
            rw [hw]
            dsimp only [t]
            rw [neg_add_cancel]
  -- Step 2: Apply total acyclicity and project via ε
  obtain ⟨x, hxε, hxd⟩ := hlift
  obtain ⟨y, hy⟩ := tot_acyclic A dh dv c hdh hcomm hvert n hn x hxd
  refine ⟨ε (n + 1) (y ⟨(0, n + 1), by omega⟩), ?_⟩
  have h0 := congrFun hy ⟨(0, n), by omega⟩
  change dh 0 n (y ⟨(1, n), by omega⟩) +
    altSign 0 (dv 0 n (y ⟨(0, n + 1), by omega⟩)) = x ⟨(0, n), by omega⟩ at h0
  rw [altSign_zero] at h0
  have h1 := congrArg (ε n) h0
  rw [map_add, hrow.2.1, zero_add, hεv, hxε] at h1
  exact h1

private lemma subquot_step
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n)
    (L K : ∀ n, AddSubgroup (C n))
    (L' K' : ∀ n, AddSubgroup (C' n))
    (hd : IsChainComplex C d) (hd' : IsChainComplex C' d')
    (hf : IsChainMap C d C' d' f)
    (hKL : ∀ n, K n ≤ L n) (hKL' : ∀ n, K' n ≤ L' n)
    (hfL : ∀ n (x : C n), x ∈ L n → f n x ∈ L' n)
    (hfK : ∀ n (x : C n), x ∈ K n → f n x ∈ K' n)
    (hgr : ∀ n, IsSubquotHIsoAt C d L K C' d' L' K' f n)
    (hq : ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) L C' d' (fun _ => ⊤) L' f n) :
    ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) K C' d' (fun _ => ⊤) K' f n := by
  intro n
  constructor
  · -- Injectivity on H_n(C / K) → H_n(C' / K')
    intro x _ hxK ⟨y', _, hy'K⟩
    have hxL : IsRelCycleAt C d L n x := by
      cases n with
      | zero => trivial
      | succ m => exact hKL m hxK
    have hy'L : f n x - d' n y' ∈ L' n := hKL' n hy'K
    obtain ⟨y1, _, hy1L⟩ := (hq n).1 x trivial hxL ⟨y', trivial, hy'L⟩
    let z : C n := x - d n y1
    have hzL : z ∈ L n := hy1L
    have hzK : IsRelCycleAt C d K n z := by
      cases n with
      | zero => trivial
      | succ m =>
        change d m (x - d (m + 1) y1) ∈ K m
        rw [map_sub, hd, sub_zero]
        exact hxK
    let u' : C' (n + 1) := y' - f (n + 1) y1
    have hu'L : d' n u' ∈ L' n := by
      dsimp only [u']
      rw [map_sub, ← hf]
      have heq : d' n y' - f n (d n y1) = f n z - (f n x - d' n y') := by
        dsimp only [z]
        rw [map_sub, sub_sub_sub_cancel_left]
      rw [heq]
      exact sub_mem (hfL n z hzL) hy'L
    obtain ⟨u, _, huL, v', _, hv'L⟩ := (hq (n + 1)).2 u' trivial hu'L
    let z1 : C n := z - d n u
    have hz1L : z1 ∈ L n := sub_mem hzL huL
    have hz1K : IsRelCycleAt C d K n z1 := by
      cases n with
      | zero => trivial
      | succ m =>
        change d m (z - d (m + 1) u) ∈ K m
        rw [map_sub, hd, sub_zero]
        exact hzK
    let w' : C' (n + 1) := u' - f (n + 1) u - d' (n + 1) v'
    have hw'L : w' ∈ L' (n + 1) := hv'L
    have hw'K : f n z1 - d' n w' ∈ K' n := by
      have heq : f n z1 - d' n w' = f n x - d' n y' := by
        dsimp only [z1, z, w', u']
        rw [map_sub, map_sub, map_sub, map_sub, hd', sub_zero, hf, hf]
        rw [sub_sub_sub_cancel_right, map_sub, sub_sub_sub_cancel_right]
      rw [heq]
      exact hy'K
    obtain ⟨w, _, hwK⟩ := (hgr n).1 z1 hz1L hz1K ⟨w', hw'L, hw'K⟩
    refine ⟨y1 + u + w, trivial, ?_⟩
    have heq : x - d n (y1 + u + w) = z1 - d n w := by
      dsimp only [z1, z]
      rw [map_add, map_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    rw [heq]
    exact hwK
  · -- Surjectivity on H_n(C / K) → H_n(C' / K')
    intro x' _ hx'K
    have hx'L : IsRelCycleAt C' d' L' n x' := by
      cases n with
      | zero => trivial
      | succ m => exact hKL' m hx'K
    obtain ⟨x1, _, hx1L, y1', _, hy1'L⟩ := (hq n).2 x' trivial hx'L
    have hstep1 : ∃ x2 : C n,
        IsRelCycleAt C d K n x2 ∧
        x' - f n x2 - d' n y1' ∈ L' n := by
      cases n with
      | zero =>
        exact ⟨x1, trivial, hy1'L⟩
      | succ m =>
        have hdx1L : d m x1 ∈ L m := hx1L
        have hdx1K : IsRelCycleAt C d K m (d m x1) := by
          cases m with
          | zero => trivial
          | succ m' => dsimp only [IsRelCycleAt]; rw [hd]; exact zero_mem _
        let w' : C' (m + 1) := x' - f (m + 1) x1 - d' (m + 1) y1'
        have hw'L : w' ∈ L' (m + 1) := hy1'L
        have hfw' : f m (d m x1) - d' m (-w') ∈ K' m := by
          have heq : f m (d m x1) - d' m (-w') = d' m x' := by
            dsimp only [w']
            rw [map_neg, sub_neg_eq_add, map_sub, map_sub, hd', sub_zero, hf]
            rw [add_sub_cancel]
          rw [heq]
          exact hx'K
        obtain ⟨u, huL, huK⟩ := (hgr m).1 (d m x1) hdx1L hdx1K ⟨-w', neg_mem hw'L, hfw'⟩
        refine ⟨x1 - u, ?_, ?_⟩
        · change d m (x1 - u) ∈ K m
          rw [map_sub]
          exact huK
        · have heq : x' - f (m + 1) (x1 - u) - d' (m + 1) y1' = w' + f (m + 1) u := by
            dsimp only [w']
            rw [map_sub, sub_sub_eq_add_sub x' (f (m + 1) x1) (f (m + 1) u)]
            rw [add_sub_right_comm x' (f (m + 1) u) (f (m + 1) x1)]
            exact add_sub_right_comm (x' - f (m + 1) x1) (f (m + 1) u) (d' (m + 1) y1')
          rw [heq]
          exact add_mem hw'L (hfL (m + 1) u huL)
    obtain ⟨x2, hx2K, hz'L⟩ := hstep1
    let z' : C' n := x' - f n x2 - d' n y1'
    have hz'K : IsRelCycleAt C' d' K' n z' := by
      cases n with
      | zero => trivial
      | succ m =>
        dsimp only [IsRelCycleAt, z']
        rw [map_sub, map_sub, hd', sub_zero, ← hf]
        exact sub_mem hx'K (hfK m (d m x2) hx2K)
    obtain ⟨x3, _, hx3K, y2', _, hy2'K⟩ := (hgr n).2 z' hz'L hz'K
    refine ⟨x2 + x3, trivial, ?_, y1' + y2', trivial, ?_⟩
    · cases n with
      | zero => trivial
      | succ m =>
        dsimp only [IsRelCycleAt]
        rw [map_add]
        exact add_mem hx2K hx3K
    · have heq : x' - f n (x2 + x3) - d' n (y1' + y2') = z' - f n x3 - d' n y2' := by
        dsimp only [z']
        rw [map_add, map_add, sub_add_eq_sub_sub, sub_add_eq_sub_sub]
        rw [sub_right_comm (x' - f n x2) (f n x3) (d' n y1')]
      rw [heq]
      exact hy2'K

private lemma part3_stabilization
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (γ : ℕ → ∀ n, AddSubgroup (C n))
    (hd : IsChainComplex C d)
    (hcurtis : ∀ r q, 2 ^ q < r → IsSubAcyclicAt C d (γ r) q)
    (q r : ℕ) (hqr : 2 ^ q < r) :
    IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C d (fun _ => ⊤) (γ r)
      (fun _ => AddMonoidHom.id _) q := by
  constructor
  · intro x _ hx0 ⟨y, _, hyγ⟩
    let z : C q := x - d q y
    have hzγ : z ∈ γ r q := hyγ
    have hz0 : IsCycleAt C d q z := by
      cases q with
      | zero => trivial
      | succ m =>
        dsimp only [IsCycleAt, z]
        rw [map_sub, hd, sub_zero]
        exact (AddSubgroup.mem_bot.mp hx0)
    obtain ⟨w, _, hdw⟩ := hcurtis r q hqr z hzγ hz0
    refine ⟨y + w, trivial, ?_⟩
    rw [AddSubgroup.mem_bot, map_add, hdw]
    dsimp only [z]
    rw [add_sub_cancel, sub_self]
  · intro x' _ hx'γ
    cases q with
    | zero =>
      refine ⟨x', trivial, trivial, 0, trivial, ?_⟩
      simp [zero_mem]
    | succ m =>
      have hmr : 2 ^ m < r := by
        have hpow : 2 ^ m < 2 ^ (m + 1) := by
          rw [Nat.pow_succ]
          have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
          omega
        omega
      have hdx'0 : IsCycleAt C d m (d m x') := by
        cases m with
        | zero => trivial
        | succ m' => exact hd m' x'
      obtain ⟨u, huγ, hdu⟩ := hcurtis r m hmr (d m x') hx'γ hdx'0
      refine ⟨x' - u, trivial, ?_, 0, trivial, ?_⟩
      · dsimp only [IsRelCycleAt]
        rw [AddSubgroup.mem_bot, map_sub, hdu, sub_self]
      · simp only [AddMonoidHom.id_apply, map_zero, sub_zero, sub_sub_cancel]
        exact huγ

private lemma sub_add_rearrange {G : Type} [AddCommGroup G] (a b c d e : G) :
    a - d - (c + e) = (a - b - c) + (b - d - e) := by
  have h1 : a - d - (c + e) = a - d - c - e := sub_add_eq_sub_sub _ _ _
  rw [h1]
  have h2 : (a - b - c) + (b - d - e) = a - d - c - e := by
    simp only [sub_eq_add_neg]
    rw [add_assoc (a + -b) (-c),
        add_comm (-c) (b + -d + -e),
        ← add_assoc (a + -b) (b + -d + -e),
        ← add_assoc (a + -b) (b + -d),
        ← add_assoc (a + -b) b,
        add_assoc a (-b) b, neg_add_cancel, add_zero]
    rw [add_assoc (a + -d) (-e) (-c),
        add_comm (-e) (-c),
        ← add_assoc]
  exact h2.symm

theorem part2_whitehead
    (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n)
    (γ : ℕ → ∀ n, AddSubgroup (C n))
    (γ' : ℕ → ∀ n, AddSubgroup (C' n))
    (hd : IsChainComplex C d) (hd' : IsChainComplex C' d')
    (hf : IsChainMap C d C' d' f)
    (hγ1 : ∀ n, γ 1 n = ⊤) (hγ'1 : ∀ n, γ' 1 n = ⊤)
    (hγ_dec : ∀ r n, γ (r + 1) n ≤ γ r n) (hγ'_dec : ∀ r n, γ' (r + 1) n ≤ γ' r n)
    (hfγ : ∀ r n (x : C n), x ∈ γ r n → f n x ∈ γ' r n)
    (hgr : ∀ r, 1 ≤ r → ∀ n, IsSubquotHIsoAt C d (γ r) (γ (r + 1)) C' d' (γ' r) (γ' (r + 1)) f n) :
    (∀ r, 1 ≤ r → ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n) ∧
    ((∀ r q, 2 ^ q < r → IsSubAcyclicAt C d (γ r) q) →
     (∀ r q, 2 ^ q < r → IsSubAcyclicAt C' d' (γ' r) q) →
     ∀ q, IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C' d' (fun _ => ⊤) (fun _ => ⊥) f q) := by
  have hquot : ∀ r, 1 ≤ r → ∀ n,
      IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro n
        constructor
        · intro x _ _ _
          exact ⟨0, trivial, by rw [hγ1]; trivial⟩
        · intro x' _ _
          refine ⟨0, trivial, ?_, 0, trivial, by rw [hγ'1]; trivial⟩
          cases n with
          | zero => trivial
          | succ m => change d m 0 ∈ γ 1 m; rw [hγ1]; trivial
      | succ r' =>
        have hprev := ih (by omega)
        exact subquot_step C d C' d' f (γ (r' + 1)) (γ (r' + 2)) (γ' (r' + 1)) (γ' (r' + 2))
          hd hd' hf (hγ_dec (r' + 1)) (hγ'_dec (r' + 1))
          (hfγ (r' + 1)) (hfγ (r' + 2)) (hgr (r' + 1) (by omega)) hprev
  refine ⟨hquot, ?_⟩
  intro hcurtis hcurtis' q
  cases q with
  | zero =>
    let r : ℕ := 2
    have hqr : 2 ^ 0 < r := by omega
    have hr1 : 1 ≤ r := by omega
    have hst := part3_stabilization C d γ hd hcurtis 0 r hqr
    have hst' := part3_stabilization C' d' γ' hd' hcurtis' 0 r hqr
    have hfq := hquot r hr1 0
    constructor
    · intro x _ _ ⟨y', _, hy'0⟩
      have hy'γ : f 0 x - d' 0 y' ∈ γ' r 0 := by
        rw [AddSubgroup.mem_bot.mp hy'0]; exact zero_mem _
      obtain ⟨y1, _, hy1γ⟩ := hfq.1 x trivial trivial ⟨y', trivial, hy'γ⟩
      exact hst.1 x trivial trivial ⟨y1, trivial, hy1γ⟩
    · intro x' _ _
      obtain ⟨x1, _, _, y1', _, hy1'γ⟩ := hfq.2 x' trivial trivial
      obtain ⟨x, _, _, y1, _, hy1γ⟩ := hst.2 x1 trivial trivial
      have hdiff_γ : x' - f 0 x - d' 0 (y1' + f 1 y1) ∈ γ' r 0 := by
        have heq :
            x' - f 0 x - d' 0 (y1' + f 1 y1) =
            (x' - f 0 x1 - d' 0 y1') + f 0 (x1 - x - d 0 y1) := by
          rw [map_add, ← hf, map_sub, map_sub]
          exact sub_add_rearrange _ _ _ _ _
        rw [heq]
        exact add_mem hy1'γ (hfγ r 0 _ hy1γ)
      obtain ⟨y', _, hy'0⟩ := hst'.1 (x' - f 0 x) trivial trivial ⟨y1' + f 1 y1, trivial, hdiff_γ⟩
      exact ⟨x, trivial, trivial, y', trivial, hy'0⟩
  | succ m =>
    let r : ℕ := 2 ^ (m + 1) + 1
    have hqr : 2 ^ (m + 1) < r := Nat.lt_succ_self _
    have hr1 : 1 ≤ r := Nat.succ_pos _
    have hst := part3_stabilization C d γ hd hcurtis (m + 1) r hqr
    have hst' := part3_stabilization C' d' γ' hd' hcurtis' (m + 1) r hqr
    have hfq := hquot r hr1 (m + 1)
    constructor
    · intro x _ hx0 ⟨y', _, hy'0⟩
      have hxγ : d m x ∈ γ r m := by
        rw [AddSubgroup.mem_bot.mp hx0]; exact zero_mem _
      have hy'γ : f (m + 1) x - d' (m + 1) y' ∈ γ' r (m + 1) := by
        rw [AddSubgroup.mem_bot.mp hy'0]; exact zero_mem _
      obtain ⟨y1, _, hy1γ⟩ := hfq.1 x trivial hxγ ⟨y', trivial, hy'γ⟩
      exact hst.1 x trivial hx0 ⟨y1, trivial, hy1γ⟩
    · intro x' _ hx'0
      have hx'γ : d' m x' ∈ γ' r m := by
        rw [AddSubgroup.mem_bot.mp hx'0]; exact zero_mem _
      obtain ⟨x1, _, hx1γ, y1', _, hy1'γ⟩ := hfq.2 x' trivial hx'γ
      obtain ⟨x, _, hx0, y1, _, hy1γ⟩ := hst.2 x1 trivial hx1γ
      have hdiff_γ : x' - f (m + 1) x - d' (m + 1) (y1' + f (m + 2) y1) ∈ γ' r (m + 1) := by
        have heq :
            x' - f (m + 1) x - d' (m + 1) (y1' + f (m + 2) y1) =
            (x' - f (m + 1) x1 - d' (m + 1) y1') + f (m + 1) (x1 - x - d (m + 1) y1) := by
          rw [map_add, ← hf, map_sub, map_sub]
          exact sub_add_rearrange _ _ _ _ _
        rw [heq]
        exact add_mem hy1'γ (hfγ r (m + 1) _ hy1γ)
      have hdiff0 : d' m (x' - f (m + 1) x) ∈ (⊥ : AddSubgroup (C' m)) := by
        rw [AddSubgroup.mem_bot, map_sub, ← hf, AddSubgroup.mem_bot.mp hx'0,
            AddSubgroup.mem_bot.mp hx0, map_zero, sub_self]
      obtain ⟨y', _, hy'0⟩ := hst'.1 (x' - f (m + 1) x) trivial hdiff0 ⟨y1' + f (m + 2) y1, trivial, hdiff_γ⟩
      exact ⟨x, trivial, hx0, y', trivial, hy'0⟩

end OMA.S_mo_468605.Proof

theorem OMA.solution : type_of% @OMA.S_mo_468605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv B _ dB ε c hdh hdv hcomm hεv hrow hvert
    exact ⟨OMA.S_mo_468605.Proof.tot_acyclic A dh dv c hdh hcomm hvert,
           OMA.S_mo_468605.Proof.target_acyclic A dh dv B dB ε c hdh hdv hcomm hεv hrow hvert⟩
  · intro C _ d C' _ d' f γ γ' hd hd' hf hγ1 hγ'1 hγ_dec hγ'_dec _ _ hfγ hgr
    exact OMA.S_mo_468605.Proof.part2_whitehead C d C' d' f γ γ'
      hd hd' hf hγ1 hγ'1 hγ_dec hγ'_dec hfγ hgr
  · intro C _ d γ hd _ hcurtis q r hqr
    exact OMA.S_mo_468605.Proof.part3_stabilization C d γ hd hcurtis q r hqr
