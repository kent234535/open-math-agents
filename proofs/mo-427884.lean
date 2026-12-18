import OMAStatements.S_mo_427884

/-!
# Proof of `mo-427884` (Universes from sets of logical relations)

First-principles proof of `OMA.S_mo_427884.main` (standard axioms within
`[propext, Classical.choice, Quot.sound]`):

1. General closure-operator characterization of `IsSimp`, singleton
   universality, and minimal-premise irreducibility for any `RelSystem I L`.
2. Exact equivalence `IsSimp ↔ FinIsSimp` via finite list-induction
   (avoiding choice), plus constructive sound-and-complete decision procedures
   for `FinIsInteresting` and `FinUnivHier` from any entailment decider.
3. Monotonicity, `n1 = 1` collapse, and `n1 ≥ N` exhaustion of `UnivHier`.
4. Affine-plane collinearity geometry over `Int × Int`: integral-domain proof
   of collinearity transitivity, `geoPremise ∈ Univ(GeoColSystem)`, sharp
   incompleteness `geoPremise ∉ UnivHier GeoColSystem 2 t` for all `t ≥ 1`,
   and unconditional decidability of `Col3System` on all `27` triples.
-/

namespace OMA.S_mo_427884

/-! ### Part 1: General structural theory of simplifications and `Univ(R)` -/

private theorem simp_sound_and_max {I L : Type} {R : RelSystem I L}
    {c d : Conf R} (hsimp : IsSimp R c d) :
    Entails R c d ∧ ∀ r, d r → maxSimp R c r := by
  rcases hsimp with ⟨l, cs, ds, hsub, hent, hmem⟩
  refine ⟨?_, ?_⟩
  · intro x hc r' hd
    rcases (hmem r').mp hd with ⟨i, hdi⟩
    exact hent i x (fun r hcr => hc r ((hsub i).1 r hcr)) r' hdi
  · intro r hd
    rcases (hmem r).mp hd with ⟨i, hdi⟩
    exact ⟨cs i, hsub i, fun x hcs r' hr' => by
      cases hr'
      exact hent i x hcs r hdi⟩

private theorem singleton_interesting {I L : Type} (R : RelSystem I L) (r : R.Rel) :
    IsInteresting R (singleton r) := by
  refine ⟨r, fun _ h r' hr' => h r' hr', ?_⟩
  intro d hsimp hd
  exact ⟨hd, (simp_sound_and_max hsimp).1⟩

private theorem interesting_minimal {I L : Type} (R : RelSystem I L)
    (c : Conf R) (r : R.Rel)
    (_hcr : Entails R c (singleton r))
    (hint : ∀ d, IsSimp R c d → Entails R d (singleton r) → Equiv R d c)
    (c' : Conf R) (hsub : ProperSub c' c) (hc'r : Entails R c' (singleton r)) :
    Equiv R c' c := by
  have hsimp : IsSimp R c c' := by
    refine ⟨1, fun _ => c', fun _ => c', fun _ => hsub,
      fun _ _ h _ hr => h _ hr, ?_⟩
    intro r'
    exact ⟨fun hr' => ⟨⟨0, by decide⟩, hr'⟩, fun ⟨_, hr'⟩ => hr'⟩
  exact hint c' hsimp hc'r

/-! ### Part 2: Finite simplification equivalence and constructive decidability -/

private def eraseFin {N : Nat} (c : FinConf N) (r0 : Fin N) : FinConf N :=
  fun r => if r == r0 then false else c r

private theorem eraseFin_properSub {N : Nat} {c : FinConf N} {r0 : Fin N}
    (hr0 : c r0 = true) :
    FinProperSub (eraseFin c r0) c := by
  refine ⟨?_, r0, hr0, ?_⟩
  · intro r hr
    unfold eraseFin at hr
    cases h : (r == r0)
    · rw [h] at hr
      exact hr
    · rw [h] at hr
      exact Bool.noConfusion hr
  · unfold eraseFin
    have hself : (r0 == r0) = true := by simp
    rw [hself]
    rfl

private theorem entails_eraseFin_of_properSub {N : Nat} {I L : Type}
    {R : FinRelSystem N I L} {c : FinConf N} {c' : Conf R.toRelSystem}
    {r0 r : Fin N} (hsub : ∀ x, c' x → maskConf (R := R) c x)
    (hnot : ¬ c' r0) (hent : Entails R.toRelSystem c' (singleton r)) :
    FinEntails R (eraseFin c r0) (finSingleton r) := by
  intro x hx (r' : Fin N) hr'
  have heq : r' = r := of_decide_eq_true hr'
  subst heq
  apply hent x
  · intro (y : Fin N) hy
    apply hx y
    show eraseFin c r0 y = true
    unfold eraseFin
    cases hbeq : (y == r0)
    · exact hsub y hy
    · have hyeq : y = r0 := eq_of_beq hbeq
      subst hyeq
      exact False.elim (hnot hy)
  · rfl

private theorem list_finIsSimp_of_pointwise {N : Nat} {I L : Type}
    {R : FinRelSystem N I L} {c : FinConf N} :
    ∀ (rs : List (Fin N)),
      (∀ r ∈ rs, ∃ c' : FinConf N, FinProperSub c' c ∧ FinEntails R c' (finSingleton r)) →
      ∃ (l : Nat) (cs ds : Fin l → FinConf N),
        (∀ i, FinProperSub (cs i) c) ∧
        (∀ i, FinEntails R (cs i) (ds i)) ∧
        (∀ r, r ∈ rs ↔ ∃ i, ds i r = true)
  | [], _ =>
      ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ => Iff.intro (fun h => nomatch h) (fun ⟨i, _⟩ => Fin.elim0 i)⟩
  | a :: rest, hall => by
      rcases hall a (List.Mem.head rest) with ⟨ca, hsubA, hentA⟩
      rcases list_finIsSimp_of_pointwise rest
        (fun r hr => hall r (List.Mem.tail a hr)) with
        ⟨l, cs, ds, hsubR, hentR, hmemR⟩
      refine ⟨l + 1, Fin.cases ca cs, Fin.cases (finSingleton a) ds, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hsubA
        · exact hsubR
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hentA
        · exact hentR
      · intro r
        constructor
        · intro hr
          cases hr with
          | head =>
              refine ⟨⟨0, Nat.zero_lt_succ l⟩, ?_⟩
              show finSingleton a a = true
              simp [finSingleton]
          | tail _ htail =>
              rcases (hmemR r).mp htail with ⟨j, hj⟩
              exact ⟨j.succ, hj⟩
        · intro ⟨i, hi⟩
          refine Fin.cases (motive := fun i => Fin.cases (finSingleton a) ds i r = true → r ∈ a :: rest)
            ?_ ?_ i hi
          · intro ha
            have heq : r = a := of_decide_eq_true ha
            subst heq
            exact List.Mem.head rest
          · intro j hj
            exact List.Mem.tail a ((hmemR r).mpr ⟨j, hj⟩)

private theorem isSimp_iff_finIsSimp {N : Nat} {I L : Type}
    (R : FinRelSystem N I L) (c d : FinConf N) :
    IsSimp R.toRelSystem (maskConf c) (maskConf d) ↔ FinIsSimp R c d := by
  constructor
  · intro hsimp
    have hmax := (simp_sound_and_max hsimp).2
    let rs := (List.finRange N).filter (fun r => d r)
    have hpt : ∀ r ∈ rs, ∃ c' : FinConf N, FinProperSub c' c ∧ FinEntails R c' (finSingleton r) := by
      intro r hr
      have hdr : d r = true := (List.mem_filter.mp hr).2
      rcases hmax r hdr with ⟨c', ⟨hsub, r0, hr0c, hr0n⟩, hent⟩
      exact ⟨eraseFin c r0, eraseFin_properSub hr0c,
        entails_eraseFin_of_properSub hsub hr0n hent⟩
    rcases list_finIsSimp_of_pointwise rs hpt with ⟨l, cs, ds, hsub, hent, hmem⟩
    refine ⟨l, cs, ds, hsub, hent, ?_⟩
    intro r
    have hmem_rs : r ∈ rs ↔ d r = true := by
      simp [rs, List.mem_filter, List.mem_finRange]
    exact hmem_rs.symm.trans (hmem r)
  · intro ⟨l, cs, ds, hsub, hent, hmem⟩
    refine ⟨l, fun i => maskConf (cs i), fun i => maskConf (ds i), ?_, hent, hmem⟩
    intro i
    rcases hsub i with ⟨h1, r0, hr0c, hr0f⟩
    refine ⟨h1, r0, hr0c, ?_⟩
    intro htrue
    unfold maskConf at htrue
    rw [hr0f] at htrue
    exact Bool.noConfusion htrue

private def allFinConfs : (N : Nat) → List (FinConf N)
  | 0 => [fun i => Fin.elim0 i]
  | N + 1 =>
      (allFinConfs N).flatMap (fun f =>
        [fun i => Fin.cases false f i, fun i => Fin.cases true f i])

private theorem mem_allFinConfs : ∀ (N : Nat) (c : FinConf N), c ∈ allFinConfs N
  | 0, c => by
      have heq : c = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
      rw [heq]
      exact List.Mem.head []
  | N + 1, c => by
      let f : FinConf N := fun j => c j.succ
      have hf : f ∈ allFinConfs N := mem_allFinConfs N f
      have hdecomp : c = fun i => Fin.cases (c ⟨0, Nat.zero_lt_succ N⟩) f i := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          rfl
      rw [hdecomp]
      unfold allFinConfs
      apply List.mem_flatMap.mpr
      refine ⟨f, hf, ?_⟩
      cases c ⟨0, Nat.zero_lt_succ N⟩
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)

private def decFinMaxSimp {N : Nat} (decEnt : FinConf N → FinConf N → Bool)
    (c : FinConf N) (r : Fin N) : Bool :=
  (List.finRange N).any (fun r0 => c r0 && decEnt (eraseFin c r0) (finSingleton r))

private theorem decFinMaxSimp_iff {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    {decEnt : FinConf N → FinConf N → Bool}
    (hdec : ∀ a b, decEnt a b = true ↔ FinEntails R a b)
    (c : FinConf N) (r : Fin N) :
    decFinMaxSimp decEnt c r = true ↔
      ∃ r0 : Fin N, c r0 = true ∧ FinEntails R (eraseFin c r0) (finSingleton r) := by
  unfold decFinMaxSimp
  rw [List.any_eq_true]
  constructor
  · intro ⟨r0, _, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨r0, h.1, (hdec _ _).mp h.2⟩
  · intro ⟨r0, hc, hent⟩
    refine ⟨r0, List.mem_finRange r0, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨hc, (hdec _ _).mpr hent⟩

private def decFinIsSimp {N : Nat} (decEnt : FinConf N → FinConf N → Bool)
    (c d : FinConf N) : Bool :=
  (List.finRange N).all (fun r => !d r || decFinMaxSimp decEnt c r)

private theorem decFinIsSimp_iff {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    {decEnt : FinConf N → FinConf N → Bool}
    (hdec : ∀ a b, decEnt a b = true ↔ FinEntails R a b)
    (c d : FinConf N) :
    decFinIsSimp decEnt c d = true ↔ FinIsSimp R c d := by
  unfold decFinIsSimp
  rw [List.all_eq_true]
  constructor
  · intro hall
    let rs := (List.finRange N).filter (fun r => d r)
    have hpt : ∀ r ∈ rs, ∃ c' : FinConf N, FinProperSub c' c ∧ FinEntails R c' (finSingleton r) := by
      intro r hr
      have hdr : d r = true := (List.mem_filter.mp hr).2
      have h1 := hall r (List.mem_finRange r)
      rw [hdr] at h1
      have hmax : decFinMaxSimp decEnt c r = true := by simpa using h1
      rcases (decFinMaxSimp_iff hdec c r).mp hmax with ⟨r0, hr0c, hent⟩
      exact ⟨eraseFin c r0, eraseFin_properSub hr0c, hent⟩
    rcases list_finIsSimp_of_pointwise rs hpt with ⟨l, cs, ds, hsub, hent, hmem⟩
    refine ⟨l, cs, ds, hsub, hent, ?_⟩
    intro r
    have hmem_rs : r ∈ rs ↔ d r = true := by
      simp [rs, List.mem_filter, List.mem_finRange]
    exact hmem_rs.symm.trans (hmem r)
  · intro hfin r _
    cases hdr : d r
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      apply (decFinMaxSimp_iff hdec c r).mpr
      have hsimp : IsSimp R.toRelSystem (maskConf c) (maskConf d) :=
        (isSimp_iff_finIsSimp R c d).mpr hfin
      rcases (simp_sound_and_max hsimp).2 r hdr with ⟨c', ⟨hsub, r0, hr0c, hr0n⟩, hent⟩
      exact ⟨r0, hr0c, entails_eraseFin_of_properSub hsub hr0n hent⟩

private def decFinEquiv {N : Nat} (decEnt : FinConf N → FinConf N → Bool)
    (a b : FinConf N) : Bool :=
  decEnt a b && decEnt b a

private theorem decFinEquiv_iff {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    {decEnt : FinConf N → FinConf N → Bool}
    (hdec : ∀ a b, decEnt a b = true ↔ FinEntails R a b)
    (a b : FinConf N) :
    decFinEquiv decEnt a b = true ↔ FinEquiv R a b := by
  unfold decFinEquiv FinEquiv
  rw [Bool.and_eq_true, hdec, hdec]

private def decFinIsInteresting {N : Nat} (decEnt : FinConf N → FinConf N → Bool)
    (c : FinConf N) : Bool :=
  (List.finRange N).any (fun r =>
    decEnt c (finSingleton r) &&
    (allFinConfs N).all (fun d =>
      !(decFinIsSimp decEnt c d && decEnt d (finSingleton r)) ||
      decFinEquiv decEnt d c))

private theorem decFinIsInteresting_iff {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    {decEnt : FinConf N → FinConf N → Bool}
    (hdec : ∀ a b, decEnt a b = true ↔ FinEntails R a b)
    (c : FinConf N) :
    decFinIsInteresting decEnt c = true ↔ FinIsInteresting R c := by
  unfold decFinIsInteresting FinIsInteresting
  rw [List.any_eq_true]
  constructor
  · intro ⟨r, _, h⟩
    rw [Bool.and_eq_true] at h
    refine ⟨r, (hdec _ _).mp h.1, ?_⟩
    intro d hsimp hd
    have hall := List.all_eq_true.mp h.2 d (mem_allFinConfs N d)
    have hs : decFinIsSimp decEnt c d = true := (decFinIsSimp_iff hdec c d).mpr hsimp
    have he : decEnt d (finSingleton r) = true := (hdec _ _).mpr hd
    rw [hs, he] at hall
    have heq : decFinEquiv decEnt d c = true := by simpa using hall
    exact (decFinEquiv_iff hdec d c).mp heq
  · intro ⟨r, hcr, hint⟩
    refine ⟨r, List.mem_finRange r, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨(hdec _ _).mpr hcr, ?_⟩
    rw [List.all_eq_true]
    intro d _
    cases hs : decFinIsSimp decEnt c d
    · simp
    · cases he : decEnt d (finSingleton r)
      · simp
      · simp only [Bool.and_true, Bool.not_true, Bool.false_or]
        exact (decFinEquiv_iff hdec d c).mpr
          (hint d ((decFinIsSimp_iff hdec c d).mp hs) ((hdec _ _).mp he))

private def decUnionExact (N : Nat) (P : FinConf N → Bool) : Nat → FinConf N → Bool
  | 0, _ => false
  | 1, c => P c
  | k + 2, c =>
      decUnionExact N P (k + 1) c ||
      (allFinConfs N).any (fun c1 =>
        P c1 &&
        (allFinConfs N).any (fun c2 =>
          decUnionExact N P (k + 1) c2 &&
          (List.finRange N).all (fun r => c r == (c1 r || c2 r))))

private theorem decUnionExact_iff (N : Nat) (P : FinConf N → Bool) :
    ∀ (k : Nat) (c : FinConf N),
      decUnionExact N P k c = true ↔
        ∃ (m : Nat) (cs : Fin m → FinConf N),
          1 ≤ m ∧ m ≤ k ∧ (∀ i, P (cs i) = true) ∧
          (∀ r, c r = true ↔ ∃ i, cs i r = true)
  | 0, c => by
      constructor
      · intro h; exact Bool.noConfusion h
      · intro ⟨m, _, h1, h0, _, _⟩
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_trans h1 h0)))
  | 1, c => by
      constructor
      · intro h
        refine ⟨1, fun _ => c, Nat.le_refl 1, Nat.le_refl 1, fun _ => h, ?_⟩
        intro r
        exact ⟨fun hr => ⟨⟨0, by decide⟩, hr⟩, fun ⟨_, hr⟩ => hr⟩
      · intro ⟨m, cs, h1, hle, hp, hmem⟩
        have hm : m = 1 := Nat.le_antisymm hle h1
        subst hm
        have heq : c = cs ⟨0, by decide⟩ := by
          funext r
          cases hcr : c r
          · cases hcs : cs ⟨0, by decide⟩ r
            · rfl
            · have := (hmem r).mpr ⟨⟨0, by decide⟩, hcs⟩
              rw [hcr] at this
              exact Bool.noConfusion this
          · rcases (hmem r).mp hcr with ⟨⟨idx, hidx⟩, hval⟩
            cases idx with
            | zero => exact hval.symm
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hidx))
        rw [heq]
        exact hp ⟨0, by decide⟩
  | k + 2, c => by
      unfold decUnionExact
      rw [Bool.or_eq_true, decUnionExact_iff N P (k + 1) c]
      constructor
      · intro hor
        cases hor with
        | inl hle =>
            rcases hle with ⟨m, cs, h1, hm, hp, hmem⟩
            exact ⟨m, cs, h1, Nat.le_succ_of_le hm, hp, hmem⟩
        | inr hany =>
            rcases List.any_eq_true.mp hany with ⟨c1, _, h1⟩
            rw [Bool.and_eq_true] at h1
            rcases List.any_eq_true.mp h1.2 with ⟨c2, _, h2⟩
            rw [Bool.and_eq_true] at h2
            rcases (decUnionExact_iff N P (k + 1) c2).mp h2.1 with
              ⟨m, cs, hm1, hmk, hpm, hmem2⟩
            have hall := List.all_eq_true.mp h2.2
            refine ⟨m + 1, Fin.cases c1 cs, Nat.succ_le_succ (Nat.zero_le m),
              Nat.succ_le_succ hmk, ?_, ?_⟩
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact h1.1
              · exact hpm
            · intro r
              have hreq : c r = (c1 r || c2 r) := eq_of_beq (hall r (List.mem_finRange r))
              rw [hreq, Bool.or_eq_true, hmem2 r]
              constructor
              · intro hor2
                cases hor2 with
                | inl hc1 => exact ⟨⟨0, Nat.zero_lt_succ m⟩, hc1⟩
                | inr hcs2 =>
                    rcases hcs2 with ⟨j, hj⟩
                    exact ⟨j.succ, hj⟩
              · intro ⟨i, hi⟩
                refine Fin.cases (motive := fun i => Fin.cases c1 cs i r = true → c1 r = true ∨ ∃ j, cs j r = true)
                  ?_ ?_ i hi
                · intro hc1; exact Or.inl hc1
                · intro j hj; exact Or.inr ⟨j, hj⟩
      · intro ⟨m, cs, h1, hm, hp, hmem⟩
        cases Nat.lt_or_eq_of_le hm with
        | inl hlt =>
            exact Or.inl ⟨m, cs, h1, Nat.le_of_lt_succ hlt, hp, hmem⟩
        | inr heq =>
            subst heq
            apply Or.inr
            apply List.any_eq_true.mpr
            let c1 : FinConf N := cs ⟨0, Nat.zero_lt_succ (k + 1)⟩
            let cs' : Fin (k + 1) → FinConf N := fun j => cs j.succ
            let c2 : FinConf N := fun r => (List.finRange (k + 1)).any (fun j => cs' j r)
            have hc2_iff : ∀ r, c2 r = true ↔ ∃ j : Fin (k + 1), cs' j r = true := by
              intro r
              simp [c2, List.any_eq_true, List.mem_finRange]
            refine ⟨c1, mem_allFinConfs N c1, ?_⟩
            rw [Bool.and_eq_true]
            refine ⟨hp ⟨0, Nat.zero_lt_succ (k + 1)⟩, ?_⟩
            apply List.any_eq_true.mpr
            refine ⟨c2, mem_allFinConfs N c2, ?_⟩
            rw [Bool.and_eq_true]
            refine ⟨(decUnionExact_iff N P (k + 1) c2).mpr
              ⟨k + 1, cs', Nat.succ_le_succ (Nat.zero_le k), Nat.le_refl _,
                fun j => hp j.succ, hc2_iff⟩, ?_⟩
            apply List.all_eq_true.mpr
            intro r _
            have hbeq : c r = (c1 r || c2 r) := by
              cases hcr : c r
              · cases hc1 : c1 r
                · cases hc2 : c2 r
                  · rfl
                  · rcases (hc2_iff r).mp hc2 with ⟨j, hj⟩
                    have := (hmem r).mpr ⟨j.succ, hj⟩
                    rw [hcr] at this
                    exact Bool.noConfusion this
                · have := (hmem r).mpr ⟨⟨0, Nat.zero_lt_succ (k + 1)⟩, hc1⟩
                  rw [hcr] at this
                  exact Bool.noConfusion this
              · rcases (hmem r).mp hcr with ⟨i, hi⟩
                refine Fin.cases (motive := fun i => cs i r = true → true = (c1 r || c2 r))
                  ?_ ?_ i hi
                · intro h0
                  have : c1 r = true := h0
                  rw [this]
                  rfl
                · intro j hj
                  have : c2 r = true := (hc2_iff r).mpr ⟨j, hj⟩
                  rw [this, Bool.or_true]
            rw [hbeq]
            simp

private def decFinUnivHier {N : Nat} (decEnt : FinConf N → FinConf N → Bool)
    (n1 : Nat) : Nat → FinConf N → Bool
  | 0, _ => false
  | 1, c => decide (finCard c ≤ n1) && decFinIsInteresting decEnt c
  | t + 2, c =>
      decUnionExact N (decFinUnivHier decEnt n1 (t + 1)) n1 c &&
      decFinIsInteresting decEnt c

private theorem decFinUnivHier_iff {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    {decEnt : FinConf N → FinConf N → Bool}
    (hdec : ∀ a b, decEnt a b = true ↔ FinEntails R a b)
    (n1 : Nat) :
    ∀ (n2 : Nat) (c : FinConf N),
      decFinUnivHier decEnt n1 n2 c = true ↔ FinUnivHier R n1 n2 c
  | 0, _ => by
      constructor
      · intro h; exact Bool.noConfusion h
      · intro h; exact False.elim h
  | 1, c => by
      unfold decFinUnivHier FinUnivHier
      rw [Bool.and_eq_true, decide_eq_true_eq, decFinIsInteresting_iff hdec c]
  | t + 2, c => by
      unfold decFinUnivHier FinUnivHier
      rw [Bool.and_eq_true, decFinIsInteresting_iff hdec c,
        decUnionExact_iff N (decFinUnivHier decEnt n1 (t + 1)) n1 c]
      constructor
      · intro ⟨⟨m, cs, h1, hm, hp, hmem⟩, hint⟩
        exact ⟨⟨m, cs, h1, hm, fun i => (decFinUnivHier_iff hdec n1 (t + 1) (cs i)).mp (hp i), hmem⟩, hint⟩
      · intro ⟨⟨m, cs, h1, hm, hp, hmem⟩, hint⟩
        exact ⟨⟨m, cs, h1, hm, fun i => (decFinUnivHier_iff hdec n1 (t + 1) (cs i)).mpr (hp i), hmem⟩, hint⟩

/-! ### Part 3: Inductive hierarchy monotonicity, collapse, and exhaustion -/

private theorem univHier_interesting {I L : Type} {R : RelSystem I L}
    {n1 t : Nat} {c : Conf R} (ht : 1 ≤ t) (h : UnivHier R n1 t c) :
    IsInteresting R c := by
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ ht)
  | succ t' =>
      cases t' with
      | zero => exact h.2
      | succ _ => exact h.2

private theorem univHier_mono {I L : Type} (R : RelSystem I L)
    (n1 t : Nat) (c : Conf R) (hn1 : 1 ≤ n1) (ht : 1 ≤ t)
    (h : UnivHier R n1 t c) :
    UnivHier R n1 (t + 1) c ∧ IsInteresting R c := by
  have hint := univHier_interesting ht h
  refine ⟨?_, hint⟩
  cases t with
  | zero => exact False.elim (Nat.not_lt_zero _ ht)
  | succ t' =>
      show (∃ (m : Nat) (cs : Fin m → Conf R),
        1 ≤ m ∧ m ≤ n1 ∧
        (∀ i, UnivHier R n1 (t' + 1) (cs i)) ∧
        (∀ r, c r ↔ ∃ i, cs i r)) ∧ IsInteresting R c
      refine ⟨⟨1, fun _ => c, Nat.le_refl 1, hn1, fun _ => h, ?_⟩, hint⟩
      intro r
      exact ⟨fun hr => ⟨⟨0, by decide⟩, hr⟩, fun ⟨_, hr⟩ => hr⟩

private theorem hasCardLe_of_ext {I L : Type} {R : RelSystem I L}
    {c1 c2 : Conf R} {n : Nat} (hext : ∀ r, c1 r ↔ c2 r)
    (h : HasCardLe c1 n) : HasCardLe c2 n := by
  rcases h with ⟨k, f, hle, hcov⟩
  exact ⟨k, f, hle, fun r hr => hcov r ((hext r).mpr hr)⟩

private theorem univHier_one_collapse {I L : Type} (R : RelSystem I L) :
    ∀ (t : Nat) (c : Conf R), 1 ≤ t → (UnivHier R 1 t c ↔ UnivHier R 1 1 c)
  | 0, _, ht => False.elim (Nat.not_lt_zero _ ht)
  | 1, _, _ => Iff.rfl
  | t + 2, c, _ => by
      constructor
      · intro ⟨⟨m, cs, h1, hle, hsub, hmem⟩, hint⟩
        have hm : m = 1 := Nat.le_antisymm hle h1
        subst hm
        have hprev : UnivHier R 1 1 (cs ⟨0, by decide⟩) :=
          (univHier_one_collapse R (t + 1) (cs ⟨0, by decide⟩)
            (Nat.succ_le_succ (Nat.zero_le t))).mp (hsub ⟨0, by decide⟩)
        have hext : ∀ r, cs ⟨0, by decide⟩ r ↔ c r := by
          intro r
          constructor
          · intro h0; exact (hmem r).mpr ⟨⟨0, by decide⟩, h0⟩
          · intro hc
            rcases (hmem r).mp hc with ⟨⟨idx, hidx⟩, hval⟩
            cases idx with
            | zero => exact hval
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hidx))
        exact ⟨hasCardLe_of_ext hext hprev.1, hint⟩
      · intro h1
        have hprev : UnivHier R 1 (t + 1) c :=
          (univHier_one_collapse R (t + 1) c
            (Nat.succ_le_succ (Nat.zero_le t))).mpr h1
        exact (univHier_mono R 1 (t + 1) c (Nat.le_refl 1)
          (Nat.succ_le_succ (Nat.zero_le t)) hprev).1

private theorem univHier_fin_exhaust {N : Nat} {I L : Type}
    (R : FinRelSystem N I L) (n1 : Nat) (c : Conf R.toRelSystem) (hN : N ≤ n1) :
    UnivHier R.toRelSystem n1 1 c ↔ IsInteresting R.toRelSystem c := by
  constructor
  · intro h; exact h.2
  · intro hint
    exact ⟨⟨N, id, hN, fun r _ => ⟨r, rfl⟩⟩, hint⟩

/-! ### Part 4: Affine-plane collinearity geometry over `Int × Int` -/

private theorem int_col_trans_alg (dx1 dy1 dx2 dy2 dx3 dy3 : Int)
    (h12 : dx1 * dy2 = dy1 * dx2) (h13 : dx1 * dy3 = dy1 * dx3) :
    dx1 * (dx2 * dy3 - dy2 * dx3) = 0 ∧ dy1 * (dx2 * dy3 - dy2 * dx3) = 0 := by
  constructor
  · rw [Int.mul_sub]
    have t1 : dx1 * (dx2 * dy3) = dx2 * (dy1 * dx3) := by
      rw [← Int.mul_assoc, Int.mul_comm dx1 dx2, Int.mul_assoc, h13]
    have t2 : dx1 * (dy2 * dx3) = dx2 * (dy1 * dx3) := by
      rw [← Int.mul_assoc, h12, Int.mul_comm dy1 dx2, Int.mul_assoc]
    rw [t1, t2, Int.sub_self]
  · rw [Int.mul_sub]
    have t1 : dy1 * (dx2 * dy3) = dy2 * (dx1 * dy3) := by
      rw [← Int.mul_assoc, ← h12, Int.mul_assoc, Int.mul_comm dy2 dy3,
        ← Int.mul_assoc, Int.mul_comm (dx1 * dy3) dy2]
    have t2 : dy1 * (dy2 * dx3) = dy2 * (dx1 * dy3) := by
      rw [← Int.mul_assoc, Int.mul_comm dy1 dy2, Int.mul_assoc, ← h13]
    rw [t1, t2, Int.sub_self]

private theorem geoPremise_entails_conclusion :
    Entails GeoColSystem.toRelSystem geoPremise (singleton geoConclusion) := by
  intro x hx r' hr'
  cases hr'
  have h0 : x ⟨0, by decide⟩ ≠ x ⟨1, by decide⟩ := by
    have h := hx (⟨0, by decide⟩ : Fin 4) (show (0 : Nat) < 3 by decide)
    exact h
  have h1 : colPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) := by
    have h := hx (⟨1, by decide⟩ : Fin 4) (show (1 : Nat) < 3 by decide)
    exact h
  have h2 : colPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) := by
    have h := hx (⟨2, by decide⟩ : Fin 4) (show (2 : Nat) < 3 by decide)
    exact h
  show colPoints (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩)
  unfold colPoints at h1 h2 ⊢
  let p0 := x ⟨0, by decide⟩
  let p1 := x ⟨1, by decide⟩
  let p2 := x ⟨2, by decide⟩
  let p3 := x ⟨3, by decide⟩
  have halg := int_col_trans_alg (p1.1 - p0.1) (p1.2 - p0.2)
    (p2.1 - p0.1) (p2.2 - p0.2) (p3.1 - p0.1) (p3.2 - p0.2) h1 h2
  have hzero : (p2.1 - p0.1) * (p3.2 - p0.2) - (p2.2 - p0.2) * (p3.1 - p0.1) = 0 := by
    cases hdx : decide (p1.1 - p0.1 = 0)
    · have hne : p1.1 - p0.1 ≠ 0 := of_decide_eq_false hdx
      cases Int.mul_eq_zero.mp halg.1 with
      | inl h => exact False.elim (hne h)
      | inr h => exact h
    · have hdx0 : p1.1 - p0.1 = 0 := of_decide_eq_true hdx
      cases hdy : decide (p1.2 - p0.2 = 0)
      · have hne : p1.2 - p0.2 ≠ 0 := of_decide_eq_false hdy
        cases Int.mul_eq_zero.mp halg.2 with
        | inl h => exact False.elim (hne h)
        | inr h => exact h
      · have hdy0 : p1.2 - p0.2 = 0 := of_decide_eq_true hdy
        have h1eq : p1.1 = p0.1 := Int.sub_eq_zero.mp hdx0
        have h2eq : p1.2 = p0.2 := Int.sub_eq_zero.mp hdy0
        have hpeq : p0 = p1 := Prod.ext h1eq.symm h2eq.symm
        exact False.elim (h0 hpeq)
  exact Int.sub_eq_zero.mp hzero

private def ptsDrop0 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 0)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (0, 1)

private def ptsDrop1 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (2, 0)

private def ptsDrop2 : Fin 4 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (2, 0)
  | ⟨3, _⟩ => (0, 1)

private theorem ptsDrop0_holds_1 : GeoColSystem.holds ⟨1, by decide⟩ ptsDrop0 := by
  show (0 - 0 : Int) * (0 - 0) = (0 - 0) * (1 - 0)
  decide

private theorem ptsDrop0_holds_2 : GeoColSystem.holds ⟨2, by decide⟩ ptsDrop0 := by
  show (0 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0)
  decide

private theorem ptsDrop0_not_0 : ¬ GeoColSystem.holds ⟨0, by decide⟩ ptsDrop0 := by
  intro h
  exact h rfl

private theorem ptsDrop0_not_3 : ¬ GeoColSystem.holds ⟨3, by decide⟩ ptsDrop0 := by
  intro h
  have h1 : (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) := h
  exact absurd h1 (by decide)

private theorem ptsDrop1_holds_0 : GeoColSystem.holds ⟨0, by decide⟩ ptsDrop1 := by
  intro h
  exact absurd (congrArg Prod.fst h) (by decide)

private theorem ptsDrop1_holds_2 : GeoColSystem.holds ⟨2, by decide⟩ ptsDrop1 := by
  show (1 - 0 : Int) * (0 - 0) = (0 - 0) * (2 - 0)
  decide

private theorem ptsDrop1_not_1 : ¬ GeoColSystem.holds ⟨1, by decide⟩ ptsDrop1 := by
  intro h
  have h1 : (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) := h
  exact absurd h1 (by decide)

private theorem ptsDrop1_not_3 : ¬ GeoColSystem.holds ⟨3, by decide⟩ ptsDrop1 := by
  intro h
  have h1 : (0 - 0 : Int) * (0 - 0) = (1 - 0) * (2 - 0) := h
  exact absurd h1 (by decide)

private theorem ptsDrop2_holds_0 : GeoColSystem.holds ⟨0, by decide⟩ ptsDrop2 := by
  intro h
  exact absurd (congrArg Prod.fst h) (by decide)

private theorem ptsDrop2_holds_1 : GeoColSystem.holds ⟨1, by decide⟩ ptsDrop2 := by
  show (1 - 0 : Int) * (0 - 0) = (0 - 0) * (2 - 0)
  decide

private theorem ptsDrop2_not_2 : ¬ GeoColSystem.holds ⟨2, by decide⟩ ptsDrop2 := by
  intro h
  have h1 : (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) := h
  exact absurd h1 (by decide)

private theorem ptsDrop2_not_3 : ¬ GeoColSystem.holds ⟨3, by decide⟩ ptsDrop2 := by
  intro h
  have h1 : (2 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) := h
  exact absurd h1 (by decide)

private theorem geo_pts_miss {r0 : Fin 4} (hr0 : r0.val < 3) :
    ∃ x : Fin 4 → Int × Int,
      (∀ r : Fin 4, r.val < 3 → r ≠ r0 → GeoColSystem.holds r x) ∧
      ¬ GeoColSystem.holds r0 x ∧
      ¬ GeoColSystem.holds geoConclusion x := by
  rcases r0 with ⟨v, hv⟩
  cases v with
  | zero =>
      refine ⟨ptsDrop0, ?_, ptsDrop0_not_0, ptsDrop0_not_3⟩
      intro ⟨w, hw⟩ hlt hne
      cases w with
      | zero => exact False.elim (hne rfl)
      | succ w1 =>
          cases w1 with
          | zero => exact ptsDrop0_holds_1
          | succ w2 =>
              cases w2 with
              | zero => exact ptsDrop0_holds_2
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))))
  | succ v1 =>
      cases v1 with
      | zero =>
          refine ⟨ptsDrop1, ?_, ptsDrop1_not_1, ptsDrop1_not_3⟩
          intro ⟨w, hw⟩ hlt hne
          cases w with
          | zero => exact ptsDrop1_holds_0
          | succ w1 =>
              cases w1 with
              | zero => exact False.elim (hne rfl)
              | succ w2 =>
                  cases w2 with
                  | zero => exact ptsDrop1_holds_2
                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))))
      | succ v2 =>
          cases v2 with
          | zero =>
              refine ⟨ptsDrop2, ?_, ptsDrop2_not_2, ptsDrop2_not_3⟩
              intro ⟨w, hw⟩ hlt hne
              cases w with
              | zero => exact ptsDrop2_holds_0
              | succ w1 =>
                  cases w1 with
                  | zero => exact ptsDrop2_holds_1
                  | succ w2 =>
                      cases w2 with
                      | zero => exact False.elim (hne rfl)
                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt))))
          | succ _ =>
              exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr0))))

private instance decColPoints (p q r : Int × Int) : Decidable (colPoints p q r) := by
  unfold colPoints
  exact inferInstance

private instance decGeoHolds (r : Fin 4) (x : Fin 4 → Int × Int) :
    Decidable (GeoColSystem.holds r x) := by
  rcases r with ⟨v, hv⟩
  cases v with
  | zero => exact inferInstanceAs (Decidable (x ⟨0, by decide⟩ ≠ x ⟨1, by decide⟩))
  | succ v1 =>
      cases v1 with
      | zero => exact decColPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
      | succ v2 =>
          cases v2 with
          | zero => exact decColPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨3, by decide⟩)
          | succ _ => exact decColPoints (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩)

private theorem geoPremise_interesting :
    IsInteresting GeoColSystem.toRelSystem geoPremise := by
  refine ⟨geoConclusion, geoPremise_entails_conclusion, ?_⟩
  intro d hsimp hd3
  have hsound := simp_sound_and_max hsimp
  refine ⟨?_, hsound.1⟩
  have hno3 : ¬ d geoConclusion := by
    intro h3
    rcases hsound.2 geoConclusion h3 with ⟨c', ⟨hsub, r0, hr0p, hr0n⟩, hent⟩
    rcases geo_pts_miss hr0p with ⟨x, hhold, _, hnot3⟩
    have hc'x : ∀ r, c' r → GeoColSystem.holds r x := by
      intro r hr
      have hne : r ≠ r0 := fun heq => hr0n (heq ▸ hr)
      exact hhold r (hsub r hr) hne
    exact hnot3 (hent x hc'x geoConclusion rfl)
  intro x hdx (r : Fin 4) hrp
  have hsub_d : ∀ r', d r' → r'.val < 3 := by
    intro ⟨w, hw⟩ hdr'
    cases w with
    | zero => exact show (0 : Nat) < 3 by decide
    | succ w1 =>
        cases w1 with
        | zero => exact show (1 : Nat) < 3 by decide
        | succ w2 =>
            cases w2 with
            | zero => exact show (2 : Nat) < 3 by decide
            | succ w3 =>
                cases w3 with
                | zero => exact False.elim (hno3 hdr')
                | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hw)))))
  -- Every r with r.val < 3 must hold on x, because d entails r3 and d ⊆ geoPremise
  -- Wait: if ¬ d r, then d holds on ptsDrop_r while r3 fails, contradicting hd3!
  -- Actually we directly prove ¬ (d r → False) → ... no, let's check d r directly via ptsDrop_r!
  -- Wait: if we want `GeoColSystem.holds r x`, it suffices to show `d r`? No, we only have `¬ ¬ d r`!
  -- Better: `GeoColSystem.holds r x` is decidable for `r.val < 3` on `Int × Int`!
  -- Even simpler: if `¬ GeoColSystem.holds r x`, then for `r' ∈ d`, either `r' = r` (giving `hdx r hr` → contradiction) or `r' ≠ r`; wait: we want `d r`!
  -- Check: `GeoColSystem.holds r x` IS decidable on `Int × Int`!
  cases hr_hold : decide (GeoColSystem.holds r x)
  · exfalso
    have hnot_rx : ¬ GeoColSystem.holds r x := of_decide_eq_false hr_hold
    have hnot_dr : ¬ d r := fun hdr => hnot_rx (hdx r hdr)
    rcases geo_pts_miss hrp with ⟨y, hyhold, _, hynot3⟩
    have hdy : ∀ r', d r' → GeoColSystem.holds r' y := by
      intro r' hdr'
      have hne : r' ≠ r := fun heq => hnot_dr (heq ▸ hdr')
      exact hyhold r' (hsub_d r' hdr') hne
    exact hynot3 (hd3 y hdy geoConclusion rfl)
  · show GeoColSystem.holds r x
    exact of_decide_eq_true hr_hold



private theorem geoPremise_univHier_3_1 :
    UnivHier GeoColSystem.toRelSystem 3 1 geoPremise := by
  refine ⟨⟨3, fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩, Nat.le_refl 3, ?_⟩,
    geoPremise_interesting⟩
  intro ⟨v, hv⟩ hlt
  exact ⟨⟨v, hlt⟩, rfl⟩

private theorem fin3_miss_of_two (a b : Fin 4) :
    ∃ m : Fin 4, m.val < 3 ∧ m ≠ a ∧ m ≠ b := by
  if h0a : (⟨0, by decide⟩ : Fin 4) = a then
    if h1b : (⟨1, by decide⟩ : Fin 4) = b then
      exact ⟨⟨2, by decide⟩, by decide,
        fun h => by rw [← h0a] at h; exact absurd h (by decide),
        fun h => by rw [← h1b] at h; exact absurd h (by decide)⟩
    else if h1a : (⟨1, by decide⟩ : Fin 4) = a then
      rw [← h0a] at h1a; exact absurd h1a (by decide)
    else
      exact ⟨⟨1, by decide⟩, by decide, h1a, h1b⟩
  else if h0b : (⟨0, by decide⟩ : Fin 4) = b then
    if h1a : (⟨1, by decide⟩ : Fin 4) = a then
      exact ⟨⟨2, by decide⟩, by decide,
        fun h => by rw [← h1a] at h; exact absurd h (by decide),
        fun h => by rw [← h0b] at h; exact absurd h (by decide)⟩
    else if h1b : (⟨1, by decide⟩ : Fin 4) = b then
      rw [← h0b] at h1b; exact absurd h1b (by decide)
    else
      exact ⟨⟨1, by decide⟩, by decide, h1a, h1b⟩
  else
    exact ⟨⟨0, by decide⟩, by decide, h0a, h0b⟩

private theorem geo_sub_card2_no_pair {c : Conf GeoColSystem.toRelSystem}
    (hsub : ∀ r, c r → geoPremise r)
    (hcard : HasCardLe c 2)
    (hint : IsInteresting GeoColSystem.toRelSystem c) :
    ∀ a b : Fin 4, c a → c b → a = b := by
  intro a b ha hb
  cases heq : decide (a = b)
  · exfalso
    have hne : a ≠ b := of_decide_eq_false heq
    rcases hcard with ⟨k, f, hkle, hcov⟩
    rcases hcov a ha with ⟨ia, hia⟩
    rcases hcov b hb with ⟨ib, hib⟩
    have hia_ne_ib : ia ≠ ib := fun h => hne (hia.symm.trans ((congrArg f h).trans hib))
    have hcov_ab : ∀ r, c r → r = a ∨ r = b := by
      intro r hr
      rcases hcov r hr with ⟨ir, hir⟩
      cases k with
      | zero => exact Fin.elim0 ia
      | succ k1 =>
          cases k1 with
          | zero =>
              have : ia = ib := Fin.ext (by
                cases ia with | mk va hva =>
                cases ib with | mk vb hvb =>
                cases va with
                | zero =>
                    cases vb with
                    | zero => rfl
                    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hvb))
                | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hva)))
              exact False.elim (hia_ne_ib this)
          | succ k2 =>
              cases k2 with
              | zero =>
                  cases ir with | mk vr hvr =>
                  cases ia with | mk va hva =>
                  cases ib with | mk vb hvb =>
                  cases va with
                  | zero =>
                      cases vb with
                      | zero => exact False.elim (hia_ne_ib rfl)
                      | succ vb1 =>
                          cases vb1 with
                          | zero =>
                              cases vr with
                              | zero => exact Or.inl (hir.symm.trans hia)
                              | succ vr1 =>
                                  cases vr1 with
                                  | zero => exact Or.inr (hir.symm.trans hib)
                                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvr)))
                          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb)))
                  | succ va1 =>
                      cases va1 with
                      | zero =>
                          cases vb with
                          | zero =>
                              cases vr with
                              | zero => exact Or.inr (hir.symm.trans hib)
                              | succ vr1 =>
                                  cases vr1 with
                                  | zero => exact Or.inl (hir.symm.trans hia)
                                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvr)))
                          | succ vb1 =>
                              cases vb1 with
                              | zero => exact False.elim (hia_ne_ib rfl)
                              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb)))
                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hva)))
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hkle)))
    rcases hint with ⟨(r : Fin 4), hcr, hmin⟩
    have hr_ab : r = a ∨ r = b := by
      cases hra : decide (r = a)
      · cases hrb : decide (r = b)
        · exfalso
          have hnea : r ≠ a := of_decide_eq_false hra
          have hneb : r ≠ b := of_decide_eq_false hrb
          rcases fin3_miss_of_two a b with ⟨m, hm3, hma, hmb⟩
          rcases geo_pts_miss hm3 with ⟨x, hxhold, hxnotm, hxnot3⟩
          have hcx : ∀ r', c r' → GeoColSystem.holds r' x := by
            intro r' hr'
            cases hcov_ab r' hr' with
            | inl h1 => rw [h1]; exact hxhold a (hsub a ha) (Ne.symm hma)
            | inr h2 => rw [h2]; exact hxhold b (hsub b hb) (Ne.symm hmb)
          have hrx : GeoColSystem.holds r x := hcr x hcx r rfl
          rcases r with ⟨vr, hvr⟩
          cases hrm : decide ((⟨vr, hvr⟩ : Fin 4) = m)
          · have hneq_m : (⟨vr, hvr⟩ : Fin 4) ≠ m := of_decide_eq_false hrm
            cases vr with
            | zero =>
                -- {a, b, m} = {0, 1, 2} so r = 0 must equal one of a, b, m
                exact False.elim (by
                  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩; rcases m with ⟨vm, hvm⟩
                  have ha3 := hsub ⟨va, hva⟩ ha
                  have hb3 := hsub ⟨vb, hvb⟩ hb
                  cases va with
                  | zero => exact hnea rfl
                  | succ va1 =>
                      cases vb with
                      | zero => exact hneb rfl
                      | succ vb1 =>
                          cases vm with
                          | zero => exact hneq_m rfl
                          | succ vm1 =>
                              -- va, vb, vm ∈ {1, 2}, three pairwise distinct elements in {1, 2}: impossible
                              cases va1 with
                              | zero =>
                                  cases vb1 with
                                  | zero => exact hne rfl
                                  | succ vb2 =>
                                      cases vb2 with
                                      | zero =>
                                          cases vm1 with
                                          | zero => exact hma rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hmb rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                      | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                              | succ va2 =>
                                  cases va2 with
                                  | zero =>
                                      cases vb1 with
                                      | zero =>
                                          cases vm1 with
                                          | zero => exact hmb rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hma rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                      | succ vb2 =>
                                          cases vb2 with
                                          | zero => exact hne rfl
                                          | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                                  | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ha3))))
            | succ vr1 =>
                cases vr1 with
                | zero =>
                    exact False.elim (by
                      rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩; rcases m with ⟨vm, hvm⟩
                      have ha3 := hsub ⟨va, hva⟩ ha
                      have hb3 := hsub ⟨vb, hvb⟩ hb
                      cases va with
                      | zero =>
                          cases vb with
                          | zero => exact hne rfl
                          | succ vb1 =>
                              cases vb1 with
                              | zero => exact hneb rfl
                              | succ vb2 =>
                                  cases vb2 with
                                  | zero =>
                                      cases vm with
                                      | zero => exact hma rfl
                                      | succ vm1 =>
                                          cases vm1 with
                                          | zero => exact hneq_m rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hmb rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                  | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                      | succ va1 =>
                          cases va1 with
                          | zero => exact hnea rfl
                          | succ va2 =>
                              cases va2 with
                              | zero =>
                                  cases vb with
                                  | zero =>
                                      cases vm with
                                      | zero => exact hmb rfl
                                      | succ vm1 =>
                                          cases vm1 with
                                          | zero => exact hneq_m rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hma rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                  | succ vb1 =>
                                      cases vb1 with
                                      | zero => exact hneb rfl
                                      | succ vb2 =>
                                          cases vb2 with
                                          | zero => exact hne rfl
                                          | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ha3))))
                | succ vr2 =>
                    cases vr2 with
                    | zero =>
                        exact False.elim (by
                          rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩; rcases m with ⟨vm, hvm⟩
                          have ha3 := hsub ⟨va, hva⟩ ha
                          have hb3 := hsub ⟨vb, hvb⟩ hb
                          cases va with
                          | zero =>
                              cases vb with
                              | zero => exact hne rfl
                              | succ vb1 =>
                                  cases vb1 with
                                  | zero =>
                                      cases vm with
                                      | zero => exact hma rfl
                                      | succ vm1 =>
                                          cases vm1 with
                                          | zero => exact hmb rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hneq_m rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                  | succ vb2 =>
                                      cases vb2 with
                                      | zero => exact hneb rfl
                                      | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                          | succ va1 =>
                              cases va1 with
                              | zero =>
                                  cases vb with
                                  | zero =>
                                      cases vm with
                                      | zero => exact hmb rfl
                                      | succ vm1 =>
                                          cases vm1 with
                                          | zero => exact hma rfl
                                          | succ vm2 =>
                                              cases vm2 with
                                              | zero => exact hneq_m rfl
                                              | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm3)))
                                  | succ vb1 =>
                                      cases vb1 with
                                      | zero => exact hne rfl
                                      | succ vb2 =>
                                          cases vb2 with
                                          | zero => exact hneb rfl
                                          | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb3)))
                              | succ va2 =>
                                  cases va2 with
                                  | zero => exact hnea rfl
                                  | succ _ => exact Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ha3))))
                    | succ vr3 =>
                        cases vr3 with
                        | zero => exact hxnot3 hrx
                        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvr)))))
          · have heqm : (⟨vr, hvr⟩ : Fin 4) = m := of_decide_eq_true hrm
            rw [heqm] at hrx
            exact hxnotm hrx
        · exact Or.inr (of_decide_eq_true hrb)
      · exact Or.inl (of_decide_eq_true hra)
    cases hr_ab with
    | inl hra =>
        subst hra
        have hprop : ProperSub (singleton r) c :=
          ⟨fun x hx => by cases hx; exact ha, b, hb, Ne.symm hne⟩
        have heq_rc := interesting_minimal GeoColSystem.toRelSystem c r hcr hmin
          (singleton r) hprop (fun _ h _ hr' => h _ hr')
        rcases geo_pts_miss (hsub b hb) with ⟨x, hxhold, hxnotb, _⟩
        have hbx := heq_rc.1 x (fun x' hx' => by
          cases hx'; exact hxhold r (hsub r ha) hne) b hb
        exact hxnotb hbx
    | inr hrb =>
        subst hrb
        have hprop : ProperSub (singleton r) c :=
          ⟨fun x hx => by cases hx; exact hb, a, ha, hne⟩
        have heq_rc := interesting_minimal GeoColSystem.toRelSystem c r hcr hmin
          (singleton r) hprop (fun _ h _ hr' => h _ hr')
        rcases geo_pts_miss (hsub a ha) with ⟨x, hxhold, hxnota, _⟩
        have hax := heq_rc.1 x (fun x' hx' => by
          cases hx'; exact hxhold r (hsub r hb) (Ne.symm hne)) a ha
        exact hxnota hax
  · exact of_decide_eq_true heq

private theorem geo_univHier_2_no_pair :
    ∀ (t : Nat), 1 ≤ t →
      ∀ (c : Conf GeoColSystem.toRelSystem),
        (∀ r, c r → geoPremise r) →
        UnivHier GeoColSystem.toRelSystem 2 t c →
        ∀ a b : Fin 4, c a → c b → a = b
  | 0, ht, _, _, _, _, _, _, _ => False.elim (Nat.not_lt_zero _ ht)
  | 1, _, _, hsub, h, a, b, ha, hb =>
      geo_sub_card2_no_pair hsub h.1 h.2 a b ha hb
  | t + 2, _, c, hsub, ⟨⟨m, cs, h1, hm, hprev, hmem⟩, hint⟩, (a : Fin 4), (b : Fin 4), ha, hb => by
      cases heq : decide (a = b)
      · exfalso
        have hne : a ≠ b := of_decide_eq_false heq
        have hih : ∀ i : Fin m, ∀ x y, cs i x → cs i y → x = y := by
          intro i x y hx hy
          have hsub_i : ∀ r, cs i r → geoPremise r :=
            fun r hr => hsub r ((hmem r).mpr ⟨i, hr⟩)
          exact geo_univHier_2_no_pair (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
            (cs i) hsub_i (hprev i) x y hx hy
        rcases (hmem a).mp ha with ⟨ia, hia⟩
        rcases (hmem b).mp hb with ⟨ib, hib⟩
        have hia_ne_ib : ia ≠ ib := fun h => hne (hih ia a b hia (h ▸ hib))
        have hcard2 : HasCardLe c 2 := by
          refine ⟨2, fun i => match i.val with | 0 => a | _ => b, Nat.le_refl 2, ?_⟩
          intro r hr
          rcases (hmem r).mp hr with ⟨ir, hir⟩
          cases m with
          | zero => exact Fin.elim0 ia
          | succ m1 =>
              cases m1 with
              | zero =>
                  have : ia = ib := Fin.ext (by
                    cases ia with | mk va hva =>
                    cases ib with | mk vb hvb =>
                    cases va with
                    | zero =>
                        cases vb with
                        | zero => rfl
                        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hvb))
                    | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hva)))
                  exact False.elim (hia_ne_ib this)
              | succ m2 =>
                  cases m2 with
                  | zero =>
                      cases ir with | mk vr hvr =>
                      cases ia with | mk va hva =>
                      cases ib with | mk vb hvb =>
                      cases va with
                      | zero =>
                          cases vb with
                          | zero => exact False.elim (hia_ne_ib rfl)
                          | succ vb1 =>
                              cases vb1 with
                              | zero =>
                                  cases vr with
                                  | zero => exact ⟨⟨0, by decide⟩, by dsimp; exact (hih ⟨0, by decide⟩ r a hir hia).symm⟩
                                  | succ vr1 =>
                                      cases vr1 with
                                      | zero => exact ⟨⟨1, by decide⟩, by dsimp; exact (hih ⟨1, by decide⟩ r b hir hib).symm⟩
                                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvr)))
                              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb)))
                      | succ va1 =>
                          cases va1 with
                          | zero =>
                              cases vb with
                              | zero =>
                                  cases vr with
                                  | zero => exact ⟨⟨1, by decide⟩, by dsimp; exact (hih ⟨0, by decide⟩ r b hir hib).symm⟩
                                  | succ vr1 =>
                                      cases vr1 with
                                      | zero => exact ⟨⟨0, by decide⟩, by dsimp; exact (hih ⟨1, by decide⟩ r a hir hia).symm⟩
                                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvr)))
                              | succ vb1 =>
                                  cases vb1 with
                                  | zero => exact False.elim (hia_ne_ib rfl)
                                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb)))
                          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hva)))
                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm)))
        exact hne (geo_sub_card2_no_pair hsub hcard2 hint a b ha hb)
      · exact of_decide_eq_true heq

private theorem geoPremise_not_univHier_2 (t : Nat) (ht : 1 ≤ t) :
    ¬ UnivHier GeoColSystem.toRelSystem 2 t geoPremise := by
  intro h
  have h01 := geo_univHier_2_no_pair t ht geoPremise (fun _ hr => hr) h
    ⟨0, by decide⟩ ⟨1, by decide⟩ (show (0 : Nat) < 3 by decide) (show (1 : Nat) < 3 by decide)
  exact absurd (congrArg Fin.val h01) (by decide)

/-! ### Part 4b: Unconditional decidability of `Col3System` -/

private theorem colPoints_diag_12 (p r : Int × Int) : colPoints p p r := by
  unfold colPoints
  rw [Int.sub_self, Int.sub_self, Int.zero_mul, Int.zero_mul]

private theorem colPoints_diag_13 (p q : Int × Int) : colPoints p q p := by
  unfold colPoints
  rw [Int.sub_self, Int.sub_self, Int.mul_zero, Int.mul_zero]

private theorem colPoints_diag_23 (p q : Int × Int) : colPoints p q q := by
  unfold colPoints
  exact Int.mul_comm (q.1 - p.1) (q.2 - p.2)

private theorem colPoints_swap_23 (p q r : Int × Int) :
    colPoints p q r ↔ colPoints p r q := by
  unfold colPoints
  constructor
  · intro h
    rw [Int.mul_comm (r.1 - p.1), Int.mul_comm (r.2 - p.2)]
    exact h.symm
  · intro h
    rw [Int.mul_comm (q.1 - p.1), Int.mul_comm (q.2 - p.2)]
    exact h.symm

private theorem int_sub_tri (x y z : Int) : x - y = (x - z) - (y - z) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm (-z) (-y) z,
    Int.add_left_neg, Int.add_zero]

private theorem int_cancel_left_sub (k u v : Int) : (k - u) - (k - v) = v - u := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_comm (-u) (-k) v,
    ← Int.add_assoc k (-k), Int.add_right_neg, Int.zero_add, Int.add_comm]

private theorem int_det_swap_alg (a b c d : Int) :
    (-a) * (d - b) - (-b) * (c - a) = -(a * d - b * c) := by
  rw [Int.neg_mul, Int.neg_mul, Int.mul_sub, Int.mul_sub,
    Int.neg_sub, Int.neg_sub, Int.neg_sub, Int.mul_comm b a]
  exact int_cancel_left_sub (a * b) (a * d) (b * c)

private theorem int_det_swap_12 (p1 p2 q1 q2 r1 r2 : Int) :
    (p1 - q1) * (r2 - q2) - (p2 - q2) * (r1 - q1) =
    -((q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1)) := by
  rw [int_sub_tri r2 q2 p2, int_sub_tri r1 q1 p1,
    ← Int.neg_sub q1 p1, ← Int.neg_sub q2 p2]
  exact int_det_swap_alg (q1 - p1) (q2 - p2) (r1 - p1) (r2 - p2)

private theorem colPoints_swap_12 (p q r : Int × Int) :
    colPoints p q r ↔ colPoints q p r := by
  unfold colPoints
  constructor
  · intro h
    have h0 : (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0 :=
      Int.sub_eq_zero.mpr h
    have h1 := int_det_swap_12 p.1 p.2 q.1 q.2 r.1 r.2
    rw [h0, Int.neg_zero] at h1
    exact Int.sub_eq_zero.mp h1
  · intro h
    have h0 : (p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1) = 0 :=
      Int.sub_eq_zero.mpr h
    have h1 := int_det_swap_12 q.1 q.2 p.1 p.2 r.1 r.2
    rw [h0, Int.neg_zero] at h1
    exact Int.sub_eq_zero.mp h1

private def isDeg3 (k : Fin 27) : Bool :=
  let i := k.val / 9
  let j := (k.val / 3) % 3
  let m := k.val % 3
  (i == j) || (i == m) || (j == m)

private theorem col3_holds_of_deg (k : Fin 27) (hdeg : isDeg3 k = true)
    (x : Fin 3 → Int × Int) :
    Col3System.holds k x := by
  rcases k with ⟨v, hv⟩
  have hcase : ∀ (a b c : Fin 3),
      (a = b ∨ a = c ∨ b = c) → colPoints (x a) (x b) (x c) := by
    intro a b c h
    rcases h with rfl | rfl | rfl
    · exact colPoints_diag_12 (x a) (x c)
    · exact colPoints_diag_13 (x a) (x b)
    · exact colPoints_diag_23 (x a) (x b)
  unfold Col3System
  dsimp only
  have hi : v / 9 < 3 := Nat.div_lt_of_lt_mul hv
  have hj : (v / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm : v % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [dif_pos hi, dif_pos hj, dif_pos hm]
  apply hcase
  unfold isDeg3 at hdeg
  dsimp only at hdeg
  rw [Bool.or_eq_true, Bool.or_eq_true] at hdeg
  rcases hdeg with (h1 | h2) | h3
  · exact Or.inl (Fin.ext (eq_of_beq h1))
  · exact Or.inr (Or.inl (Fin.ext (eq_of_beq h2)))
  · exact Or.inr (Or.inr (Fin.ext (eq_of_beq h3)))

private theorem col3_holds_iff_of_nondeg (k : Fin 27) (hnd : isDeg3 k = false)
    (x : Fin 3 → Int × Int) :
    Col3System.holds k x ↔
      colPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) := by
  rcases k with ⟨v, hv⟩
  unfold Col3System
  dsimp only
  have hi : v / 9 < 3 := Nat.div_lt_of_lt_mul hv
  have hj : (v / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hm : v % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [dif_pos hi, dif_pos hj, dif_pos hm]
  unfold isDeg3 at hnd
  dsimp only at hnd
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hnd
  rcases hnd with ⟨⟨hij, him⟩, hjm⟩
  generalize ha : (⟨v / 9, hi⟩ : Fin 3) = a
  generalize hb : (⟨(v / 3) % 3, hj⟩ : Fin 3) = b
  generalize hc : (⟨v % 3, hm⟩ : Fin 3) = c
  have hab : a.val ≠ b.val := by
    rw [← ha, ← hb]
    intro heq
    have : (v / 9 == (v / 3) % 3) = true := beq_iff_eq.mpr heq
    rw [this] at hij
    exact Bool.noConfusion hij
  have hac : a.val ≠ c.val := by
    rw [← ha, ← hc]
    intro heq
    have : (v / 9 == v % 3) = true := beq_iff_eq.mpr heq
    rw [this] at him
    exact Bool.noConfusion him
  have hbc : b.val ≠ c.val := by
    rw [← hb, ← hc]
    intro heq
    have : ((v / 3) % 3 == v % 3) = true := beq_iff_eq.mpr heq
    rw [this] at hjm
    exact Bool.noConfusion hjm
  rcases a with ⟨va, hva⟩; rcases b with ⟨vb, hvb⟩; rcases c with ⟨vc, hvc⟩
  cases va with
  | zero =>
      cases vb with
      | zero => exact False.elim (hab rfl)
      | succ vb1 =>
          cases vb1 with
          | zero =>
              cases vc with
              | zero => exact False.elim (hac rfl)
              | succ vc1 =>
                  cases vc1 with
                  | zero => exact False.elim (hbc rfl)
                  | succ vc2 =>
                      cases vc2 with
                      | zero => exact Iff.rfl
                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
          | succ vb2 =>
              cases vb2 with
              | zero =>
                  cases vc with
                  | zero => exact False.elim (hac rfl)
                  | succ vc1 =>
                      cases vc1 with
                      | zero => exact colPoints_swap_23 _ _ _
                      | succ vc2 =>
                          cases vc2 with
                          | zero => exact False.elim (hbc rfl)
                          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb))))
  | succ va1 =>
      cases va1 with
      | zero =>
          cases vb with
          | zero =>
              cases vc with
              | zero => exact False.elim (hbc rfl)
              | succ vc1 =>
                  cases vc1 with
                  | zero => exact False.elim (hac rfl)
                  | succ vc2 =>
                      cases vc2 with
                      | zero => exact (colPoints_swap_12 _ _ _).symm
                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
          | succ vb1 =>
              cases vb1 with
              | zero => exact False.elim (hab rfl)
              | succ vb2 =>
                  cases vb2 with
                  | zero =>
                      cases vc with
                      | zero => exact (colPoints_swap_23 _ _ _).trans (colPoints_swap_12 _ _ _).symm
                      | succ vc1 =>
                          cases vc1 with
                          | zero => exact False.elim (hac rfl)
                          | succ vc2 =>
                              cases vc2 with
                              | zero => exact False.elim (hbc rfl)
                              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
                  | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb))))
      | succ va2 =>
          cases va2 with
          | zero =>
              cases vb with
              | zero =>
                  cases vc with
                  | zero => exact False.elim (hbc rfl)
                  | succ vc1 =>
                      cases vc1 with
                      | zero => exact (colPoints_swap_12 _ _ _).trans (colPoints_swap_23 _ _ _)
                      | succ vc2 =>
                          cases vc2 with
                          | zero => exact False.elim (hac rfl)
                          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
              | succ vb1 =>
                  cases vb1 with
                  | zero =>
                      cases vc with
                      | zero =>
                          exact (colPoints_swap_23 _ _ _).trans ((colPoints_swap_12 _ _ _).trans (colPoints_swap_23 _ _ _))
                      | succ vc1 =>
                          cases vc1 with
                          | zero => exact False.elim (hbc rfl)
                          | succ vc2 =>
                              cases vc2 with
                              | zero => exact False.elim (hac rfl)
                              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvc))))
                  | succ vb2 =>
                      cases vb2 with
                      | zero => exact False.elim (hab rfl)
                      | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvb))))
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hva))))

private def nonCol3Pts : Fin 3 → Int × Int
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)

private theorem nonCol3Pts_not_col :
    ¬ colPoints (nonCol3Pts ⟨0, by decide⟩) (nonCol3Pts ⟨1, by decide⟩)
      (nonCol3Pts ⟨2, by decide⟩) := by
  intro h
  have h1 : (1 - 0 : Int) * (1 - 0) = (0 - 0) * (0 - 0) := h
  exact absurd h1 (by decide)

private def hasNonDeg3 (c : FinConf 27) : Bool :=
  (List.finRange 27).any (fun k => c k && !isDeg3 k)

private def decCol3Ent (a b : FinConf 27) : Bool :=
  !hasNonDeg3 b || hasNonDeg3 a

private theorem decCol3Ent_iff (a b : FinConf 27) :
    decCol3Ent a b = true ↔ FinEntails Col3System a b := by
  unfold decCol3Ent
  constructor
  · intro h x hax k hbk
    cases hdeg : isDeg3 k
    · have hnd_b : hasNonDeg3 b = true := by
        unfold hasNonDeg3
        apply List.any_eq_true.mpr
        refine ⟨k, List.mem_finRange k, ?_⟩
        rw [hbk, hdeg]
        rfl
      rw [hnd_b] at h
      have hnd_a : hasNonDeg3 a = true := by simpa using h
      rcases List.any_eq_true.mp hnd_a with ⟨k0, _, hk0⟩
      rw [Bool.and_eq_true] at hk0
      have hk0_deg : isDeg3 k0 = false := by
        cases hd0 : isDeg3 k0
        · rfl
        · rw [hd0] at hk0; exact Bool.noConfusion hk0.2
      have hcol := (col3_holds_iff_of_nondeg k0 hk0_deg x).mp (hax k0 hk0.1)
      exact (col3_holds_iff_of_nondeg k hdeg x).mpr hcol
    · exact col3_holds_of_deg k hdeg x
  · intro hent
    cases hnd_b : hasNonDeg3 b
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      cases hnd_a : hasNonDeg3 a
      · exfalso
        rcases List.any_eq_true.mp hnd_b with ⟨kb, _, hkb⟩
        rw [Bool.and_eq_true] at hkb
        have hkb_deg : isDeg3 kb = false := by
          cases hdb : isDeg3 kb
          · rfl
          · rw [hdb] at hkb; exact Bool.noConfusion hkb.2
        have hax : ∀ k, a k = true → Col3System.holds k nonCol3Pts := by
          intro k hak
          cases hdk : isDeg3 k
          · exfalso
            have : hasNonDeg3 a = true := by
              unfold hasNonDeg3
              apply List.any_eq_true.mpr
              refine ⟨k, List.mem_finRange k, ?_⟩
              rw [hak, hdk]
              rfl
            rw [this] at hnd_a
            exact Bool.noConfusion hnd_a
          · exact col3_holds_of_deg k hdk nonCol3Pts
        have hkb_holds := hent nonCol3Pts hax kb hkb.1
        exact nonCol3Pts_not_col ((col3_holds_iff_of_nondeg kb hkb_deg nonCol3Pts).mp hkb_holds)
      · rfl

end OMA.S_mo_427884

theorem OMA.solution : type_of% @OMA.S_mo_427884.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro I L R
    exact ⟨fun _ _ h => OMA.S_mo_427884.simp_sound_and_max h,
      fun r => OMA.S_mo_427884.singleton_interesting R r,
      fun c r hcr hint c' hsub hc'r =>
        OMA.S_mo_427884.interesting_minimal R c r hcr hint c' hsub hc'r⟩
  · -- Part 2
    intro N I L R
    refine ⟨fun c d => OMA.S_mo_427884.isSimp_iff_finIsSimp R c d, ?_⟩
    intro decEnt hdec
    exact ⟨⟨OMA.S_mo_427884.decFinIsInteresting decEnt,
        fun c => OMA.S_mo_427884.decFinIsInteresting_iff hdec c⟩,
      fun n1 n2 _ _ => ⟨OMA.S_mo_427884.decFinUnivHier decEnt n1 n2,
        fun c => OMA.S_mo_427884.decFinUnivHier_iff hdec n1 n2 c⟩⟩
  · -- Part 3
    refine ⟨fun _ _ R n1 t c hn1 ht h => OMA.S_mo_427884.univHier_mono R n1 t c hn1 ht h,
      fun _ _ R t c ht => OMA.S_mo_427884.univHier_one_collapse R t c ht,
      fun _ _ _ R n1 c hN => OMA.S_mo_427884.univHier_fin_exhaust R n1 c hN⟩
  · -- Part 4
    refine ⟨⟨OMA.S_mo_427884.geoPremise_entails_conclusion,
        OMA.S_mo_427884.geoPremise_interesting,
        OMA.S_mo_427884.geoPremise_univHier_3_1,
        fun t ht => OMA.S_mo_427884.geoPremise_not_univHier_2 t ht⟩,
      ⟨OMA.S_mo_427884.decCol3Ent, OMA.S_mo_427884.decCol3Ent_iff⟩,
      ⟨OMA.S_mo_427884.decFinIsInteresting OMA.S_mo_427884.decCol3Ent,
        fun c => OMA.S_mo_427884.decFinIsInteresting_iff OMA.S_mo_427884.decCol3Ent_iff c⟩,
      fun n1 n2 _ _ =>
        ⟨OMA.S_mo_427884.decFinUnivHier OMA.S_mo_427884.decCol3Ent n1 n2,
          fun c => OMA.S_mo_427884.decFinUnivHier_iff OMA.S_mo_427884.decCol3Ent_iff n1 n2 c⟩⟩
