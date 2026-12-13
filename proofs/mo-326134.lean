import OMAStatements.S_mo_326134

private lemma rel_symm {A : Type} (U : A → Prop) {a b : Bool × A}
    (h : a = b ∨ (a.2 = b.2 ∧ U a.2)) : b = a ∨ (b.2 = a.2 ∧ U b.2) := by
  rcases h with rfl | ⟨h2, hu⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h2.symm, h2 ▸ hu⟩

private lemma rel_trans {A : Type} (U : A → Prop) {a b c : Bool × A}
    (hab : a = b ∨ (a.2 = b.2 ∧ U a.2))
    (hbc : b = c ∨ (b.2 = c.2 ∧ U b.2)) :
    a = c ∨ (a.2 = c.2 ∧ U a.2) := by
  rcases hab with rfl | ⟨h1, hu1⟩
  · exact hbc
  · rcases hbc with rfl | ⟨h2, _⟩
    · exact Or.inr ⟨h1, hu1⟩
    · exact Or.inr ⟨h1.trans h2, hu1⟩

private lemma quot_rel_exact {A : Type} (U : A → Prop) {a b : Bool × A}
    (h : Quot.mk (fun x y : Bool × A => x = y ∨ (x.2 = y.2 ∧ U x.2)) a =
         Quot.mk (fun x y : Bool × A => x = y ∨ (x.2 = y.2 ∧ U x.2)) b) :
    a = b ∨ (a.2 = b.2 ∧ U a.2) := by
  let Rel : (Bool × A) → (Bool × A) → Prop := fun x y => x = y ∨ (x.2 = y.2 ∧ U x.2)
  let P : Quot Rel → Prop :=
    Quot.lift (fun x => Rel a x) (fun x y hxy =>
      propext ⟨fun hax => rel_trans U hax hxy, fun hay => rel_trans U hay (rel_symm U hxy)⟩)
  have ha : P (Quot.mk Rel a) := Or.inl rfl
  have hb : P (Quot.mk Rel b) := h ▸ ha
  exact hb

private def listMax : List Nat → Nat
  | [] => 0
  | a :: t => max a (listMax t)

private lemma le_listMax : ∀ (L : List Nat) (n : Nat), n ∈ L → n ≤ listMax L
  | [], _, h => nomatch h
  | a :: t, n, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · exact Nat.le_max_left n (listMax t)
    · exact Nat.le_trans (le_listMax t n ht) (Nat.le_max_right a (listMax t))

theorem OMA.solution : type_of% @OMA.S_mo_326134.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ========================================================================
    -- (1) Structural properties of Property (P)
    -- ========================================================================
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1a) Affine implies (P)
      intro X Y AffX AffY f haff V hV
      exact ⟨fun x => V (f x), haff V hV, fun _ h => h⟩
    · -- (1b) (P) is closed under composition
      intro X Y Z AffX AffY AffZ f g hf hg W hW
      obtain ⟨V, hVaff, hWV⟩ := hg W hW
      obtain ⟨U, hUaff, hVU⟩ := hf V hVaff
      exact ⟨U, hUaff, fun x hx => hVU x (hWV (f x) hx)⟩
    · -- (1c) Over an affine target Y, f satisfies (P) iff X is affine
      intro X Y AffX AffY f hext hYaff
      constructor
      · intro hf
        obtain ⟨U, hUaff, hUall⟩ := hf (fun _ => True) hYaff
        exact hext U (fun _ => True) (fun x => ⟨fun _ => trivial, fun _ => hUall x trivial⟩) hUaff
      · intro hXaff V _
        exact ⟨fun _ => True, hXaff, fun _ _ => trivial⟩
    · -- (1d) (P) + quasi-compact implies quasi-affine
      intro X Y OpenX AffX OpenY AffY f hAffOpen hCont _ hf hQC V hV
      obtain ⟨U, hUaff, hVU⟩ := hf V hV
      exact ⟨U, hUaff, hCont V (hAffOpen V hV), hVU, hQC V hV⟩
  · -- ========================================================================
    -- (2) Concrete separations via Spec(K[x, y]) and U = D(x) ∪ D(y) = 𝔸²_K \ {0}
    -- ========================================================================
    intro K zeroK oneK addK mulK hadd_zero_l hmul_zero_l hmul_zero_r hone_ne_zero hdom
      Poly2 FinPoly zeroP oneP xPoly yPoly addP mulP IsPrimeP SpecA2 U_punct
      LocX LocY LocXY FinLocX FinLocY toLocX toLocY locXtoXY locYtoXY
    have hm0_prime : IsPrimeP (fun p => p (0, 0) = zeroK) := by
      refine ⟨rfl, hone_ne_zero, fun p q hp hq => ?_, fun p q => ?_⟩
      · dsimp only [addP]
        rw [hp, hq, hadd_zero_l]
      · have hmul0 : mulP p q (0, 0) = mulK (p (0, 0)) (q (0, 0)) := by
          dsimp only [mulP]
          simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
          rw [hadd_zero_l, hadd_zero_l]
        dsimp only
        rw [hmul0]
        constructor
        · exact hdom (p (0, 0)) (q (0, 0))
        · intro h
          rcases h with hp | hq
          · rw [hp, hmul_zero_l]
          · rw [hq, hmul_zero_r]
    refine ⟨?_, ?_⟩
    · -- (2a) Algebraic Hartogs' lemma + origin 𝔪₀ ∈ Spec(K[x, y]) \ U
      refine ⟨?_, ?_, ?_⟩
      · intro p
        funext ⟨i, j⟩
        dsimp only [locXtoXY, locYtoXY, toLocX, toLocY]
        by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
        · rw [if_pos hj, if_pos hi, if_pos hi, if_pos hj]
        · rw [if_neg hj, if_pos hi, if_neg hj]
        · rw [if_pos hj, if_neg hi, if_neg hi]
        · rw [if_neg hj, if_neg hi]
      · intro s t hst
        let p : Poly2 := fun ij => s (Int.ofNat ij.1, ij.2)
        have hpx : toLocX p = s := by
          funext ⟨i, j⟩
          dsimp only [toLocX, p]
          by_cases hi : 0 ≤ i
          · rw [if_pos hi]
            have hi' : Int.ofNat i.toNat = i := Int.toNat_of_nonneg hi
            rw [hi']
          · rw [if_neg hi]
            have h1 := congrFun hst (i, Int.ofNat j)
            dsimp only [locXtoXY, locYtoXY] at h1
            have hj0 : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
            rw [if_pos hj0, if_neg hi] at h1
            have hj' : (Int.ofNat j).toNat = j := rfl
            rw [hj'] at h1
            exact h1.symm
        have hpy : toLocY p = t := by
          funext ⟨i, j⟩
          dsimp only [toLocY, p]
          by_cases hj : 0 ≤ j
          · rw [if_pos hj]
            have h1 := congrFun hst (Int.ofNat i, j)
            dsimp only [locXtoXY, locYtoXY] at h1
            have hi0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
            rw [if_pos hj, if_pos hi0] at h1
            have hi' : (Int.ofNat i).toNat = i := rfl
            rw [hi'] at h1
            exact h1
          · rw [if_neg hj]
            have h1 := congrFun hst (Int.ofNat i, j)
            dsimp only [locXtoXY, locYtoXY] at h1
            have hi0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
            rw [if_neg hj, if_pos hi0] at h1
            have hi' : (Int.ofNat i).toNat = i := rfl
            rw [hi'] at h1
            exact h1
        refine ⟨p, hpx, hpy, fun q hqx _ => ?_, fun ⟨Nx, hNx⟩ ⟨Ny, hNy⟩ => ?_⟩
        · funext ⟨i, j⟩
          have h1 := congrFun (hqx.trans hpx.symm) (Int.ofNat i, j)
          dsimp only [toLocX] at h1
          have hi0 : (0 : Int) ≤ Int.ofNat i := Int.natCast_nonneg i
          rw [if_pos hi0, if_pos hi0] at h1
          have hi' : (Int.ofNat i).toNat = i := rfl
          rwa [hi'] at h1
        · refine ⟨max Nx Ny, fun i j hij => ?_⟩
          rcases hij with hi | hj
          · exact hNx (Int.ofNat i) j (Or.inl (Nat.lt_of_le_of_lt (Nat.le_max_left Nx Ny) hi))
          · have h1 := congrFun hpy (i, Int.ofNat j)
            dsimp only [toLocY] at h1
            have hj0 : (0 : Int) ≤ Int.ofNat j := Int.natCast_nonneg j
            rw [if_pos hj0] at h1
            have hj' : (Int.ofNat j).toNat = j := rfl
            rw [hj'] at h1
            rw [h1]
            exact hNy i (Int.ofNat j) (Or.inr (Nat.lt_of_le_of_lt (Nat.le_max_right Nx Ny) hj))
      · refine ⟨⟨fun p => p (0, 0) = zeroK, hm0_prime⟩, ?_⟩
        intro hU
        rcases hU with hx | hy
        · exact hx (by dsimp only [xPoly]; rfl)
        · exact hy (by dsimp only [yPoly]; rfl)
    · -- (2b) Glued affine plane with doubled origin
      intro Rel Y_dbl chart1 chart2 V₂
      refine ⟨?_, ?_, ?_⟩
      · intro P Q hPQ
        have hrel := quot_rel_exact U_punct hPQ
        rcases hrel with h | ⟨h2, _⟩
        · exact congrArg Prod.snd h
        · exact h2
      · intro P
        constructor
        · rintro ⟨Q, hQ⟩
          have hrel := quot_rel_exact U_punct hQ
          rcases hrel with h | ⟨h2, hu⟩
          · exact nomatch (congrArg Prod.fst h)
          · dsimp only at h2 hu; exact h2 ▸ hu
        · intro hUP
          exact ⟨P, Quot.sound (Or.inr ⟨rfl, hUP⟩)⟩
      · refine ⟨⟨fun p => p (0, 0) = zeroK, hm0_prime⟩, ?_⟩
        rintro ⟨Q, hQ⟩
        have hrel := quot_rel_exact U_punct hQ
        rcases hrel with h | ⟨h2, hu⟩
        · exact nomatch (congrArg Prod.fst h)
        · dsimp only at h2 hu
          have hU : U_punct ⟨fun p => p (0, 0) = zeroK, hm0_prime⟩ := h2 ▸ hu
          rcases hU with hx | hy
          · exact hx (by dsimp only [xPoly]; rfl)
          · exact hy (by dsimp only [yPoly]; rfl)
  · -- ========================================================================
    -- (3) Concrete separation (P) ⇏ quasi-compact / quasi-affine via Spec(∏ 𝔽₂)
    -- ========================================================================
    intro R zeroR oneR addR mulR IsPrimeR SpecR D idem pt W
    have hpt_prime : ∀ n : Nat, IsPrimeR (pt n) := by
      intro n
      refine ⟨rfl, by intro h; exact Bool.noConfusion h, fun a b ha hb => ?_, fun a b => ?_⟩
      · dsimp only [pt, addR]; rw [ha, hb]; rfl
      · dsimp only [pt, mulR]
        cases ha : a n <;> cases hb : b n <;> simp
    let pn : Nat → SpecR := fun n => ⟨pt n, hpt_prime n⟩
    have hD_eq : ∀ n : Nat, ∀ P : SpecR, D (idem n) P ↔ P = pn n := by
      intro n P
      constructor
      · intro hnot
        apply Subtype.ext
        funext s
        apply propext
        dsimp only [pn, pt]
        cases hs : s n
        · constructor
          · intro _; rfl
          · intro _
            have hmul0 : mulR s (idem n) = zeroR := by
              funext k
              dsimp only [mulR, idem, zeroR]
              by_cases hk : k = n
              · subst hk; rw [hs]; rfl
              · rw [decide_eq_false hk]; simp
            have hP0 : P.1 (mulR s (idem n)) := hmul0 ▸ P.2.1
            rcases (P.2.2.2.2 s (idem n)).mp hP0 with hPs | hPe
            · exact hPs
            · exact absurd hPe hnot
        · constructor
          · intro hPs
            let t : R := addR oneR s
            have ht0 : mulR t (idem n) = zeroR := by
              funext k
              dsimp only [mulR, t, addR, oneR, idem, zeroR]
              by_cases hk : k = n
              · subst hk; rw [hs]; rfl
              · rw [decide_eq_false hk]; simp
            have hPt0 : P.1 (mulR t (idem n)) := ht0 ▸ P.2.1
            have hPt : P.1 t := by
              rcases (P.2.2.2.2 t (idem n)).mp hPt0 with h | h
              · exact h
              · exact absurd h hnot
            have hP1 : P.1 (addR s t) := P.2.2.2.1 s t hPs hPt
            have hst1 : addR s t = oneR := by
              funext k
              dsimp only [addR, t, oneR]
              cases s k <;> rfl
            exact absurd (hst1 ▸ hP1) P.2.2.1
          · intro h; exact Bool.noConfusion h
      · intro hEq
        subst hEq
        intro h
        dsimp only [pn, pt, idem] at h
        rw [decide_eq_true rfl] at h
        exact Bool.noConfusion h
    have hW_nqc : ∀ L : List Nat, ∃ P : SpecR, W P ∧ ∀ n ∈ L, ¬ D (idem n) P := by
      intro L
      let m := listMax L + 1
      refine ⟨pn m, ⟨m, (hD_eq m (pn m)).mpr rfl⟩, fun n hn hDn => ?_⟩
      have heq : pn m = pn n := (hD_eq n (pn m)).mp hDn
      have hle : n ≤ listMax L := le_listMax L n hn
      have hne : m ≠ n := by omega
      have hpt_eq : pt m (idem n) = pt n (idem n) := congrFun (congrArg Subtype.val heq) (idem n)
      have hm_true : pt m (idem n) := by
        dsimp only [pt, idem]; exact decide_eq_false hne
      have hn_true : pt n (idem n) := hpt_eq ▸ hm_true
      dsimp only [pt, idem] at hn_true
      rw [decide_eq_true rfl] at hn_true
      exact Bool.noConfusion hn_true
    refine ⟨fun n => ⟨pn n, rfl, hD_eq n⟩, hW_nqc, ?_⟩
    · intro Rel Y chart1 chart2 V₂
      have hV2_iff : ∀ P : SpecR, V₂ (chart1 P) ↔ W P := by
        intro P
        constructor
        · rintro ⟨Q, hQ⟩
          have hrel := quot_rel_exact W hQ
          rcases hrel with h | ⟨h2, hu⟩
          · exact nomatch (congrArg Prod.fst h)
          · dsimp only at h2 hu; exact h2 ▸ hu
        · intro hWP
          exact ⟨P, Quot.sound (Or.inr ⟨rfl, hWP⟩)⟩
      refine ⟨?_, hV2_iff, ?_⟩
      · intro P Q hPQ
        have hrel := quot_rel_exact W hPQ
        rcases hrel with h | ⟨h2, _⟩
        · exact congrArg Prod.snd h
        · exact h2
      · intro L
        obtain ⟨P, hWP, hnot⟩ := hW_nqc L
        exact ⟨P, (hV2_iff P).mpr hWP, hnot⟩
  · -- ========================================================================
    -- (4) Pushforward stalk computation on a single affine chart
    -- ========================================================================
    intro X Y OpenY AffX AffY f hInter hAffOpen hPropP Sec res hres_id hres_comp y V₀ hV₀aff hV₀y
    obtain ⟨U₀, hU₀aff, hU₀sub⟩ := hPropP V₀ hV₀aff
    have hV₀open : OpenY V₀ := hAffOpen V₀ hV₀aff
    refine ⟨U₀, hU₀aff, hU₀sub, ?_⟩
    intro FullPair FullEq ChartPair ChartEq
    let toChartRaw : FullPair → ChartPair := fun ⟨⟨V, hVo, hVy⟩, s⟩ =>
      ⟨⟨fun z => V z ∧ V₀ z, hInter V V₀ hVo hV₀open, ⟨hVy, hV₀y⟩, fun _ h => h.2⟩,
       res (fun _ h => h.1) s⟩
    let toChart : Quot FullEq → Quot ChartEq :=
      Quot.lift (fun p => Quot.mk ChartEq (toChartRaw p)) (by
        intro ⟨⟨V₁, hV₁o, hV₁y⟩, s₁⟩ ⟨⟨V₂, hV₂o, hV₂y⟩, s₂⟩ ⟨W, hWo, hWy, hW1, hW2, heq⟩
        apply Quot.sound
        refine ⟨fun z => W z ∧ V₀ z, hInter W V₀ hWo hV₀open, ⟨hWy, hV₀y⟩,
          fun z hz => ⟨hW1 z hz.1, hz.2⟩, fun z hz => ⟨hW2 z hz.1, hz.2⟩, ?_⟩
        dsimp only [toChartRaw]
        rw [hres_comp, hres_comp]
        have h1 : res (fun x hx => hW1 (f x) hx.1) s₁ =
            res (fun x (hx : W (f x) ∧ V₀ (f x)) => hx.1) (res (fun x hx => hW1 (f x) hx) s₁) :=
          (hres_comp _ _ _ _ _ s₁).symm
        have h2 : res (fun x hx => hW2 (f x) hx.1) s₂ =
            res (fun x (hx : W (f x) ∧ V₀ (f x)) => hx.1) (res (fun x hx => hW2 (f x) hx) s₂) :=
          (hres_comp _ _ _ _ _ s₂).symm
        rw [h1, h2, heq])
    let ofChartRaw : ChartPair → FullPair := fun ⟨⟨V, hVo, hVy, _⟩, s⟩ =>
      ⟨⟨V, hVo, hVy⟩, s⟩
    let ofChart : Quot ChartEq → Quot FullEq :=
      Quot.lift (fun p => Quot.mk FullEq (ofChartRaw p)) (by
        intro ⟨⟨V₁, hV₁o, hV₁y, _⟩, s₁⟩ ⟨⟨V₂, hV₂o, hV₂y, _⟩, s₂⟩ ⟨W, hWo, hWy, hW1, hW2, heq⟩
        apply Quot.sound
        exact ⟨W, hWo, hWy, hW1, hW2, heq⟩)
    refine ⟨toChart, ofChart, ?_, ?_⟩
    · intro g
      induction g using Quot.ind with
      | _ p =>
        rcases p with ⟨⟨V, hVo, hVy⟩, s⟩
        apply Quot.sound
        refine ⟨fun z => V z ∧ V₀ z, hInter V V₀ hVo hV₀open, ⟨hVy, hV₀y⟩,
          fun _ h => h, fun _ h => h.1, ?_⟩
        exact hres_id _ _
    · intro g
      induction g using Quot.ind with
      | _ p =>
        rcases p with ⟨⟨V, hVo, hVy, hVsub⟩, s⟩
        apply Quot.sound
        refine ⟨fun z => V z ∧ V₀ z, hInter V V₀ hVo hV₀open, ⟨hVy, hV₀y⟩,
          fun _ h => h, fun _ h => h.1, ?_⟩
        exact hres_id _ _

