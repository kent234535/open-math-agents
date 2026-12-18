import OMAStatements.S_mo_297096
import Mathlib.Init

/-!
# Proof of MathOverflow 297096: Fake and Weak Cardinals

All helper definitions and lemmas are `private` and 100% reachable from `OMA.solution`.
-/

namespace OMA.P_mo_297096

open OMA.S_mo_297096

/-! ### Part 1: Weak ⇒ Fake & Regularity Characterization of `κ^{<κ} = κ` -/

private theorem weak_implies_fake (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord)
    (h : IsWeakWitness O M κ lam) : IsFakeWitness O M κ lam :=
  h.1

private theorem bounded_of_regular_map (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop)
    {κ θ : O.Ord} (hreg : IsRegularIn O M κ) (hθ : O.lt θ κ)
    {g : O.Ord → O.Ord} (hgM : M g) (hg_lt : ∀ x : O.Ord, O.lt x θ → O.lt (g x) κ) :
    ∃ α : O.Ord, O.lt α κ ∧ ∀ x : O.Ord, O.lt x θ → O.lt (g x) α := by
  have hncof : ¬ IsCofinalMap O M θ κ := hreg.2 θ hθ
  have hnot_all : ¬ (∀ y : O.Ord, O.lt y κ → ∃ x : O.Ord, O.lt x θ ∧ ¬ O.lt (g x) y) := by
    intro hall
    exact hncof ⟨g, hgM, hg_lt, hall⟩
  exact Classical.byContradiction fun hnone => by
    apply hnot_all
    intro y hy
    exact Classical.byContradiction fun hno_x => by
      apply hnone
      refine ⟨y, hy, ?_⟩
      intro x hx
      exact Classical.byContradiction fun hnotlt => hno_x ⟨x, hx, hnotlt⟩

private theorem regularity_kappa_lt_kappa_iff (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop)
    (κ : O.Ord) (hreg : IsRegularIn O M κ) (P : PairingOn O κ) :
    KappaLtKappaEq O M κ ↔ BoundedExpLe O M κ := by
  constructor
  · rintro ⟨enum, henum⟩ θ α hθ hα
    refine ⟨enum, fun g hgM hglt => ?_⟩
    exact henum θ hθ g hgM (fun x hx => O.lt_trans (hglt x hx) hα)
  · intro hbdd
    let enumOf : O.Ord → O.Ord → (O.Ord → O.Ord → O.Ord) := fun θ α =>
      @dite _ (O.lt θ κ ∧ O.lt α κ) (Classical.propDecidable _)
        (fun h => Classical.choose (hbdd θ α h.1 h.2))
        (fun _ => fun _ _ => O.zero)
    let bigEnum : O.Ord → O.Ord → O.Ord := fun z x =>
      enumOf (P.fst (P.fst z)) (P.snd (P.fst z)) (P.snd z) x
    refine ⟨bigEnum, fun θ hθ g hgM hglt => ?_⟩
    rcases bounded_of_regular_map O M hreg hθ hgM hglt with ⟨α, hα, hgα⟩
    have hspec := Classical.choose_spec (hbdd θ α hθ hα)
    rcases hspec g hgM hgα with ⟨ξ, hξ, hξ_eq⟩
    let z : O.Ord := P.pair (P.pair θ α) ξ
    have hθα : O.lt (P.pair θ α) κ := P.pair_lt hθ hα
    refine ⟨z, P.pair_lt hθα hξ, fun x hx => ?_⟩
    dsimp only [bigEnum, z]
    rw [P.fst_pair hθα hξ, P.snd_pair hθα hξ, P.fst_pair hθ hα, P.snd_pair hθ hα]
    dsimp only [enumOf]
    rw [dif_pos (And.intro hθ hα)]
    exact hξ_eq x hx

/-! ### Part 2: Collapse-Preserving Inner-Model Transfer -/

private theorem surjOn_mono {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {α β : O.Ord} (h : SurjOn O N α β) : SurjOn O M α β := by
  rcases h with ⟨f, hfN, hsurj⟩
  exact ⟨f, hsub f hfN, hsurj⟩

private theorem isCofinalMap_mono {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {θ κ : O.Ord} (h : IsCofinalMap O N θ κ) :
    IsCofinalMap O M θ κ := by
  rcases h with ⟨f, hfN, hlt, hcof⟩
  exact ⟨f, hsub f hfN, hlt, hcof⟩

private theorem isCardIn_downward {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {κ : O.Ord} (h : IsCardIn O M κ) : IsCardIn O N κ :=
  ⟨h.1, fun α hα hsurj => h.2 α hα (surjOn_mono hsub hsurj)⟩

private theorem isRegularIn_downward {O : OrdStruct} {N M : (O.Ord → O.Ord) → Prop}
    (hsub : ∀ f, N f → M f) {κ : O.Ord} (h : IsRegularIn O M κ) : IsRegularIn O N κ :=
  ⟨isCardIn_downward hsub h.1, fun θ hθ hcof => h.2 θ hθ (isCofinalMap_mono hsub hcof)⟩

private theorem inner_model_transfer (O : OrdStruct) (M N : (O.Ord → O.Ord) → Prop)
    (κ lam : O.Ord) (hsub : ∀ f, N f → M f) (hfake : IsFakeWitness O M κ lam)
    (hcoll : ∀ α : O.Ord, O.lt κ α → O.lt α lam → SurjOn O N κ α) :
    IsFakeWitness O N κ lam ∧
      (PairingOn O κ → BoundedExpLe O N κ → IsWeakWitness O N κ lam) := by
  have hregN : IsRegularIn O N κ := isRegularIn_downward hsub hfake.2
  have hfakeN : IsFakeWitness O N κ lam :=
    ⟨⟨hfake.1.1, hregN.1, hcoll⟩, hregN⟩
  refine ⟨hfakeN, fun P hbdd => ?_⟩
  exact ⟨hfakeN, (regularity_kappa_lt_kappa_iff O N κ hregN P).mpr hbdd⟩

/-! ### Part 3: Singular-Predecessor Dichotomy & Covering Obstruction -/

private theorem singular_predecessor_dichotomy (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop)
    (μ lam κ : O.Ord) (hsub : ∀ f, M f → V f) (hsucc : IsSuccOf O V lam μ)
    (hsing : IsSingularIn O V μ) (hfake : IsFakeWitness O M κ lam) :
    (κ = μ ∧ ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O V θ μ ∧ ¬ IsCofinalMap O M θ μ) ∨
    (O.lt μ κ ∧ O.lt κ lam ∧ SurjOn O V μ κ ∧ ¬ SurjOn O M μ κ) := by
  rcases O.lt_trichotomy κ μ with hlt | rfl | hgt
  · exfalso
    have hsurjM : SurjOn O M κ μ := hfake.1.2.2 μ hlt hsucc.2.1
    have hsurjV : SurjOn O V κ μ := surjOn_mono hsub hsurjM
    exact hsing.1.2 κ hlt hsurjV
  · left
    rcases hsing.2 with ⟨θ, hθ, hcofV⟩
    exact ⟨rfl, θ, hθ, hcofV, hfake.2.2 θ hθ⟩
  · right
    have hκ_lam : O.lt κ lam := hfake.1.1
    have hsurjV : SurjOn O V μ κ := hsucc.2.2.2 κ hgt hκ_lam
    have hnsurjM : ¬ SurjOn O M μ κ := hfake.1.2.1.2 μ hgt
    exact ⟨hgt, hκ_lam, hsurjV, hnsurjM⟩

private theorem singular_predecessor_obstruction (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop)
    (μ lam : O.Ord) (hsub : ∀ f, M f → V f) (hsucc : IsSuccOf O V lam μ)
    (hcofM : ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O M θ μ)
    (hcollM : ∀ α : O.Ord, O.lt μ α → O.lt α lam → SurjOn O M μ α)
    (κ : O.Ord) :
    ¬ IsFakeWitness O M κ lam ∧ ¬ IsWeakWitness O M κ lam := by
  have hsingV : IsSingularIn O V μ := by
    rcases hcofM with ⟨θ, hθ, hcof⟩
    exact ⟨hsucc.2.2.1, θ, hθ, isCofinalMap_mono hsub hcof⟩
  have hnotFake : ¬ IsFakeWitness O M κ lam := by
    intro hfake
    rcases singular_predecessor_dichotomy O V M μ lam κ hsub hsucc hsingV hfake with
      ⟨rfl, _⟩ | ⟨hgt, hκ_lam, _, hnsurjM⟩
    · rcases hcofM with ⟨θ, hθ, hcof⟩
      exact hfake.2.2 θ hθ hcof
    · exact hnsurjM (hcollM κ hgt hκ_lam)
  exact ⟨hnotFake, fun hweak => hnotFake hweak.1⟩

/-! ### Part 4: Exactness at `ω`, Concrete Non-Vacuity, and Cantor Separation -/

private theorem lt_two_pow : ∀ h : Nat, h < 2 ^ h
  | 0 => by omega
  | h + 1 => by
    have ih := lt_two_pow h
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by
      rw [Nat.pow_succ]; omega
    omega

private def encodeCons (h t : Nat) : Nat :=
  (2 * t + 1) * 2 ^ h

private theorem encodeCons_pos (h t : Nat) : 0 < encodeCons h t :=
  Nat.mul_pos (by omega) (Nat.two_pow_pos h)

private theorem lt_encodeCons_succ (h t : Nat) : h < encodeCons h t + 1 := by
  have h1 : h < 2 ^ h := lt_two_pow h
  have h2 : 2 ^ h ≤ encodeCons h t := by
    dsimp only [encodeCons]
    calc 2 ^ h = 1 * 2 ^ h := (Nat.one_mul _).symm
      _ ≤ (2 * t + 1) * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) (by omega)
  omega

private def decodePairFuel : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, c =>
    if c = 0 then (0, 0)
    else if c % 2 = 1 then (0, c / 2)
    else
      let p := decodePairFuel fuel (c / 2)
      (p.1 + 1, p.2)

private theorem decodePairFuel_encodeCons : ∀ (h t fuel : Nat), h < fuel →
    decodePairFuel fuel (encodeCons h t) = (h, t)
  | 0, t, 0, hlt => by omega
  | 0, t, fuel + 1, _ => by
    dsimp only [decodePairFuel, encodeCons]
    have hval : (2 * t + 1) * 2 ^ 0 = 2 * t + 1 := by simp
    rw [hval]
    have hne : 2 * t + 1 ≠ 0 := by omega
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    have hdiv : (2 * t + 1) / 2 = t := by omega
    rw [if_neg hne, if_pos hmod, hdiv]
  | h + 1, t, 0, hlt => by omega
  | h + 1, t, fuel + 1, hlt => by
    have hprev_pos : 0 < encodeCons h t := encodeCons_pos h t
    have hstep : encodeCons (h + 1) t = encodeCons h t * 2 := by
      dsimp only [encodeCons]
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hne : encodeCons (h + 1) t ≠ 0 := by omega
    have hmod : encodeCons (h + 1) t % 2 ≠ 1 := by omega
    have hdiv : encodeCons (h + 1) t / 2 = encodeCons h t := by omega
    dsimp only [decodePairFuel]
    rw [if_neg hne, if_neg hmod, hdiv]
    rw [decodePairFuel_encodeCons h t fuel (by omega)]

private def decodePair (c : Nat) : Nat × Nat :=
  decodePairFuel (c + 1) c

private theorem decodePair_encodeCons (h t : Nat) : decodePair (encodeCons h t) = (h, t) :=
  decodePairFuel_encodeCons h t (encodeCons h t + 1) (lt_encodeCons_succ h t)

private def encodeList : List Nat → Nat
  | [] => 0
  | h :: t => encodeCons h (encodeList t)

private def decodeNth : Nat → Nat → Nat
  | code, 0 => (decodePair code).1
  | code, i + 1 => decodeNth (decodePair code).2 i

private def listGetDef : List Nat → Nat → Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, i + 1 => listGetDef t i

private theorem decodeNth_encodeList : ∀ (l : List Nat) (i : Nat), i < l.length →
    decodeNth (encodeList l) i = listGetDef l i
  | [], _, hi => by cases hi
  | h :: _, 0, _ => by
    dsimp only [encodeList, decodeNth, listGetDef]
    rw [decodePair_encodeCons]
  | h :: t, i + 1, hi => by
    dsimp only [encodeList, decodeNth, listGetDef]
    rw [decodePair_encodeCons]
    exact decodeNth_encodeList t i (Nat.lt_of_succ_lt_succ hi)

private def buildList (f : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => f 0 :: buildList (fun k => f (k + 1)) n

private theorem buildList_length (f : Nat → Nat) : ∀ n : Nat, (buildList f n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (buildList_length (fun k => f (k + 1)) n)

private theorem listGetDef_buildList : ∀ (f : Nat → Nat) (n i : Nat), i < n →
    listGetDef (buildList f n) i = f i
  | _, 0, _, hi => by omega
  | _, _ + 1, 0, _ => rfl
  | f, n + 1, i + 1, hi =>
    listGetDef_buildList (fun k => f (k + 1)) n i (Nat.lt_of_succ_lt_succ hi)

private def omegaEnum (z x : omegaPlusOmega.Ord) : omegaPlusOmega.Ord :=
  match z, x with
  | Sum.inl code, Sum.inl i => Sum.inl (decodeNth code i)
  | _, _ => Sum.inl 0

private def extractNat (x : omegaPlusOmega.Ord) : Nat :=
  match x with
  | Sum.inl k => k
  | Sum.inr _ => 0

private theorem omega_kappaLtKappaEq (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop) :
    KappaLtKappaEq omegaPlusOmega M (Sum.inr 0) := by
  refine ⟨omegaEnum, fun θ hθ g _ hglt => ?_⟩
  cases θ with
  | inr m => exact False.elim (Nat.not_lt_zero m hθ)
  | inl n =>
    let fNat : Nat → Nat := fun i => extractNat (g (Sum.inl i))
    let l : List Nat := buildList fNat n
    let code : Nat := encodeList l
    refine ⟨Sum.inl code, trivial, fun x hx => ?_⟩
    cases x with
    | inr _ => exact False.elim hx
    | inl i =>
      have hi : i < n := hx
      have hlen : i < l.length := by rw [buildList_length]; exact hi
      have hdec : decodeNth code i = fNat i := by
        dsimp only [code]
        rw [decodeNth_encodeList l i hlen]
        exact listGetDef_buildList fNat n i hi
      dsimp only [omegaEnum]
      rw [hdec]
      have hgi : omegaPlusOmegaLt (g (Sum.inl i)) (Sum.inr 0) := hglt (Sum.inl i) hi
      cases hval : g (Sum.inl i) with
      | inl k =>
        dsimp only [fNat, extractNat]
        rw [hval]
      | inr m =>
        rw [hval] at hgi
        exact False.elim (Nat.not_lt_zero m hgi)

private theorem omega_fake_implies_weak (M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop)
    (hfake : IsFakeWitness omegaPlusOmega M (Sum.inr 0) (Sum.inr 2)) :
    IsWeakWitness omegaPlusOmega M (Sum.inr 0) (Sum.inr 2) :=
  ⟨hfake, omega_kappaLtKappaEq M⟩

private def finMax (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (finMax f n) (f n)

private theorem le_finMax (f : Nat → Nat) : ∀ (n i : Nat), i < n → f i ≤ finMax f n
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    dsimp only [finMax]
    by_cases heq : i = n
    · rw [heq]; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_finMax f n i (by omega)) (Nat.le_max_left _ _)

private theorem omega_no_fin_cofinal (n : Nat) :
    ¬ IsCofinalMap omegaPlusOmega (fun _ => True) (Sum.inl n) (Sum.inr 0) := by
  rintro ⟨f, _, hlt, hcof⟩
  let fNat : Nat → Nat := fun i => extractNat (f (Sum.inl i))
  let bound : Nat := finMax fNat n + 1
  rcases hcof (Sum.inl bound) trivial with ⟨x, hx, hnotlt⟩
  cases x with
  | inr _ => exact False.elim hx
  | inl i =>
    have hi : i < n := hx
    have hfi : omegaPlusOmegaLt (f (Sum.inl i)) (Sum.inr 0) := hlt (Sum.inl i) hi
    cases hval : f (Sum.inl i) with
    | inr m =>
      rw [hval] at hfi
      exact False.elim (Nat.not_lt_zero m hfi)
    | inl k =>
      have hk_le : k ≤ finMax fNat n := by
        have h1 := le_finMax fNat n i hi
        dsimp only [fNat, extractNat] at h1
        rw [hval] at h1
        exact h1
      rw [hval] at hnotlt
      exact hnotlt (show k < bound by omega)

private theorem omega_no_fin_surj (n : Nat) :
    ¬ SurjOn omegaPlusOmega (fun _ => True) (Sum.inl n) (Sum.inr 0) := by
  rintro ⟨f, _, hsurj⟩
  let fNat : Nat → Nat := fun i => extractNat (f (Sum.inl i))
  let bound : Nat := finMax fNat n + 1
  rcases hsurj (Sum.inl bound) trivial with ⟨x, hx, hfx⟩
  cases x with
  | inr _ => exact False.elim hx
  | inl i =>
    have hi : i < n := hx
    have hk_le : bound ≤ finMax fNat n := by
      have h1 := le_finMax fNat n i hi
      dsimp only [fNat, extractNat] at h1
      rw [hfx] at h1
      exact h1
    omega

private theorem omega_full_isWeakWitness :
    IsWeakWitness omegaPlusOmega (fun _ => True) (Sum.inr 0) (Sum.inr 2) := by
  have hcard : IsCardIn omegaPlusOmega (fun _ => True) (Sum.inr 0) := by
    refine ⟨trivial, fun α hα => ?_⟩
    cases α with
    | inl n => exact omega_no_fin_surj n
    | inr m => exact False.elim (Nat.not_lt_zero m hα)
  have hreg : IsRegularIn omegaPlusOmega (fun _ => True) (Sum.inr 0) := by
    refine ⟨hcard, fun θ hθ => ?_⟩
    cases θ with
    | inl n => exact omega_no_fin_cofinal n
    | inr m => exact False.elim (Nat.not_lt_zero m hθ)
  have hlargest : IsLargestCardBelow omegaPlusOmega (fun _ => True) (Sum.inr 0) (Sum.inr 2) := by
    refine ⟨by change (0 : Nat) < 2; omega, hcard, fun α h1 h2 => ?_⟩
    cases α with
    | inl _ => exact False.elim h1
    | inr m =>
      have hm : m = 1 := by
        change (0 : Nat) < m at h1
        change m < (2 : Nat) at h2
        omega
      subst hm
      let shift : omegaPlusOmega.Ord → omegaPlusOmega.Ord := fun x =>
        match x with
        | Sum.inl 0 => Sum.inr 0
        | Sum.inl (k + 1) => Sum.inl k
        | Sum.inr _ => Sum.inl 0
      refine ⟨shift, trivial, fun y hy => ?_⟩
      cases y with
      | inl k => exact ⟨Sum.inl (k + 1), trivial, rfl⟩
      | inr r =>
        have hr : r = 0 := by change r < (1 : Nat) at hy; omega
        subst hr
        exact ⟨Sum.inl 0, trivial, rfl⟩
  exact omega_fake_implies_weak (fun _ => True) ⟨hlargest, hreg⟩

private theorem cantor_separation (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord)
    (h1κ : O.lt (O.succ O.zero) κ) (_hfake : IsFakeWitness O M κ lam)
    (hbig : ∃ θ : O.Ord, O.lt θ κ ∧ ¬ BinSeqEnum O M θ κ) :
    ¬ IsWeakWitness O M κ lam := by
  rintro ⟨_, ⟨enum, henum⟩⟩
  rcases hbig with ⟨θ, hθ, hnotBin⟩
  apply hnotBin
  refine ⟨enum, fun g hgM hgbin => ?_⟩
  have hglt : ∀ x : O.Ord, O.lt x θ → O.lt (g x) κ := fun x hx => by
    rcases hgbin x hx with h0 | h1
    · rw [h0]; exact O.lt_trans (O.lt_succ O.zero) h1κ
    · rw [h1]; exact h1κ
  exact henum θ hθ g hgM hglt

end OMA.P_mo_297096

theorem OMA.solution : type_of% @OMA.S_mo_297096.main :=
  ⟨⟨OMA.P_mo_297096.weak_implies_fake,
    OMA.P_mo_297096.regularity_kappa_lt_kappa_iff⟩,
   OMA.P_mo_297096.inner_model_transfer,
   ⟨OMA.P_mo_297096.singular_predecessor_dichotomy,
    OMA.P_mo_297096.singular_predecessor_obstruction⟩,
   ⟨OMA.P_mo_297096.omega_fake_implies_weak,
    OMA.P_mo_297096.omega_full_isWeakWitness,
    OMA.P_mo_297096.cantor_separation⟩⟩
