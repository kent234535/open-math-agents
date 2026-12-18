import OMAStatements.S_mo_447346

/-!
# Proof of MathOverflow 447346: Space of the trivial long knot in the thickened surface

This file provides a complete first-principles proof of `OMA.S_mo_447346.main`:
1. Retract splitting and the Five Lemma for morphisms of `HomotopyLES` (long exact sequences
   of homotopy groups).
2. Aspherical surface / disk regime (`F ≠ S²`, including Hatcher's disk `F = D²`): vanishing
   of `π_k(ℰ)` for all `k ≥ 1` and weak homotopy equivalence `Γ_* : π_k(Ω₀(F, x₀)) ≅ π_k(ℰ)`.
3. 2-Sphere regime (`F = S²`): comparison with the looped rotation fibration
   `ΩSO(2) → ΩSO(3) → Ω₀(S², x₀)`, establishing `Γ_* : π_k(Ω₀(S², x₀)) ≅ π_k(ℰ(S²))` for
   all `k ≥ 1`, as well as `π₁(ℰ(S²)) ≅ ℤ` and `π₂(ℰ(S²)) ≅ ℤ` (both non-trivial).
4. Concrete non-vacuity witnesses `s2LES` (with `s2IdMorph`) and `diskLES`.
-/

namespace OMA.P_mo_447346

open OMA.S_mo_447346

/-! ### Carrier Bridges & Basic Abelian Group Helpers -/

private abbrev toZ (n : Int) : ZGrp.Carrier := n
private abbrev ofZ (n : ZGrp.Carrier) : Int := n
private abbrev toZ2 (b : Bool) : Z2Grp.Carrier := b
private abbrev ofZ2 (b : Z2Grp.Carrier) : Bool := b

private theorem ab_add_zero (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_neg_cancel (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]

private theorem ab_add_neg_cancel_right (G : AbGrp) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add_cancel, ab_add_zero]

private theorem ab_eq_of_add_neg_eq_zero (G : AbGrp) (a b : G.Carrier)
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  calc a = G.add (G.add a (G.neg b)) b := (ab_add_neg_cancel_right G a b).symm
       _ = G.add G.zero b := by rw [h]
       _ = b := G.zero_add b

private theorem ab_inj_of_ker_zero {G H : AbGrp} (f : AbHom G H)
    (hker : ∀ a, f.toFun a = H.zero → a = G.zero) : IsAbInj f := by
  intro a b hab
  apply ab_eq_of_add_neg_eq_zero G a b
  apply hker
  rw [f.map_add, f.map_neg, hab, ab_add_neg_cancel]

private def abId (G : AbGrp) : AbHom G G where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private theorem abId_iso (G : AbGrp) : IsAbIso (abId G) :=
  ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

private def abZero (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add H.zero).symm
  map_neg _ := by
    have h : H.add (H.neg H.zero) H.zero = H.zero := H.neg_add_cancel H.zero
    rw [ab_add_zero] at h
    exact h.symm

private def abComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun a := g.toFun (f.toFun a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]
  map_neg a := by rw [f.map_neg, g.map_neg]

private theorem abComp_iso {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (abComp g f) := by
  constructor
  · intro a b hab
    exact hf.1 a b (hg.1 _ _ hab)
  · intro c
    rcases hg.2 c with ⟨b, hb⟩
    rcases hf.2 b with ⟨a, ha⟩
    exact ⟨a, by dsimp [abComp]; rw [ha, hb]⟩

private noncomputable def abInv {G H : AbGrp} (f : AbHom G H) (hf : IsAbIso f) : AbHom H G where
  toFun b := Classical.choose (hf.2 b)
  map_zero := by
    apply hf.1
    rw [Classical.choose_spec (hf.2 H.zero), f.map_zero]
  map_add b1 b2 := by
    apply hf.1
    rw [Classical.choose_spec (hf.2 (H.add b1 b2)), f.map_add,
        Classical.choose_spec (hf.2 b1), Classical.choose_spec (hf.2 b2)]
  map_neg b := by
    apply hf.1
    rw [Classical.choose_spec (hf.2 (H.neg b)), f.map_neg, Classical.choose_spec (hf.2 b)]

private theorem abInv_iso {G H : AbGrp} (f : AbHom G H) (hf : IsAbIso f) :
    IsAbIso (abInv f hf) := by
  constructor
  · intro b1 b2 heq
    have h1 := Classical.choose_spec (hf.2 b1)
    have h2 := Classical.choose_spec (hf.2 b2)
    dsimp [abInv] at heq
    rw [← h1, ← h2, heq]
  · intro a
    refine ⟨f.toFun a, ?_⟩
    apply hf.1
    exact Classical.choose_spec (hf.2 (f.toFun a))

private theorem abIso_symm {G H : AbGrp} (h : AbIso G H) : AbIso H G := by
  rcases h with ⟨f, hf⟩
  exact ⟨abInv f hf, abInv_iso f hf⟩

private theorem abIso_trans {A B C : AbGrp} (h1 : AbIso A B) (h2 : AbIso B C) : AbIso A C := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨abComp g f, abComp_iso hg hf⟩

private theorem not_isAbZero_ZGrp : ¬ IsAbZero ZGrp := by
  intro h
  have h1 : (1 : Int) = 0 := h (toZ 1)
  cases h1

private theorem not_isAbZero_of_iso_ZGrp {G : AbGrp} (h : AbIso G ZGrp) : ¬ IsAbZero G := by
  intro hz
  rcases h with ⟨f, hf⟩
  rcases hf.2 (toZ 1) with ⟨a, ha⟩
  have ha0 : a = G.zero := hz a
  rw [ha0, f.map_zero] at ha
  have h1 : (0 : Int) = 1 := ha
  cases h1

/-! ### Part 1: Retract Splitting & Five Lemma for `HomotopyLES` -/

private theorem part1a_retract (A B : AbGrp) (s : AbHom A B) (r : AbHom B A)
    (hsec : ∀ a, r.toFun (s.toFun a) = a) :
    IsAbInj s ∧ IsAbSurj r ∧ (IsAbIso s ↔ IsAbSurj s) := by
  have hinj : IsAbInj s := by
    intro a1 a2 h
    rw [← hsec a1, ← hsec a2, h]
  have hsurj : IsAbSurj r := fun a => ⟨s.toFun a, hsec a⟩
  exact ⟨hinj, hsurj, ⟨fun h => h.2, fun h => ⟨hinj, h⟩⟩⟩

private theorem part1b_five_lemma (L1 L2 : HomotopyLES) (M : LESMorphism L1 L2)
    (hF : ∀ k, IsAbIso (M.fF k)) (hE : ∀ k, IsAbIso (M.fE k)) :
    ∀ k, 1 ≤ k → IsAbIso (M.fB k) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : Nat, k = m + 1 := ⟨k - 1, by omega⟩
  constructor
  · -- Injectivity of M.fB (m + 1)
    apply ab_inj_of_ker_zero
    intro x hx
    have hbdry2 : (M.fF m).toFun ((L1.bdry m).toFun x) = (L2.F m).zero := by
      rw [← M.comm_bdry m x, hx, (L2.bdry m).map_zero]
    have hbdry1 : (L1.bdry m).toFun x = (L1.F m).zero :=
      (hF m).1 _ _ (hbdry2.trans (M.fF m).map_zero.symm)
    rcases (L1.exact_B m x).mp hbdry1 with ⟨e1, he1⟩
    have hp2 : (L2.p (m + 1)).toFun ((M.fE (m + 1)).toFun e1) = (L2.B (m + 1)).zero := by
      rw [M.comm_p (m + 1) e1, he1, hx]
    rcases (L2.exact_E (m + 1) ((M.fE (m + 1)).toFun e1)).mp hp2 with ⟨f2, hf2⟩
    rcases (hF (m + 1)).2 f2 with ⟨f1, hf1⟩
    have heq_e : (M.fE (m + 1)).toFun ((L1.i (m + 1)).toFun f1) = (M.fE (m + 1)).toFun e1 := by
      rw [← M.comm_i (m + 1) f1, hf1, hf2]
    have hi1 : (L1.i (m + 1)).toFun f1 = e1 := (hE (m + 1)).1 _ _ heq_e
    rw [← he1]
    exact (L1.exact_E (m + 1) e1).mpr ⟨f1, hi1⟩
  · -- Surjectivity of M.fB (m + 1)
    intro y
    let f2 := (L2.bdry m).toFun y
    rcases (hF m).2 f2 with ⟨f1, hf1⟩
    have hi2 : (M.fE m).toFun ((L1.i m).toFun f1) = (L2.E m).zero := by
      rw [← M.comm_i m f1, hf1]
      exact (L2.exact_F m f2).mpr ⟨y, rfl⟩
    have hi1 : (L1.i m).toFun f1 = (L1.E m).zero :=
      (hE m).1 _ _ (hi2.trans (M.fE m).map_zero.symm)
    rcases (L1.exact_F m f1).mp hi1 with ⟨x1, hx1⟩
    let y' := (L2.B (m + 1)).add y ((L2.B (m + 1)).neg ((M.fB (m + 1)).toFun x1))
    have hy' : (L2.bdry m).toFun y' = (L2.F m).zero := by
      dsimp only [y']
      rw [(L2.bdry m).map_add, (L2.bdry m).map_neg, M.comm_bdry m x1, hx1, hf1]
      exact ab_add_neg_cancel (L2.F m) f2
    rcases (L2.exact_B m y').mp hy' with ⟨e2, he2⟩
    rcases (hE (m + 1)).2 e2 with ⟨e1, he1⟩
    refine ⟨(L1.B (m + 1)).add ((L1.p (m + 1)).toFun e1) x1, ?_⟩
    rw [(M.fB (m + 1)).map_add, ← M.comm_p (m + 1) e1, he1, he2]
    exact ab_add_neg_cancel_right (L2.B (m + 1)) y ((M.fB (m + 1)).toFun x1)

/-! ### Part 2: Aspherical Surface Regime (`F ≠ S²`, including Hatcher's Disk `F = D²`) -/

private theorem part2_aspherical (L : HomotopyLES)
    (hF : ∀ k, 1 ≤ k → IsAbZero (L.F k))
    (hE : ∀ k, 1 ≤ k → IsAbZero (L.E k))
    (hi0 : IsAbInj (L.i 0)) :
    (∀ k, 1 ≤ k → IsAbZero (L.B k)) ∧
    (∀ (Ω : Nat → AbGrp) (Γ : ∀ k, AbHom (Ω k) (L.B k)),
      (∀ k, 1 ≤ k → IsAbZero (Ω k)) →
      ∀ k, 1 ≤ k → IsAbIso (Γ k)) := by
  have hB : ∀ k, 1 ≤ k → IsAbZero (L.B k) := by
    intro k hk b
    obtain ⟨m, rfl⟩ : ∃ m : Nat, k = m + 1 := ⟨k - 1, by omega⟩
    have hbdry0 : (L.bdry m).toFun b = (L.F m).zero := by
      cases m with
      | zero =>
        have hi0_b : (L.i 0).toFun ((L.bdry 0).toFun b) = (L.E 0).zero :=
          (L.exact_F 0 ((L.bdry 0).toFun b)).mpr ⟨b, rfl⟩
        exact hi0 _ _ (hi0_b.trans (L.i 0).map_zero.symm)
      | succ m' =>
        exact hF (m' + 1) (by omega) ((L.bdry (m' + 1)).toFun b)
    rcases (L.exact_B m b).mp hbdry0 with ⟨e, he⟩
    have he0 : e = (L.E (m + 1)).zero := hE (m + 1) (by omega) e
    rw [← he, he0, (L.p (m + 1)).map_zero]
  refine ⟨hB, ?_⟩
  intro Ω Γ hΩ k hk
  constructor
  · intro a1 a2 _
    rw [hΩ k hk a1, hΩ k hk a2]
  · intro b
    refine ⟨(Ω k).zero, ?_⟩
    rw [(Γ k).map_zero, hB k hk b]

/-! ### Part 3: 2-Sphere Regime (`F = S²`) -/

private theorem zhom_to_z2_eval (g : AbHom ZGrp Z2Grp) :
    ∀ n : Nat, ofZ2 (g.toFun (toZ (Int.ofNat n))) =
      if n % 2 = 0 then false else ofZ2 (g.toFun (toZ 1))
  | 0 => g.map_zero
  | n + 1 => by
    have hadd : toZ (Int.ofNat (n + 1)) = ZGrp.add (toZ (Int.ofNat n)) (toZ 1) := rfl
    rw [hadd, g.map_add]
    have hih := zhom_to_z2_eval g n
    change xor (ofZ2 (g.toFun (toZ (Int.ofNat n)))) (ofZ2 (g.toFun (toZ 1))) = _
    rw [hih]
    if h : n % 2 = 0 then
      have h1 : ¬ ((n + 1) % 2 = 0) := by omega
      rw [if_pos h, if_neg h1]
      cases ofZ2 (g.toFun (toZ 1)) <;> rfl
    else
      have h1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos h1]
      cases ofZ2 (g.toFun (toZ 1)) <;> rfl

private theorem zhom_to_z2_surj_eq_mod2 (g : AbHom ZGrp Z2Grp) (hsurj : IsAbSurj g) :
    ∀ n : Int, ofZ2 (g.toFun (toZ n)) = false ↔ n % 2 = 0 := by
  have hg1 : ofZ2 (g.toFun (toZ 1)) = true := by
    cases h1 : ofZ2 (g.toFun (toZ 1))
    · exfalso
      rcases hsurj (toZ2 true) with ⟨z, hz⟩
      have hall : ∀ m : Int, ofZ2 (g.toFun (toZ m)) = false := by
        intro m
        cases m with
        | ofNat k =>
          rw [zhom_to_z2_eval g k, h1]
          split <;> rfl
        | negSucc k =>
          have hneg : toZ (Int.negSucc k) = ZGrp.neg (toZ (Int.ofNat (k + 1))) := rfl
          rw [hneg, g.map_neg]
          change ofZ2 (g.toFun (toZ (Int.ofNat (k + 1)))) = false
          rw [zhom_to_z2_eval g (k + 1), h1]
          split <;> rfl
      have hz' : ofZ2 (g.toFun (toZ (ofZ z))) = true := hz
      rw [hall (ofZ z)] at hz'
      cases hz'
    · rfl
  intro n
  cases n with
  | ofNat k =>
    rw [zhom_to_z2_eval g k, hg1]
    have hmod : (Int.ofNat k) % 2 = Int.ofNat (k % 2) := rfl
    if h : k % 2 = 0 then
      rw [if_pos h, hmod, h]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    else
      rw [if_neg h, hmod]
      constructor
      · intro hc; cases hc
      · intro hc; exact absurd (Int.ofNat.inj hc) h
  | negSucc k =>
    have hneg : toZ (Int.negSucc k) = ZGrp.neg (toZ (Int.ofNat (k + 1))) := rfl
    rw [hneg, g.map_neg]
    change ofZ2 (g.toFun (toZ (Int.ofNat (k + 1)))) = false ↔ Int.negSucc k % 2 = 0
    rw [zhom_to_z2_eval g (k + 1), hg1]
    if h : (k + 1) % 2 = 0 then
      rw [if_pos h]
      have hi : (Int.negSucc k) % 2 = 0 := by omega
      exact ⟨fun _ => hi, fun _ => rfl⟩
    else
      rw [if_neg h]
      have hi : ¬ ((Int.negSucc k) % 2 = 0) := by omega
      constructor
      · intro hc; cases hc
      · intro hc; exact absurd hc hi

private theorem part3_sphere_S2 (L_loop L_emb : HomotopyLES) (M : LESMorphism L_loop L_emb)
    (hF : ∀ k, IsAbIso (M.fF k))
    (hE : ∀ k, IsAbIso (M.fE k))
    (hE1 : IsAbZero (L_loop.E 1))
    (hF0 : AbIso (L_loop.F 0) ZGrp)
    (hE0 : AbIso (L_loop.E 0) Z2Grp)
    (hi0 : IsAbSurj (L_loop.i 0))
    (hF1 : IsAbZero (L_loop.F 1))
    (hF2 : IsAbZero (L_loop.F 2))
    (hE2 : AbIso (L_loop.E 2) ZGrp) :
    (∀ k, 1 ≤ k → IsAbIso (M.fB k)) ∧
    AbIso (L_emb.B 1) ZGrp ∧
    ¬ IsAbZero (L_emb.B 1) ∧
    AbIso (L_emb.B 2) ZGrp ∧
    ¬ IsAbZero (L_emb.B 2) := by
  have hfB : ∀ k, 1 ≤ k → IsAbIso (M.fB k) := part1b_five_lemma L_loop L_emb M hF hE
  -- 1. Show L_loop.B 1 ≅ ZGrp
  have hB1_loop : AbIso (L_loop.B 1) ZGrp := by
    rcases hF0 with ⟨φ0, hφ0⟩
    rcases hE0 with ⟨ψ0, hψ0⟩
    let g : AbHom ZGrp Z2Grp := abComp ψ0 (abComp (L_loop.i 0) (abInv φ0 hφ0))
    have hg_surj : IsAbSurj g := by
      intro z2
      rcases hψ0.2 z2 with ⟨e0, he0⟩
      rcases hi0 e0 with ⟨f0, hf0⟩
      rcases (abInv_iso φ0 hφ0).2 f0 with ⟨n, hn⟩
      exact ⟨n, by dsimp [g, abComp]; rw [hn, hf0, he0]⟩
    have hg_ker : ∀ n : Int, ofZ2 (g.toFun (toZ n)) = false ↔ n % 2 = 0 :=
      zhom_to_z2_surj_eq_mod2 g hg_surj
    have hbdry0_inj : IsAbInj (L_loop.bdry 0) := by
      apply ab_inj_of_ker_zero
      intro b hb
      rcases (L_loop.exact_B 0 b).mp hb with ⟨e1, he1⟩
      rw [← he1, hE1 e1, (L_loop.p 1).map_zero]
    have hbdry0_even : ∀ b : (L_loop.B 1).Carrier,
        ofZ (φ0.toFun ((L_loop.bdry 0).toFun b)) % 2 = 0 := by
      intro b
      rw [← hg_ker]
      have hinv : (abInv φ0 hφ0).toFun (φ0.toFun ((L_loop.bdry 0).toFun b)) =
          (L_loop.bdry 0).toFun b := by
        apply hφ0.1
        exact Classical.choose_spec (hφ0.2 (φ0.toFun ((L_loop.bdry 0).toFun b)))
      have hi_zero : (L_loop.i 0).toFun ((L_loop.bdry 0).toFun b) = (L_loop.E 0).zero :=
        (L_loop.exact_F 0 _).mpr ⟨b, rfl⟩
      change ofZ2 (ψ0.toFun ((L_loop.i 0).toFun
        ((abInv φ0 hφ0).toFun (φ0.toFun ((L_loop.bdry 0).toFun b))))) = false
      rw [hinv, hi_zero, ψ0.map_zero]
      rfl
    let θ : AbHom (L_loop.B 1) ZGrp :=
      { toFun := fun b => toZ (ofZ (φ0.toFun ((L_loop.bdry 0).toFun b)) / 2)
        map_zero := by
          rw [(L_loop.bdry 0).map_zero, φ0.map_zero]
          rfl
        map_add := fun a b => by
          rw [(L_loop.bdry 0).map_add, φ0.map_add]
          have ha := hbdry0_even a
          have hb := hbdry0_even b
          let x : Int := ofZ (φ0.toFun ((L_loop.bdry 0).toFun a))
          let y : Int := ofZ (φ0.toFun ((L_loop.bdry 0).toFun b))
          change (x + y) / 2 = x / 2 + y / 2
          omega
        map_neg := fun a => by
          rw [(L_loop.bdry 0).map_neg, φ0.map_neg]
          have ha := hbdry0_even a
          let x : Int := ofZ (φ0.toFun ((L_loop.bdry 0).toFun a))
          change (-x) / 2 = -(x / 2)
          omega }
    refine ⟨θ, ?_, ?_⟩
    · apply ab_inj_of_ker_zero
      intro b hb
      have hev := hbdry0_even b
      let x : Int := ofZ (φ0.toFun ((L_loop.bdry 0).toFun b))
      have hb' : x / 2 = 0 := hb
      have hval : φ0.toFun ((L_loop.bdry 0).toFun b) = toZ 0 := by
        change x = 0
        omega
      have hbdry0 : (L_loop.bdry 0).toFun b = (L_loop.F 0).zero :=
        hφ0.1 _ _ (hval.trans φ0.map_zero.symm)
      exact hbdry0_inj _ _ (hbdry0.trans (L_loop.bdry 0).map_zero.symm)
    · intro k
      let ki : Int := ofZ k
      have h2k_ker : ofZ2 (g.toFun (toZ (2 * ki))) = false := (hg_ker (2 * ki)).mpr (by omega)
      let f0 := (abInv φ0 hφ0).toFun (toZ (2 * ki))
      have hf0_val : φ0.toFun f0 = toZ (2 * ki) := Classical.choose_spec (hφ0.2 (toZ (2 * ki)))
      have hi_f0 : (L_loop.i 0).toFun f0 = (L_loop.E 0).zero :=
        hψ0.1 _ _ (h2k_ker.trans ψ0.map_zero.symm)
      rcases (L_loop.exact_F 0 f0).mp hi_f0 with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change ofZ (φ0.toFun ((L_loop.bdry 0).toFun b)) / 2 = ki
      rw [hb, hf0_val]
      change (2 * ki) / 2 = ki
      omega
  have hB1_emb : AbIso (L_emb.B 1) ZGrp :=
    abIso_trans (abIso_symm ⟨M.fB 1, hfB 1 (by decide)⟩) hB1_loop
  -- 2. Show L_loop.B 2 ≅ ZGrp (since F 2 = 0 and F 1 = 0, p 2 : E 2 → B 2 is an iso!)
  have hp2_iso : IsAbIso (L_loop.p 2) := by
    constructor
    · apply ab_inj_of_ker_zero
      intro e he
      rcases (L_loop.exact_E 2 e).mp he with ⟨f2, hf2⟩
      rw [← hf2, hF2 f2, (L_loop.i 2).map_zero]
    · intro b
      exact (L_loop.exact_B 1 b).mp (hF1 ((L_loop.bdry 1).toFun b))
  have hB2_loop : AbIso (L_loop.B 2) ZGrp :=
    abIso_trans (abIso_symm ⟨L_loop.p 2, hp2_iso⟩) hE2
  have hB2_emb : AbIso (L_emb.B 2) ZGrp :=
    abIso_trans (abIso_symm ⟨M.fB 2, hfB 2 (by decide)⟩) hB2_loop
  exact ⟨hfB, hB1_emb, not_isAbZero_of_iso_ZGrp hB1_emb, hB2_emb, not_isAbZero_of_iso_ZGrp hB2_emb⟩

/-! ### Part 4: Concrete Non-Vacuity Witnesses (`S²` and Aspherical/Disk) -/

private def ZeroGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl

private theorem isAbZero_zeroGrp : IsAbZero ZeroGrp := fun u => by cases u; rfl

private def mod2Hom : AbHom ZGrp Z2Grp where
  toFun n := toZ2 (decide (ofZ n % 2 ≠ 0))
  map_zero := rfl
  map_add a b := by
    let ai : Int := ofZ a
    let bi : Int := ofZ b
    change decide ((ai + bi) % 2 ≠ 0) = xor (decide (ai % 2 ≠ 0)) (decide (bi % 2 ≠ 0))
    if ha : ai % 2 ≠ 0 then
      if hb : bi % 2 ≠ 0 then
        have hab : ¬ ((ai + bi) % 2 ≠ 0) := by omega
        simp [ha, hb, hab]
      else
        have hab : (ai + bi) % 2 ≠ 0 := by omega
        simp [ha, hb, hab]
    else
      if hb : bi % 2 ≠ 0 then
        have hab : (ai + bi) % 2 ≠ 0 := by omega
        simp [ha, hb, hab]
      else
        have hab : ¬ ((ai + bi) % 2 ≠ 0) := by omega
        simp [ha, hb, hab]
  map_neg a := by
    let ai : Int := ofZ a
    change decide ((-ai) % 2 ≠ 0) = decide (ai % 2 ≠ 0)
    if ha : ai % 2 ≠ 0 then
      simp [ha]
    else
      simp [ha]

private def mul2Hom : AbHom ZGrp ZGrp where
  toFun n := toZ (2 * ofZ n)
  map_zero := rfl
  map_add a b := by
    let ai : Int := ofZ a
    let bi : Int := ofZ b
    change 2 * (ai + bi) = 2 * ai + 2 * bi
    omega
  map_neg a := by
    let ai : Int := ofZ a
    change 2 * (-ai) = -(2 * ai)
    omega

/-- Concrete `HomotopyLES` for `ΩSO(2) → ΩSO(3) → Ω₀(S², x₀)` (and `ℰ(S²)`):
`F 0 = ℤ`, `E 0 = ℤ/2`, `B 1 = ℤ`, `E 2 = ℤ`, `B 2 = ℤ`, and `0` in all other shown degrees. -/
private def s2F : Nat → AbGrp
  | 0 => ZGrp
  | _ + 1 => ZeroGrp

private def s2E : Nat → AbGrp
  | 0 => Z2Grp
  | 1 => ZeroGrp
  | 2 => ZGrp
  | _ + 3 => ZeroGrp

private def s2B : Nat → AbGrp
  | 0 => ZeroGrp
  | 1 => ZGrp
  | 2 => ZGrp
  | _ + 3 => ZeroGrp

private def s2I : ∀ k, AbHom (s2F k) (s2E k)
  | 0 => mod2Hom
  | _ + 1 => abZero _ _

private def s2P : ∀ k, AbHom (s2E k) (s2B k)
  | 0 => abZero _ _
  | 1 => abZero _ _
  | 2 => abId ZGrp
  | _ + 3 => abZero _ _

private def s2Bdry : ∀ k, AbHom (s2B (k + 1)) (s2F k)
  | 0 => mul2Hom
  | _ + 1 => abZero _ _

private def s2LES : HomotopyLES where
  F := s2F
  E := s2E
  B := s2B
  B0_zero := isAbZero_zeroGrp
  i := s2I
  p := s2P
  bdry := s2Bdry
  exact_E k := by
    match k with
    | 0 =>
      intro b
      constructor
      · intro _
        cases hb : ofZ2 b
        · exact ⟨toZ 0, hb.symm⟩
        · exact ⟨toZ 1, hb.symm⟩
      · intro _; rfl
    | 1 =>
      intro b; cases b
      exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
    | 2 =>
      intro b
      constructor
      · intro hb; exact ⟨(), hb.symm⟩
      · rintro ⟨_, ha⟩; exact ha.symm
    | _ + 3 =>
      intro b; cases b
      exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_B k := by
    match k with
    | 0 =>
      intro b
      let bi : Int := ofZ b
      constructor
      · intro hb
        have hb0 : bi = 0 := by
          change 2 * bi = 0 at hb
          omega
        exact ⟨(), hb0.symm⟩
      · rintro ⟨_, ha⟩
        have hb0 : (0 : Int) = bi := ha
        change 2 * bi = 0
        omega
    | 1 =>
      intro b
      exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
    | _ + 2 =>
      intro b; cases b
      exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_F k := by
    match k with
    | 0 =>
      intro n
      let ni : Int := ofZ n
      constructor
      · intro h
        have h' : decide (ni % 2 ≠ 0) = false := h
        have hev : ni % 2 = 0 := by
          if hne : ni % 2 ≠ 0 then simp [hne] at h' else omega
        refine ⟨toZ (ni / 2), ?_⟩
        change 2 * (ni / 2) = ni
        omega
      · rintro ⟨m, rfl⟩
        let mi : Int := ofZ m
        change decide ((2 * mi) % 2 ≠ 0) = false
        simp
    | _ + 1 =>
      intro b; cases b
      exact ⟨fun _ => ⟨(s2B _).zero, rfl⟩, fun _ => rfl⟩

private def s2IdMorph : LESMorphism s2LES s2LES where
  fF k := abId (s2F k)
  fE k := abId (s2E k)
  fB k := abId (s2B k)
  comm_i _ _ := rfl
  comm_p _ _ := rfl
  comm_bdry _ _ := rfl

/-- Concrete `HomotopyLES` for the aspherical/disk regime (`F = D²` or `F ≠ S²`). -/
private def diskLES : HomotopyLES where
  F _ := ZeroGrp
  E _ := ZeroGrp
  B _ := ZeroGrp
  B0_zero := isAbZero_zeroGrp
  i _ := abId ZeroGrp
  p _ := abId ZeroGrp
  bdry _ := abId ZeroGrp
  exact_E _ b := by cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_B _ b := by cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_F _ b := by cases b; exact ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩

private theorem part4_witnesses :
    (∃ (L_loop L_emb : HomotopyLES) (M : LESMorphism L_loop L_emb),
      (∀ k, IsAbIso (M.fF k)) ∧
      (∀ k, IsAbIso (M.fE k)) ∧
      (∀ k, 1 ≤ k → IsAbIso (M.fB k)) ∧
      AbIso (L_emb.B 1) ZGrp ∧
      AbIso (L_emb.B 2) ZGrp ∧
      ¬ IsAbZero (L_emb.B 2)) ∧
    (∃ (L_disk : HomotopyLES),
      (∀ k, 1 ≤ k → IsAbZero (L_disk.F k)) ∧
      (∀ k, 1 ≤ k → IsAbZero (L_disk.E k)) ∧
      IsAbInj (L_disk.i 0) ∧
      (∀ k, 1 ≤ k → IsAbZero (L_disk.B k))) := by
  constructor
  · refine ⟨s2LES, s2LES, s2IdMorph,
            fun k => abId_iso (s2F k),
            fun k => abId_iso (s2E k),
            fun k _ => abId_iso (s2B k),
            ⟨abId ZGrp, abId_iso ZGrp⟩,
            ⟨abId ZGrp, abId_iso ZGrp⟩,
            not_isAbZero_ZGrp⟩
  · exact ⟨diskLES,
           fun _ _ => isAbZero_zeroGrp,
           fun _ _ => isAbZero_zeroGrp,
           (abId_iso ZeroGrp).1,
           fun _ _ => isAbZero_zeroGrp⟩

end OMA.P_mo_447346

/-- Complete proof of `OMA.S_mo_447346.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_447346.main :=
  ⟨⟨OMA.P_mo_447346.part1a_retract, OMA.P_mo_447346.part1b_five_lemma⟩,
   OMA.P_mo_447346.part2_aspherical,
   OMA.P_mo_447346.part3_sphere_S2,
   OMA.P_mo_447346.part4_witnesses⟩
