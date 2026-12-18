import OMAStatements.S_mo_215665

namespace OMA.S_mo_215665

/-! ## Section 1: Basic Abelian Group, Finite Sum, and Constructive Lifting Lemmas -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGroup) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_right_cancel (G : AbGroup) (a b c : G.Carrier)
    (h : G.add a c = G.add b c) : a = b := by
  calc
    a = G.add a G.zero := (ab_add_zero G a).symm
    _ = G.add a (G.add c (G.neg c)) := by rw [ab_add_right_neg]
    _ = G.add (G.add a c) (G.neg c) := (G.add_assoc a c (G.neg c)).symm
    _ = G.add (G.add b c) (G.neg c) := by rw [h]
    _ = G.add b (G.add c (G.neg c)) := G.add_assoc b c (G.neg c)
    _ = G.add b G.zero := by rw [ab_add_right_neg]
    _ = b := ab_add_zero G b

private theorem ab_hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add B.zero (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add, B.zero_add]
  exact ab_add_right_cancel B _ _ _ h

private theorem ab_hom_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have hsum : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, ab_hom_zero]
  calc
    f.toFun (A.neg a) = B.add (f.toFun (A.neg a)) B.zero := (ab_add_zero B _).symm
    _ = B.add (f.toFun (A.neg a)) (B.add (f.toFun a) (B.neg (f.toFun a))) := by
          rw [ab_add_right_neg]
    _ = B.add (B.add (f.toFun (A.neg a)) (f.toFun a)) (B.neg (f.toFun a)) :=
          (B.add_assoc _ _ _).symm
    _ = B.add B.zero (B.neg (f.toFun a)) := by rw [hsum]
    _ = B.neg (f.toFun a) := B.zero_add _

private theorem ab_hom_finSum {A B : AbGroup} (f : AbHom A B) :
    ∀ (m : Nat) (g : Fin m → A.Carrier),
      f.toFun (abFinSum A m g) = abFinSum B m (fun i => f.toFun (g i))
  | 0, _ => ab_hom_zero f
  | m + 1, g => by
    dsimp [abFinSum]
    rw [f.map_add, ab_hom_finSum f m (fun i => g i.castSucc)]

/-- Constructive finite choice over `Fin m` (avoids `Classical.choice`). -/
private theorem fin_lift {α : Type} :
    ∀ (m : Nat) (P : Fin m → α → Prop),
      (∀ i : Fin m, ∃ x : α, P i x) → ∃ f : Fin m → α, ∀ i : Fin m, P i (f i)
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, P, h => by
    rcases fin_lift m (fun i => P i.castSucc) (fun i => h i.castSucc) with ⟨f, hf⟩
    rcases h (Fin.last m) with ⟨x, hx⟩
    refine ⟨Fin.lastCases x f, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa using hx
    · intro j
      simpa using hf j

/-! ## Section 2: Mumford's Regularity Theorem (Hyperplane-Section Diagram Chase) -/

private theorem cm_regular_step (T : HyperplaneRegularityTower) (k : Int)
    (hF : IsCMRegular T k) (hH : IsCMRegularHyp T (k + 1)) :
    IsCMRegular T (k + 1) := by
  intro i hi
  have heq : (k + 1) - (i : Int) = (k - (i : Int)) + 1 := by omega
  rw [heq]
  intro x
  have hzeroH : IsZeroAb (T.HH i ((k - (i : Int)) + 1)) := by
    have h1 := hH i hi
    rw [heq] at h1
    exact h1
  have hres : (T.res i ((k - (i : Int)) + 1)).toFun x = (T.HH i ((k - (i : Int)) + 1)).zero :=
    hzeroH _
  rcases (T.ex_Hi i (k - (i : Int))).2 x hres with ⟨y, hy⟩
  have hy0 : y = (T.H i (k - (i : Int))).zero := hF i hi y
  rw [← hy, hy0, ab_hom_zero]

private theorem cm_regular_add_nat (T : HyperplaneRegularityTower) (m : Int)
    (hF : IsCMRegular T m) (hH : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) :
    ∀ d : Nat, IsCMRegular T (m + (d : Int))
  | 0 => by
    have h0 : m + (0 : Nat) = m := by omega
    rw [h0]
    exact hF
  | d + 1 => by
    have hs : m + ((d + 1 : Nat) : Int) = (m + (d : Int)) + 1 := by omega
    rw [hs]
    exact cm_regular_step T (m + (d : Int))
      (cm_regular_add_nat T m hF hH d)
      (hH ((m + (d : Int)) + 1) (by omega))

private theorem cm_regular_persist (T : HyperplaneRegularityTower) (m : Int)
    (hF : IsCMRegular T m) (hH : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) :
    ∀ k : Int, m ≤ k → IsCMRegular T k := by
  intro k hk
  have hk_eq : k = m + ((k - m).toNat : Int) := by omega
  rw [hk_eq]
  exact cm_regular_add_nat T m hF hH (k - m).toNat

private theorem cm_higher_vanish (T : HyperplaneRegularityTower) (m : Int)
    (hF : IsCMRegular T m) (hH : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) :
    ∀ (i : Nat), 1 ≤ i → ∀ (k : Int), m - (i : Int) ≤ k → IsZeroAb (T.H i k) := by
  intro i hi k hk
  have hreg := cm_regular_persist T m hF hH (k + (i : Int)) (by omega) i hi
  have hsub : (k + (i : Int)) - (i : Int) = k := by omega
  rw [hsub] at hreg
  exact hreg

private theorem cm_mul_surj (T : HyperplaneRegularityTower) (m : Int)
    (hF : IsCMRegular T m) (hH : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) :
    ∀ k : Int, m ≤ k → IsSurjHom (hypMulMap T k) → IsSurjHom (fullMulMap T k) := by
  intro k hk hsurjH y
  rcases hsurjH ((T.res 0 (k + 1)).toFun y) with ⟨u, hu⟩
  have hH1 : IsZeroAb (T.H 1 (k - 1)) :=
    cm_higher_vanish T m hF hH 1 (by omega) (k - 1) (by omega)
  have hres_k : ∀ j : Fin T.numOther,
      ∃ x : (T.H 0 k).Carrier, (T.res 0 k).toFun x = u j := by
    intro j
    exact (T.ex_H0_res k).2 (u j) (hH1 _)
  rcases fin_lift T.numOther (fun j x => (T.res 0 k).toFun x = u j) hres_k with ⟨s, hs⟩
  let sumS : (T.H 0 (k + 1)).Carrier :=
    abFinSum (T.H 0 (k + 1)) T.numOther (fun j => (T.mulOther j k).toFun (s j))
  let diff : (T.H 0 (k + 1)).Carrier :=
    (T.H 0 (k + 1)).add y ((T.H 0 (k + 1)).neg sumS)
  have hres_sum : (T.res 0 (k + 1)).toFun sumS = (T.res 0 (k + 1)).toFun y := by
    dsimp [sumS]
    rw [ab_hom_finSum (T.res 0 (k + 1))]
    have hfun : (fun j => (T.res 0 (k + 1)).toFun ((T.mulOther j k).toFun (s j))) =
        (fun j => (T.mulOtherH j k).toFun (u j)) := by
      funext j
      rw [T.res_mulOther j k (s j), hs j]
    rw [hfun]
    exact hu
  have hres_diff : (T.res 0 (k + 1)).toFun diff = (T.HH 0 (k + 1)).zero := by
    dsimp [diff]
    rw [(T.res 0 (k + 1)).map_add, ab_hom_neg, hres_sum, ab_add_right_neg]
  rcases (T.ex_Hi 0 k).2 diff hres_diff with ⟨t, ht⟩
  refine ⟨(t, s), ?_⟩
  dsimp [fullMulMap]
  change (T.H 0 (k + 1)).add ((T.mulH 0 k).toFun t) sumS = y
  rw [ht]
  dsimp [diff]
  rw [(T.H 0 (k + 1)).add_assoc, (T.H 0 (k + 1)).add_left_neg, ab_add_zero]

private theorem mumford_regularity_part (T : HyperplaneRegularityTower) (m : Int)
    (hF : IsCMRegular T m) (hH : ∀ k : Int, m ≤ k → IsCMRegularHyp T k) :
    (∀ k : Int, m ≤ k → IsCMRegular T k) ∧
    (∀ (i : Nat), 1 ≤ i → ∀ (k : Int), m - (i : Int) ≤ k → IsZeroAb (T.H i k)) ∧
    (∀ k : Int, m ≤ k → IsSurjHom (hypMulMap T k) → IsSurjHom (fullMulMap T k)) :=
  ⟨cm_regular_persist T m hF hH, cm_higher_vanish T m hF hH, cm_mul_surj T m hF hH⟩

/-! ## Section 3: Monomial Arithmetic & Hypersurface Ideals `O_{P^n}(-d)` -/

private theorem natFinSum_zero : ∀ m : Nat, natFinSum m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by
    dsimp [natFinSum]
    rw [natFinSum_zero m]

private theorem natFinSum_le : ∀ (m : Nat) (f : Fin m → Nat) (i : Fin m), f i ≤ natFinSum m f
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
    dsimp [natFinSum]
    refine Fin.lastCases ?_ ?_ i
    · omega
    · intro j
      have ih := natFinSum_le m (fun r => f r.castSucc) j
      omega

private theorem natFinSum_add :
    ∀ (m : Nat) (f g : Fin m → Nat),
      natFinSum m (fun i => f i + g i) = natFinSum m f + natFinSum m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    dsimp [natFinSum]
    rw [natFinSum_add m (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem fin_castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [Fin.castSucc, Fin.last] at hv
  omega

private theorem natFinSum_single :
    ∀ (m : Nat) (j : Fin m) (c : Nat),
      natFinSum m (fun i => if i = j then c else 0) = c
  | 0, j, _ => Fin.elim0 j
  | m + 1, j, c => by
    dsimp [natFinSum]
    refine Fin.lastCases ?_ ?_ j
    · have hfn : (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = (fun _ => 0) := by
        funext i
        simp [fin_castSucc_ne_last i]
      rw [hfn, natFinSum_zero m]
      simp
    · intro j0
      have hne : Fin.last m ≠ j0.castSucc := (fin_castSucc_ne_last j0).symm
      have hfun : (fun i : Fin m => if i.castSucc = j0.castSucc then c else 0) =
          (fun i : Fin m => if i = j0 then c else 0) := by
        funext i
        by_cases hij : i = j0
        · subst hij; simp
        · have hne2 : i.castSucc ≠ j0.castSucc := by
            intro h
            apply hij
            apply Fin.ext
            have hv := congrArg Fin.val h
            exact hv
          simp [hij, hne2]
      rw [hfun, natFinSum_single m j0 c]
      simp [hne]

private theorem natFinSum_pos_exists :
    ∀ (m : Nat) (f : Fin m → Nat), 1 ≤ natFinSum m f → ∃ i : Fin m, 1 ≤ f i
  | 0, _, h => by dsimp [natFinSum] at h; omega
  | m + 1, f, h => by
    dsimp [natFinSum] at h
    by_cases hlast : 1 ≤ f (Fin.last m)
    · exact ⟨Fin.last m, hlast⟩
    · have hprev : 1 ≤ natFinSum m (fun i => f i.castSucc) := by omega
      rcases natFinSum_pos_exists m (fun i => f i.castSucc) hprev with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private theorem monoDeg_mulVar {n : Nat} (j : Fin (n + 1)) (m : Mono n) :
    monoDeg (mulVar j m) = monoDeg m + 1 := by
  have hfun : mulVar j m = (fun i => m i + if i = j then 1 else 0) := by
    funext i
    dsimp [mulVar]
    by_cases h : i = j <;> simp [h]
  dsimp [monoDeg]
  rw [hfun, natFinSum_add, natFinSum_single]

private theorem hypersurface_part (n d : Nat) (hd : 1 ≤ d) :
    (∀ k : Nat, d ≤ k → MonoMulSurj n (hypersurfaceIdeal n d) k) ∧
    ¬ MonoMulSurj n (hypersurfaceIdeal n d) (d - 1) := by
  let z0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  constructor
  · intro k hk m hdeg hI
    change d ≤ m z0 at hI
    by_cases h0 : d + 1 ≤ m z0
    · let m' : Mono n := fun i => if i = z0 then m i - 1 else m i
      have hmul : mulVar z0 m' = m := by
        funext i
        dsimp [mulVar, m']
        by_cases hi : i = z0
        · subst hi; simp; omega
        · simp [hi]
      have hdeg' : monoDeg m' = k := by
        have h1 := monoDeg_mulVar z0 m'
        rw [hmul, hdeg] at h1
        omega
      refine ⟨z0, m', hdeg', ?_, hmul⟩
      change d ≤ m' z0
      dsimp [m']
      omega
    · have hm0 : m z0 = d := by omega
      let rest : Fin (n + 1) → Nat := fun i => if i = z0 then 0 else m i
      have hsplit : m = fun i => rest i + if i = z0 then m z0 else 0 := by
        funext i
        dsimp [rest]
        by_cases hi : i = z0
        · subst hi; simp
        · simp [hi]
      have hrest_sum : monoDeg m = natFinSum (n + 1) rest + m z0 := by
        dsimp [monoDeg]
        calc
          natFinSum (n + 1) m = natFinSum (n + 1) (fun i => rest i + if i = z0 then m z0 else 0) :=
            congrArg (natFinSum (n + 1)) hsplit
          _ = natFinSum (n + 1) rest + m z0 := by rw [natFinSum_add, natFinSum_single]
      have hrest_pos : 1 ≤ natFinSum (n + 1) rest := by omega
      rcases natFinSum_pos_exists (n + 1) rest hrest_pos with ⟨j, hj⟩
      have hj_ne : j ≠ z0 := by
        intro hEq
        subst hEq
        dsimp [rest] at hj
        omega
      have hmj : 1 ≤ m j := by
        dsimp [rest] at hj
        rw [if_neg hj_ne] at hj
        exact hj
      let m' : Mono n := fun i => if i = j then m i - 1 else m i
      have hmul : mulVar j m' = m := by
        funext i
        dsimp [mulVar, m']
        by_cases hi : i = j
        · subst hi; simp; omega
        · simp [hi]
      have hdeg' : monoDeg m' = k := by
        have h1 := monoDeg_mulVar j m'
        rw [hmul, hdeg] at h1
        omega
      refine ⟨j, m', hdeg', ?_, hmul⟩
      change d ≤ m' z0
      dsimp [m']
      rw [if_neg hj_ne.symm]
      exact hI
  · intro hsurj
    let m0 : Mono n := fun i => if i = z0 then d else 0
    have hdeg0 : monoDeg m0 = (d - 1) + 1 := by
      dsimp [monoDeg, m0]
      rw [natFinSum_single]
      omega
    have hI0 : hypersurfaceIdeal n d m0 := by
      change d ≤ m0 z0
      dsimp [m0]
      omega
    rcases hsurj m0 hdeg0 hI0 with ⟨_, m', hdeg', hI', _⟩
    change d ≤ m' z0 at hI'
    have hle : m' z0 ≤ monoDeg m' := natFinSum_le (n + 1) m' z0
    omega

/-! ## Section 4: `P^2` Collinear Points vs. Length-3 Fat Point -/

private def f0 : Fin 3 := ⟨0, by omega⟩
private def f1 : Fin 3 := ⟨1, by omega⟩
private def f2 : Fin 3 := ⟨2, by omega⟩

private def mkMono2 (a b c : Nat) : Mono 2 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

private theorem mkMono2_0 (a b c : Nat) : mkMono2 a b c f0 = a := rfl
private theorem mkMono2_1 (a b c : Nat) : mkMono2 a b c f1 = b := rfl
private theorem mkMono2_2 (a b c : Nat) : mkMono2 a b c f2 = c := rfl

private theorem monoDeg_two (m : Mono 2) :
    monoDeg m = m f0 + m f1 + m f2 := by
  dsimp [monoDeg, natFinSum, Fin.castSucc, Fin.last, f0, f1, f2]
  omega

private theorem mono2_ext {m₁ m₂ : Mono 2}
    (h0 : m₁ f0 = m₂ f0) (h1 : m₁ f1 = m₂ f1) (h2 : m₁ f2 = m₂ f2) : m₁ = m₂ := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | v + 3 => omega

private theorem mulVar_f0_f0 (m : Mono 2) : mulVar f0 m f0 = m f0 + 1 := rfl
private theorem mulVar_f0_f1 (m : Mono 2) : mulVar f0 m f1 = m f1 := rfl
private theorem mulVar_f0_f2 (m : Mono 2) : mulVar f0 m f2 = m f2 := rfl
private theorem mulVar_f1_f0 (m : Mono 2) : mulVar f1 m f0 = m f0 := rfl
private theorem mulVar_f1_f1 (m : Mono 2) : mulVar f1 m f1 = m f1 + 1 := rfl
private theorem mulVar_f1_f2 (m : Mono 2) : mulVar f1 m f2 = m f2 := rfl
private theorem mulVar_f2_f0 (m : Mono 2) : mulVar f2 m f0 = m f0 := rfl
private theorem mulVar_f2_f1 (m : Mono 2) : mulVar f2 m f1 = m f1 := rfl
private theorem mulVar_f2_f2 (m : Mono 2) : mulVar f2 m f2 = m f2 + 1 := rfl

private theorem collinear_hilbert (d : Nat) (k : Nat) :
    HasHilbertValue 2 (collinearIdeal d) k (collinearHilbert d k) := by
  refine ⟨fun j => mkMono2 (k - j.val) j.val 0, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrFun hab f1
    dsimp only at h1
    rw [mkMono2_1, mkMono2_1] at h1
    exact Fin.ext h1
  · intro a
    have ha_lt : a.val < collinearHilbert d k := a.isLt
    have ha_le_k : a.val ≤ k := by
      have h : a.val < if k < d then k + 1 else d := ha_lt
      by_cases hkd : k < d
      · rw [if_pos hkd] at h; omega
      · rw [if_neg hkd] at h; omega
    have ha_lt_d : a.val < d := by
      have h : a.val < if k < d then k + 1 else d := ha_lt
      by_cases hkd : k < d
      · rw [if_pos hkd] at h; omega
      · rw [if_neg hkd] at h; omega
    constructor
    · dsimp only
      rw [monoDeg_two, mkMono2_0, mkMono2_1, mkMono2_2]
      omega
    · intro hI
      change 1 ≤ mkMono2 (k - a.val) a.val 0 f2 ∨ d ≤ mkMono2 (k - a.val) a.val 0 f1 at hI
      rw [mkMono2_1, mkMono2_2] at hI
      omega
  · intro m hdeg hnotI
    rw [monoDeg_two] at hdeg
    change ¬ (1 ≤ m f2 ∨ d ≤ m f1) at hnotI
    have hm2 : m f2 = 0 := by omega
    have hm1_lt_d : m f1 < d := by omega
    have hm1_lt_c : m f1 < collinearHilbert d k := by
      dsimp [collinearHilbert]
      by_cases hkd : k < d
      · rw [if_pos hkd]; omega
      · rw [if_neg hkd]; omega
    refine ⟨⟨m f1, hm1_lt_c⟩, ?_⟩
    apply mono2_ext
    · dsimp only; rw [mkMono2_0]; omega
    · dsimp only; rw [mkMono2_1]
    · dsimp only; rw [mkMono2_2]; exact hm2.symm

private theorem collinear_mul_part (d : Nat) (hd : 2 ≤ d) :
    (∀ k : Nat, d ≤ k → MonoMulSurj 2 (collinearIdeal d) k) ∧
    ¬ MonoMulSurj 2 (collinearIdeal d) (d - 1) := by
  constructor
  · intro k hk m hdeg hI
    rw [monoDeg_two] at hdeg
    change 1 ≤ m f2 ∨ d ≤ m f1 at hI
    by_cases hm2 : 1 ≤ m f2
    · by_cases hm0 : 1 ≤ m f0
      · let m' := mkMono2 (m f0 - 1) (m f1) (m f2)
        refine ⟨f0, m', ?_, Or.inl (by show 1 ≤ m' f2; dsimp [m']; rw [mkMono2_2]; exact hm2), ?_⟩
        · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
        · apply mono2_ext
          · rw [mulVar_f0_f0]; dsimp [m']; rw [mkMono2_0]; omega
          · rw [mulVar_f0_f1]; dsimp [m']; rw [mkMono2_1]
          · rw [mulVar_f0_f2]; dsimp [m']; rw [mkMono2_2]
      · by_cases hm1 : 1 ≤ m f1
        · let m' := mkMono2 (m f0) (m f1 - 1) (m f2)
          refine ⟨f1, m', ?_, Or.inl (by show 1 ≤ m' f2; dsimp [m']; rw [mkMono2_2]; exact hm2), ?_⟩
          · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
          · apply mono2_ext
            · rw [mulVar_f1_f0]; dsimp [m']; rw [mkMono2_0]
            · rw [mulVar_f1_f1]; dsimp [m']; rw [mkMono2_1]; omega
            · rw [mulVar_f1_f2]; dsimp [m']; rw [mkMono2_2]
        · have hm2_ge2 : 2 ≤ m f2 := by omega
          let m' := mkMono2 (m f0) (m f1) (m f2 - 1)
          refine ⟨f2, m', ?_, Or.inl (by show 1 ≤ m' f2; dsimp [m']; rw [mkMono2_2]; omega), ?_⟩
          · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
          · apply mono2_ext
            · rw [mulVar_f2_f0]; dsimp [m']; rw [mkMono2_0]
            · rw [mulVar_f2_f1]; dsimp [m']; rw [mkMono2_1]
            · rw [mulVar_f2_f2]; dsimp [m']; rw [mkMono2_2]; omega
    · have hm2_zero : m f2 = 0 := by omega
      have hm1_ge_d : d ≤ m f1 := by omega
      by_cases hm0 : 1 ≤ m f0
      · let m' := mkMono2 (m f0 - 1) (m f1) 0
        refine ⟨f0, m', ?_, Or.inr (by show d ≤ m' f1; dsimp [m']; rw [mkMono2_1]; exact hm1_ge_d), ?_⟩
        · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
        · apply mono2_ext
          · rw [mulVar_f0_f0]; dsimp [m']; rw [mkMono2_0]; omega
          · rw [mulVar_f0_f1]; dsimp [m']; rw [mkMono2_1]
          · rw [mulVar_f0_f2]; dsimp [m']; rw [mkMono2_2]; omega
      · have hm1_gt_d : d + 1 ≤ m f1 := by omega
        let m' := mkMono2 0 (m f1 - 1) 0
        refine ⟨f1, m', ?_, Or.inr (by show d ≤ m' f1; dsimp [m']; rw [mkMono2_1]; omega), ?_⟩
        · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
        · apply mono2_ext
          · rw [mulVar_f1_f0]; dsimp [m']; rw [mkMono2_0]; omega
          · rw [mulVar_f1_f1]; dsimp [m']; rw [mkMono2_1]; omega
          · rw [mulVar_f1_f2]; dsimp [m']; rw [mkMono2_2]; omega
  · intro hsurj
    let m0 := mkMono2 0 d 0
    have hdeg0 : monoDeg m0 = (d - 1) + 1 := by
      rw [monoDeg_two]; dsimp [m0]; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
    have hI0 : collinearIdeal d m0 := Or.inr (by show d ≤ m0 f1; dsimp [m0]; rw [mkMono2_1]; omega)
    rcases hsurj m0 hdeg0 hI0 with ⟨j, m', hdeg', hI', hmul⟩
    rw [monoDeg_two] at hdeg'
    change 1 ≤ m' f2 ∨ d ≤ m' f1 at hI'
    rcases hI' with hm2' | hm1'
    · have h2 := congrFun hmul f2
      dsimp [mulVar, m0] at h2
      rw [mkMono2_2] at h2
      by_cases hj : f2 = j
      · rw [if_pos hj] at h2; omega
      · rw [if_neg hj] at h2; omega
    · omega

private theorem thickPoint3_part :
    (∀ k : Nat, HasHilbertValue 2 thickPoint3Ideal k (thick3Hilbert k)) ∧
    (∀ k : Nat, 2 ≤ k → thick3Hilbert k = collinearHilbert 3 k) ∧
    collinearHilbert 3 1 < thick3Hilbert 1 ∧
    (∀ k : Nat, 2 ≤ k → MonoMulSurj 2 thickPoint3Ideal k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      refine ⟨fun _ => mkMono2 0 0 0, ?_, ?_, ?_⟩
      · intro a b _
        have ha : a.val < 1 := by simpa [thick3Hilbert] using a.isLt
        have hb : b.val < 1 := by simpa [thick3Hilbert] using b.isLt
        exact Fin.ext (by omega)
      · intro a
        constructor
        · dsimp only; rw [monoDeg_two, mkMono2_0, mkMono2_1, mkMono2_2]
        · intro hI
          change 2 ≤ mkMono2 0 0 0 f1 + mkMono2 0 0 0 f2 at hI
          rw [mkMono2_1, mkMono2_2] at hI; omega
      · intro m hdeg _
        rw [monoDeg_two] at hdeg
        refine ⟨⟨0, by dsimp [thick3Hilbert]; omega⟩, ?_⟩
        apply mono2_ext
        · dsimp only; rw [mkMono2_0]; omega
        · dsimp only; rw [mkMono2_1]; omega
        · dsimp only; rw [mkMono2_2]; omega
    | succ k' =>
      let e : Fin (thick3Hilbert (k' + 1)) → Mono 2 := fun j =>
        if j.val = 0 then mkMono2 (k' + 1) 0 0
        else if j.val = 1 then mkMono2 k' 1 0
        else mkMono2 k' 0 1
      refine ⟨e, ?_, ?_, ?_⟩
      · intro a b hab
        have ha : a.val < 3 := by simpa [thick3Hilbert] using a.isLt
        have hb : b.val < 3 := by simpa [thick3Hilbert] using b.isLt
        have h1 := congrFun hab f1
        have h2 := congrFun hab f2
        rcases a with ⟨av, _⟩
        rcases b with ⟨bv, _⟩
        match av, bv with
        | 0, 0 => rfl
        | 1, 1 => rfl
        | 2, 2 => rfl
        | 0, 1 => dsimp [e] at h1; rw [mkMono2_1, mkMono2_1] at h1; omega
        | 0, 2 => dsimp [e] at h2; rw [mkMono2_2, mkMono2_2] at h2; omega
        | 1, 0 => dsimp [e] at h1; rw [mkMono2_1, mkMono2_1] at h1; omega
        | 1, 2 => dsimp [e] at h1; rw [mkMono2_1, mkMono2_1] at h1; omega
        | 2, 0 => dsimp [e] at h2; rw [mkMono2_2, mkMono2_2] at h2; omega
        | 2, 1 => dsimp [e] at h1; rw [mkMono2_1, mkMono2_1] at h1; omega
      · intro a
        have ha : a.val < 3 := by simpa [thick3Hilbert] using a.isLt
        rcases a with ⟨av, _⟩
        match av with
        | 0 =>
          constructor
          · rw [monoDeg_two]; dsimp [e]; rw [mkMono2_0, mkMono2_1, mkMono2_2]; try omega
          · intro hI; change 2 ≤ e ⟨0, _⟩ f1 + e ⟨0, _⟩ f2 at hI
            dsimp [e] at hI; rw [mkMono2_1, mkMono2_2] at hI; omega
        | 1 =>
          constructor
          · rw [monoDeg_two]; dsimp [e]; rw [mkMono2_0, mkMono2_1, mkMono2_2]; try omega
          · intro hI; change 2 ≤ e ⟨1, _⟩ f1 + e ⟨1, _⟩ f2 at hI
            dsimp [e] at hI; rw [mkMono2_1, mkMono2_2] at hI; omega
        | 2 =>
          constructor
          · rw [monoDeg_two]; dsimp [e]; rw [mkMono2_0, mkMono2_1, mkMono2_2]; try omega
          · intro hI; change 2 ≤ e ⟨2, _⟩ f1 + e ⟨2, _⟩ f2 at hI
            dsimp [e] at hI; rw [mkMono2_1, mkMono2_2] at hI; omega
      · intro m hdeg hnotI
        rw [monoDeg_two] at hdeg
        change ¬ (2 ≤ m f1 + m f2) at hnotI
        have hsum : m f1 + m f2 ≤ 1 := by omega
        by_cases h1 : m f1 = 1
        · refine ⟨⟨1, by dsimp [thick3Hilbert]; omega⟩, ?_⟩
          apply mono2_ext
          · dsimp [e]; rw [mkMono2_0]; omega
          · dsimp [e]; rw [mkMono2_1]; omega
          · dsimp [e]; rw [mkMono2_2]; omega
        · by_cases h2 : m f2 = 1
          · refine ⟨⟨2, by dsimp [thick3Hilbert]; omega⟩, ?_⟩
            apply mono2_ext
            · dsimp [e]; rw [mkMono2_0]; omega
            · dsimp [e]; rw [mkMono2_1]; omega
            · dsimp [e]; rw [mkMono2_2]; omega
          · refine ⟨⟨0, by dsimp [thick3Hilbert]; omega⟩, ?_⟩
            apply mono2_ext
            · dsimp [e]; rw [mkMono2_0]; omega
            · dsimp [e]; rw [mkMono2_1]; omega
            · dsimp [e]; rw [mkMono2_2]; omega
  · intro k hk
    dsimp [thick3Hilbert, collinearHilbert]
    by_cases h0 : k = 0
    · omega
    · by_cases h3 : k < 3
      · rw [if_neg h0, if_pos h3]; omega
      · rw [if_neg h0, if_neg h3]
  · dsimp [collinearHilbert, thick3Hilbert]; decide
  · intro k hk m hdeg hI
    rw [monoDeg_two] at hdeg
    change 2 ≤ m f1 + m f2 at hI
    by_cases hm0 : 1 ≤ m f0
    · let m' := mkMono2 (m f0 - 1) (m f1) (m f2)
      refine ⟨f0, m', ?_, ?_, ?_⟩
      · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
      · change 2 ≤ m' f1 + m' f2; dsimp [m']; rw [mkMono2_1, mkMono2_2]; exact hI
      · apply mono2_ext
        · rw [mulVar_f0_f0]; dsimp [m']; rw [mkMono2_0]; omega
        · rw [mulVar_f0_f1]; dsimp [m']; rw [mkMono2_1]
        · rw [mulVar_f0_f2]; dsimp [m']; rw [mkMono2_2]
    · have hsum_ge3 : 3 ≤ m f1 + m f2 := by omega
      by_cases hm1 : 1 ≤ m f1
      · let m' := mkMono2 (m f0) (m f1 - 1) (m f2)
        refine ⟨f1, m', ?_, ?_, ?_⟩
        · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
        · change 2 ≤ m' f1 + m' f2; dsimp [m']; rw [mkMono2_1, mkMono2_2]; omega
        · apply mono2_ext
          · rw [mulVar_f1_f0]; dsimp [m']; rw [mkMono2_0]
          · rw [mulVar_f1_f1]; dsimp [m']; rw [mkMono2_1]; omega
          · rw [mulVar_f1_f2]; dsimp [m']; rw [mkMono2_2]
      · have hm2 : 3 ≤ m f2 := by omega
        let m' := mkMono2 (m f0) (m f1) (m f2 - 1)
        refine ⟨f2, m', ?_, ?_, ?_⟩
        · rw [monoDeg_two]; dsimp [m']; rw [mkMono2_0, mkMono2_1, mkMono2_2]; omega
        · change 2 ≤ m' f1 + m' f2; dsimp [m']; rw [mkMono2_1, mkMono2_2]; omega
        · apply mono2_ext
          · rw [mulVar_f2_f0]; dsimp [m']; rw [mkMono2_0]
          · rw [mulVar_f2_f1]; dsimp [m']; rw [mkMono2_1]
          · rw [mulVar_f2_f2]; dsimp [m']; rw [mkMono2_2]; omega

/-! ## Section 5: Uniform Macaulay / Gotzmann Stabilization Bound -/

private theorem macaulay_strict_growth (d : Nat) (h : Nat → Nat)
    (h0 : 1 ≤ h 0)
    (hmono : ∀ k : Nat, h k ≤ h (k + 1))
    (hpers : ∀ k : Nat, h (k + 1) = h k → h k = d) :
    ∀ k : Nat, h k < d → k + 1 ≤ h k
  | 0, _ => h0
  | k + 1, hlt => by
    have hlt_k : h k < d := Nat.lt_of_le_of_lt (hmono k) hlt
    have ih := macaulay_strict_growth d h h0 hmono hpers k hlt_k
    have hne : h (k + 1) ≠ h k := fun heq => Nat.ne_of_lt hlt_k (hpers k heq)
    have hle := hmono k
    omega

private theorem uniform_zero_dim_bound (d : Nat) (h : Nat → Nat)
    (hd : 1 ≤ d) (h0 : 1 ≤ h 0)
    (hmono : ∀ k : Nat, h k ≤ h (k + 1))
    (hbound : ∀ k : Nat, h k ≤ d)
    (hpers : ∀ k : Nat, h (k + 1) = h k → h k = d) :
    ∀ k : Nat, d - 1 ≤ k → h k = d := by
  intro k hk
  have hle := hbound k
  by_cases hlt : h k < d
  · have hgrow := macaulay_strict_growth d h h0 hmono hpers k hlt
    omega
  · omega

end OMA.S_mo_215665

theorem OMA.solution : type_of% @OMA.S_mo_215665.main :=
  ⟨OMA.S_mo_215665.mumford_regularity_part,
   OMA.S_mo_215665.hypersurface_part,
   ⟨fun d hd => ⟨OMA.S_mo_215665.collinear_hilbert d, OMA.S_mo_215665.collinear_mul_part d hd⟩,
    OMA.S_mo_215665.thickPoint3_part⟩,
   OMA.S_mo_215665.uniform_zero_dim_bound⟩
