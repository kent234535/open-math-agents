import OMAStatements.S_mo_470686
import Mathlib.Init

/-!
# Proof of MathOverflow 470686: Fivebrane Bordism `Ω_d^{Fivebrane}`

All helper definitions and lemmas are marked `private` and are 100% reachable from
`OMA.solution`. Zero `Classical.choice` is used.
-/

namespace OMA.S_mo_470686_Proof

open OMA.S_mo_470686

/-! ### Part 0: Constructive Abelian Group Helpers -/

private def abZero (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := by
    have h := B.add_neg B.zero
    rw [B.zero_add] at h
    exact h.symm

private theorem ab_add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add (A : AbGrp) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_eq_of_add_neg_eq_zero (A : AbGrp) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc a = A.add a A.zero := (ab_add_zero A a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [ab_neg_add]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private theorem ab_inj_of_ker_zero {A B : AbGrp} (f : AbHom A B)
    (hker : ∀ x, f.toFun x = B.zero → x = A.zero) : IsAbInj f := by
  intro a b hab
  apply ab_eq_of_add_neg_eq_zero A
  apply hker
  rw [f.map_add, f.map_neg, hab, B.add_neg]

private theorem abId_iso (A : AbGrp) : IsAbIso (abId A) :=
  ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

private theorem abComp_iso {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbIso g) (hf : IsAbIso f) : IsAbIso (abComp g f) := by
  constructor
  · intro a₁ a₂ h
    exact hf.1 a₁ a₂ (hg.1 _ _ h)
  · intro c
    rcases hg.2 c with ⟨b, hb⟩
    rcases hf.2 b with ⟨a, ha⟩
    exact ⟨a, by dsimp [abComp]; rw [ha, hb]⟩

private theorem abComp_surj {A B C : AbGrp} {g : AbHom B C} {f : AbHom A B}
    (hg : IsAbSurj g) (hf : IsAbSurj f) : IsAbSurj (abComp g f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  exact ⟨a, by dsimp [abComp]; rw [ha, hb]⟩

private theorem isAbZero_zeroGrp : IsAbZero ZeroGrp := by
  intro a; cases a; rfl

/-! ### Part 1: Whitehead Tower Connectivity of `BString = BO⟨8⟩` and `BFivebrane = BO⟨9⟩` -/

private theorem part1_whitehead_tower :
    (∀ k : Nat, k ≤ 7 → IsAbZero (whiteheadPiBO 8 k)) ∧
    ¬ IsAbZero (whiteheadPiBO 8 8) ∧
    (∀ k : Nat, k ≤ 8 → IsAbZero (whiteheadPiBO 9 k)) ∧
    ¬ IsAbZero (whiteheadPiBO 9 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    unfold whiteheadPiBO
    have hlt : k < 8 := by omega
    simp only [hlt, ↓reduceIte]
    exact isAbZero_zeroGrp
  · intro hz
    have h1 : (1 : Int) = 0 := hz (1 : Int)
    cases h1
  · intro k hk
    unfold whiteheadPiBO
    have hlt : k < 9 := by omega
    simp only [hlt, ↓reduceIte]
    exact isAbZero_zeroGrp
  · intro hz
    have h1 : true = false := hz true
    cases h1

/-! ### Part 2: General AHSS Connectivity Edge Isomorphism and Threshold Transgression -/

private theorem pageStep_iso_of_zero_strip (SS : FirstQuadSS) {N : Nat}
    (hstrip : HasZeroStrip SS N) (r q : Nat) (hr : r + 2 ≤ N) :
    IsAbIso (SS.pageStep r q) := by
  if hq : q < r + 1 then
    exact SS.pageStep_iso_high r q hq
  else
    obtain ⟨m, rfl⟩ : ∃ m : Nat, q = r + 1 + m := ⟨q - (r + 1), by omega⟩
    refine ⟨?_, SS.pageStep_surj r (r + 1 + m)⟩
    apply ab_inj_of_ker_zero
    intro x hx
    have hdom0 : IsAbZero (SS.E r (r + 2 + 0) m) :=
      SS.zero_persists r (r + 2 + 0) m (hstrip (r + 2 + 0) m (by omega) (by omega))
    rcases (SS.pageStep_exact r m x).mp hx with ⟨a, ha⟩
    have ha0 : a = (SS.E r (r + 2 + 0) m).zero := hdom0 a
    rw [← ha, ha0, (SS.d r 0 m).map_zero]

private theorem col0Iter_iso_of_zero_strip (SS : FirstQuadSS) {N : Nat}
    (hstrip : HasZeroStrip SS N) (q : Nat) :
    ∀ k : Nat, k + 1 ≤ N → IsAbIso (col0Iter SS q k)
  | 0, _ => abId_iso (SS.E 0 0 q)
  | r + 1, hk => by
    dsimp [col0Iter]
    have hstep : IsAbIso (SS.pageStep r q) :=
      pageStep_iso_of_zero_strip SS hstrip r q (by omega)
    have hprev : IsAbIso (col0Iter SS q r) :=
      col0Iter_iso_of_zero_strip SS hstrip q r (by omega)
    exact abComp_iso hstep hprev

private theorem edgeToA_iso_of_zero_strip (SS : FirstQuadSS) {N : Nat}
    (hstrip : HasZeroStrip SS N) (d : Nat) (hd : d ≤ N) :
    IsAbIso (SS.edgeToA d) := by
  apply SS.edgeToA_iso_of_strip_zero d
  intro p hp1 hpd
  exact SS.zero_persists_inf p (d - p) (hstrip p (d - p) hp1 (by omega))

private theorem part2_ahss_edge_and_transgression
    (SS : FirstQuadSS) (N : Nat) (hstrip : HasZeroStrip SS N) :
    (∀ d : Nat, d + 1 ≤ N → IsAbIso (edgeHom SS d)) ∧
    (∀ m : Nat, N = m + 1 →
      ∃ (φ : AbHom (SS.E 0 0 (m + 1)) (SS.E m 0 (m + 1)))
        (π : AbHom (SS.E m 0 (m + 1)) (SS.A (m + 1))),
        IsAbIso φ ∧
        IsAbSurj π ∧
        IsExactAt (SS.d m 0 0) π ∧
        (∀ x, (edgeHom SS (m + 1)).toFun x = π.toFun (φ.toFun x))) := by
  constructor
  · intro d hd
    unfold edgeHom
    have h1 : IsAbIso (col0Iter SS d d) := col0Iter_iso_of_zero_strip SS hstrip d d hd
    have h2 : IsAbIso (SS.stabilize_col0 d) := SS.stabilize_col0_iso d
    have h3 : IsAbIso (SS.edgeToA d) := edgeToA_iso_of_zero_strip SS hstrip d (by omega)
    exact abComp_iso h3 (abComp_iso h2 h1)
  · intro m hN
    subst hN
    let φ : AbHom (SS.E 0 0 (m + 1)) (SS.E m 0 (m + 1)) := col0Iter SS (m + 1) m
    let ψ : AbHom (SS.E (m + 1) 0 (m + 1)) (SS.A (m + 1)) :=
      abComp (SS.edgeToA (m + 1)) (SS.stabilize_col0 (m + 1))
    let π : AbHom (SS.E m 0 (m + 1)) (SS.A (m + 1)) :=
      abComp ψ (SS.pageStep m (m + 1))
    have hφ : IsAbIso φ := col0Iter_iso_of_zero_strip SS hstrip (m + 1) m (Nat.le_refl _)
    have hψ : IsAbIso ψ :=
      abComp_iso (edgeToA_iso_of_zero_strip SS hstrip (m + 1) (Nat.le_refl _))
                 (SS.stabilize_col0_iso (m + 1))
    have hπ_surj : IsAbSurj π := abComp_surj hψ.2 (SS.pageStep_surj m (m + 1))
    have hπ_exact : IsExactAt (SS.d m 0 0) π := by
      intro b
      constructor
      · intro hb
        have hb0 : (SS.pageStep m (m + 1)).toFun b = (SS.E (m + 1) 0 (m + 1)).zero :=
          hψ.1 _ _ (hb.trans ψ.map_zero.symm)
        exact (SS.pageStep_exact m 0 b).mp hb0
      · intro hex
        have hb0 : (SS.pageStep m (m + 1)).toFun b = (SS.E (m + 1) 0 (m + 1)).zero :=
          (SS.pageStep_exact m 0 b).mpr hex
        dsimp [π, abComp]
        rw [hb0, ψ.map_zero]
    exact ⟨φ, π, hφ, hπ_surj, hπ_exact, fun _ => rfl⟩

/-! ### Part 3: Fivebrane (`N = 8`) vs String (`N = 7`) Bordism Consequences -/

private theorem fivebrane_d8_nontrivial (SS : FirstQuadSS) (hstrip : HasZeroStrip SS 8)
    (hE9 : AbIso (SS.E 7 9 0) Z2Grp)
    (hE8 : AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp)) :
    ¬ IsAbZero (SS.A 8) := by
  intro hA8
  obtain ⟨φ, π, hφ, _, hπ_ex, _⟩ := (part2_ahss_edge_and_transgression SS 8 hstrip).2 7 rfl
  rcases hE9 with ⟨f9, hf9⟩
  rcases hE8 with ⟨f8, hf8⟩
  -- Since A_8 = 0, π = 0, so SS.d 7 0 0 : E^9_{9, 0} → E^9_{0, 8} is surjective!
  have hd_surj : IsAbSurj (SS.d 7 0 0) := by
    intro b
    exact (hπ_ex b).mp (hA8 (π.toFun b))
  -- Construct a surjection Bool → Bool × Bool by lifting through f9, d, φ, f8
  -- Wait: we only have forward isos f9 : E 7 9 0 → Bool and f8 : E 0 0 8 → Bool × Bool,
  -- so prove directly by picking 3 elements of Bool × Bool without needing an explicit inverse!
  rcases hf8.2 (false, false) with ⟨x0, hx0⟩
  rcases hf8.2 (false, true) with ⟨x1, hx1⟩
  rcases hf8.2 (true, false) with ⟨x2, hx2⟩
  rcases hd_surj (φ.toFun x0) with ⟨y0, hy0⟩
  rcases hd_surj (φ.toFun x1) with ⟨y1, hy1⟩
  rcases hd_surj (φ.toFun x2) with ⟨y2, hy2⟩
  have heq_of_f9 : ∀ {u v : (SS.E 7 9 0).Carrier} {a b : (SS.E 0 0 8).Carrier},
      (SS.d 7 0 0).toFun u = φ.toFun a →
      (SS.d 7 0 0).toFun v = φ.toFun b →
      f9.toFun u = f9.toFun v →
      f8.toFun a = f8.toFun b := by
    intro u v a b hu hv hf
    have huv : u = v := hf9.1 u v hf
    have hab : a = b := hφ.1 a b (by rw [← hu, ← hv, huv])
    rw [hab]
  cases h0 : f9.toFun y0 <;> cases h1 : f9.toFun y1 <;> cases h2 : f9.toFun y2
  · have h := heq_of_f9 hy0 hy1 (h0.trans h1.symm); rw [hx0, hx1] at h; cases h
  · have h := heq_of_f9 hy0 hy1 (h0.trans h1.symm); rw [hx0, hx1] at h; cases h
  · have h := heq_of_f9 hy0 hy2 (h0.trans h2.symm); rw [hx0, hx2] at h; cases h
  · have h := heq_of_f9 hy1 hy2 (h1.trans h2.symm); rw [hx1, hx2] at h; cases h
  · have h := heq_of_f9 hy1 hy2 (h1.trans h2.symm); rw [hx1, hx2] at h; cases h
  · have h := heq_of_f9 hy0 hy2 (h0.trans h2.symm); rw [hx0, hx2] at h; cases h
  · have h := heq_of_f9 hy0 hy1 (h0.trans h1.symm); rw [hx0, hx1] at h; cases h
  · have h := heq_of_f9 hy0 hy1 (h0.trans h1.symm); rw [hx0, hx1] at h; cases h

private theorem part3_fivebrane_and_string :
    (∀ (SS : FirstQuadSS), HasZeroStrip SS 8 →
      (∀ d : Nat, d ≤ 7 → IsAbIso (edgeHom SS d)) ∧
      (AbIso (SS.E 7 9 0) Z2Grp →
       AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp) →
       ¬ IsAbZero (SS.A 8))) ∧
    (∀ (SS : FirstQuadSS), HasZeroStrip SS 7 →
      ∀ d : Nat, d ≤ 6 → IsAbIso (edgeHom SS d)) := by
  constructor
  · intro SS hstrip
    refine ⟨fun d hd => (part2_ahss_edge_and_transgression SS 8 hstrip).1 d (by omega),
            fivebrane_d8_nontrivial SS hstrip⟩
  · intro SS hstrip d hd
    exact (part2_ahss_edge_and_transgression SS 7 hstrip).1 d (by omega)

/-! ### Part 4: Concrete Non-Vacuity Spectral Sequence Witnesses (`String` and `Fivebrane`) -/

private def Z240Grp : AbGrp := ZModGrp 240 (by decide)

private def abCast {G H : AbGrp} (h : G = H) : AbHom G H :=
  h ▸ abId G

private theorem abCast_iso {G H : AbGrp} (h : G = H) : IsAbIso (abCast h) := by
  cases h; exact abId_iso G

/-- Concrete `String` AHSS (`N = 7`): `E²_{0,7} = ℤ/240`, `E²_{8,0} = ℤ/240`,
transgression `d⁸ : E⁸_{8,0} → E⁸_{0,7}` is the identity, yielding `Ω₇^{String} = A₇ = 0`. -/
private def stringE (r p q : Nat) : AbGrp :=
  if p = 0 ∧ q = 7 ∧ r < 7 then Z240Grp
  else if p = 8 ∧ q = 0 then Z240Grp
  else ZeroGrp

private theorem stringE_col0_zero (r q : Nat) (h : ¬ (q = 7 ∧ r < 7)) :
    IsAbZero (stringE r 0 q) := by
  unfold stringE
  have h1 : ¬ (0 = 0 ∧ q = 7 ∧ r < 7) := fun ⟨_, hq, hr⟩ => h ⟨hq, hr⟩
  have h2 : ¬ (0 = 8 ∧ q = 0) := by omega
  rw [if_neg h1, if_neg h2]
  exact isAbZero_zeroGrp

private def stringD (r p q : Nat) :
    AbHom (stringE r (r + 2 + p) q) (stringE r p (r + 1 + q)) :=
  if h : r = 6 ∧ p = 0 ∧ q = 0 then
    match r, p, q, h with
    | 6, 0, 0, ⟨rfl, rfl, rfl⟩ => abId Z240Grp
  else
    abZero _ _

private def stringPageStep (r q : Nat) : AbHom (stringE r 0 q) (stringE (r + 1) 0 q) :=
  if h : q = 7 ∧ r < 6 then
    abCast (by
      rcases h with ⟨rfl, hr⟩
      have hr1 : r < 7 := by omega
      have hr2 : r + 1 < 7 := by omega
      unfold stringE
      rw [if_pos ⟨rfl, rfl, hr1⟩, if_pos ⟨rfl, rfl, hr2⟩])
  else
    abZero _ _

private def stringSS : FirstQuadSS where
  E := stringE
  d := stringD
  pageStep := stringPageStep
  pageStep_surj r q := by
    unfold stringPageStep
    if h : q = 7 ∧ r < 6 then
      rw [dif_pos h]
      exact (abCast_iso _).2
    else
      rw [dif_neg h]
      have hzero : IsAbZero (stringE (r + 1) 0 q) :=
        stringE_col0_zero (r + 1) q (fun ⟨hq, hr⟩ => h ⟨hq, by omega⟩)
      intro b
      exact ⟨(stringE r 0 q).zero, (hzero b).symm⟩
  pageStep_exact r m := by
    if h : r = 6 ∧ m = 0 then
      rcases h with ⟨rfl, rfl⟩
      intro b
      constructor
      · intro _
        refine ⟨b, ?_⟩
        rfl
      · intro _
        rfl
    else
      intro b
      have hd : stringD r 0 m = abZero _ _ := by
        unfold stringD
        exact dif_neg (fun ⟨hr, _, hm⟩ => h ⟨hr, hm⟩)
      rw [hd]
      if h7 : r + 1 + m = 7 ∧ r < 6 then
        have hstep : IsAbInj (stringPageStep r (r + 1 + m)) := by
          unfold stringPageStep
          rw [dif_pos h7]
          exact (abCast_iso _).1
        constructor
        · intro hb
          have hb0 : b = (stringE r 0 (r + 1 + m)).zero :=
            hstep b _ (hb.trans (stringPageStep r (r + 1 + m)).map_zero.symm)
          exact ⟨(stringE r (r + 2 + 0) m).zero, hb0.symm⟩
        · rintro ⟨_, ha⟩
          change (stringE r 0 (r + 1 + m)).zero = b at ha
          rw [← ha, (stringPageStep r (r + 1 + m)).map_zero]
      else
        have hzero : IsAbZero (stringE r 0 (r + 1 + m)) :=
          stringE_col0_zero r (r + 1 + m) (fun ⟨hq, hr⟩ => by
            by_cases hr6 : r < 6
            · exact h7 ⟨hq, hr6⟩
            · exact h ⟨by omega, by omega⟩)
        constructor
        · intro _
          exact ⟨(stringE r (r + 2 + 0) m).zero, (hzero b).symm⟩
        · intro _
          rw [hzero b, (stringPageStep r (r + 1 + m)).map_zero]
  pageStep_iso_high r q hq := by
    have hzero1 : IsAbZero (stringE r 0 q) :=
      stringE_col0_zero r q (fun ⟨hq7, hr7⟩ => by omega)
    have hzero2 : IsAbZero (stringE (r + 1) 0 q) :=
      stringE_col0_zero (r + 1) q (fun ⟨hq7, hr7⟩ => by omega)
    constructor
    · intro a b _; rw [hzero1 a, hzero1 b]
    · intro b; exact ⟨(stringE r 0 q).zero, by rw [hzero2 b, (stringPageStep r q).map_zero]⟩
  zero_persists r p q h0 := by
    unfold stringE at h0 ⊢
    if h1 : p = 0 ∧ q = 7 ∧ r < 7 then
      have h0' : p = 0 ∧ q = 7 ∧ 0 < 7 := ⟨h1.1, h1.2.1, by decide⟩
      rw [if_pos h0'] at h0
      have hc : (⟨1, by decide⟩ : Fin 240) = ⟨0, by decide⟩ := h0 ⟨1, by decide⟩
      cases hc
    else
      rw [if_neg h1]
      if h2 : p = 8 ∧ q = 0 then
        have h0' : ¬ (p = 0 ∧ q = 7 ∧ 0 < 7) := by omega
        rw [if_neg h0', if_pos h2] at h0
        have hc : (⟨1, by decide⟩ : Fin 240) = ⟨0, by decide⟩ := h0 ⟨1, by decide⟩
        cases hc
      else
        rw [if_neg h2]
        exact isAbZero_zeroGrp
  EInf _ _ := ZeroGrp
  stabilize_col0 q := abZero _ _
  stabilize_col0_iso q := by
    have hzero : IsAbZero (stringE q 0 q) :=
      stringE_col0_zero q q (fun ⟨hq7, hr7⟩ => by omega)
    constructor
    · intro a b _; rw [hzero a, hzero b]
    · intro b; cases b; exact ⟨(stringE q 0 q).zero, rfl⟩
  zero_persists_inf _ _ _ := isAbZero_zeroGrp
  A _ := ZeroGrp
  edgeToA _ := abId ZeroGrp
  edgeToA_iso_of_strip_zero _ _ := abId_iso ZeroGrp

/-- Concrete `Fivebrane` AHSS (`N = 8`): `E²_{0,7} = ℤ/240`, `E²_{0,8} = ℤ/2 ⊕ ℤ/2`,
`E²_{9,0} = ℤ/2`, transgression `d⁹ : ℤ/2 → ℤ/2 ⊕ ℤ/2` is `b ↦ (b, false)`,
yielding `Ω₇^{Fivebrane} = ℤ/240` and `Ω₈^{Fivebrane} = ℤ/2`. -/
private def fiveE (r p q : Nat) : AbGrp :=
  if p = 0 ∧ q = 7 then Z240Grp
  else if p = 0 ∧ q = 8 ∧ r < 8 then abSum Z2Grp Z2Grp
  else if p = 0 ∧ q = 8 then Z2Grp
  else if p = 9 ∧ q = 0 then Z2Grp
  else ZeroGrp

private theorem fiveE_col0_zero (r q : Nat) (h7 : q ≠ 7) (h8 : q ≠ 8) :
    IsAbZero (fiveE r 0 q) := by
  unfold fiveE
  have c1 : ¬ (0 = 0 ∧ q = 7) := fun ⟨_, h⟩ => h7 h
  have c2 : ¬ (0 = 0 ∧ q = 8 ∧ r < 8) := fun ⟨_, h, _⟩ => h8 h
  have c3 : ¬ (0 = 0 ∧ q = 8) := fun ⟨_, h⟩ => h8 h
  have c4 : ¬ (0 = 9 ∧ q = 0) := by omega
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
  exact isAbZero_zeroGrp

private def fiveD9 : AbHom Z2Grp (abSum Z2Grp Z2Grp) where
  toFun b := (b, false)
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def fiveProj2 : AbHom (abSum Z2Grp Z2Grp) Z2Grp where
  toFun p := p.2
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def fiveD (r p q : Nat) :
    AbHom (fiveE r (r + 2 + p) q) (fiveE r p (r + 1 + q)) :=
  if h : r = 7 ∧ p = 0 ∧ q = 0 then
    match r, p, q, h with
    | 7, 0, 0, ⟨rfl, rfl, rfl⟩ => fiveD9
  else
    abZero _ _

private def fivePageStep (r q : Nat) : AbHom (fiveE r 0 q) (fiveE (r + 1) 0 q) :=
  if h7 : q = 7 then
    abCast (by subst h7; rfl)
  else if h8 : q = 8 then
    if hr : r < 7 then
      abCast (by
        subst h8
        unfold fiveE
        have h1 : ¬ (0 = 0 ∧ 8 = 7) := by decide
        have hr1 : r < 8 := by omega
        have hr2 : r + 1 < 8 := by omega
        rw [if_neg h1, if_pos ⟨rfl, rfl, hr1⟩, if_neg h1, if_pos ⟨rfl, rfl, hr2⟩])
    else if hr7 : r = 7 then
      match q, r, h8, hr7 with
      | 8, 7, rfl, rfl => fiveProj2
    else
      abCast (by
        subst h8
        unfold fiveE
        have h1 : ¬ (0 = 0 ∧ 8 = 7) := by decide
        have hr1 : ¬ (0 = 0 ∧ 8 = 8 ∧ r < 8) := by omega
        have hr2 : ¬ (0 = 0 ∧ 8 = 8 ∧ r + 1 < 8) := by omega
        rw [if_neg h1, if_neg hr1, if_neg h1, if_neg hr2, if_pos ⟨rfl, rfl⟩])
  else
    abZero _ _

private def fiveEInf (p q : Nat) : AbGrp :=
  if p = 0 ∧ q = 7 then Z240Grp
  else if p = 0 ∧ q = 8 then Z2Grp
  else ZeroGrp

private theorem fiveEInf_col0_zero (q : Nat) (h7 : q ≠ 7) (h8 : q ≠ 8) :
    IsAbZero (fiveEInf 0 q) := by
  unfold fiveEInf
  have c1 : ¬ (0 = 0 ∧ q = 7) := fun ⟨_, h⟩ => h7 h
  have c2 : ¬ (0 = 0 ∧ q = 8) := fun ⟨_, h⟩ => h8 h
  rw [if_neg c1, if_neg c2]
  exact isAbZero_zeroGrp

private def fiveStabCol0 (q : Nat) : AbHom (fiveE q 0 q) (fiveEInf 0 q) :=
  if h7 : q = 7 then
    abCast (by subst h7; rfl)
  else if h8 : q = 8 then
    abCast (by subst h8; rfl)
  else
    abZero _ _

private def fiveSS : FirstQuadSS where
  E := fiveE
  d := fiveD
  pageStep := fivePageStep
  pageStep_surj r q := by
    unfold fivePageStep
    if h7 : q = 7 then
      rw [dif_pos h7]; exact (abCast_iso _).2
    else if h8 : q = 8 then
      rw [dif_neg h7, dif_pos h8]
      if hr : r < 7 then
        rw [dif_pos hr]; exact (abCast_iso _).2
      else if hr7 : r = 7 then
        subst h8; subst hr7
        rw [dif_neg hr, dif_pos rfl]
        intro b; exact ⟨(false, b), rfl⟩
      else
        rw [dif_neg hr, dif_neg hr7]; exact (abCast_iso _).2
    else
      rw [dif_neg h7, dif_neg h8]
      have hzero := fiveE_col0_zero (r + 1) q h7 h8
      intro b; exact ⟨(fiveE r 0 q).zero, (hzero b).symm⟩
  pageStep_exact r m := by
    if h : r = 7 ∧ m = 0 then
      rcases h with ⟨rfl, rfl⟩
      intro b
      constructor
      · intro hb
        cases b with
        | mk b1 b2 =>
          change b2 = false at hb
          subst hb
          exact ⟨b1, rfl⟩
      · rintro ⟨a, ha⟩
        change (a, false) = b at ha
        rw [← ha]
        rfl
    else
      intro b
      have hd : fiveD r 0 m = abZero _ _ := by
        unfold fiveD
        exact dif_neg (fun ⟨hr, _, hm⟩ => h ⟨hr, hm⟩)
      rw [hd]
      have hinj : IsAbInj (fivePageStep r (r + 1 + m)) := by
        unfold fivePageStep
        if h7 : r + 1 + m = 7 then
          rw [dif_pos h7]; exact (abCast_iso _).1
        else if h8 : r + 1 + m = 8 then
          rw [dif_neg h7, dif_pos h8]
          have hne7 : r ≠ 7 := fun hr7 => h ⟨hr7, by omega⟩
          if hr : r < 7 then
            rw [dif_pos hr]; exact (abCast_iso _).1
          else
            rw [dif_neg hr, dif_neg hne7]; exact (abCast_iso _).1
        else
          rw [dif_neg h7, dif_neg h8]
          have hzero := fiveE_col0_zero r (r + 1 + m) h7 h8
          intro x y _; rw [hzero x, hzero y]
      constructor
      · intro hb
        have hb0 : b = (fiveE r 0 (r + 1 + m)).zero :=
          hinj b _ (hb.trans (fivePageStep r (r + 1 + m)).map_zero.symm)
        exact ⟨(fiveE r (r + 2 + 0) m).zero, hb0.symm⟩
      · rintro ⟨_, ha⟩
        change (fiveE r 0 (r + 1 + m)).zero = b at ha
        rw [← ha, (fivePageStep r (r + 1 + m)).map_zero]
  pageStep_iso_high r q hq := by
    unfold fivePageStep
    if h7 : q = 7 then
      rw [dif_pos h7]; exact abCast_iso _
    else if h8 : q = 8 then
      rw [dif_neg h7, dif_pos h8]
      have hr : ¬ (r < 7) := by omega
      have hr7 : r ≠ 7 := by omega
      rw [dif_neg hr, dif_neg hr7]; exact abCast_iso _
    else
      rw [dif_neg h7, dif_neg h8]
      have hzero1 := fiveE_col0_zero r q h7 h8
      have hzero2 := fiveE_col0_zero (r + 1) q h7 h8
      constructor
      · intro a b _; rw [hzero1 a, hzero1 b]
      · intro b; exact ⟨(fiveE r 0 q).zero, (hzero2 b).symm⟩
  zero_persists r p q h0 := by
    unfold fiveE at h0 ⊢
    if h1 : p = 0 ∧ q = 7 then
      rw [if_pos h1] at h0
      have hc : (⟨1, by decide⟩ : Fin 240) = ⟨0, by decide⟩ := h0 ⟨1, by decide⟩
      cases hc
    else if h2 : p = 0 ∧ q = 8 then
      have h0' : p = 0 ∧ q = 8 ∧ 0 < 8 := ⟨h2.1, h2.2, by decide⟩
      rw [if_neg h1, if_pos h0'] at h0
      have hc : (true, false) = (false, false) := h0 (true, false)
      cases hc
    else if h3 : p = 9 ∧ q = 0 then
      have h2' : ¬ (p = 0 ∧ q = 8 ∧ 0 < 8) := fun x => h2 ⟨x.1, x.2.1⟩
      rw [if_neg h1, if_neg h2', if_neg h2, if_pos h3] at h0
      have hc : true = false := h0 true
      cases hc
    else
      have h2' : ¬ (p = 0 ∧ q = 8 ∧ r < 8) := fun x => h2 ⟨x.1, x.2.1⟩
      rw [if_neg h1, if_neg h2', if_neg h2, if_neg h3]
      exact isAbZero_zeroGrp
  EInf := fiveEInf
  stabilize_col0 := fiveStabCol0
  stabilize_col0_iso q := by
    unfold fiveStabCol0
    if h7 : q = 7 then
      rw [dif_pos h7]; exact abCast_iso _
    else if h8 : q = 8 then
      rw [dif_neg h7, dif_pos h8]; exact abCast_iso _
    else
      rw [dif_neg h7, dif_neg h8]
      have hzero1 := fiveE_col0_zero q q h7 h8
      have hzero2 := fiveEInf_col0_zero q h7 h8
      constructor
      · intro a b _; rw [hzero1 a, hzero1 b]
      · intro b; exact ⟨(fiveE q 0 q).zero, (hzero2 b).symm⟩
  zero_persists_inf p q h0 := by
    unfold fiveE at h0
    unfold fiveEInf
    if h1 : p = 0 ∧ q = 7 then
      rw [if_pos h1] at h0
      have hc : (⟨1, by decide⟩ : Fin 240) = ⟨0, by decide⟩ := h0 ⟨1, by decide⟩
      cases hc
    else if h2 : p = 0 ∧ q = 8 then
      have h0' : p = 0 ∧ q = 8 ∧ 0 < 8 := ⟨h2.1, h2.2, by decide⟩
      rw [if_neg h1, if_pos h0'] at h0
      have hc : (true, false) = (false, false) := h0 (true, false)
      cases hc
    else
      rw [if_neg h1, if_neg h2]
      exact isAbZero_zeroGrp
  A d := fiveEInf 0 d
  edgeToA d := abId (fiveEInf 0 d)
  edgeToA_iso_of_strip_zero d _ := abId_iso (fiveEInf 0 d)

private theorem part4_concrete_witnesses :
    (∃ SS : FirstQuadSS,
      HasZeroStrip SS 7 ∧
      AbIso (SS.E 0 0 7) (ZModGrp 240 (by decide)) ∧
      IsAbZero (SS.A 7)) ∧
    (∃ SS : FirstQuadSS,
      HasZeroStrip SS 8 ∧
      AbIso (SS.E 0 0 7) (ZModGrp 240 (by decide)) ∧
      AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp) ∧
      AbIso (SS.E 0 9 0) Z2Grp ∧
      AbIso (SS.A 7) (ZModGrp 240 (by decide)) ∧
      AbIso (SS.A 8) Z2Grp) := by
  constructor
  · refine ⟨stringSS, ?_, ⟨abId Z240Grp, abId_iso Z240Grp⟩, isAbZero_zeroGrp⟩
    intro p q hp1 hp7
    dsimp only [stringSS, stringE]
    have hp0 : ¬ (p = 0 ∧ q = 7 ∧ 0 < 7) := by omega
    have hp8 : ¬ (p = 8 ∧ q = 0) := by omega
    simp only [hp0, hp8, ↓reduceIte]
    exact isAbZero_zeroGrp
  · refine ⟨fiveSS, ?_,
      ⟨abId Z240Grp, abId_iso Z240Grp⟩,
      ⟨abId (abSum Z2Grp Z2Grp), abId_iso (abSum Z2Grp Z2Grp)⟩,
      ⟨abId Z2Grp, abId_iso Z2Grp⟩,
      ⟨abId Z240Grp, abId_iso Z240Grp⟩,
      ⟨abId Z2Grp, abId_iso Z2Grp⟩⟩
    intro p q hp1 hp8
    dsimp only [fiveSS, fiveE]
    have h1 : ¬ (p = 0 ∧ q = 7) := by omega
    have h2 : ¬ (p = 0 ∧ q = 8 ∧ 0 < 8) := by omega
    have h3 : ¬ (p = 0 ∧ q = 8) := by omega
    have h4 : ¬ (p = 9 ∧ q = 0) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    exact isAbZero_zeroGrp

end OMA.S_mo_470686_Proof

theorem OMA.solution : type_of% @OMA.S_mo_470686.main :=
  ⟨OMA.S_mo_470686_Proof.part1_whitehead_tower,
   OMA.S_mo_470686_Proof.part2_ahss_edge_and_transgression,
   OMA.S_mo_470686_Proof.part3_fivebrane_and_string,
   OMA.S_mo_470686_Proof.part4_concrete_witnesses⟩
