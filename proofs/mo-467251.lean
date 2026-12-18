import OMAStatements.S_mo_467251
import Mathlib.Init

open OMA.S_mo_467251

/-! ### Section 1: Part 1 — Compactification Extension Criterion -/

private def catIsoSymm {C : CatData} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X where
  hom := e.inv
  inv := e.hom
  inv_comp := e.comp_inv
  comp_inv := e.inv_comp

private def catIsoTrans {C : CatData} {X Y Z : C.Obj}
    (e1 : CatIso C X Y) (e2 : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  inv_comp := by
    rw [C.comp_assoc, ← C.comp_assoc e2.inv e2.hom e1.hom, e2.inv_comp, C.id_comp, e1.inv_comp]
  comp_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e1.hom e1.inv e2.inv, e1.comp_inv, C.id_comp, e2.comp_inv]

private def catIsoMap {C D : CatData} (F : FunctorData C D) {X Y : C.Obj}
    (e : CatIso C X Y) : CatIso D (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  inv_comp := by rw [← F.map_comp, e.inv_comp, F.map_id]
  comp_inv := by rw [← F.map_comp, e.comp_inv, F.map_id]

private theorem compactification_extension_algebraizable
    (CohX CohXbar CohXan CohXbaran : CatData)
    (G : CompactificationGAGA CohX CohXbar CohXan CohXbaran)
    (E : CohXan.Obj) (hext : ExtendsToCompactification G.jAn E) :
    IsAlgebraizable G.anX E := by
  obtain ⟨Ebar, ⟨isoExt⟩⟩ := hext
  let Fbar : CohXbar.Obj := G.gagaXbar.invFun.obj Ebar
  let F : CohX.Obj := G.jAlg.obj Fbar
  let iso1 : CatIso CohXan (G.anX.obj F) (G.jAn.obj (G.gagaXbar.toFun.obj Fbar)) :=
    catIsoSymm (G.commIso.app Fbar)
  let iso2 : CatIso CohXan (G.jAn.obj (G.gagaXbar.toFun.obj Fbar)) (G.jAn.obj Ebar) :=
    catIsoMap G.jAn (G.gagaXbar.counitIso.app Ebar)
  exact ⟨F, ⟨catIsoTrans (catIsoTrans iso1 iso2) isoExt⟩⟩

private theorem part1_proof : Part1CompactificationExtension := by
  intro CohX CohXbar CohXan CohXbaran G
  refine ⟨compactification_extension_algebraizable CohX CohXbar CohXan CohXbaran G, ?_⟩
  intro P hP E hPE
  exact compactification_extension_algebraizable CohX CohXbar CohXan CohXbaran G E (hP E hPE)

/-! ### Section 2: Part 2 — Exact Algebraic Hartogs Codimension-$\ge 2$ Dichotomy -/

private theorem hartogs_ge2 (r : Nat) (hr : 2 ≤ r) (m : Fin r → Int) :
    (∀ i : Fin r, InOpenLoc r i m) ↔ IsRegularMonomial r m := by
  constructor
  · intro hloc j
    by_cases hj0 : j.val = 0
    · let i1 : Fin r := ⟨1, by omega⟩
      have hne : j ≠ i1 := by
        intro h
        have hv : j.val = 1 := congrArg Fin.val h
        omega
      exact hloc i1 j hne
    · let i0 : Fin r := ⟨0, by omega⟩
      have hne : j ≠ i0 := by
        intro h
        have hv : j.val = 0 := congrArg Fin.val h
        omega
      exact hloc i0 j hne
  · intro hreg _ j _
    exact hreg j

private theorem hartogs_fails_dim1 :
    ∃ m : Fin 1 → Int, (∀ i : Fin 1, InOpenLoc 1 i m) ∧ ¬ IsRegularMonomial 1 m := by
  refine ⟨fun _ => -1, ?_, ?_⟩
  · intro i j hne
    exfalso
    apply hne
    exact Fin.ext (by omega)
  · intro hreg
    have h0 : (0 : Int) ≤ -1 := hreg ⟨0, by omega⟩
    omega

private theorem part2_proof : Part2HartogsCodim2 :=
  ⟨hartogs_ge2, hartogs_fails_dim1⟩

/-! ### Section 3: Part 3 — Polynomial Root Bound vs. Entire Rigid-Analytic Functions -/

private def polyScale (r : Int) : List Int → List Int
  | [] => []
  | a :: as => (r * a) :: polyScale r as

private def polyAdd : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

private lemma polyScale_length (r : Int) (L : List Int) :
    (polyScale r L).length = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]

private lemma evalPoly_scale (r : Int) (L : List Int) (x : Int) :
    evalPoly (polyScale r L) x = r * evalPoly L x := by
  induction L with
  | nil => simp [polyScale, evalPoly]
  | cons a as ih =>
    simp only [polyScale, evalPoly, ih]
    rw [Int.mul_add, Int.mul_left_comm]

private lemma evalPoly_add (L1 L2 : List Int) (x : Int) :
    evalPoly (polyAdd L1 L2) x = evalPoly L1 x + evalPoly L2 x := by
  induction L1 generalizing L2 with
  | nil =>
    simp only [polyAdd, evalPoly, Int.zero_add]
  | cons a as ih =>
    cases L2 with
    | nil =>
      simp only [polyAdd, evalPoly, Int.add_zero]
    | cons b bs =>
      simp only [polyAdd, evalPoly, ih bs]
      rw [Int.mul_add]
      omega

private lemma polyAdd_length_of_lt (L1 L2 : List Int) (hlt : L2.length < L1.length) :
    (polyAdd L1 L2).length = L1.length := by
  induction L1 generalizing L2 with
  | nil => simp at hlt
  | cons a as ih =>
    cases L2 with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons] at hlt
      simp only [polyAdd, List.length_cons]
      rw [ih bs (by omega)]

private lemma polyAdd_nonzeroLead_of_lt (L1 L2 : List Int) (hlt : L2.length < L1.length)
    (h1 : HasNonzeroLead L1) : HasNonzeroLead (polyAdd L1 L2) := by
  induction L1 generalizing L2 with
  | nil => cases h1
  | cons a as ih =>
    cases as with
    | nil =>
      cases L2 with
      | nil => exact h1
      | cons _ _ => simp at hlt
    | cons a' rest =>
      cases L2 with
      | nil => exact h1
      | cons b bs =>
        have hlt' : bs.length < (a' :: rest).length := by
          simp only [List.length_cons] at hlt ⊢
          omega
        have hsub : HasNonzeroLead (polyAdd (a' :: rest) bs) := ih bs hlt' h1
        have hlen : (polyAdd (a' :: rest) bs).length = (a' :: rest).length :=
          polyAdd_length_of_lt (a' :: rest) bs hlt'
        cases hpa : polyAdd (a' :: rest) bs with
        | nil =>
          rw [hpa] at hlen
          simp at hlen
        | cons c cs =>
          simp only [polyAdd, hpa]
          rw [hpa] at hsub
          exact hsub

private lemma poly_sub_factor (L : List Int) (r : Int) (hne : L ≠ []) :
    ∃ Q : List Int, Q.length + 1 = L.length ∧
      (2 ≤ L.length → HasNonzeroLead L → HasNonzeroLead Q) ∧
      ∀ x : Int, evalPoly L x - evalPoly L r = (x - r) * evalPoly Q x := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    cases cs with
    | nil =>
      refine ⟨[], rfl, fun h2 _ => by simp at h2, fun x => ?_⟩
      simp only [evalPoly, Int.mul_zero, Int.add_zero]
      omega
    | cons a rest =>
      have hcs_ne : a :: rest ≠ [] := by intro h; cases h
      obtain ⟨Q1, hQ1len, _, hQ1eval⟩ := ih hcs_ne
      let Q := polyAdd (a :: rest) (polyScale r Q1)
      have hlt : (polyScale r Q1).length < (a :: rest).length := by
        rw [polyScale_length]
        omega
      refine ⟨Q, ?_, ?_, ?_⟩
      · have hlen := polyAdd_length_of_lt (a :: rest) (polyScale r Q1) hlt
        simp only [Q, hlen, List.length_cons]
      · intro _ hlead
        exact polyAdd_nonzeroLead_of_lt (a :: rest) (polyScale r Q1) hlt hlead
      · intro x
        have hfactor := hQ1eval x
        have hlhs : evalPoly (c :: a :: rest) x - evalPoly (c :: a :: rest) r =
            (c + x * evalPoly (a :: rest) x) - (c + r * evalPoly (a :: rest) r) := rfl
        have hrhs : evalPoly Q x = evalPoly (a :: rest) x + r * evalPoly Q1 x := by
          simp only [Q, evalPoly_add, evalPoly_scale]
        rw [hlhs, hrhs]
        have hstep : (c + x * evalPoly (a :: rest) x) - (c + r * evalPoly (a :: rest) r) =
            (x - r) * evalPoly (a :: rest) x + r * (evalPoly (a :: rest) x - evalPoly (a :: rest) r) := by
          rw [Int.sub_mul, Int.mul_sub]
          omega
        rw [hstep, hfactor, Int.mul_add, Int.mul_left_comm r (x - r) (evalPoly Q1 x)]

private theorem poly_root_bound :
    ∀ (d : Nat) (L : List Int), L.length = d + 1 → HasNonzeroLead L →
      ∀ S : List Int, S.Nodup → (∀ x ∈ S, evalPoly L x = 0) → S.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro L hlen hlead S _ hroots
    cases L with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil =>
        cases S with
        | nil => exact Nat.le_refl 0
        | cons r _ =>
          have hr := hroots r List.mem_cons_self
          simp only [evalPoly, Int.mul_zero, Int.add_zero] at hr
          exact False.elim (hlead hr)
      | cons _ _ => simp at hlen
  | succ k ih =>
    intro L hlen hlead S hnd hroots
    cases S with
    | nil => exact Nat.zero_le (k + 1)
    | cons r rest =>
      have hLne : L ≠ [] := by intro h; subst h; simp at hlen
      obtain ⟨Q, hQlen, hQlead, hQeval⟩ := poly_sub_factor L r hLne
      have hQlen' : Q.length = k + 1 := by omega
      have hQlead' : HasNonzeroLead Q := hQlead (by omega) hlead
      have hr0 : evalPoly L r = 0 := hroots r List.mem_cons_self
      have hnd_cons := List.nodup_cons.mp hnd
      have hrest_roots : ∀ x ∈ rest, evalPoly Q x = 0 := by
        intro x hx
        have hne : x ≠ r := fun heq => hnd_cons.1 (heq ▸ hx)
        have hx0 : evalPoly L x = 0 := hroots x (List.mem_cons_of_mem r hx)
        have hmul : (x - r) * evalPoly Q x = 0 := by
          have := hQeval x
          omega
        cases Int.mul_eq_zero.mp hmul with
        | inl hsub => omega
        | inr hq => exact hq
      have hrest_le : rest.length ≤ k := ih Q hQlen' hQlead' rest hnd_cons.2 hrest_roots
      simp only [List.length_cons]
      omega

private theorem quadVal_entire : IsEntireVal quadVal := by
  intro R
  refine ⟨R, ?_⟩
  intro n hn
  unfold quadVal
  have h1 : (R : Int) ≤ (n : Int) := Int.ofNat_le.mpr hn
  have h2 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg n
  exact Int.mul_le_mul_of_nonneg_right h1 h2

private theorem quadVal_slope (n : Nat) : newtonSlope quadVal n = 2 * (n : Int) + 1 := by
  unfold newtonSlope quadVal
  have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [h, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

private theorem quadVal_slope_strictMono (m n : Nat) (h : m < n) :
    newtonSlope quadVal m < newtonSlope quadVal n := by
  rw [quadVal_slope, quadVal_slope]
  omega

private def slopeList : Nat → List Int
  | 0 => []
  | k + 1 => newtonSlope quadVal k :: slopeList k

private lemma slopeList_length (k : Nat) : (slopeList k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [slopeList, ih]

private lemma slopeList_mem_lt (k : Nat) (s : Int) (hs : s ∈ slopeList k) :
    ∃ n : Nat, n < k ∧ newtonSlope quadVal n = s := by
  induction k with
  | zero => cases hs
  | succ m ih =>
    cases List.mem_cons.mp hs with
    | inl heq => exact ⟨m, Nat.lt_succ_self m, heq.symm⟩
    | inr htl =>
      obtain ⟨n, hnm, hn⟩ := ih htl
      exact ⟨n, Nat.lt_succ_of_lt hnm, hn⟩

private lemma slopeList_nodup (k : Nat) : (slopeList k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ m ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    obtain ⟨n, hnm, heq⟩ := slopeList_mem_lt m _ hmem
    have hlt := quadVal_slope_strictMono n m hnm
    omega

private theorem part3_proof : Part3NonAlgebraizableEntireSeries := by
  refine ⟨poly_root_bound, quadVal_entire, quadVal_slope, quadVal_slope_strictMono, ?_⟩
  intro d
  refine ⟨slopeList (d + 1), slopeList_length (d + 1), slopeList_nodup (d + 1), ?_⟩
  intro s hs
  obtain ⟨n, _, hn⟩ := slopeList_mem_lt (d + 1) s hs
  exact ⟨n, hn⟩

theorem OMA.solution : type_of% @OMA.S_mo_467251.main :=
  ⟨part1_proof, part2_proof, part3_proof⟩
