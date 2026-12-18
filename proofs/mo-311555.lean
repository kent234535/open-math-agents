import OMAStatements.S_mo_311555

/-!
# Proof of `mo-311555`

First-principles proof comparing Joyal and Kan–Quillen homotopy pullbacks of simplicial sets along
categorical, left, right, and Kan fibrations, including the Joyal–Lurie base criterion over Kan
complexes and the explicit counterexample `d^0, d^1 : Δ^0 → Δ^1`.
-/

namespace OMA.S_mo_311555.Proof

open OMA.S_mo_311555

private theorem kan_iff_left_and_right {X T : SimplicialSet} (p : SimplicialMap X T) :
    IsKanFibration p ↔ IsLeftFibration p ∧ IsRightFibration p := by
  constructor
  · intro hp
    exact ⟨fun n k _ => hp n k, fun n k _ => hp n k⟩
  · rintro ⟨hL, hR⟩ n k
    by_cases hk : k.val = 0
    · exact hL n k (by omega)
    · exact hR n k (by omega)

private theorem lift_edge_zero {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 0 ⟨0, Nat.zero_lt_succ 1⟩)
    (x : X.obj 0) (e : T.obj 1)
    (hsrc : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e = p.map 0 x) :
    ∃ e' : X.obj 1,
      p.map 1 e' = e ∧
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e' = x := by
  let fs : ∀ i : Fin 2, i ≠ ⟨0, Nat.zero_lt_succ 1⟩ → X.obj 0 := fun _ _ => x
  have hfs : ∀ (i : Fin 2) (hi : i ≠ ⟨0, Nat.zero_lt_succ 1⟩), p.map 0 (fs i hi) = T.face i e := by
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero => exact hsrc.symm
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  obtain ⟨e', hpe, hfe⟩ := hp e fs trivial hfs
  exact ⟨e', hpe, hfe ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (by intro h; cases h)⟩

private theorem lift_edge_one {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
    (y : X.obj 0) (e : T.obj 1)
    (htgt : T.face ⟨0, Nat.zero_lt_succ 1⟩ e = p.map 0 y) :
    ∃ e' : X.obj 1,
      p.map 1 e' = e ∧
      X.face ⟨0, Nat.zero_lt_succ 1⟩ e' = y := by
  let fs : ∀ i : Fin 2, i ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ → X.obj 0 := fun _ _ => y
  have hfs : ∀ (i : Fin 2) (hi : i ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩),
      p.map 0 (fs i hi) = T.face i e := by
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact htgt.symm
      | succ iv' =>
        cases iv' with
        | zero => exact absurd rfl hi
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  obtain ⟨e', hpe, hfe⟩ := hp e fs trivial hfs
  exact ⟨e', hpe, hfe ⟨0, Nat.zero_lt_succ 1⟩ (by intro h; cases h)⟩

private theorem lift_horn2_0 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 ⟨0, Nat.zero_lt_succ 2⟩)
    (t : T.obj 2) (f1 f2 : X.obj 1)
    (hcompat : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ f2 =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ f1)
    (hp1 : p.map 1 f1 = T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ t)
    (hp2 : p.map 1 f2 = T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ t) :
    ∃ σ : X.obj 2,
      p.map 2 σ = t ∧
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ = f1 ∧
      X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ = f2 := by
  let fs : ∀ i : Fin 3, i ≠ ⟨0, Nat.zero_lt_succ 2⟩ → X.obj 1 := fun i _ =>
    match i.val with
    | 1 => f1
    | _ => f2
  have hc : HornCompat X ⟨0, Nat.zero_lt_succ 2⟩ fs := by
    intro i j hij hi _
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero =>
          cases j with
          | mk jv hjl =>
            cases jv with
            | zero => exact absurd hij (Nat.not_succ_le_zero 0)
            | succ jv' =>
              cases jv' with
              | zero => exact hcompat
              | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  have hfs : ∀ (i : Fin 3) (hi : i ≠ ⟨0, Nat.zero_lt_succ 2⟩), p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero => exact hp1
        | succ iv'' =>
          cases iv'' with
          | zero => exact hp2
          | succ _ => omega
  obtain ⟨σ, hpσ, hfσ⟩ := hp t fs hc hfs
  exact ⟨σ, hpσ,
    hfσ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h),
    hfσ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (by intro h; cases h)⟩

private theorem lift_horn2_1 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    (t : T.obj 2) (f0 f2 : X.obj 1)
    (hcompat : X.face ⟨0, Nat.zero_lt_succ 1⟩ f2 =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ f0)
    (hp0 : p.map 1 f0 = T.face ⟨0, Nat.zero_lt_succ 2⟩ t)
    (hp2 : p.map 1 f2 = T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ t) :
    ∃ σ : X.obj 2,
      p.map 2 σ = t ∧
      X.face ⟨0, Nat.zero_lt_succ 2⟩ σ = f0 ∧
      X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ = f2 := by
  let fs : ∀ i : Fin 3, i ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ → X.obj 1 := fun i _ =>
    match i.val with
    | 0 => f0
    | _ => f2
  have hc : HornCompat X ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ fs := by
    intro i j _ hi hj
    cases i with
    | mk iv hil =>
      cases iv with
      | zero =>
        cases j with
        | mk jv hjl =>
          cases jv with
          | zero => exact absurd rfl hj
          | succ jv' =>
            cases jv' with
            | zero => exact hcompat
            | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
      | succ iv' =>
        cases iv' with
        | zero => exact absurd rfl hi
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  have hfs : ∀ (i : Fin 3) (hi : i ≠ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩),
      p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact hp0
      | succ iv' =>
        cases iv' with
        | zero => exact absurd rfl hi
        | succ iv'' =>
          cases iv'' with
          | zero => exact hp2
          | succ _ => omega
  obtain ⟨σ, hpσ, hfσ⟩ := hp t fs hc hfs
  exact ⟨σ, hpσ,
    hfσ ⟨0, Nat.zero_lt_succ 2⟩ (by intro h; cases h),
    hfσ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (by intro h; cases h)⟩

private theorem lift_horn2_2 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩)
    (t : T.obj 2) (f0 f1 : X.obj 1)
    (hcompat : X.face ⟨0, Nat.zero_lt_succ 1⟩ f1 = X.face ⟨0, Nat.zero_lt_succ 1⟩ f0)
    (hp0 : p.map 1 f0 = T.face ⟨0, Nat.zero_lt_succ 2⟩ t)
    (hp1 : p.map 1 f1 = T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ t) :
    ∃ σ : X.obj 2,
      p.map 2 σ = t ∧
      X.face ⟨0, Nat.zero_lt_succ 2⟩ σ = f0 ∧
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ = f1 := by
  let fs : ∀ i : Fin 3,
      i ≠ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ → X.obj 1 := fun i _ =>
    match i.val with
    | 0 => f0
    | _ => f1
  have hc : HornCompat X ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ fs := by
    intro i j hij _ hj
    cases i with
    | mk iv hil =>
      cases iv with
      | zero =>
        cases j with
        | mk jv hjl =>
          cases jv with
          | zero => exact hcompat
          | succ jv' =>
            cases jv' with
            | zero => exact absurd rfl hj
            | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
      | succ iv' =>
        cases iv' with
        | zero =>
          cases j with
          | mk jv hjl =>
            cases jv with
            | zero => exact absurd hij (Nat.not_succ_le_zero 0)
            | succ jv' =>
              cases jv' with
              | zero => exact absurd rfl hj
              | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  have hfs : ∀ (i : Fin 3)
      (hi : i ≠ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩),
      p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact hp0
      | succ iv' =>
        cases iv' with
        | zero => exact hp1
        | succ iv'' =>
          cases iv'' with
          | zero => exact absurd rfl hi
          | succ _ => omega
  obtain ⟨σ, hpσ, hfσ⟩ := hp t fs hc hfs
  exact ⟨σ, hpσ,
    hfσ ⟨0, Nat.zero_lt_succ 2⟩ (by intro h; cases h),
    hfσ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h)⟩

private theorem kan_imp_categorical {X T : SimplicialSet} (p : SimplicialMap X T)
    (hp : IsKanFibration p) : IsCategoricalFibration p := by
  refine ⟨fun n k _ _ => hp n k, ?_⟩
  intro x e eL eR σ τ hw hsrc
  obtain ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ := hw
  obtain ⟨e', hpe', he'1⟩ := lift_edge_zero (hp 0 ⟨0, Nat.zero_lt_succ 1⟩) x e hsrc
  have hσ_compat : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e' =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (X.degen ⟨0, Nat.zero_lt_succ 0⟩ x) := by
    exact he'1.trans (X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ x).symm
  have hσ_p1 : p.map 1 (X.degen ⟨0, Nat.zero_lt_succ 0⟩ x) =
      T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ := by
    rw [p.map_degen, hσ1, hsrc]
  obtain ⟨σ', hpσ', hσ'1, hσ'2⟩ := lift_horn2_0 (hp 1 ⟨0, Nat.zero_lt_succ 2⟩) σ
    (X.degen ⟨0, Nat.zero_lt_succ 0⟩ x) e' hσ_compat hσ_p1 (hpe'.trans hσ2.symm)
  let y : X.obj 0 := X.face ⟨0, Nat.zero_lt_succ 1⟩ e'
  have hτ_compat : X.face ⟨0, Nat.zero_lt_succ 1⟩ (X.degen ⟨0, Nat.zero_lt_succ 0⟩ y) =
      X.face ⟨0, Nat.zero_lt_succ 1⟩ e' :=
    X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ y
  have hτ_p1 : p.map 1 (X.degen ⟨0, Nat.zero_lt_succ 0⟩ y) =
      T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ τ := by
    rw [p.map_degen, hτ1, p.map_face, hpe']
  obtain ⟨τ', hpτ', hτ'0, hτ'1⟩ := lift_horn2_2
    (hp 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩) τ
    e' (X.degen ⟨0, Nat.zero_lt_succ 0⟩ y) hτ_compat (hpe'.trans hτ0.symm) hτ_p1
  refine ⟨e', X.face ⟨0, Nat.zero_lt_succ 2⟩ σ',
    X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ τ', σ', τ',
    ⟨hσ'2, rfl, ?_, rfl, hτ'0, hτ'1⟩, hpe', ?_, ?_, hpσ', hpτ', he'1⟩
  · rw [he'1]; exact hσ'1
  · rw [p.map_face, hpσ', hσ0]
  · rw [p.map_face, hpτ', hτ2]

private theorem pullback_horn_lift {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (n : Nat) (k : Fin (n + 2))
    (hp : HasHornLift p n k) : HasHornLift (pullbackFst f p) n k := by
  intro s fs hcompat hfs
  let gs : ∀ i : Fin (n + 2), i ≠ k → X.obj n := fun i hi => (fs i hi).val.2
  have hgs_compat : HornCompat X k gs := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      exact congrArg (fun z => z.val.2) (hcompat i j hij hi hj)
  have hgs_p : ∀ (i : Fin (n + 2)) (hi : i ≠ k),
      p.map n (gs i hi) = T.face i (f.map (n + 1) s) := by
    intro i hi
    exact ((fs i hi).property.symm.trans (congrArg (f.map n) (hfs i hi))).trans (f.map_face i s)
  obtain ⟨x, hpx, hfx⟩ := hp (f.map (n + 1) s) gs hgs_compat hgs_p
  refine ⟨⟨(s, x), hpx.symm⟩, rfl, ?_⟩
  intro i hi
  apply Subtype.ext
  exact Prod.ext (hfs i hi).symm (hfx i hi)

private theorem pullback_categorical {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (hp : IsCategoricalFibration p) : IsCategoricalFibration (pullbackFst f p) := by
  refine ⟨fun n k hk0 hkn => pullback_horn_lift f p n k (hp.1 n k hk0 hkn), ?_⟩
  intro w eS eSL eSR σS τS hw hsrc
  obtain ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ := hw
  have hwf : IsEquivWitness T (f.map 1 eS) (f.map 1 eSL) (f.map 1 eSR)
      (f.map 2 σS) (f.map 2 τS) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← f.map_face, hσ2]
    · rw [← f.map_face, hσ0]
    · rw [← f.map_face, hσ1, f.map_degen, f.map_face]
    · rw [← f.map_face, hτ2]
    · rw [← f.map_face, hτ0]
    · rw [← f.map_face, hτ1, f.map_degen, f.map_face]
  have hsrcT : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (f.map 1 eS) =
      p.map 0 w.val.2 := by
    rw [← f.map_face, hsrc, ← w.property]; rfl
  obtain ⟨eX, eXL, eXR, σX, τX, hwX, hpe, hpeL, hpeR, hpσ, hpτ, heX1⟩ :=
    hp.2 w.val.2 (f.map 1 eS) (f.map 1 eSL) (f.map 1 eSR) (f.map 2 σS) (f.map 2 τS) hwf hsrcT
  obtain ⟨hσX2, hσX0, hσX1, hτX2, hτX0, hτX1⟩ := hwX
  refine ⟨⟨(eS, eX), hpe.symm⟩, ⟨(eSL, eXL), hpeL.symm⟩, ⟨(eSR, eXR), hpeR.symm⟩,
    ⟨(σS, σX), hpσ.symm⟩, ⟨(τS, τX), hpτ.symm⟩,
    ⟨Subtype.ext (Prod.ext hσ2 hσX2), Subtype.ext (Prod.ext hσ0 hσX0),
      Subtype.ext (Prod.ext hσ1 hσX1), Subtype.ext (Prod.ext hτ2 hτX2),
      Subtype.ext (Prod.ext hτ0 hτX0), Subtype.ext (Prod.ext hτ1 hτX1)⟩,
    rfl, rfl, rfl, rfl, rfl, Subtype.ext (Prod.ext hsrc heX1)⟩

private theorem forward_lift_edge_compat {S X T : SimplicialSet}
    {f : SimplicialMap S T} {p : SimplicialMap X T}
    (hp : IsRightFibration p)
    {u v : ForwardHoObj f p} (huv : ForwardHoEdge f p u v)
    (gu : X.obj 1) (hgu_p : p.map 1 gu = u.edge)
    (hgu_0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ gu = u.x)
    (gv : X.obj 1) (hgv_p : p.map 1 gv = v.edge)
    (hgv_0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ gv = v.x) :
    EdgeRel (PullbackSSet f p)
      ⟨(u.s, X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gu), by
        rw [p.map_face, hgu_p, u.src]⟩
      ⟨(v.s, X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gv), by
        rw [p.map_face, hgv_p, v.src]⟩ := by
  obtain ⟨eS, eX, σ0, σ1, heS1, heS0, heX1, heX0, hσ02, hσ00, hσ12, hσ10, hdiag⟩ := huv
  obtain ⟨σ0', hpσ0', hσ0'0, hσ0'2⟩ := lift_horn2_1
    (hp 1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (Nat.zero_lt_succ 0))
    σ0 eX gu (hgu_0.trans heX1.symm) hσ00.symm (hgu_p.trans hσ02.symm)
  let d : X.obj 1 := X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0'
  have hd0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ d = v.x := by
    have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
      (Nat.le_refl 0) σ0'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.trans (by rw [hσ0'0, heX0])
  have hd1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ d =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gu := by
    have hff := X.face_face (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.le_refl 1) σ0'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.symm.trans (by rw [hσ0'2])
  have hdp : p.map 1 d = T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1 := by
    rw [p.map_face, hpσ0', hdiag]
  obtain ⟨σ1', hpσ1', hσ1'0, hσ1'1⟩ := lift_horn2_2
    (hp 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (Nat.zero_lt_succ 1))
    σ1 gv d (hd0.trans hgv_0.symm) (hgv_p.trans hσ10.symm) hdp
  let eX' : X.obj 1 := X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ1'
  have heX'p : f.map 1 eS = p.map 1 eX' := by
    rw [p.map_face, hpσ1', hσ12]
  have heX'1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eX' =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gu := by
    have hff := X.face_face (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.le_refl 1) σ1'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.trans (by rw [hσ1'1, hd1])
  have heX'0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ eX' =
      X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gv := by
    have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.zero_le 1) σ1'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.trans (by rw [hσ1'0])
  exact ⟨⟨(eS, eX'), heX'p⟩,
    Subtype.ext (Prod.ext heS1 heX'1),
    Subtype.ext (Prod.ext heS0 heX'0)⟩

private theorem forward_refl_edge {S X T : SimplicialSet}
    {f : SimplicialMap S T} {p : SimplicialMap X T} (u : ForwardHoObj f p) :
    ForwardHoEdge f p u u := by
  refine ⟨S.degen ⟨0, Nat.zero_lt_succ 0⟩ u.s, X.degen ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
    T.degen ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
    S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.s,
    S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.s,
    X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
    ?_, ?_,
    T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
    ?_⟩
  · have hlt := T.face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
      (Nat.le_refl 0) u.edge
    rw [p.map_degen, ← u.tgt]
    exact hlt
  · have hgt := T.face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) u.edge
    rw [f.map_degen, ← u.src]
    exact hgt
  · have h1 := T.face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge
    have h2 := T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ u.edge
    exact h1.trans h2.symm

private theorem right_fib_forward_bijection {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsRightFibration p) :
    ∃ inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p),
      (∀ a, inv (strictToForwardPi0 f p a) = a) ∧
      (∀ b, strictToForwardPi0 f p (inv b) = b) := by
  have hlift : ∀ u : ForwardHoObj f p,
      ∃ g : X.obj 1, p.map 1 g = u.edge ∧ X.face ⟨0, Nat.zero_lt_succ 1⟩ g = u.x := fun u =>
    lift_edge_one (hp 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.zero_lt_succ 0))
      u.x u.edge u.tgt
  let pick : ∀ u : ForwardHoObj f p, X.obj 1 := fun u => Classical.choose (hlift u)
  have hpick_p : ∀ u, p.map 1 (pick u) = u.edge := fun u => (Classical.choose_spec (hlift u)).1
  have hpick_0 : ∀ u, X.face ⟨0, Nat.zero_lt_succ 1⟩ (pick u) = u.x := fun u =>
    (Classical.choose_spec (hlift u)).2
  let invObj : ForwardHoObj f p → Pi0 (PullbackSSet f p) := fun u =>
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (pick u)), by
        rw [p.map_face, hpick_p u, u.src]⟩
  let inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p) :=
    Quot.lift invObj (fun u v huv =>
      Quot.sound (forward_lift_edge_compat hp huv (pick u) (hpick_p u) (hpick_0 u)
        (pick v) (hpick_p v) (hpick_0 v)))
  refine ⟨inv, ?_, ?_⟩
  · intro a
    refine Quot.ind (r := EdgeRel (PullbackSSet f p))
      (β := fun a => inv (strictToForwardPi0 f p a) = a) (fun w => ?_) a
    let u0 : ForwardHoObj f p :=
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (f.map 0 w.val.1),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property⟩
    have hedge := forward_lift_edge_compat hp (forward_refl_edge u0)
      (pick u0) (hpick_p u0) (hpick_0 u0)
      (X.degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
      (by rw [p.map_degen, ← w.property])
      (X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
    have hq := Quot.sound hedge
    have hw_eq : (⟨(u0.s, X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
        (X.degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)), by
          rw [p.map_face, p.map_degen, ← w.property]
          exact (T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _).symm⟩ :
        (PullbackSSet f p).obj 0) = w := by
      apply Subtype.ext
      exact Prod.ext rfl (X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
    rw [hw_eq] at hq
    exact hq
  · intro b
    refine Quot.ind (r := ForwardHoEdge f p)
      (β := fun b => strictToForwardPi0 f p (inv b) = b) (fun u => ?_) b
    change Quot.mk (ForwardHoEdge f p) _ = Quot.mk (ForwardHoEdge f p) u
    apply Quot.sound
    refine ⟨S.degen ⟨0, Nat.zero_lt_succ 0⟩ u.s, pick u,
      T.degen ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
      T.degen ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
      S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.s,
      S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.s,
      rfl, hpick_0 u, ?_, ?_, ?_, ?_, rfl⟩
    · have hgt := T.face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
        ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) u.edge
      exact hgt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) u.src)
    · exact (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ u.edge).trans (hpick_p u).symm
    · have hgt := T.face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
        ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) u.edge
      rw [f.map_degen, ← u.src]
      exact hgt
    · exact T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ u.edge

private theorem backward_lift_edge_compat {S X T : SimplicialSet}
    {f : SimplicialMap S T} {p : SimplicialMap X T}
    (hp : IsLeftFibration p)
    {u v : BackwardHoObj f p} (huv : BackwardHoEdge f p u v)
    (gu : X.obj 1) (hgu_p : p.map 1 gu = u.edge)
    (hgu_1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gu = u.x)
    (gv : X.obj 1) (hgv_p : p.map 1 gv = v.edge)
    (hgv_1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ gv = v.x) :
    EdgeRel (PullbackSSet f p)
      ⟨(u.s, X.face ⟨0, Nat.zero_lt_succ 1⟩ gu), by
        rw [p.map_face, hgu_p, u.tgt]⟩
      ⟨(v.s, X.face ⟨0, Nat.zero_lt_succ 1⟩ gv), by
        rw [p.map_face, hgv_p, v.tgt]⟩ := by
  obtain ⟨eS, eX, σ0, σ1, heS1, heS0, heX1, heX0, hσ02, hσ00, hσ12, hσ10, hdiag⟩ := huv
  obtain ⟨σ1', hpσ1', hσ1'0, hσ1'2⟩ := lift_horn2_1
    (hp 1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))
    σ1 gv eX (heX0.trans hgv_1.symm) (hgv_p.trans hσ10.symm) hσ12.symm
  let d : X.obj 1 := X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ1'
  have hd1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ d = u.x := by
    have hff := X.face_face (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.le_refl 1) σ1'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.symm.trans (by rw [hσ1'2, heX1])
  have hd0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ d = X.face ⟨0, Nat.zero_lt_succ 1⟩ gv := by
    have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
      (Nat.le_refl 0) σ1'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.trans (by rw [hσ1'0])
  have hdp : p.map 1 d = T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ0 := by
    rw [p.map_face, hpσ1', ← hdiag]
  obtain ⟨σ0', hpσ0', hσ0'1, hσ0'2⟩ := lift_horn2_0
    (hp 1 ⟨0, Nat.zero_lt_succ 2⟩ (Nat.zero_lt_succ 1))
    σ0 d gu (hgu_1.trans hd1.symm) hdp (hgu_p.trans hσ02.symm)
  let eX' : X.obj 1 := X.face ⟨0, Nat.zero_lt_succ 2⟩ σ0'
  have heX'p : f.map 1 eS = p.map 1 eX' := by
    rw [p.map_face, hpσ0', hσ00]
  have heX'1 : X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ eX' =
      X.face ⟨0, Nat.zero_lt_succ 1⟩ gu := by
    have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.zero_le 1) σ0'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.symm.trans (by rw [hσ0'2])
  have heX'0 : X.face ⟨0, Nat.zero_lt_succ 1⟩ eX' =
      X.face ⟨0, Nat.zero_lt_succ 1⟩ gv := by
    have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
      (Nat.le_refl 0) σ0'
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.symm.trans (by rw [hσ0'1, hd0])
  exact ⟨⟨(eS, eX'), heX'p⟩,
    Subtype.ext (Prod.ext heS1 heX'1),
    Subtype.ext (Prod.ext heS0 heX'0)⟩

private theorem backward_refl_edge {S X T : SimplicialSet}
    {f : SimplicialMap S T} {p : SimplicialMap X T} (u : BackwardHoObj f p) :
    BackwardHoEdge f p u u := by
  refine ⟨S.degen ⟨0, Nat.zero_lt_succ 0⟩ u.s, X.degen ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
    T.degen ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
    S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.s,
    S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.s,
    X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.x,
    T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
    ?_, ?_,
    T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 1⟩ u.edge,
    ?_⟩
  · have hlt := T.face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
      (Nat.le_refl 0) u.edge
    rw [f.map_degen, ← u.tgt]
    exact hlt
  · have hgt := T.face_degen_gt (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨0, Nat.zero_lt_succ 0⟩ (Nat.zero_lt_succ 0) u.edge
    rw [p.map_degen, ← u.src]
    exact hgt
  · have h1 := T.face_degen_eq_left ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge
    have h2 := T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 1⟩ u.edge
    exact h1.trans h2.symm

private theorem left_fib_backward_bijection {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsLeftFibration p) :
    ∃ inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p),
      (∀ a, inv (strictToBackwardPi0 f p a) = a) ∧
      (∀ b, strictToBackwardPi0 f p (inv b) = b) := by
  have hlift : ∀ u : BackwardHoObj f p,
      ∃ g : X.obj 1, p.map 1 g = u.edge ∧
        X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ g = u.x := fun u =>
    lift_edge_zero (hp 0 ⟨0, Nat.zero_lt_succ 1⟩ (Nat.zero_lt_succ 0))
      u.x u.edge u.src
  let pick : ∀ u : BackwardHoObj f p, X.obj 1 := fun u => Classical.choose (hlift u)
  have hpick_p : ∀ u, p.map 1 (pick u) = u.edge := fun u => (Classical.choose_spec (hlift u)).1
  have hpick_1 : ∀ u, X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (pick u) = u.x := fun u =>
    (Classical.choose_spec (hlift u)).2
  let invObj : BackwardHoObj f p → Pi0 (PullbackSSet f p) := fun u =>
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face ⟨0, Nat.zero_lt_succ 1⟩ (pick u)), by
        rw [p.map_face, hpick_p u, u.tgt]⟩
  let inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p) :=
    Quot.lift invObj (fun u v huv =>
      Quot.sound (backward_lift_edge_compat hp huv (pick u) (hpick_p u) (hpick_1 u)
        (pick v) (hpick_p v) (hpick_1 v)))
  refine ⟨inv, ?_, ?_⟩
  · intro a
    refine Quot.ind (r := EdgeRel (PullbackSSet f p))
      (β := fun a => inv (strictToBackwardPi0 f p a) = a) (fun w => ?_) a
    let u0 : BackwardHoObj f p :=
      ⟨w.val.1, w.val.2, T.degen ⟨0, Nat.zero_lt_succ 0⟩ (p.map 0 w.val.2),
        T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ _,
        (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).trans w.property.symm⟩
    have hedge := backward_lift_edge_compat hp (backward_refl_edge u0)
      (pick u0) (hpick_p u0) (hpick_1 u0)
      (X.degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
      (p.map_degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
      (X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
    have hq := Quot.sound hedge
    have hw_eq : (⟨(u0.s, X.face ⟨0, Nat.zero_lt_succ 1⟩
        (X.degen ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)), by
          rw [p.map_face, p.map_degen]
          exact w.property.trans (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ _).symm⟩ :
        (PullbackSSet f p).obj 0) = w := by
      apply Subtype.ext
      exact Prod.ext rfl (X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ w.val.2)
    rw [hw_eq] at hq
    exact hq
  · intro b
    refine Quot.ind (r := BackwardHoEdge f p)
      (β := fun b => strictToBackwardPi0 f p (inv b) = b) (fun u => ?_) b
    change Quot.mk (BackwardHoEdge f p) _ = Quot.mk (BackwardHoEdge f p) u
    symm
    apply Quot.sound
    refine ⟨S.degen ⟨0, Nat.zero_lt_succ 0⟩ u.s, pick u,
      T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
      T.degen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
      S.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ u.s,
      S.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ u.s,
      hpick_1 u, rfl,
      T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge,
      ?_, ?_, ?_, rfl⟩
    · have hlt := T.face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
        (Nat.le_refl 0) u.edge
      rw [f.map_degen, ← u.tgt]
      exact hlt
    · exact (T.face_degen_eq_right ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ u.edge).trans
        (hpick_p u).symm
    · have hlt := T.face_degen_lt (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 0⟩
        (Nat.le_refl 0) u.edge
      have h1 : T.face ⟨0, Nat.zero_lt_succ 1⟩ u.edge =
          p.map 0 (X.face ⟨0, Nat.zero_lt_succ 1⟩ (pick u)) := by
        rw [p.map_face, hpick_p u]
      exact hlt.trans (congrArg (T.degen ⟨0, Nat.zero_lt_succ 0⟩) h1)

private theorem zigzag_lift {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (hp0 : HasHornLift p 0 ⟨0, Nat.zero_lt_succ 1⟩)
    (hp1 : HasHornLift p 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
    (s : S.obj 0) (x : X.obj 0)
    (h : Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x)) :
    ∃ x' : X.obj 0, Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x' := by
  let P : Pi0 T → Prop := Quot.lift
    (fun t => ∃ x' : X.obj 0, Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ t = p.map 0 x')
    (fun a b ⟨e, he1, he0⟩ => propext ⟨fun ⟨x', hx', hpx'⟩ => by
      obtain ⟨e', hpe', he'1⟩ := lift_edge_zero hp0 x' e (he1.trans hpx')
      refine ⟨X.face ⟨0, Nat.zero_lt_succ 1⟩ e', ?_, ?_⟩
      · exact (Quot.sound ⟨e', he'1, rfl⟩).symm.trans hx'
      · rw [p.map_face, hpe', he0]
    , fun ⟨x', hx', hpx'⟩ => by
      obtain ⟨e', hpe', he'0⟩ := lift_edge_one hp1 x' e (he0.trans hpx')
      refine ⟨X.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e', ?_, ?_⟩
      · exact (Quot.sound ⟨e', rfl, he'0⟩).trans hx'
      · rw [p.map_face, hpe', he1]⟩)
  have hPx : P (Quot.mk (EdgeRel T) (p.map 0 x)) := ⟨x, rfl, rfl⟩
  rw [← h] at hPx
  exact hPx

private theorem left_fib_over_kan_lifts_1_1 {X T : SimplicialSet}
    (p : SimplicialMap X T) (hT : IsKanComplex T) (hp : IsLeftFibration p) :
    HasHornLift p 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ := by
  intro e fs _ hfs
  let x1 : X.obj 0 := fs ⟨0, Nat.zero_lt_succ 1⟩ (by intro h; cases h)
  have hx1 : p.map 0 x1 = T.face ⟨0, Nat.zero_lt_succ 1⟩ e :=
    hfs ⟨0, Nat.zero_lt_succ 1⟩ (by intro h; cases h)
  let t1 : T.obj 0 := T.face ⟨0, Nat.zero_lt_succ 1⟩ e
  let gs : ∀ i : Fin 3,
      i ≠ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ → T.obj 1 := fun i _ =>
    match i.val with
    | 0 => e
    | _ => T.degen ⟨0, Nat.zero_lt_succ 0⟩ t1
  have hgs : HornCompat T ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ gs := by
    intro i j hij _ hj
    cases i with
    | mk iv hil =>
      cases iv with
      | zero =>
        cases j with
        | mk jv hjl =>
          cases jv with
          | zero => exact T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ t1
          | succ jv' =>
            cases jv' with
            | zero => exact absurd rfl hj
            | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
      | succ iv' =>
        cases iv' with
        | zero =>
          cases j with
          | mk jv hjl =>
            cases jv with
            | zero => exact absurd hij (Nat.not_succ_le_zero 0)
            | succ jv' =>
              cases jv' with
              | zero => exact absurd rfl hj
              | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  obtain ⟨τ, hτ⟩ := hT 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ gs hgs
  have hτ0 : T.face ⟨0, Nat.zero_lt_succ 2⟩ τ = e :=
    hτ ⟨0, Nat.zero_lt_succ 2⟩ (by intro h; cases h)
  have hτ1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ τ =
      T.degen ⟨0, Nat.zero_lt_succ 0⟩ t1 :=
    hτ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h)
  let e' : T.obj 1 := T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ τ
  have he'1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e' = p.map 0 x1 := by
    have hff := T.face_face (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.le_refl 1) τ
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.trans (by rw [hτ1]; exact (T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ t1).trans hx1.symm)
  obtain ⟨e'X, hpe'X, he'X1⟩ :=
    lift_edge_zero (hp 0 ⟨0, Nat.zero_lt_succ 1⟩ (Nat.zero_lt_succ 0)) x1 e' he'1
  obtain ⟨τX, hpτX, hτX1, _⟩ := lift_horn2_0
    (hp 1 ⟨0, Nat.zero_lt_succ 2⟩ (Nat.zero_lt_succ 1)) τ
    (X.degen ⟨0, Nat.zero_lt_succ 0⟩ x1) e'X
    (he'X1.trans (X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ x1).symm)
    (by rw [p.map_degen, hx1, ← hτ1]) hpe'X
  refine ⟨X.face ⟨0, Nat.zero_lt_succ 2⟩ τX, by rw [p.map_face, hpτX, hτ0], ?_⟩
  intro i hi
  cases i with
  | mk iv hil =>
    cases iv with
    | zero =>
      have hff := X.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
        (Nat.le_refl 0) τX
      dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
      exact hff.symm.trans (by rw [hτX1]; exact X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ x1)
    | succ iv' =>
      cases iv' with
      | zero => exact absurd rfl hi
      | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)

private theorem right_fib_over_kan_lifts_1_0 {X T : SimplicialSet}
    (p : SimplicialMap X T) (hT : IsKanComplex T) (hp : IsRightFibration p) :
    HasHornLift p 0 ⟨0, Nat.zero_lt_succ 1⟩ := by
  intro e fs _ hfs
  let x0 : X.obj 0 := fs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (by intro h; cases h)
  have hx0 : p.map 0 x0 = T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e :=
    hfs ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (by intro h; cases h)
  let t0 : T.obj 0 := T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e
  let gs : ∀ i : Fin 3, i ≠ ⟨0, Nat.zero_lt_succ 2⟩ → T.obj 1 := fun i _ =>
    match i.val with
    | 1 => T.degen ⟨0, Nat.zero_lt_succ 0⟩ t0
    | _ => e
  have hgs : HornCompat T ⟨0, Nat.zero_lt_succ 2⟩ gs := by
    intro i j hij hi _
    cases i with
    | mk iv hil =>
      cases iv with
      | zero => exact absurd rfl hi
      | succ iv' =>
        cases iv' with
        | zero =>
          cases j with
          | mk jv hjl =>
            cases jv with
            | zero => exact absurd hij (Nat.not_succ_le_zero 0)
            | succ jv' =>
              cases jv' with
              | zero => exact (T.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ t0).symm
              | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjl)) (Nat.not_succ_le_zero _)
        | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)
  obtain ⟨σ, hσ⟩ := hT 1 ⟨0, Nat.zero_lt_succ 2⟩ gs hgs
  have hσ2 : T.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σ = e :=
    hσ ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (by intro h; cases h)
  have hσ1 : T.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ σ =
      T.degen ⟨0, Nat.zero_lt_succ 0⟩ t0 :=
    hσ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (by intro h; cases h)
  let e' : T.obj 1 := T.face ⟨0, Nat.zero_lt_succ 2⟩ σ
  have he'0 : T.face ⟨0, Nat.zero_lt_succ 1⟩ e' = p.map 0 x0 := by
    have hff := T.face_face (n := 0) ⟨0, Nat.zero_lt_succ 1⟩ ⟨0, Nat.zero_lt_succ 1⟩
      (Nat.le_refl 0) σ
    dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
    exact hff.symm.trans (by rw [hσ1]; exact (T.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ t0).trans hx0.symm)
  obtain ⟨e'X, hpe'X, he'X0⟩ :=
    lift_edge_one (hp 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.zero_lt_succ 0)) x0 e' he'0
  obtain ⟨σX, hpσX, _, hσX1⟩ := lift_horn2_2
    (hp 1 ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ (Nat.zero_lt_succ 1)) σ
    e'X (X.degen ⟨0, Nat.zero_lt_succ 0⟩ x0)
    ((X.face_degen_eq_left ⟨0, Nat.zero_lt_succ 0⟩ x0).trans he'X0.symm)
    hpe'X (by rw [p.map_degen, hx0, ← hσ1])
  refine ⟨X.face ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ σX,
    by rw [p.map_face, hpσX, hσ2], ?_⟩
  intro i hi
  cases i with
  | mk iv hil =>
    cases iv with
    | zero => exact absurd rfl hi
    | succ iv' =>
      cases iv' with
      | zero =>
        have hff := X.face_face (n := 0) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.le_refl 1) σX
        dsimp only [Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] at hff
        exact hff.trans (by rw [hσX1]; exact X.face_degen_eq_right ⟨0, Nat.zero_lt_succ 0⟩ x0)
      | succ _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hil)) (Nat.not_succ_le_zero _)

private theorem delta0_is_quasicat : IsQuasiCategory Delta0 :=
  fun _ _ _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl⟩

private theorem delta1_horn_vertex {n : Nat} (k : Fin (n + 2))
    (h1 : 0 < n) (v : Fin (n + 2)) :
    ∃ (i : Fin (n + 2)) (_ : i ≠ k) (u : Fin (n + 1)), coface i u = v := by
  have hklt := k.isLt
  have hvlt := v.isLt
  have hex_i : ∃ i : Fin (n + 2), i ≠ k ∧ i.val ≠ v.val := by
    by_cases h0 : k.val = 0 ∨ v.val = 0
    · by_cases h1' : k.val = 1 ∨ v.val = 1
      · refine ⟨⟨2, by omega⟩, fun h => ?_, ?_⟩
        · have hv := congrArg Fin.val h; simp only at hv; rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1' <;> omega
        · dsimp only; rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1' <;> omega
      · refine ⟨⟨1, by omega⟩, fun h => ?_, ?_⟩
        · have hv := congrArg Fin.val h; simp only at hv; exact h1' (Or.inl hv.symm)
        · exact fun hv => h1' (Or.inr hv.symm)
    · refine ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, fun h => ?_, ?_⟩
      · have hv := congrArg Fin.val h; simp only at hv; exact h0 (Or.inl hv.symm)
      · exact fun hv => h0 (Or.inr hv.symm)
  obtain ⟨i, hi, hiv⟩ := hex_i
  have hilt := i.isLt
  refine ⟨i, hi, if h : v.val < i.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by omega⟩, ?_⟩
  apply Fin.ext
  by_cases h : v.val < i.val
  · simp only [coface, dif_pos h, if_pos h]
  · simp only [coface, dif_neg h]; split <;> dsimp only at * <;> omega

private theorem delta1_is_quasicat : IsQuasiCategory Delta1 := by
  intro n k hk0 hkn fs hcompat
  have hn : 0 < n := by omega
  have hfs_congr : ∀ (a b : Fin (n + 2)) (h : a = b) (ha : a ≠ k) (hb : b ≠ k),
      fs a ha = fs b hb := fun _ _ h _ _ => by subst h; rfl
  have hagree_lt : ∀ (i1 i2 : Fin (n + 2)) (hi1 : i1 ≠ k) (hi2 : i2 ≠ k)
      (u1 u2 : Fin (n + 1)), i1.val < i2.val → coface i1 u1 = coface i2 u2 →
      (fs i1 hi1).val u1 = (fs i2 hi2).val u2 := by
    intro i1 i2 hi1 hi2 u1 u2 hlt heq
    have hi1lt := i1.isLt
    have hi2lt := i2.isLt
    have hu1lt := u1.isLt
    have hu2lt := u2.isLt
    cases n with
    | zero => omega
    | succ m =>
      let i1' : Fin (m + 2) := ⟨i1.val, by omega⟩
      let i2' : Fin (m + 2) := ⟨i2.val - 1, by omega⟩
      have hi1' : i1'.castSucc = i1 := Fin.ext rfl
      have hi2' : i2'.succ = i2 := Fin.ext (by simp only [Fin.val_succ, i2']; omega)
      have hle : i1'.val ≤ i2'.val := by dsimp only [i1', i2']; omega
      have hc := hcompat i1' i2' hle (by rw [hi1']; exact hi1) (by rw [hi2']; exact hi2)
      have hval := congrArg Fin.val heq
      unfold coface at hval
      have hrel : (u1.val < i1.val ∧ u2.val = u1.val) ∨
          (i1.val ≤ u1.val ∧ u1.val + 1 < i2.val ∧ u2.val = u1.val + 1) ∨
          (i1.val ≤ u1.val ∧ i2.val ≤ u1.val ∧ u2.val = u1.val) := by
        split at hval <;> split at hval <;> dsimp only at hval <;> omega
      let w : Fin (m + 1) :=
        if h : u1.val < i2.val - 1 then ⟨u1.val, by omega⟩ else ⟨u1.val - 1, by omega⟩
      have hw1 : coface i2' w = u1 := by
        apply Fin.ext
        rcases hrel with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          (by_cases h : u1.val < i2.val - 1
           · simp only [coface, i2', w, dif_pos h, if_pos h]
           · simp only [coface, i2', w, dif_neg h]; split <;> dsimp only at * <;> omega)
      have hw2 : coface i1' w = u2 := by
        apply Fin.ext
        rcases hrel with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          (by_cases h : u1.val < i2.val - 1
           · simp only [coface, i1', w, dif_pos h]; split <;> dsimp only at * <;> omega
           · simp only [coface, i1', w, dif_neg h]; split <;> dsimp only at * <;> omega)
      have hcw := congrFun (congrArg Subtype.val hc) w
      change (fs i2'.succ _).val (coface i1' w) = (fs i1'.castSucc _).val (coface i2' w) at hcw
      rw [hw1, hw2] at hcw
      rw [hfs_congr i2'.succ i2 hi2' _ hi2, hfs_congr i1'.castSucc i1 hi1' _ hi1] at hcw
      exact hcw.symm
  have hagree : ∀ (i1 i2 : Fin (n + 2)) (hi1 : i1 ≠ k) (hi2 : i2 ≠ k)
      (u1 u2 : Fin (n + 1)), coface i1 u1 = coface i2 u2 →
      (fs i1 hi1).val u1 = (fs i2 hi2).val u2 := by
    intro i1 i2 hi1 hi2 u1 u2 heq
    by_cases h12 : i1.val = i2.val
    · have hi : i1 = i2 := Fin.ext h12
      subst hi
      have hu : u1 = u2 := by
        apply Fin.ext
        have hval := congrArg Fin.val heq
        unfold coface at hval
        split at hval <;> split at hval <;> dsimp only at * <;> omega
      rw [hu]
    · by_cases hlt : i1.val < i2.val
      · exact hagree_lt i1 i2 hi1 hi2 u1 u2 hlt heq
      · exact (hagree_lt i2 i1 hi2 hi1 u2 u1 (by omega) heq.symm).symm
  let g : Fin (n + 2) → Bool := fun v =>
    (fs (Classical.choose (delta1_horn_vertex k hn v))
        (Classical.choose (Classical.choose_spec (delta1_horn_vertex k hn v)))).val
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (delta1_horn_vertex k hn v))))
  have hg_eval : ∀ (i : Fin (n + 2)) (hi : i ≠ k) (u : Fin (n + 1)),
      g (coface i u) = (fs i hi).val u := fun i hi u =>
    hagree _ i _ hi _ u
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (delta1_horn_vertex k hn (coface i u)))))
  have hg_mono : ∀ (a b : Fin (n + 2)), a.val ≤ b.val → g a = true → g b = true := by
    intro a b hab ha
    by_cases heq : a.val = b.val
    · rw [← Fin.ext heq]; exact ha
    · have hlt : a.val < b.val := by omega
      -- Choose an index i ≠ k with i ≠ a and i ≠ b, or handle n = 1 (a = 0, b = 2, k = 1)
      by_cases hpair : a.val = 0 ∧ b.val = n + 1 ∧ n = 1
      · obtain ⟨ha0, hb2, hn1⟩ := hpair
        have hk1 : k.val = 1 := by omega
        have h0ne : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have h2ne : (⟨2, by omega⟩ : Fin (n + 2)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        let mid : Fin (n + 2) := ⟨1, by omega⟩
        have hmid1 : coface ⟨2, by omega⟩ ⟨0, by omega⟩ = a := by
          apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
        have hmid2 : coface ⟨2, by omega⟩ ⟨1, by omega⟩ = mid := by
          apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
        have hmid3 : coface ⟨0, Nat.zero_lt_succ (n + 1)⟩ ⟨0, by omega⟩ = mid := by
          apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
        have hmid4 : coface ⟨0, Nat.zero_lt_succ (n + 1)⟩ ⟨1, by omega⟩ = b := by
          apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
        rw [← hmid1, hg_eval _ h2ne] at ha
        have hmid_true : g mid = true := by
          rw [← hmid2, hg_eval _ h2ne]
          exact (fs _ h2ne).property ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) ha
        rw [← hmid3, hg_eval _ h0ne] at hmid_true
        rw [← hmid4, hg_eval _ h0ne]
        exact (fs _ h0ne).property ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) hmid_true
      · -- There exists a face i ≠ k missing neither a nor b
        have hex_i : ∃ i : Fin (n + 2), i ≠ k ∧ i.val ≠ a.val ∧ i.val ≠ b.val := by
          by_cases h0 : 0 ≠ k.val ∧ 0 ≠ a.val ∧ 0 ≠ b.val
          · exact ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩,
              fun h => h0.1 (congrArg Fin.val h), h0.2.1, h0.2.2⟩
          · by_cases hlast : n + 1 ≠ k.val ∧ n + 1 ≠ a.val ∧ n + 1 ≠ b.val
            · exact ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩,
                fun h => hlast.1 (congrArg Fin.val h), hlast.2.1, hlast.2.2⟩
            · by_cases h1 : 1 ≠ k.val ∧ 1 ≠ a.val ∧ 1 ≠ b.val
              · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h), h1.2.1, h1.2.2⟩
              · by_cases h2 : 2 ≠ k.val ∧ 2 ≠ a.val ∧ 2 ≠ b.val
                · exact ⟨⟨2, by omega⟩, fun h => h2.1 (congrArg Fin.val h), h2.2.1, h2.2.2⟩
                · omega
        obtain ⟨i, hi, hia, hib⟩ := hex_i
        have halt := a.isLt
        have hblt := b.isLt
        have hilt := i.isLt
        let ua : Fin (n + 1) := if h : a.val < i.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
        let ub : Fin (n + 1) := if h : b.val < i.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩
        have hua : coface i ua = a := by
          apply Fin.ext
          by_cases h : a.val < i.val
          · simp only [coface, ua, dif_pos h, if_pos h]
          · simp only [coface, ua, dif_neg h]; split <;> dsimp only at * <;> omega
        have hub : coface i ub = b := by
          apply Fin.ext
          by_cases h : b.val < i.val
          · simp only [coface, ub, dif_pos h, if_pos h]
          · simp only [coface, ub, dif_neg h]; split <;> dsimp only at * <;> omega
        have huab : ua.val ≤ ub.val := by
          by_cases ha' : a.val < i.val <;> by_cases hb' : b.val < i.val <;>
            simp only [ua, ub, ha', hb', ↓reduceDIte] <;> omega
        rw [← hua, hg_eval i hi] at ha
        rw [← hub, hg_eval i hi]
        exact (fs i hi).property ua ub huab ha
  refine ⟨⟨g, hg_mono⟩, ?_⟩
  intro i hi
  apply Subtype.ext
  funext u
  exact hg_eval i hi u

private theorem d0Map_left_fib : IsLeftFibration d0Map := by
  intro n k hk t fs _ hfs
  refine ⟨PUnit.unit, ?_, fun _ _ => rfl⟩
  apply Subtype.ext
  funext v
  have h0_true : t.val ⟨0, Nat.zero_lt_succ (n + 1)⟩ = true := by
    have hlast_ne : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hf := hfs ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ hlast_ne
    have hf0 := congrFun (congrArg Subtype.val hf) ⟨0, Nat.zero_lt_succ n⟩
    have hcf : coface (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2))
        ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
    change true = t.val (coface _ _) at hf0
    rw [hcf] at hf0
    exact hf0.symm
  exact (t.property ⟨0, Nat.zero_lt_succ (n + 1)⟩ v (Nat.zero_le v.val) h0_true).symm

private theorem d1Map_right_fib : IsRightFibration d1Map := by
  intro n k hk t fs _ hfs
  refine ⟨PUnit.unit, ?_, fun _ _ => rfl⟩
  apply Subtype.ext
  funext v
  have hlast_false : t.val ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = false := by
    have h0_ne : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ k := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hf := hfs ⟨0, Nat.zero_lt_succ (n + 1)⟩ h0_ne
    have hfl := congrFun (congrArg Subtype.val hf) ⟨n, Nat.lt_succ_self n⟩
    have hcf : coface (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2))
        ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
      apply Fin.ext; unfold coface; split <;> dsimp only at * <;> omega
    change false = t.val (coface _ _) at hfl
    rw [hcf] at hfl
    exact hfl.symm
  cases htv : t.val v with
  | false => rfl
  | true =>
    have htr := t.property v ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ (Nat.le_of_lt_succ v.isLt) htv
    rw [hlast_false] at htr
    exact Bool.noConfusion htr

private theorem delta1_equiv_const (e eL eR : Delta1.obj 1) (σ τ : Delta1.obj 2)
    (hw : IsEquivWitness Delta1 e eL eR σ τ) (b : Bool)
    (hsrc : (Delta1.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e).val
      ⟨0, Nat.zero_lt_succ 0⟩ = b) :
    (∀ u, e.val u = b) ∧ (∀ u, eL.val u = b) ∧ (∀ u, eR.val u = b) ∧
    (∀ u, σ.val u = b) ∧ (∀ u, τ.val u = b) := by
  obtain ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ := hw
  have he0 : e.val ⟨0, Nat.zero_lt_succ 1⟩ = b := hsrc
  have hσ_0 : σ.val ⟨0, Nat.zero_lt_succ 2⟩ = b := by
    have := congrFun (congrArg Subtype.val hσ2) ⟨0, Nat.zero_lt_succ 1⟩
    exact this.trans he0
  have hσ_2 : σ.val ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ = b := by
    have := congrFun (congrArg Subtype.val hσ1) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    exact this.trans he0
  have hσ_all : ∀ u : Fin 3, σ.val u = b := by
    intro u
    cases b with
    | true => exact σ.property ⟨0, Nat.zero_lt_succ 2⟩ u (Nat.zero_le u.val) hσ_0
    | false =>
      cases hu : σ.val u with
      | false => rfl
      | true =>
        have h2 := σ.property u ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
          (Nat.le_of_lt_succ u.isLt) hu
        rw [hσ_2] at h2; exact Bool.noConfusion h2
  have he_all : ∀ u : Fin 2, e.val u = b := by
    intro u
    have := congrFun (congrArg Subtype.val hσ2) u
    exact this.symm.trans (hσ_all _)
  have heL_all : ∀ u : Fin 2, eL.val u = b := by
    intro u
    have := congrFun (congrArg Subtype.val hσ0) u
    exact this.symm.trans (hσ_all _)
  have hτ_0 : τ.val ⟨0, Nat.zero_lt_succ 2⟩ = b := by
    have := congrFun (congrArg Subtype.val hτ1) ⟨0, Nat.zero_lt_succ 1⟩
    exact this.trans (he_all ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  have hτ_2 : τ.val ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ = b := by
    have := congrFun (congrArg Subtype.val hτ1) ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    exact this.trans (he_all ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)
  have hτ_all : ∀ u : Fin 3, τ.val u = b := by
    intro u
    cases b with
    | true => exact τ.property ⟨0, Nat.zero_lt_succ 2⟩ u (Nat.zero_le u.val) hτ_0
    | false =>
      cases hu : τ.val u with
      | false => rfl
      | true =>
        have h2 := τ.property u ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
          (Nat.le_of_lt_succ u.isLt) hu
        rw [hτ_2] at h2; exact Bool.noConfusion h2
  have heR_all : ∀ u : Fin 2, eR.val u = b := by
    intro u
    have := congrFun (congrArg Subtype.val hτ2) u
    exact this.symm.trans (hτ_all _)
  exact ⟨he_all, heL_all, heR_all, hσ_all, hτ_all⟩

private theorem d0Map_cat_fib : IsCategoricalFibration d0Map := by
  refine ⟨fun n k _ hkn => d0Map_left_fib n k hkn, ?_⟩
  intro _ e eL eR σ τ hw hsrc
  have hsrc' : (Delta1.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e).val
      ⟨0, Nat.zero_lt_succ 0⟩ = true :=
    congrFun (congrArg Subtype.val hsrc) ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨he, heL, heR, hσ, hτ⟩ := delta1_equiv_const e eL eR σ τ hw true hsrc'
  refine ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Subtype.ext (funext fun u => (he u).symm),
    Subtype.ext (funext fun u => (heL u).symm),
    Subtype.ext (funext fun u => (heR u).symm),
    Subtype.ext (funext fun u => (hσ u).symm),
    Subtype.ext (funext fun u => (hτ u).symm), rfl⟩

private theorem d1Map_cat_fib : IsCategoricalFibration d1Map := by
  refine ⟨fun n k hk0 _ => d1Map_right_fib n k hk0, ?_⟩
  intro _ e eL eR σ τ hw hsrc
  have hsrc' : (Delta1.face ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ e).val
      ⟨0, Nat.zero_lt_succ 0⟩ = false :=
    congrFun (congrArg Subtype.val hsrc) ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨he, heL, heR, hσ, hτ⟩ := delta1_equiv_const e eL eR σ τ hw false hsrc'
  refine ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Subtype.ext (funext fun u => (he u).symm),
    Subtype.ext (funext fun u => (heL u).symm),
    Subtype.ext (funext fun u => (heR u).symm),
    Subtype.ext (funext fun u => (hσ u).symm),
    Subtype.ext (funext fun u => (hτ u).symm), rfl⟩

private theorem counterexample_pullback_empty :
    ∀ n : Nat, (PullbackSSet d1Map d0Map).obj n → False := by
  intro n w
  have h := congrFun (congrArg Subtype.val w.property) ⟨0, Nat.zero_lt_succ n⟩
  exact Bool.noConfusion h

private theorem counterexample_forward_contractible :
    ∃ u : ForwardHoPi0 d1Map d0Map, ∀ v : ForwardHoPi0 d1Map d0Map, v = u := by
  let e01 : Delta1.obj 1 :=
    ⟨fun k => if k.val = 0 then false else true, fun a b hab ha => by
      dsimp only at ha ⊢
      split at ha
      · exact Bool.noConfusion ha
      · split
        · omega
        · rfl⟩
  let u0 : ForwardHoObj d1Map d0Map :=
    ⟨PUnit.unit, PUnit.unit, e01,
      Subtype.ext (funext fun k => by cases k with | mk kv hkl => cases kv with | zero => rfl | succ _ => omega),
      Subtype.ext (funext fun k => by cases k with | mk kv hkl => cases kv with | zero => rfl | succ _ => omega)⟩
  refine ⟨Quot.mk (ForwardHoEdge d1Map d0Map) u0, ?_⟩
  intro v
  refine Quot.ind (r := ForwardHoEdge d1Map d0Map)
    (β := fun v => v = Quot.mk (ForwardHoEdge d1Map d0Map) u0) (fun w => ?_) v
  have hw_eq : w = u0 := by
    cases w with
    | mk s x edge hsrc htgt =>
      cases s; cases x
      have hedge : edge = e01 := by
        apply Subtype.ext
        funext k
        cases k with
        | mk kv hkl =>
          cases kv with
          | zero =>
            exact congrFun (congrArg Subtype.val hsrc) ⟨0, Nat.zero_lt_succ 0⟩
          | succ kv' =>
            cases kv' with
            | zero =>
              exact congrFun (congrArg Subtype.val htgt) ⟨0, Nat.zero_lt_succ 0⟩
            | succ _ => omega
      subst hedge
      rfl
  rw [hw_eq]

private theorem main_proof :
    (∀ {X T : SimplicialSet} (p : SimplicialMap X T),
      (IsKanFibration p ↔ IsLeftFibration p ∧ IsRightFibration p) ∧
      (IsKanFibration p → IsCategoricalFibration p)) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      (IsInnerFibration p → IsInnerFibration (pullbackFst f p)) ∧
      (IsLeftFibration p → IsLeftFibration (pullbackFst f p)) ∧
      (IsRightFibration p → IsRightFibration (pullbackFst f p)) ∧
      (IsCategoricalFibration p → IsCategoricalFibration (pullbackFst f p)) ∧
      (IsKanFibration p → IsKanFibration (pullbackFst f p))) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      (IsRightFibration p →
        ∃ inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p),
          (∀ a, inv (strictToForwardPi0 f p a) = a) ∧
          (∀ b, strictToForwardPi0 f p (inv b) = b)) ∧
      (IsLeftFibration p →
        ∃ inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p),
          (∀ a, inv (strictToBackwardPi0 f p a) = a) ∧
          (∀ b, strictToBackwardPi0 f p (inv b) = b)) ∧
      (IsKanFibration p →
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x')) ∧
    (∀ {S X T : SimplicialSet} (f : SimplicialMap S T) (p : SimplicialMap X T),
      IsKanComplex T →
      (IsLeftFibration p →
        HasHornLift p 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ∧
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x') ∧
      (IsRightFibration p →
        HasHornLift p 0 ⟨0, Nat.zero_lt_succ 1⟩ ∧
        ∀ (s : S.obj 0) (x : X.obj 0),
          Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x) →
          ∃ x' : X.obj 0,
            Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x')) ∧
    (IsQuasiCategory Delta0 ∧ IsQuasiCategory Delta1 ∧
      IsLeftFibration d0Map ∧ IsCategoricalFibration d0Map ∧
      IsRightFibration d1Map ∧ IsCategoricalFibration d1Map ∧
      (∀ n : Nat, (PullbackSSet d1Map d0Map).obj n → False) ∧
      (∃ u : ForwardHoPi0 d1Map d0Map, ∀ v : ForwardHoPi0 d1Map d0Map, v = u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X T p
    exact ⟨kan_iff_left_and_right p, kan_imp_categorical p⟩
  · intro S X T f p
    exact ⟨fun hp n k hk0 hkn => pullback_horn_lift f p n k (hp n k hk0 hkn),
      fun hp n k hkn => pullback_horn_lift f p n k (hp n k hkn),
      fun hp n k hk0 => pullback_horn_lift f p n k (hp n k hk0),
      pullback_categorical f p,
      fun hp n k => pullback_horn_lift f p n k (hp n k)⟩
  · intro S X T f p
    exact ⟨right_fib_forward_bijection f p,
      left_fib_backward_bijection f p,
      fun hp => zigzag_lift f p (hp 0 ⟨0, Nat.zero_lt_succ 1⟩)
        (hp 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)⟩
  · intro S X T f p hT
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have h1 := left_fib_over_kan_lifts_1_1 p hT hp
      exact ⟨h1, zigzag_lift f p (hp 0 ⟨0, Nat.zero_lt_succ 1⟩ (Nat.zero_lt_succ 0)) h1⟩
    · have h0 := right_fib_over_kan_lifts_1_0 p hT hp
      exact ⟨h0, zigzag_lift f p h0 (hp 0 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ (Nat.zero_lt_succ 0))⟩
  · exact ⟨delta0_is_quasicat, delta1_is_quasicat,
      d0Map_left_fib, d0Map_cat_fib, d1Map_right_fib, d1Map_cat_fib,
      counterexample_pullback_empty, counterexample_forward_contractible⟩

end OMA.S_mo_311555.Proof

theorem OMA.solution : type_of% @OMA.S_mo_311555.main :=
  OMA.S_mo_311555.Proof.main_proof
