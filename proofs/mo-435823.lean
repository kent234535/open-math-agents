import OMAStatements.S_mo_435823

open scoped unitInterval Topology
open OMA.S_mo_435823

/-!
# Proof of `mo-435823`: The key step in Serre's method on higher homotopy groups

We prove `OMA.S_mo_435823.main` from first principles in three modular parts:
1. Group-homomorphism properties of `PointedMap.piMap` and `loopShift`, bijectivity of
   `loopShift`, and exactness of the homotopy fiber sequence
   `... → π_{k+1}(X) → π_k(Ω K) → π_k(E_φ) → π_k(X) → ...` at every spot via explicit
   cube homotopies on `I^k` and `I × I`.
2. **Question 1 (Serre's killing-`π_n` theorem)**: Combining exactness with path-connectivity
   of `E_φ` (`π_0(X) = 0`, `π_1(K) = 0` ⇒ `π_0(E_φ) = 0`), we prove `IsConnectedUpTo E_φ n`,
   bijectivity of `(fiberProj φ).piMap k` for all `k > n`, and `IsEilenbergMacLane (Ω K) (n - 1)`.
3. **Question 2 (Functoriality and the 5-step Hurewicz diagram)**: We verify
   `(fiberProj φ_Y).comp (fiberLift ...) = f.comp (fiberProj φ_X)` strictly and chase the
   naturality square of any `HurewiczData n` to obtain the 5-step identity.
-/

namespace OMA.P_mo_435823

/-! ### Helper: clamping a real number into `I` and loop coercion -/

private noncomputable def clampI (r : ℝ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one r

private lemma continuous_clampI : Continuous clampI :=
  @continuous_projIcc ℝ _ 0 1 zero_le_one _ _

private lemma clampI_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (clampI r : ℝ) = r := by
  dsimp [clampI, Set.projIcc]
  rw [min_eq_right h1, max_eq_right h0]

private lemma clampI_zero : clampI 0 = 0 := by
  ext; exact clampI_of_mem le_rfl zero_le_one

private lemma clampI_eq_zero_of_le {r : ℝ} (hr : r ≤ 0) : clampI r = 0 := by
  ext
  dsimp [clampI, Set.projIcc]
  rw [min_eq_right (le_trans hr zero_le_one), max_eq_left hr]

private lemma clampI_eq_one_of_ge {r : ℝ} (hr : 1 ≤ r) : clampI r = 1 := by
  ext
  dsimp [clampI, Set.projIcc]
  rw [min_eq_left hr, max_eq_right zero_le_one]

private def asPath {K : PointedSpace} (ω : (LoopSpacePt K).carrier) : Path K.pt K.pt := ω

/-! ### Part 1A: Group homomorphism properties of `piMap` and `loopShift` -/

private lemma piMap_const {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) :
    f.piMap k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  change ⟦f.genLoopMap k GenLoop.const⟧ = ⟦GenLoop.const⟧
  congr 1
  apply GenLoop.ext
  intro y
  exact f.map_pt

private lemma piMap_one {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) :
    f.piMap (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
  exact piMap_const f (k + 1)

private lemma piMap_mul {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ)
    (a b : π_ (k + 1) X.carrier X.pt) :
    f.piMap (k + 1) (a * b) = f.piMap (k + 1) a * f.piMap (k + 1) b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  change f.piMap (k + 1) (((· * ·) : π_ (k + 1) X.carrier X.pt → _ → _) ⟦p⟧ ⟦q⟧) =
    ((· * ·) : π_ (k + 1) Y.carrier Y.pt → _ → _) ⟦f.genLoopMap (k + 1) p⟧
      ⟦f.genLoopMap (k + 1) q⟧
  rw [HomotopyGroup.mul_spec (i := (0 : Fin (k + 1))),
    HomotopyGroup.mul_spec (i := (0 : Fin (k + 1)))]
  change ⟦f.genLoopMap (k + 1) (GenLoop.transAt 0 q p)⟧ =
    ⟦GenLoop.transAt 0 (f.genLoopMap (k + 1) q) (f.genLoopMap (k + 1) p)⟧
  congr 1
  apply GenLoop.ext
  intro y
  change f.toFun (GenLoop.transAt 0 q p y) =
    GenLoop.transAt 0 (f.genLoopMap (k + 1) q) (f.genLoopMap (k + 1) p) y
  dsimp only [GenLoop.transAt]
  rw [GenLoop.coe_copy, GenLoop.coe_copy]
  split_ifs <;> rfl

private lemma piMap_comp {X Y Z : PointedSpace}
    (g : PointedMap Y Z) (f : PointedMap X Y) (k : ℕ)
    (a : π_ k X.carrier X.pt) :
    (g.comp f).piMap k a = g.piMap k (f.piMap k a) := by
  refine Quotient.inductionOn a fun p => ?_
  change ⟦(g.comp f).genLoopMap k p⟧ = ⟦g.genLoopMap k (f.genLoopMap k p)⟧
  rfl

private def loopShiftGenInv (K : PointedSpace) (k : ℕ)
    (q : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    GenLoop (Fin (k + 1)) K.carrier K.pt :=
  ⟨⟨fun z => asPath (q (Fin.tail z)) (z 0),
      (Path.continuous_uncurry_iff.2 (q.1.continuous : Continuous fun y => asPath (q y))).comp
        ((continuous_pi fun j => continuous_apply j.succ).prodMk (continuous_apply 0))⟩,
    fun z hz => by
      rcases hz with ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · rintro (h0 | h1)
        · change asPath (q (Fin.tail z)) (z 0) = K.pt
          rw [h0]
          exact (asPath (q (Fin.tail z))).source
        · change asPath (q (Fin.tail z)) (z 0) = K.pt
          rw [h1]
          exact (asPath (q (Fin.tail z))).target
      · intro j hj
        change asPath (q (Fin.tail z)) (z 0) = K.pt
        have hbd : q (Fin.tail z) = Path.refl K.pt :=
          GenLoop.boundary q (Fin.tail z) ⟨j, hj⟩
        rw [hbd]
        rfl⟩

private def loopShiftInv (K : PointedSpace) (k : ℕ) :
    π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt → π_ (k + 1) K.carrier K.pt :=
  Quotient.lift (fun q => ⟦loopShiftGenInv K k q⟧) fun q₁ q₂ h => by
    rcases h with ⟨H⟩
    apply Quotient.sound
    refine ⟨{
      toFun := fun rz => asPath (H (rz.1, Fin.tail rz.2)) (rz.2 0)
      continuous_toFun :=
        (Path.continuous_uncurry_iff.2
            (H.continuous : Continuous fun ry => asPath (H ry))).comp
          ((continuous_fst.prodMk
            (continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd)).prodMk
            ((continuous_apply 0).comp continuous_snd))
      map_zero_left := fun z => by
        change asPath (H (0, Fin.tail z)) (z 0) = asPath (q₁ (Fin.tail z)) (z 0)
        rw [H.apply_zero (Fin.tail z)]; rfl
      map_one_left := fun z => by
        change asPath (H (1, Fin.tail z)) (z 0) = asPath (q₂ (Fin.tail z)) (z 0)
        rw [H.apply_one (Fin.tail z)]; rfl
      prop' := fun r z hz => by
        rcases hz with ⟨i, hi⟩
        refine Fin.cases ?_ ?_ i hi
        · rintro (h0 | h1)
          · change asPath (H (r, Fin.tail z)) (z 0) = asPath (q₁ (Fin.tail z)) (z 0)
            rw [h0, (asPath (H (r, Fin.tail z))).source, (asPath (q₁ (Fin.tail z))).source]
          · change asPath (H (r, Fin.tail z)) (z 0) = asPath (q₁ (Fin.tail z)) (z 0)
            rw [h1, (asPath (H (r, Fin.tail z))).target, (asPath (q₁ (Fin.tail z))).target]
        · intro j hj
          change asPath (H (r, Fin.tail z)) (z 0) = asPath (q₁ (Fin.tail z)) (z 0)
          have hbd : H (r, Fin.tail z) = q₁ (Fin.tail z) := H.prop' r (Fin.tail z) ⟨j, hj⟩
          rw [hbd]
    }⟩

private lemma loopShift_left_inv (K : PointedSpace) (k : ℕ)
    (a : π_ (k + 1) K.carrier K.pt) :
    loopShiftInv K k (loopShift K k a) = a := by
  refine Quotient.inductionOn a fun p => ?_
  change ⟦loopShiftGenInv K k (loopShiftGen K k p)⟧ = ⟦p⟧
  congr 1
  apply GenLoop.ext
  intro z
  change p (Fin.cons (z 0) (Fin.tail z)) = p z
  rw [Fin.cons_self_tail]

private lemma loopShift_right_inv (K : PointedSpace) (k : ℕ)
    (w : π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    loopShift K k (loopShiftInv K k w) = w := by
  refine Quotient.inductionOn w fun _ => rfl

private lemma loopShift_bijective (K : PointedSpace) (k : ℕ) :
    Function.Bijective (loopShift K k) :=
  ⟨Function.LeftInverse.injective (loopShift_left_inv K k),
    Function.RightInverse.surjective (loopShift_right_inv K k)⟩

private lemma loopShift_const (K : PointedSpace) (k : ℕ) :
    loopShift K k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  change ⟦loopShiftGen K k GenLoop.const⟧ = ⟦GenLoop.const⟧
  rfl

private lemma loopShift_one (K : PointedSpace) (k : ℕ) :
    loopShift K (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
  exact loopShift_const K (k + 1)

private lemma loopShift_mul (K : PointedSpace) (k : ℕ)
    (a b : π_ (k + 2) K.carrier K.pt) :
    loopShift K (k + 1) (a * b) =
      loopShift K (k + 1) a * loopShift K (k + 1) b := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  change loopShift K (k + 1) (((· * ·) : π_ (k + 2) K.carrier K.pt → _ → _) ⟦p⟧ ⟦q⟧) =
    ((· * ·) : π_ (k + 1) (LoopSpacePt K).carrier (LoopSpacePt K).pt → _ → _)
      ⟦loopShiftGen K (k + 1) p⟧ ⟦loopShiftGen K (k + 1) q⟧
  rw [HomotopyGroup.mul_spec (i := (0 : Fin (k + 1)).succ),
    HomotopyGroup.mul_spec (i := (0 : Fin (k + 1)))]
  change ⟦loopShiftGen K (k + 1) (GenLoop.transAt (0 : Fin (k + 1)).succ q p)⟧ =
    ⟦GenLoop.transAt (0 : Fin (k + 1)) (loopShiftGen K (k + 1) q)
      (loopShiftGen K (k + 1) p)⟧
  congr 1
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  change GenLoop.transAt (0 : Fin (k + 1)).succ q p (Fin.cons t y) =
    asPath (GenLoop.transAt (0 : Fin (k + 1)) (loopShiftGen K (k + 1) q)
      (loopShiftGen K (k + 1) p) y) t
  dsimp only [GenLoop.transAt]
  rw [GenLoop.coe_copy, GenLoop.coe_copy]
  simp only [Fin.cons_succ]
  split_ifs with h
  · change q (Function.update (Fin.cons t y) (0 : Fin (k + 1)).succ _) =
      q (Fin.cons t (Function.update y 0 _))
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      by_cases hj : j = 0
      · subst hj; simp
      · have hne : j.succ ≠ (1 : Fin (k + 2)) := fun h => hj (Fin.succ_injective _ h)
        simp [Function.update_of_ne hne, hj]
  · change p (Function.update (Fin.cons t y) (0 : Fin (k + 1)).succ _) =
      p (Fin.cons t (Function.update y 0 _))
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      by_cases hj : j = 0
      · subst hj; simp
      · have hne : j.succ ≠ (1 : Fin (k + 2)) := fun h => hj (Fin.succ_injective _ h)
        simp [Function.update_of_ne hne, hj]

/-! ### Part 1B: Exactness of the homotopy fiber sequence `Ω K → E_φ → X → K` -/

private lemma exact_at_X {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (a : π_ (k + 1) X.carrier X.pt) :
    a ∈ Set.range ((fiberProj φ).piMap (k + 1)) ↔
      connectingMap φ k a = ⟦GenLoop.const⟧ := by
  have hShiftEq : connectingMap φ k a = ⟦GenLoop.const⟧ ↔
      φ.piMap (k + 1) a = ⟦GenLoop.const⟧ := by
    constructor
    · intro h
      have hinj := (loopShift_bijective K k).1
      apply hinj
      exact h.trans (loopShift_const K k).symm
    · intro h
      dsimp only [connectingMap]
      rw [h, loopShift_const]
  rw [hShiftEq]
  constructor
  · rintro ⟨e, rfl⟩
    refine Quotient.inductionOn e fun p => ?_
    change ⟦φ.genLoopMap (k + 1) ((fiberProj φ).genLoopMap (k + 1) p)⟧ = ⟦GenLoop.const⟧
    apply Quotient.sound
    have hPathCont : Continuous fun q : I × (Fin (k + 1) → I) => (p q.2).1.2.1 q.1 := by
      have h1 : Continuous fun z : (HomotopyFiber φ).carrier => z.1.2.1 :=
        (continuous_subtype_val : Continuous fun γ : (PathSpace K).carrier => γ.1).comp
          (continuous_snd.comp
            (continuous_subtype_val : Continuous fun z : (HomotopyFiber φ).carrier => z.1))
      exact continuous_eval.comp ((h1.comp (p.1.continuous.comp continuous_snd)).prodMk continuous_fst)
    let H0 : (GenLoop.const : GenLoop (Fin (k + 1)) K.carrier K.pt).1.HomotopyRel
        (φ.genLoopMap (k + 1) ((fiberProj φ).genLoopMap (k + 1) p)).1
        (Cube.boundary (Fin (k + 1))) :=
      { toFun := fun q => (p q.2).1.2.1 q.1
        continuous_toFun := hPathCont
        map_zero_left := fun y => (p y).1.2.2
        map_one_left := fun y => (p y).2
        prop' := fun s y hy => by
          change (p y).1.2.1 s = K.pt
          have hpy : p y = (HomotopyFiber φ).pt := GenLoop.boundary p y hy
          rw [hpy]
          rfl }
    exact ⟨H0.symm⟩
  · refine Quotient.inductionOn a fun u hu => ?_
    have hHom : GenLoop.Homotopic (φ.genLoopMap (k + 1) u) GenLoop.const :=
      Quotient.exact hu
    rcases hHom with ⟨H⟩
    let H' := H.symm
    have hStart : ∀ y : Fin (k + 1) → I, H' (0, y) = K.pt := fun y => H'.apply_zero y
    have hEnd : ∀ y : Fin (k + 1) → I, H' (1, y) = φ.toFun (u y) := fun y => H'.apply_one y
    have hCurCont : Continuous fun y : Fin (k + 1) → I =>
        (⟨fun s => H' (s, y), H'.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
          C(I, K.carrier)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ (H'.continuous.comp continuous_swap)
    let e : GenLoop (Fin (k + 1)) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt :=
      ⟨⟨fun y =>
          ⟨(u y, ⟨⟨fun s => H' (s, y), H'.continuous.comp (continuous_id.prodMk continuous_const)⟩,
              hStart y⟩),
            hEnd y⟩,
        Continuous.subtype_mk
          (u.1.continuous.prodMk (Continuous.subtype_mk hCurCont hStart))
          hEnd⟩,
        fun y hy => by
          refine Subtype.ext (Prod.ext (GenLoop.boundary u y hy) (Subtype.ext ?_))
          ext s
          change H' (s, y) = K.pt
          exact H'.prop' s y hy⟩
    exact ⟨⟦e⟧, rfl⟩

private lemma exact_at_E {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (e : π_ (k + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    (fiberProj φ).piMap (k + 1) e = 1 ↔
      e ∈ Set.range ((fiberIncl φ).piMap (k + 1)) := by
  constructor
  · refine Quotient.inductionOn e fun p hp => ?_
    rw [HomotopyGroup.one_def] at hp
    have hHom : GenLoop.Homotopic ((fiberProj φ).genLoopMap (k + 1) p) GenLoop.const :=
      Quotient.exact hp
    rcases hHom with ⟨H⟩
    have hContPath : Continuous fun z : (HomotopyFiber φ).carrier => z.1.2.1 :=
      (continuous_subtype_val : Continuous fun γ : (PathSpace K).carrier => γ.1).comp
        (continuous_snd.comp
          (continuous_subtype_val : Continuous fun z : (HomotopyFiber φ).carrier => z.1))
    -- Step 1: reparametrize p so the path finishes at s = 1/2
    have hCont1 : Continuous fun q : (I × (Fin (k + 1) → I)) × I =>
        (p q.1.2).1.2.1 (clampI ((1 + (q.1.1 : ℝ)) * (q.2 : ℝ))) :=
      continuous_eval.comp
        ((hContPath.comp (p.1.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_clampI.comp
            ((continuous_const.add
              (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
              (continuous_subtype_val.comp continuous_snd))))
    have hStart1 : ∀ q : I × (Fin (k + 1) → I),
        (p q.2).1.2.1 (clampI ((1 + (q.1 : ℝ)) * ((0 : I) : ℝ))) = K.pt := fun q => by
      have h0 : clampI ((1 + (q.1 : ℝ)) * ((0 : I) : ℝ)) = 0 := by
        simpa using clampI_zero
      rw [h0, (p q.2).1.2.2]
    have hEnd1 : ∀ q : I × (Fin (k + 1) → I),
        (p q.2).1.2.1 (clampI ((1 + (q.1 : ℝ)) * ((1 : I) : ℝ))) = φ.toFun (p q.2).1.1 := fun q => by
      have h1 : clampI ((1 + (q.1 : ℝ)) * ((1 : I) : ℝ)) = 1 :=
        clampI_eq_one_of_ge (by simp only [Set.Icc.coe_one]; linarith [q.1.2.1])
      rw [h1, (p q.2).2]
    have hCont1One : Continuous fun q : (Fin (k + 1) → I) × I =>
        (p q.1).1.2.1 (clampI ((1 + ((1 : I) : ℝ)) * (q.2 : ℝ))) :=
      hCont1.comp (((continuous_const : Continuous fun _ : (Fin (k + 1) → I) => (1 : I)).prodMk
        continuous_id).prodMap continuous_id)
    let pMid : GenLoop (Fin (k + 1)) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt :=
      ⟨⟨fun y =>
          ⟨((p y).1.1,
            ⟨⟨fun s => (p y).1.2.1 (clampI ((1 + ((1 : I) : ℝ)) * (s : ℝ))),
                hCont1One.comp (continuous_const.prodMk continuous_id)⟩,
              hStart1 (1, y)⟩),
            hEnd1 (1, y)⟩,
        Continuous.subtype_mk
          (((fiberProj φ).toFun.continuous.comp p.1.continuous).prodMk
            (Continuous.subtype_mk
              (ContinuousMap.continuous_of_continuous_uncurry _ hCont1One)
              (fun y => hStart1 (1, y))))
          (fun y => hEnd1 (1, y))⟩,
        fun y hy => by
          have hpy : p y = (HomotopyFiber φ).pt := GenLoop.boundary p y hy
          refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
          · change (p y).1.1 = X.pt
            exact congrArg (fun z : (HomotopyFiber φ).carrier => z.1.1) hpy
          · ext s
            change (p y).1.2.1 _ = K.pt
            rw [hpy]
            rfl⟩
    have hp_mid : GenLoop.Homotopic p pMid := by
      refine ⟨{
        toFun := fun q =>
          ⟨((p q.2).1.1,
            ⟨⟨fun s => (p q.2).1.2.1 (clampI ((1 + (q.1 : ℝ)) * (s : ℝ))),
                hCont1.comp (continuous_const.prodMk continuous_id)⟩,
              hStart1 q⟩),
            hEnd1 q⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (((fiberProj φ).toFun.continuous.comp (p.1.continuous.comp continuous_snd)).prodMk
              (Continuous.subtype_mk
                (ContinuousMap.continuous_of_continuous_uncurry _ hCont1) hStart1))
            hEnd1
        map_zero_left := fun y => by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          ext s
          change (p y).1.2.1 (clampI ((1 + ((0 : I) : ℝ)) * (s : ℝ))) = (p y).1.2.1 s
          congr 1
          ext
          dsimp
          rw [clampI_of_mem (by linarith [s.2.1]) (by linarith [s.2.2])]
          ring
        map_one_left := fun _ => rfl
        prop' := fun t y hy => by
          have hpy := GenLoop.boundary p y hy
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          ext s
          change (p y).1.2.1 _ = (p y).1.2.1 s
          rw [hpy]
          rfl
      }⟩
    -- Step 2: slide endpoint along H from t = 0 to t = 1
    let pathFun2 : (I × (Fin (k + 1) → I)) × I → K.carrier := fun q =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        (p q.1.2).1.2.1 (clampI (2 * (q.2 : ℝ)))
      else
        φ.toFun (H (clampI ((q.1.1 : ℝ) * (2 * (q.2 : ℝ) - 1)), q.1.2))
    have hCont2 : Continuous pathFun2 := by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact continuous_eval.comp
          ((hContPath.comp (p.1.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_clampI.comp
              (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
      · exact φ.toFun.continuous.comp <|
          H.continuous.comp <|
            (continuous_clampI.comp
              ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
                ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                  continuous_const))).prodMk
              (continuous_snd.comp continuous_fst)
      · intro q hq
        have h1 : clampI (2 * (q.2 : ℝ)) = 1 := by
          ext; rw [clampI_of_mem (by linarith) (by linarith)]; simp only [Set.Icc.coe_one]; linarith
        have h0 : clampI ((q.1.1 : ℝ) * (2 * (q.2 : ℝ) - 1)) = 0 := by
          have hz : (q.1.1 : ℝ) * (2 * (q.2 : ℝ) - 1) = 0 := by
            have : 2 * (q.2 : ℝ) - 1 = 0 := by linarith
            rw [this, mul_zero]
          rw [hz, clampI_zero]
        rw [h1, h0, (p q.1.2).2, H.apply_zero q.1.2]
        rfl
    have hStart2 : ∀ q : I × (Fin (k + 1) → I), pathFun2 (q, 0) = K.pt := fun q => by
      dsimp only [pathFun2]
      have h0le : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      rw [if_pos h0le]
      have h0 : clampI (2 * ((0 : I) : ℝ)) = 0 := by simpa using clampI_zero
      rw [h0, (p q.2).1.2.2]
    have hEnd2 : ∀ q : I × (Fin (k + 1) → I), pathFun2 (q, 1) = φ.toFun (H q) := fun q => by
      dsimp only [pathFun2]
      have h1nle : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
      rw [if_neg h1nle]
      have hq1 : clampI ((q.1 : ℝ) * (2 * ((1 : I) : ℝ) - 1)) = q.1 := by
        ext
        have hEq : (q.1 : ℝ) * (2 * ((1 : I) : ℝ) - 1) = (q.1 : ℝ) := by norm_num
        rw [hEq, clampI_of_mem q.1.2.1 q.1.2.2]
      rw [hq1]
    let w : GenLoop (Fin (k + 1)) (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
      ⟨⟨fun y =>
          { toFun := fun s => pathFun2 ((1, y), s)
            continuous_toFun := hCont2.comp (continuous_const.prodMk continuous_id)
            source' := hStart2 (1, y)
            target' := (hEnd2 (1, y)).trans (by rw [H.apply_one y]; exact φ.map_pt) },
        Path.continuous_uncurry_iff.1
          (hCont2.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩,
        fun y hy => by
          apply Path.ext
          funext s
          change pathFun2 ((1, y), s) = K.pt
          dsimp only [pathFun2]
          split_ifs with hs
          · rw [GenLoop.boundary p y hy]; rfl
          · have hHy : H (clampI (((1 : I) : ℝ) * (2 * (s : ℝ) - 1)), y) =
                ((fiberProj φ).genLoopMap (k + 1) p) y :=
              H.prop' (clampI (((1 : I) : ℝ) * (2 * (s : ℝ) - 1))) y hy
            have hp0 : ((fiberProj φ).genLoopMap (k + 1) p) y = X.pt :=
              GenLoop.boundary _ y hy
            rw [hHy, hp0, φ.map_pt]⟩
    have hmid_w : GenLoop.Homotopic pMid ((fiberIncl φ).genLoopMap (k + 1) w) := by
      refine ⟨{
        toFun := fun q =>
          ⟨(H q,
            ⟨⟨fun s => pathFun2 (q, s), hCont2.comp (continuous_const.prodMk continuous_id)⟩,
              hStart2 q⟩),
            hEnd2 q⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (H.continuous.prodMk
              (Continuous.subtype_mk
                (ContinuousMap.continuous_of_continuous_uncurry _ hCont2) hStart2))
            hEnd2
        map_zero_left := fun y => by
          refine Subtype.ext (Prod.ext (H.apply_zero y) (Subtype.ext ?_))
          ext s
          change pathFun2 ((0, y), s) =
            (p y).1.2.1 (clampI ((1 + ((1 : I) : ℝ)) * (s : ℝ)))
          dsimp only [pathFun2]
          split_ifs with hs
          · congr 1
            ext
            dsimp [clampI, Set.projIcc]
            have h2 : (1 + (1 : ℝ)) * (s : ℝ) = 2 * (s : ℝ) := by ring
            rw [h2]
          · have h0 : clampI (((0 : I) : ℝ) * (2 * (s : ℝ) - 1)) = 0 := by
              simpa using clampI_zero
            have h1 : clampI ((1 + ((1 : I) : ℝ)) * (s : ℝ)) = 1 :=
              clampI_eq_one_of_ge (by simp only [Set.Icc.coe_one]; linarith [not_le.mp hs])
            rw [h0, H.apply_zero y, h1, (p y).2]
            rfl
        map_one_left := fun y => by
          refine Subtype.ext (Prod.ext (H.apply_one y) (Subtype.ext ?_))
          ext s
          rfl
        prop' := fun t y hy => by
          have hp0 : ((fiberProj φ).genLoopMap (k + 1) p) y = X.pt :=
            GenLoop.boundary _ y hy
          have hpy := GenLoop.boundary p y hy
          refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
          · change H (t, y) = (p y).1.1
            exact H.prop' t y hy
          · ext s
            change pathFun2 ((t, y), s) =
              (p y).1.2.1 (clampI ((1 + ((1 : I) : ℝ)) * (s : ℝ)))
            rw [hpy]
            dsimp only [pathFun2]
            split_ifs with hs
            · rw [hpy]; rfl
            · have hHy : H (clampI ((t : ℝ) * (2 * (s : ℝ) - 1)), y) =
                  ((fiberProj φ).genLoopMap (k + 1) p) y :=
                H.prop' (clampI ((t : ℝ) * (2 * (s : ℝ) - 1))) y hy
              rw [hHy, hp0, φ.map_pt]
              rfl
      }⟩
    exact ⟨⟦w⟧, Quotient.sound (GenLoop.Homotopic.symm (hp_mid.trans hmid_w))⟩
  · rintro ⟨w, rfl⟩
    refine Quotient.inductionOn w fun _ => ?_
    rw [HomotopyGroup.one_def]
    rfl

/-- Auxiliary piecewise-linear corner path `α : I → I × I` from `(0, 1)` via `(0, 0)` to `(1, 0)`. -/
private noncomputable def cornerPathR (τ : I) : I :=
  clampI (2 * (τ : ℝ) - 1)

private noncomputable def cornerPathS (τ : I) : I :=
  clampI (1 - 2 * (τ : ℝ))

private lemma continuous_cornerPathR : Continuous cornerPathR :=
  continuous_clampI.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private lemma continuous_cornerPathS : Continuous cornerPathS :=
  continuous_clampI.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))

private lemma cornerPath_zero_or_zero (τ : I) :
    cornerPathR τ = 0 ∨ cornerPathS τ = 0 := by
  by_cases h : (τ : ℝ) ≤ 1 / 2
  · exact Or.inl (clampI_eq_zero_of_le (by linarith))
  · exact Or.inr (clampI_eq_zero_of_le (by linarith))

private noncomputable def sqR (τt : I × I) : I :=
  clampI ((1 - (τt.2 : ℝ)) * (cornerPathR τt.1 : ℝ) + (τt.2 : ℝ))

private noncomputable def sqS (τt : I × I) : I :=
  clampI ((1 - (τt.2 : ℝ)) * (cornerPathS τt.1 : ℝ) + (τt.2 : ℝ))

private lemma continuous_sqR : Continuous sqR :=
  continuous_clampI.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_cornerPathR.comp continuous_fst))).add
      (continuous_subtype_val.comp continuous_snd))

private lemma continuous_sqS : Continuous sqS :=
  continuous_clampI.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_cornerPathS.comp continuous_fst))).add
      (continuous_subtype_val.comp continuous_snd))

private lemma sqR_zero (τ : I) : sqR (τ, 0) = cornerPathR τ := by
  ext
  dsimp only [sqR]
  rw [clampI_of_mem
    (by simp only [Set.Icc.coe_zero]; nlinarith [(cornerPathR τ).2.1])
    (by simp only [Set.Icc.coe_zero]; nlinarith [(cornerPathR τ).2.2])]
  simp only [Set.Icc.coe_zero]
  ring

private lemma sqS_zero (τ : I) : sqS (τ, 0) = cornerPathS τ := by
  ext
  dsimp only [sqS]
  rw [clampI_of_mem
    (by simp only [Set.Icc.coe_zero]; nlinarith [(cornerPathS τ).2.1])
    (by simp only [Set.Icc.coe_zero]; nlinarith [(cornerPathS τ).2.2])]
  simp only [Set.Icc.coe_zero]
  ring

private lemma sqR_one (τ : I) : sqR (τ, 1) = 1 := by
  ext
  dsimp only [sqR]
  rw [clampI_of_mem (by simp only [Set.Icc.coe_one]; norm_num)
    (by simp only [Set.Icc.coe_one]; norm_num)]
  simp only [Set.Icc.coe_one]
  ring

private lemma sqS_one (τ : I) : sqS (τ, 1) = 1 := by
  ext
  dsimp only [sqS]
  rw [clampI_of_mem (by simp only [Set.Icc.coe_one]; norm_num)
    (by simp only [Set.Icc.coe_one]; norm_num)]
  simp only [Set.Icc.coe_one]
  ring

private lemma sqR_left (t : I) : sqR (0, t) = t := by
  have hc0 : cornerPathR 0 = 0 := clampI_eq_zero_of_le (by simp only [Set.Icc.coe_zero]; norm_num)
  ext
  dsimp only [sqR]
  rw [hc0, clampI_of_mem (by simp only [Set.Icc.coe_zero]; linarith [t.2.1])
    (by simp only [Set.Icc.coe_zero]; linarith [t.2.2])]
  simp only [Set.Icc.coe_zero]
  ring

private lemma sqS_left (t : I) : sqS (0, t) = 1 := by
  have hc1 : cornerPathS 0 = 1 := clampI_eq_one_of_ge (by simp only [Set.Icc.coe_zero]; norm_num)
  ext
  dsimp only [sqS]
  rw [hc1, clampI_of_mem (by simp only [Set.Icc.coe_one]; linarith)
    (by simp only [Set.Icc.coe_one]; linarith)]
  simp only [Set.Icc.coe_one]
  ring

private lemma sqR_right (t : I) : sqR (1, t) = 1 := by
  have hc1 : cornerPathR 1 = 1 := clampI_eq_one_of_ge (by simp only [Set.Icc.coe_one]; norm_num)
  ext
  dsimp only [sqR]
  rw [hc1, clampI_of_mem (by simp only [Set.Icc.coe_one]; linarith)
    (by simp only [Set.Icc.coe_one]; linarith)]
  simp only [Set.Icc.coe_one]
  ring

private lemma sqS_right (t : I) : sqS (1, t) = t := by
  have hc0 : cornerPathS 1 = 0 := clampI_eq_zero_of_le (by simp only [Set.Icc.coe_one]; norm_num)
  ext
  dsimp only [sqS]
  rw [hc0, clampI_of_mem (by simp only [Set.Icc.coe_zero]; linarith [t.2.1])
    (by simp only [Set.Icc.coe_zero]; linarith [t.2.2])]
  simp only [Set.Icc.coe_zero]
  ring

private def extractLoop {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (v : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (G' : (GenLoop.const :
        GenLoop (Fin k) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt).1.HomotopyRel
      ((fiberIncl φ).genLoopMap k v).1 (Cube.boundary (Fin k))) :
    GenLoop (Fin (k + 1)) X.carrier X.pt :=
  ⟨⟨fun z => (G' (z 0, Fin.tail z)).1.1,
      (continuous_fst.comp
        (continuous_subtype_val : Continuous fun z : (HomotopyFiber φ).carrier => z.1)).comp
        (G'.continuous.comp
          ((continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)))⟩,
    fun z hz => by
      rcases hz with ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · rintro (h0 | h1)
        · change (G' (z 0, Fin.tail z)).1.1 = X.pt
          rw [h0, G'.apply_zero (Fin.tail z)]
          rfl
        · change (G' (z 0, Fin.tail z)).1.1 = X.pt
          rw [h1, G'.apply_one (Fin.tail z)]
          rfl
      · intro j hj
        change (G' (z 0, Fin.tail z)).1.1 = X.pt
        have hbd : G' (z 0, Fin.tail z) = (HomotopyFiber φ).pt :=
          G'.prop' (z 0) (Fin.tail z) ⟨j, hj⟩
        rw [hbd]
        rfl⟩

private noncomputable def squarePathAt {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (v : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (G' : (GenLoop.const :
        GenLoop (Fin k) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt).1.HomotopyRel
      ((fiberIncl φ).genLoopMap k v).1 (Cube.boundary (Fin k)))
    (τy : I × (Fin k → I)) : Path K.pt K.pt :=
  have hContPath : Continuous fun z : (HomotopyFiber φ).carrier => z.1.2.1 :=
    (continuous_subtype_val : Continuous fun γ : (PathSpace K).carrier => γ.1).comp
      (continuous_snd.comp
        (continuous_subtype_val : Continuous fun z : (HomotopyFiber φ).carrier => z.1))
  { toFun := fun t => (G' (sqR (τy.1, t), τy.2)).1.2.1 (sqS (τy.1, t))
    continuous_toFun :=
      continuous_eval.comp
        ((hContPath.comp (G'.continuous.comp
          ((continuous_sqR.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))).prodMk
          (continuous_sqS.comp (continuous_const.prodMk continuous_id)))
    source' := by
      rw [sqR_zero, sqS_zero]
      rcases cornerPath_zero_or_zero τy.1 with hr0 | hs0
      · rw [hr0, G'.apply_zero τy.2]; rfl
      · rw [hs0, (G' (cornerPathR τy.1, τy.2)).1.2.2]
    target' := by
      rw [sqR_one, sqS_one, G'.apply_one τy.2]
      exact (asPath (v τy.2)).target }

private lemma continuous_squarePathAt {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (v : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (G' : (GenLoop.const :
        GenLoop (Fin k) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt).1.HomotopyRel
      ((fiberIncl φ).genLoopMap k v).1 (Cube.boundary (Fin k))) :
    Continuous (squarePathAt φ k v G') := by
  have hContPath : Continuous fun z : (HomotopyFiber φ).carrier => z.1.2.1 :=
    (continuous_subtype_val : Continuous fun γ : (PathSpace K).carrier => γ.1).comp
      (continuous_snd.comp
        (continuous_subtype_val : Continuous fun z : (HomotopyFiber φ).carrier => z.1))
  exact Path.continuous_uncurry_iff.1 <|
    continuous_eval.comp
      ((hContPath.comp (G'.continuous.comp
        ((continuous_sqR.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
          (continuous_snd.comp continuous_fst)))).prodMk
        (continuous_sqS.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private lemma exact_at_Omega_forward {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (v : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (G' : (GenLoop.const :
        GenLoop (Fin k) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt).1.HomotopyRel
      ((fiberIncl φ).genLoopMap k v).1 (Cube.boundary (Fin k))) :
    ∃ u : GenLoop (Fin (k + 1)) X.carrier X.pt,
      GenLoop.Homotopic (loopShiftGen K k (φ.genLoopMap (k + 1) u)) v := by
  refine ⟨extractLoop φ k v G', ⟨{
    toFun := squarePathAt φ k v G'
    continuous_toFun := continuous_squarePathAt φ k v G'
    map_zero_left := fun y => by
      apply Path.ext
      funext t
      change (G' (sqR (0, t), y)).1.2.1 (sqS (0, t)) =
        φ.toFun (G' (Fin.cons (α := fun _ => I) t y 0, Fin.tail (Fin.cons (α := fun _ => I) t y))).1.1
      rw [sqR_left, sqS_left, Fin.cons_zero, Fin.tail_cons, (G' (t, y)).2]
    map_one_left := fun y => by
      apply Path.ext
      funext t
      change (G' (sqR (1, t), y)).1.2.1 (sqS (1, t)) = asPath (v y) t
      rw [sqR_right, sqS_right, G'.apply_one y]
      rfl
    prop' := fun τ y hy => by
      apply Path.ext
      funext t
      change (G' (sqR (τ, t), y)).1.2.1 (sqS (τ, t)) =
        φ.toFun (G' (Fin.cons (α := fun _ => I) t y 0, Fin.tail (Fin.cons (α := fun _ => I) t y))).1.1
      have h1 : G' (sqR (τ, t), y) = (HomotopyFiber φ).pt := G'.prop' (sqR (τ, t)) y hy
      have h2 : G' (t, y) = (HomotopyFiber φ).pt := G'.prop' t y hy
      rw [h1, Fin.cons_zero, Fin.tail_cons, h2]
      exact φ.map_pt.symm
  }⟩⟩

private lemma exact_at_Omega {X K : PointedSpace} (φ : PointedMap X K) (k : ℕ)
    (w : π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    (fiberIncl φ).piMap k w = ⟦GenLoop.const⟧ ↔
      w ∈ Set.range (connectingMap φ k) := by
  constructor
  · refine Quotient.inductionOn w fun v hv => ?_
    have hHom : GenLoop.Homotopic ((fiberIncl φ).genLoopMap k v) GenLoop.const :=
      Quotient.exact hv
    rcases hHom with ⟨G⟩
    obtain ⟨u, hu⟩ := exact_at_Omega_forward φ k v G.symm
    exact ⟨⟦u⟧, Quotient.sound hu⟩
  · rintro ⟨a, rfl⟩
    refine Quotient.inductionOn a fun u => ?_
    change ⟦(fiberIncl φ).genLoopMap k (loopShiftGen K k (φ.genLoopMap (k + 1) u))⟧ =
      ⟦GenLoop.const⟧
    apply Quotient.sound
    have hMulI : Continuous fun rs : I × I => clampI ((rs.1 : ℝ) * (rs.2 : ℝ)) :=
      continuous_clampI.comp
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
    have hPathCont : Continuous fun q : (I × (Fin k → I)) × I =>
        φ.toFun (u (Fin.cons (clampI ((q.1.1 : ℝ) * (q.2 : ℝ))) q.1.2)) :=
      φ.toFun.continuous.comp <|
        u.1.continuous.comp <|
          continuous_pi fun i =>
            Fin.cases
              (hMulI.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
              (fun j => (continuous_apply j).comp (continuous_snd.comp continuous_fst)) i
    have hStart : ∀ q : I × (Fin k → I),
        φ.toFun (u (Fin.cons (clampI ((q.1 : ℝ) * ((0 : I) : ℝ))) q.2)) = K.pt := fun q => by
      have h0 : clampI ((q.1 : ℝ) * ((0 : I) : ℝ)) = 0 := by simpa using clampI_zero
      rw [h0, GenLoop.boundary u (Fin.cons 0 q.2) ⟨0, Or.inl rfl⟩, φ.map_pt]
    have hEnd : ∀ q : I × (Fin k → I),
        φ.toFun (u (Fin.cons (clampI ((q.1 : ℝ) * ((1 : I) : ℝ))) q.2)) =
          φ.toFun (u (Fin.cons q.1 q.2)) := fun q => by
      have hq : clampI ((q.1 : ℝ) * ((1 : I) : ℝ)) = q.1 := by
        ext; simp only [Set.Icc.coe_one, mul_one]; exact clampI_of_mem q.1.2.1 q.1.2.2
      rw [hq]
    let H0 : (GenLoop.const : GenLoop (Fin k) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt).1.HomotopyRel
        ((fiberIncl φ).genLoopMap k (loopShiftGen K k (φ.genLoopMap (k + 1) u))).1
        (Cube.boundary (Fin k)) :=
      { toFun := fun q =>
          ⟨(u (Fin.cons q.1 q.2),
            ⟨⟨fun s => φ.toFun (u (Fin.cons (clampI ((q.1 : ℝ) * (s : ℝ))) q.2)),
                hPathCont.comp (continuous_const.prodMk continuous_id)⟩,
              hStart q⟩),
            hEnd q⟩
        continuous_toFun :=
          Continuous.subtype_mk
            ((u.1.continuous.comp
              (continuous_pi fun i =>
                Fin.cases continuous_fst
                  (fun j => (continuous_apply j).comp continuous_snd) i)).prodMk
              (Continuous.subtype_mk
                (ContinuousMap.continuous_of_continuous_uncurry _ hPathCont) hStart))
            hEnd
        map_zero_left := fun y => by
          refine Subtype.ext (Prod.ext (GenLoop.boundary u (Fin.cons 0 y) ⟨0, Or.inl rfl⟩) (Subtype.ext ?_))
          ext s
          change φ.toFun (u (Fin.cons (clampI (((0 : I) : ℝ) * (s : ℝ))) y)) = K.pt
          have h0 : clampI (((0 : I) : ℝ) * (s : ℝ)) = 0 := by simpa using clampI_zero
          rw [h0, GenLoop.boundary u (Fin.cons 0 y) ⟨0, Or.inl rfl⟩, φ.map_pt]
        map_one_left := fun y => by
          refine Subtype.ext (Prod.ext (GenLoop.boundary u (Fin.cons 1 y) ⟨0, Or.inr rfl⟩) (Subtype.ext ?_))
          ext s
          change φ.toFun (u (Fin.cons (clampI (((1 : I) : ℝ) * (s : ℝ))) y)) =
            φ.toFun (u (Fin.cons s y))
          have hs : clampI (((1 : I) : ℝ) * (s : ℝ)) = s := by
            ext; simp only [Set.Icc.coe_one, one_mul]; exact clampI_of_mem s.2.1 s.2.2
          rw [hs]
        prop' := fun r y hy => by
          rcases hy with ⟨j, hj⟩
          refine Subtype.ext (Prod.ext (GenLoop.boundary u (Fin.cons r y) ⟨j.succ, hj⟩) (Subtype.ext ?_))
          ext s
          change φ.toFun (u (Fin.cons (clampI ((r : ℝ) * (s : ℝ))) y)) = K.pt
          rw [GenLoop.boundary u (Fin.cons (clampI ((r : ℝ) * (s : ℝ))) y) ⟨j.succ, hj⟩, φ.map_pt] }
    exact ⟨H0.symm⟩

/-! ### Part 2: Path-connectivity of `E_φ` and Serre's killing-`π_n` theorem (Question 1) -/

private lemma pi0_fiber_subsingleton {X K : PointedSpace} (φ : PointedMap X K)
    (hX0 : Subsingleton (π_ 0 X.carrier X.pt))
    (hK1 : Subsingleton (π_ 1 K.carrier K.pt)) :
    Subsingleton (π_ 0 (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) := by
  have hZero : ∀ a : π_ 0 (HomotopyFiber φ).carrier (HomotopyFiber φ).pt, a = ⟦GenLoop.const⟧ := by
    intro a
    refine Quotient.inductionOn a fun p => ?_
    let z0 : (HomotopyFiber φ).carrier := p (fun i => Fin.elim0 i)
    -- Step 1: path α : Path X.pt z0.1.1 from hX0
    let uX : GenLoop (Fin 0) X.carrier X.pt :=
      ⟨ContinuousMap.const _ z0.1.1, fun _ ⟨i, _⟩ => Fin.elim0 i⟩
    have hXhom : GenLoop.Homotopic GenLoop.const uX :=
      Quotient.exact (@Subsingleton.elim (π_ 0 X.carrier X.pt) hX0 ⟦GenLoop.const⟧ ⟦uX⟧)
    rcases hXhom with ⟨HX⟩
    let α : Path X.pt z0.1.1 :=
      { toFun := fun t => HX (t, fun i => Fin.elim0 i)
        continuous_toFun := HX.continuous.comp (continuous_id.prodMk continuous_const)
        source' := HX.apply_zero _
        target' := HX.apply_one _ }
    -- Step 2: paths γ and φ ∘ α from K.pt to φ z0.1.1
    let γ : Path K.pt (φ.toFun z0.1.1) :=
      { toFun := fun s => z0.1.2.1 s
        continuous_toFun := z0.1.2.1.continuous
        source' := z0.1.2.2
        target' := z0.2 }
    let φα : Path K.pt (φ.toFun z0.1.1) :=
      { toFun := fun s => φ.toFun (α s)
        continuous_toFun := φ.toFun.continuous.comp α.continuous
        source' := by rw [α.source, φ.map_pt]
        target' := by rw [α.target] }
    -- Step 3: loop γ.trans φα.symm is null-homotopic since π_1(K) = 0
    let ω : Path K.pt K.pt := γ.trans φα.symm
    have hω_null : Path.Homotopic ω (Path.refl K.pt) := by
      have hFG : Subsingleton (FundamentalGroup K.carrier K.pt) :=
        Equiv.subsingleton.symm HomotopyGroup.pi1EquivFundamentalGroup
      exact Quotient.exact (@Subsingleton.elim (FundamentalGroup K.carrier K.pt) hFG
        ⟦ω⟧ ⟦Path.refl K.pt⟧)
    have hγ_φα : Path.Homotopic γ φα := by
      have h1 : (⟦γ⟧ : Path.Homotopic.Quotient K.pt (φ.toFun z0.1.1)) =
          ⟦(γ.trans φα.symm).trans φα⟧ := by
        have hstep : (⟦(γ.trans φα.symm).trans φα⟧ : Path.Homotopic.Quotient _ _) =
            ⟦γ.trans (φα.symm.trans φα)⟧ :=
          Quotient.sound (Path.Homotopic.trans_assoc γ φα.symm φα)
        rw [hstep]
        have hstep2 : (⟦γ.trans (φα.symm.trans φα)⟧ : Path.Homotopic.Quotient _ _) =
            ⟦γ.trans (Path.refl _)⟧ :=
          Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.refl γ) (Path.Homotopic.symm_trans φα))
        rw [hstep2]
        exact (Quotient.sound (Path.Homotopic.trans_refl γ)).symm
      have h2 : (⟦(γ.trans φα.symm).trans φα⟧ : Path.Homotopic.Quotient _ _) =
          ⟦(Path.refl K.pt).trans φα⟧ :=
        Quotient.sound (Path.Homotopic.hcomp hω_null (Path.Homotopic.refl φα))
      have h3 : (⟦(Path.refl K.pt).trans φα⟧ : Path.Homotopic.Quotient _ _) = ⟦φα⟧ :=
        Quotient.sound (Path.Homotopic.refl_trans φα)
      exact Quotient.exact (h1.trans (h2.trans h3))
    rcases hγ_φα with ⟨Hγ⟩
    -- Step 4: Path 1 in E_φ from z0 = (x, γ) to (x, φα)
    have hHγStart : ∀ t : I, Hγ (t, 0) = K.pt := fun t =>
      (Hγ.prop' t 0 (Or.inl rfl)).trans γ.source
    have hHγEnd : ∀ t : I, Hγ (t, 1) = φ.toFun z0.1.1 := fun t =>
      (Hγ.prop' t 1 (Or.inr rfl)).trans γ.target
    have hHγCont : Continuous fun t : I =>
        (⟨fun s => Hγ (t, s), Hγ.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
          C(I, K.carrier)) :=
      ContinuousMap.continuous_of_continuous_uncurry _ Hγ.continuous
    let path1 : Path z0 ⟨(z0.1.1, ⟨φα.toContinuousMap, φα.source⟩), φα.target⟩ :=
      { toFun := fun t =>
          ⟨(z0.1.1, ⟨⟨fun s => Hγ (t, s), Hγ.continuous.comp (continuous_const.prodMk continuous_id)⟩,
              hHγStart t⟩),
            hHγEnd t⟩
        continuous_toFun :=
          Continuous.subtype_mk
            (continuous_const.prodMk (Continuous.subtype_mk hHγCont hHγStart))
            hHγEnd
        source' := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          ext s
          exact Hγ.apply_zero s
        target' := by
          refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
          ext s
          exact Hγ.apply_one s }
    -- Step 5: Path 2 in E_φ from (x, φα) to (X.pt, const K.pt)
    have hCont2 : Continuous fun ts : I × I =>
        φ.toFun (α (clampI ((unitInterval.symm ts.1 : ℝ) * (ts.2 : ℝ)))) :=
      φ.toFun.continuous.comp <| α.continuous.comp <| continuous_clampI.comp <|
        ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))
    have hStart2 : ∀ t : I,
        φ.toFun (α (clampI ((unitInterval.symm t : ℝ) * ((0 : I) : ℝ)))) = K.pt := fun t => by
      have h0 : clampI ((unitInterval.symm t : ℝ) * ((0 : I) : ℝ)) = 0 := by
        simpa using clampI_zero
      rw [h0, α.source, φ.map_pt]
    have hEnd2 : ∀ t : I,
        φ.toFun (α (clampI ((unitInterval.symm t : ℝ) * ((1 : I) : ℝ)))) =
          φ.toFun (α (unitInterval.symm t)) := fun t => by
      have h1 : clampI ((unitInterval.symm t : ℝ) * ((1 : I) : ℝ)) = unitInterval.symm t := by
        ext
        simp only [Set.Icc.coe_one, mul_one]
        exact clampI_of_mem (unitInterval.symm t).2.1 (unitInterval.symm t).2.2
      rw [h1]
    let path2 : Path ⟨(z0.1.1, ⟨φα.toContinuousMap, φα.source⟩), φα.target⟩ (HomotopyFiber φ).pt :=
      { toFun := fun t =>
          ⟨(α (unitInterval.symm t),
            ⟨⟨fun s => φ.toFun (α (clampI ((unitInterval.symm t : ℝ) * (s : ℝ)))),
                hCont2.comp (continuous_const.prodMk continuous_id)⟩,
              hStart2 t⟩),
            hEnd2 t⟩
        continuous_toFun :=
          Continuous.subtype_mk
            ((α.continuous.comp unitInterval.continuous_symm).prodMk
              (Continuous.subtype_mk
                (ContinuousMap.continuous_of_continuous_uncurry _ hCont2) hStart2))
            hEnd2
        source' := by
          refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
          · change α (unitInterval.symm 0) = z0.1.1
            rw [unitInterval.symm_zero, α.target]
          · ext s
            change φ.toFun (α (clampI ((unitInterval.symm 0 : ℝ) * (s : ℝ)))) = φ.toFun (α s)
            have h1 : clampI ((unitInterval.symm 0 : ℝ) * (s : ℝ)) = s := by
              ext; rw [unitInterval.symm_zero, Set.Icc.coe_one, one_mul, clampI_of_mem s.2.1 s.2.2]
            rw [h1]
        target' := by
          refine Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))
          · change α (unitInterval.symm 1) = X.pt
            rw [unitInterval.symm_one, α.source]
          · ext s
            change φ.toFun (α (clampI ((unitInterval.symm 1 : ℝ) * (s : ℝ)))) = K.pt
            have h0 : clampI ((unitInterval.symm 1 : ℝ) * (s : ℝ)) = 0 := by
              ext; rw [unitInterval.symm_one, Set.Icc.coe_zero, zero_mul, clampI_of_mem le_rfl zero_le_one]
            rw [h0, α.source, φ.map_pt] }
    let fullPath : Path z0 (HomotopyFiber φ).pt := path1.trans path2
    apply Quotient.sound
    refine ⟨{
      toFun := fun ty => fullPath ty.1
      continuous_toFun := fullPath.continuous.comp continuous_fst
      map_zero_left := fun y => by
        change fullPath 0 = p y
        rw [fullPath.source]
        exact congrArg p (Subsingleton.elim _ _)
      map_one_left := fun _ => fullPath.target
      prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i
    }⟩
  exact ⟨fun a b => (hZero a).trans (hZero b).symm⟩

private lemma serre_killing_step {n : ℕ} (hn : 2 ≤ n)
    {X K : PointedSpace} (φ : PointedMap X K)
    (hX : IsConnectedUpTo X (n - 1))
    (hK : IsEilenbergMacLane K n)
    (hConn : Function.Bijective (connectingMap φ (n - 1))) :
    IsConnectedUpTo (HomotopyFiber φ) n ∧
    (∀ k, n < k → Function.Bijective ((fiberProj φ).piMap k)) ∧
    IsEilenbergMacLane (LoopSpacePt K) (n - 1) := by
  have hLoopEM : IsEilenbergMacLane (LoopSpacePt K) (n - 1) := by
    intro k hk
    have hk1 : k + 1 ≠ n := by omega
    have hSubK : Subsingleton (π_ (k + 1) K.carrier K.pt) := hK (k + 1) hk1
    exact Equiv.subsingleton.symm (Equiv.ofBijective (loopShift K k) (loopShift_bijective K k))
  have hConnE : IsConnectedUpTo (HomotopyFiber φ) n := by
    intro k hk
    cases k with
    | zero =>
      exact pi0_fiber_subsingleton φ (hX 0 (Nat.zero_le _)) (hK 1 (by omega))
    | succ m =>
      have hTriv : ∀ e : π_ (m + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt, e = 1 := by
        intro e
        by_cases hmn : m + 1 < n
        · -- Case 1 ≤ m + 1 < n
          have hSubX : Subsingleton (π_ (m + 1) X.carrier X.pt) := hX (m + 1) (by omega)
          have hp1 : (fiberProj φ).piMap (m + 1) e = 1 := Subsingleton.elim _ _
          obtain ⟨w, rfl⟩ := (exact_at_E φ m e).1 hp1
          by_cases hm : m + 1 = n - 1
          · -- Subcase m + 1 = n - 1: connectingMap φ (m + 1) is surjective
            have hConnM : Function.Bijective (connectingMap φ (m + 1)) := by
              rw [hm]; exact hConn
            obtain ⟨a, rfl⟩ := hConnM.2 w
            have h0 := (exact_at_Omega φ (m + 1) (connectingMap φ (m + 1) a)).2 ⟨a, rfl⟩
            rwa [HomotopyGroup.one_def]
          · -- Subcase m + 1 < n - 1: π_{m+1}(Ω K) = 0
            have hSubW : Subsingleton (π_ (m + 1) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
              hLoopEM (m + 1) (by omega)
            rw [Subsingleton.elim w 1, piMap_one]
        · -- Case m + 1 = n
          have hmEq : m = n - 1 := by omega
          have hConnM : Function.Bijective (connectingMap φ m) := by
            rw [hmEq]; exact hConn
          have hRange : (fiberProj φ).piMap (m + 1) e ∈ Set.range ((fiberProj φ).piMap (m + 1)) :=
            ⟨e, rfl⟩
          have hcm : connectingMap φ m ((fiberProj φ).piMap (m + 1) e) = ⟦GenLoop.const⟧ :=
            (exact_at_X φ m _).1 hRange
          have hcm1 : connectingMap φ m 1 = ⟦GenLoop.const⟧ := by
            dsimp only [connectingMap]
            rw [piMap_one, HomotopyGroup.one_def, loopShift_const]
          have hp1 : (fiberProj φ).piMap (m + 1) e = 1 :=
            hConnM.1 (hcm.trans hcm1.symm)
          obtain ⟨w, rfl⟩ := (exact_at_E φ m e).1 hp1
          have hSubW : Subsingleton (π_ (m + 1) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
            hLoopEM (m + 1) (by omega)
          rw [Subsingleton.elim w 1, piMap_one]
      exact ⟨fun a b => (hTriv a).trans (hTriv b).symm⟩
  have hProjBij : ∀ k, n < k → Function.Bijective ((fiberProj φ).piMap k) := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      have hm_gt : m ≠ n - 1 := by omega
      have hm1_gt : m + 1 ≠ n - 1 := by omega
      have hSubW0 : Subsingleton (π_ m (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
        hLoopEM m hm_gt
      have hSubW1 : Subsingleton (π_ (m + 1) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
        hLoopEM (m + 1) hm1_gt
      constructor
      · intro e₁ e₂ hEq
        have hInv : (fiberProj φ).piMap (m + 1) (e₁ * e₂⁻¹) = 1 := by
          have hMul := piMap_mul (fiberProj φ) m (e₁ * e₂⁻¹) e₂
          rw [inv_mul_cancel_right, hEq] at hMul
          have hOne : (fiberProj φ).piMap (m + 1) (e₁ * e₂⁻¹) *
              (fiberProj φ).piMap (m + 1) e₂ = 1 * (fiberProj φ).piMap (m + 1) e₂ := by
            rw [one_mul, ← hMul]
          exact mul_right_cancel hOne
        obtain ⟨w, hw⟩ := (exact_at_E φ m (e₁ * e₂⁻¹)).1 hInv
        have hw1 : w = 1 := Subsingleton.elim w 1
        rw [hw1, piMap_one] at hw
        exact eq_of_mul_inv_eq_one hw.symm
      · intro a
        have h0 : connectingMap φ m a = ⟦GenLoop.const⟧ := Subsingleton.elim _ _
        exact (exact_at_X φ m a).2 h0
  exact ⟨hConnE, hProjBij, hLoopEM⟩

/-! ### Part 3: Functoriality and 5-step Hurewicz diagram (Question 2) -/

private lemma fiberProj_comp_fiberLift {X Y K_X K_Y : PointedSpace}
    (φ_X : PointedMap X K_X) (φ_Y : PointedMap Y K_Y)
    (f : PointedMap X Y) (g : PointedMap K_X K_Y)
    (H : (φ_Y.comp f).toFun.HomotopyRel (g.comp φ_X).toFun {X.pt}) :
    (fiberProj φ_Y).comp (fiberLift φ_X φ_Y f g H) = f.comp (fiberProj φ_X) := by
  dsimp [PointedMap.comp, fiberProj, fiberLift]
  congr 1

end OMA.P_mo_435823

/-- Verified solution to `OMA.S_mo_435823.main` (`mo-435823`). -/
theorem OMA.solution : type_of% @OMA.S_mo_435823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f k
    exact ⟨OMA.P_mo_435823.piMap_one f k, OMA.P_mo_435823.piMap_mul f k⟩
  · intro K k
    exact ⟨OMA.P_mo_435823.loopShift_bijective K k,
      ⟨OMA.P_mo_435823.loopShift_one K k, OMA.P_mo_435823.loopShift_mul K k⟩⟩
  · intro X K φ k
    exact ⟨OMA.P_mo_435823.exact_at_X φ k,
      OMA.P_mo_435823.exact_at_E φ k,
      OMA.P_mo_435823.exact_at_Omega φ k⟩
  · intro n hn X K φ hX hK hConn
    exact OMA.P_mo_435823.serre_killing_step hn φ hX hK hConn
  · intro n hn X Y K_X K_Y φ_X φ_Y f g H hX hKX hCX hY hKY hCY
    dsimp only
    have hComm : (fiberProj φ_Y).comp (fiberLift φ_X φ_Y f g H) = f.comp (fiberProj φ_X) :=
      OMA.P_mo_435823.fiberProj_comp_fiberLift φ_X φ_Y f g H
    refine ⟨hComm, fun HD => ?_⟩
    obtain ⟨hEX_conn, hProjX_bij, _⟩ := OMA.P_mo_435823.serre_killing_step hn φ_X hX hKX hCX
    obtain ⟨hEY_conn, hProjY_bij, _⟩ := OMA.P_mo_435823.serre_killing_step hn φ_Y hY hKY hCY
    let b_X := Equiv.ofBijective ((fiberProj φ_X).piMap (n + 1)) (hProjX_bij (n + 1) (Nat.lt_succ_self n))
    let b_Y := Equiv.ofBijective ((fiberProj φ_Y).piMap (n + 1)) (hProjY_bij (n + 1) (Nat.lt_succ_self n))
    let h_X := Equiv.ofBijective (HD.hurewicz (HomotopyFiber φ_X)) (HD.hurewicz_bijective _ hEX_conn)
    let h_Y := Equiv.ofBijective (HD.hurewicz (HomotopyFiber φ_Y)) (HD.hurewicz_bijective _ hEY_conn)
    refine ⟨b_X, b_Y, h_X, h_Y, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun a => ?_⟩
    have hNat : HD.HMap (fiberLift φ_X φ_Y f g H) (h_X (b_X.symm a)) =
        h_Y ((fiberLift φ_X φ_Y f g H).piMap (n + 1) (b_X.symm a)) :=
      HD.hurewicz_natural (fiberLift φ_X φ_Y f g H) (b_X.symm a)
    rw [hNat, h_Y.symm_apply_apply]
    change (fiberProj φ_Y).piMap (n + 1) ((fiberLift φ_X φ_Y f g H).piMap (n + 1) (b_X.symm a)) =
      f.piMap (n + 1) a
    rw [← OMA.P_mo_435823.piMap_comp, hComm, OMA.P_mo_435823.piMap_comp]
    have hbX : (fiberProj φ_X).piMap (n + 1) (b_X.symm a) = a := b_X.apply_symm_apply a
    rw [hbX]
