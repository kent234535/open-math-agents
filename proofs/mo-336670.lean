import OMAStatements.S_mo_336670

/-!
# Proof of MathOverflow 336670: Homotopy Equivalence of K-Theory and G-Theory

We prove all four parts of `OMA.S_mo_336670.main` constructively (using only `[propext, Quot.sound]`):
1. Rigidity of `QMor E E.zero E.zero` from `E.ses_zero_zero`.
2. Resolution Euler class compatibility with `K0.map ι` and rank preservation under
   `K0.evalInvariant (pullInvariant ι rk)` by induction on `FiniteResolution ι X`.
3. Obstruction to `K₀`-compatible `Q`-maps sending `T` to `V.zero` via subsingleton collapse of
   `QMor V V.zero V.zero`.
4. Explicit concrete separation model `Vect(ℙ¹) ↪ Coh(ℙ¹)` with skyscraper sheaf `k_p = (0, 1)`
   having rank `0`, finite `Vect(ℙ¹)`-resolution `0 → O(-1) → O(0) → k_p → 0`, `K₀`-rank `0`,
   yet degree `1 ≠ 0` in `K₀(Vect(ℙ¹))`.
-/

open OMA.S_mo_336670

namespace OMA.P_mo_336670

/-! ## 1. Rigidity of Q(E)(0, 0) -/

private theorem qMor_zero_zero_unique (E : ExactCat) (f g : QMor E E.zero E.zero) : f = g := by
  rcases f with ⟨mf, kf, cf, ef, monof⟩
  rcases g with ⟨mg, kg, cg, eg, monog⟩
  rcases E.ses_zero_zero mf cf monof with ⟨rfl, rfl⟩
  rcases E.ses_zero_zero mg cg monog with ⟨rfl, rfl⟩
  rcases E.ses_zero_zero kf E.zero ef with ⟨rfl, _⟩
  rcases E.ses_zero_zero kg E.zero eg with ⟨rfl, _⟩
  rfl

private theorem qMor_eq_of_eq_zero {E : ExactCat} {A B : E.Obj}
    (hA : A = E.zero) (hB : B = E.zero) (f g : QMor E A B) : f = g := by
  subst hA
  subst hB
  exact qMor_zero_zero_unique E f g

/-! ## 2. Grothendieck Group Lemmas and Resolution Rank Preservation -/

private theorem k0_map_sub {V M : ExactCat} (ι : ExactFunctor V M) (x y : K0 V) :
    K0.map ι (K0.sub x y) = K0.sub (K0.map ι x) (K0.map ι y) := by
  have hNeg : ∀ l : SignedSum V,
      (signedNeg l).map (fun p => (ι.obj p.1, p.2)) =
      signedNeg (l.map (fun p => (ι.obj p.1, p.2))) := by
    intro l
    induction l with
    | nil => rfl
    | cons p xs ih =>
        change (ι.obj p.1, !p.2) :: (signedNeg xs).map (fun q => (ι.obj q.1, q.2)) =
          (ι.obj p.1, !p.2) :: signedNeg (xs.map (fun q => (ι.obj q.1, q.2)))
        rw [ih]
  induction x using Quot.ind with
  | _ a =>
      induction y using Quot.ind with
      | _ b =>
          change Quot.mk (K0Rel M) ((a ++ signedNeg b).map (fun p => (ι.obj p.1, p.2))) =
            Quot.mk (K0Rel M)
              (a.map (fun p => (ι.obj p.1, p.2)) ++
                signedNeg (b.map (fun p => (ι.obj p.1, p.2))))
          rw [List.map_append, hNeg]

private theorem k0_sub_ses {E : ExactCat} {A B C : E.Obj} (hses : E.SES A B C) :
    K0.sub (K0.of B) (K0.of A) = K0.of C := by
  have s1 : K0Rel E [(B, true), (A, false)] [(A, true), (C, true), (A, false)] :=
    K0Rel.app_right [(A, false)] (K0Rel.ses_rel hses)
  have s2 : K0Rel E [(A, true), (C, true), (A, false)] [(A, true), (A, false), (C, true)] :=
    K0Rel.app_left [(A, true)] (K0Rel.swap (C, true) (A, false))
  have s3 : K0Rel E [(A, true), (A, false), (C, true)] [(C, true)] :=
    K0Rel.app_right [(C, true)] (K0Rel.cancel A)
  exact Quot.sound (K0Rel.trans s1 (K0Rel.trans s2 s3))

private theorem k0_eval_sub {E : ExactCat} (φ : AdditiveInvariant E) (x y : K0 E) :
    K0.evalInvariant φ (K0.sub x y) = K0.evalInvariant φ x - K0.evalInvariant φ y := by
  have hAppend : ∀ (l₁ l₂ : SignedSum E),
      evalSignedSum φ (l₁ ++ l₂) = evalSignedSum φ l₁ + evalSignedSum φ l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil =>
        change evalSignedSum φ l₂ = 0 + evalSignedSum φ l₂
        omega
    | cons p xs ih =>
        rcases p with ⟨X, b⟩
        cases b with
        | true =>
            change φ.val X + evalSignedSum φ (xs ++ l₂) =
              (φ.val X + evalSignedSum φ xs) + evalSignedSum φ l₂
            omega
        | false =>
            change -φ.val X + evalSignedSum φ (xs ++ l₂) =
              (-φ.val X + evalSignedSum φ xs) + evalSignedSum φ l₂
            omega
  have hNeg : ∀ l : SignedSum E, evalSignedSum φ (signedNeg l) = -evalSignedSum φ l := by
    intro l
    induction l with
    | nil => rfl
    | cons p xs ih =>
        rcases p with ⟨X, b⟩
        cases b with
        | true =>
            change -φ.val X + evalSignedSum φ (signedNeg xs) =
              -(φ.val X + evalSignedSum φ xs)
            omega
        | false =>
            change φ.val X + evalSignedSum φ (signedNeg xs) =
              -(-φ.val X + evalSignedSum φ xs)
            omega
  induction x using Quot.ind with
  | _ a =>
      induction y using Quot.ind with
      | _ b =>
          change evalSignedSum φ (a ++ signedNeg b) =
            evalSignedSum φ a - evalSignedSum φ b
          rw [hAppend, hNeg]
          omega

private theorem resolution_map_and_rank (V M : ExactCat) (ι : ExactFunctor V M)
    (rk : AdditiveInvariant M) (X : M.Obj) (res : FiniteResolution ι X) :
    K0.map ι (resolutionEuler res) = K0.of X ∧
    K0.evalInvariant (pullInvariant ι rk) (resolutionEuler res) = rk.val X := by
  induction res with
  | base P =>
      refine ⟨rfl, ?_⟩
      change rk.val (ι.obj P) + 0 = rk.val (ι.obj P)
      omega
  | step P₀ hP hses resK ih =>
      rcases ih with ⟨ihMap, ihRk⟩
      subst hP
      constructor
      · change K0.map ι (K0.sub (K0.of P₀) (resolutionEuler resK)) = K0.of _
        rw [k0_map_sub, ihMap]
        exact k0_sub_ses hses
      · change K0.evalInvariant (pullInvariant ι rk)
            (K0.sub (K0.of P₀) (resolutionEuler resK)) = rk.val _
        rw [k0_eval_sub, ihRk]
        have hP0 : K0.evalInvariant (pullInvariant ι rk) (K0.of P₀) = rk.val (ι.obj P₀) := by
          change rk.val (ι.obj P₀) + 0 = rk.val (ι.obj P₀)
          omega
        have hSes := rk.val_ses hses
        omega

/-! ## 3. Obstruction to K₀-Compatible Q-Retractions Sending T to 0 -/

private theorem qMap_zero_forces_invK0_zero (M V : ExactCat) (r : QMap M V)
    (invK0 : M.Obj → K0 V) (T : M.Obj)
    (hcomp : IsK0Compatible r invK0) (hT : r.obj T = V.zero) :
    invK0 T = K0.zero V := by
  have hEq : r.map (qEpiZero M T) = r.map (qMonoZero M T) :=
    qMor_eq_of_eq_zero r.map_zero hT _ _
  have h := hcomp T
  rw [hEq] at h
  rw [← h]
  exact Quot.sound (K0Rel.cancel (r.map (qMonoZero M T)).ker)

/-! ## 4. Concrete Separation Model: Vect(ℙ¹) ↪ Coh(ℙ¹) -/

/-- Grothendieck-invariant data `(rank, degree)` of a vector bundle on `ℙ¹` (`rank = 0 → deg = 0`). -/
private structure VectP1Obj where
  rk : Nat
  deg : Int
  zero_deg : rk = 0 → deg = 0

/-- Grothendieck-invariant data `(rank, degree)` of a coherent sheaf on `ℙ¹`
(`rank = 0 → deg ≥ 0`, allowing torsion sheaves of strictly positive length). -/
private structure CohP1Obj where
  rk : Nat
  deg : Int
  zero_deg_nonneg : rk = 0 → 0 ≤ deg

private def VectP1 : ExactCat where
  Obj := VectP1Obj
  zero := ⟨0, 0, fun _ => rfl⟩
  SES A B C := A.rk + C.rk = B.rk ∧ A.deg + C.deg = B.deg
  ses_zero_left X := ⟨by dsimp only; omega, by dsimp only; omega⟩
  ses_zero_right X := ⟨by dsimp only; omega, by dsimp only; omega⟩
  ses_zero_zero A C h := by
    rcases A with ⟨rA, dA, hzA⟩
    rcases C with ⟨rC, dC, hzC⟩
    rcases h with ⟨hr, _⟩
    dsimp only at hr
    have hrA : rA = 0 := by omega
    have hrC : rC = 0 := by omega
    have hdA : dA = 0 := hzA hrA
    have hdC : dC = 0 := hzC hrC
    constructor <;> simp only [VectP1Obj.mk.injEq] <;> exact ⟨by assumption, by assumption⟩

private def CohP1 : ExactCat where
  Obj := CohP1Obj
  zero := ⟨0, 0, fun _ => Int.le_refl 0⟩
  SES A B C := A.rk + C.rk = B.rk ∧ A.deg + C.deg = B.deg
  ses_zero_left X := ⟨by dsimp only; omega, by dsimp only; omega⟩
  ses_zero_right X := ⟨by dsimp only; omega, by dsimp only; omega⟩
  ses_zero_zero A C h := by
    rcases A with ⟨rA, dA, hzA⟩
    rcases C with ⟨rC, dC, hzC⟩
    rcases h with ⟨hr, hd⟩
    dsimp only at hr hd
    have hrA : rA = 0 := by omega
    have hrC : rC = 0 := by omega
    have hdA0 : 0 ≤ dA := hzA hrA
    have hdC0 : 0 ≤ dC := hzC hrC
    have hdA : dA = 0 := by omega
    have hdC : dC = 0 := by omega
    constructor <;> simp only [CohP1Obj.mk.injEq] <;> exact ⟨by assumption, by assumption⟩

private def inclP1 : ExactFunctor VectP1 CohP1 where
  obj X := ⟨X.rk, X.deg, fun h => by rw [X.zero_deg h]; exact Int.le_refl 0⟩
  map_zero := rfl
  map_ses h := h

private def rkP1 : AdditiveInvariant CohP1 where
  val X := (X.rk : Int)
  val_zero := rfl
  val_ses h := by
    rcases h with ⟨hr, _⟩
    omega

private def degVectP1 : AdditiveInvariant VectP1 where
  val X := X.deg
  val_zero := rfl
  val_ses h := by
    rcases h with ⟨_, hd⟩
    omega

private def skyP1 : CohP1.Obj := ⟨0, 1, fun _ => by decide⟩

private def lineO0 : VectP1.Obj := ⟨1, 0, fun h => by omega⟩
private def lineOm1 : VectP1.Obj := ⟨1, -1, fun h => by omega⟩

private def resSkyP1 : FiniteResolution inclP1 skyP1 :=
  FiniteResolution.step
    (K := inclP1.obj lineOm1)
    (P := inclP1.obj lineO0)
    lineO0
    rfl
    ⟨by decide, by decide⟩
    (FiniteResolution.base lineOm1)

private theorem all_cohP1_resolved (X : CohP1.Obj) : Nonempty (FiniteResolution inclP1 X) := by
  rcases X with ⟨r, d, h0⟩
  cases r with
  | zero =>
      let K0v : VectP1.Obj := ⟨1, -d, fun h => by omega⟩
      exact ⟨FiniteResolution.step
        (K := inclP1.obj K0v)
        (P := inclP1.obj lineO0)
        lineO0
        rfl
        ⟨rfl, by dsimp only [inclP1, lineO0, K0v]; omega⟩
        (FiniteResolution.base K0v)⟩
  | succ n =>
      let V0 : VectP1.Obj := ⟨n + 1, d, fun h => by omega⟩
      exact ⟨FiniteResolution.base V0⟩

private theorem skyP1_euler_ne_zero : resolutionEuler resSkyP1 ≠ K0.zero VectP1 := by
  intro hEq
  have hDeg := congrArg (K0.evalInvariant degVectP1) hEq
  change K0.evalInvariant degVectP1 (K0.sub (K0.of lineO0) (K0.of lineOm1)) = 0 at hDeg
  rw [k0_eval_sub] at hDeg
  have h0 : K0.evalInvariant degVectP1 (K0.of lineO0) = 0 := by
    change (0 : Int) + 0 = 0
    omega
  have hm1 : K0.evalInvariant degVectP1 (K0.of lineOm1) = -1 := by
    change (-1 : Int) + 0 = -1
    omega
  omega

end OMA.P_mo_336670

theorem OMA.solution : type_of% @OMA.S_mo_336670.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_336670.qMor_zero_zero_unique
  · exact OMA.P_mo_336670.resolution_map_and_rank
  · exact OMA.P_mo_336670.qMap_zero_forces_invK0_zero
  · refine ⟨OMA.P_mo_336670.VectP1, OMA.P_mo_336670.CohP1, OMA.P_mo_336670.inclP1,
      OMA.P_mo_336670.rkP1, OMA.P_mo_336670.skyP1, OMA.P_mo_336670.resSkyP1,
      OMA.P_mo_336670.all_cohP1_resolved, rfl, ?_, OMA.P_mo_336670.skyP1_euler_ne_zero, ?_⟩
    · exact (OMA.P_mo_336670.resolution_map_and_rank
        OMA.P_mo_336670.VectP1 OMA.P_mo_336670.CohP1 OMA.P_mo_336670.inclP1
        OMA.P_mo_336670.rkP1 OMA.P_mo_336670.skyP1 OMA.P_mo_336670.resSkyP1).2
    · intro r invK0 hcomp hinv hzero
      have h0 : invK0 OMA.P_mo_336670.skyP1 = K0.zero OMA.P_mo_336670.VectP1 :=
        OMA.P_mo_336670.qMap_zero_forces_invK0_zero
          OMA.P_mo_336670.CohP1 OMA.P_mo_336670.VectP1 r invK0 OMA.P_mo_336670.skyP1 hcomp hzero
      rw [hinv] at h0
      exact OMA.P_mo_336670.skyP1_euler_ne_zero h0
