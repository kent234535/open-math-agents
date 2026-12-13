import OMAStatements.S_mo_503994

/-!
# Proof of MathOverflow 503994: Quivers with Potential and Opposite-Quiver Representations

Purely constructive proof (`[propext, Quot.sound]` or `[propext]`, zero `Classical.choice`,
zero extra imports) of `OMA.S_mo_503994.main`:
1. Proves path associativity, reversal anti-homomorphism `(q.comp p).rev = p.rev.comp q.rev`,
   involutivity `p.rev.rev = p`, and the coefficient-level anti-isomorphism
   `(RΓ)^op ≅ R(Γ^op)`.
2. Proves the exact splitting identity for `cyclicDerivAux` under path composition and
   deduces that `opPathLin` sends `∂_a W` identically to `∂_{a^op} W^op`.
3. Constructs the canonical inverse bijections between `RightJacMod Q R W S` and
   `JacRep Q.op R (opPotential W) S`.
4. Constructs the right `P(Γ, W)`-module structure on `F(X) = Hom_C(T, X)` via precomposition
   and verifies that its associated quiver representation lives on `Γ^op`.
5. Computes the three cyclic derivatives of `W_3 = γ β α` on `Γ_3` and constructs the
   explicit indecomposable right Jacobian module supported on `{v0, v1}` with `arrMap α = id_R`.
-/

namespace OMA.P_mo_503994

open OMA.S_mo_503994

/-! ## Section 1: Path Identities and Boolean Path Equality -/

private theorem path_comp_nil {Q : Quiver} :
    ∀ {u v : Q.V} (p : Path Q u v), p.comp (Path.nil u) = p
  | _, _, .nil _ => rfl
  | _, _, .cons a q => by
    simp only [Path.comp]
    rw [path_comp_nil q]

private theorem path_comp_assoc {Q : Quiver} :
    ∀ {u v w z : Q.V} (r : Path Q w z) (q : Path Q v w) (p : Path Q u v),
      (r.comp q).comp p = r.comp (q.comp p)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons a r', q, p => by
    simp only [Path.comp]
    rw [path_comp_assoc r' q p]

private theorem path_rev_comp {Q : Quiver} :
    ∀ {u v w : Q.V} (q : Path Q v w) (p : Path Q u v),
      (q.comp p).rev = p.rev.comp q.rev
  | _, _, _, .nil _, p => by
    simp only [Path.comp, Path.rev]
    exact (path_comp_nil p.rev).symm
  | _, _, _, .cons a q', p => by
    simp only [Path.comp, Path.rev]
    rw [path_rev_comp q' p, path_comp_assoc]

/-! ## Section 2: Finite Sums and Path Algebra Anti-Isomorphism -/

private theorem sumR_append {R : Type} [CommRing R] (l₁ l₂ : List R) :
    sumR (l₁ ++ l₂) = sumR l₁ + sumR l₂ := by
  induction l₁ with
  | nil => simp [sumR]
  | cons a t ih =>
    simp only [List.cons_append, sumR, ih, add_assoc]

private theorem sumR_map_zero {α R : Type} [CommRing R] (l : List α) :
    sumR (l.map (fun _ => (0 : R))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [sumR, ih]

private theorem sumR_map_add {α R : Type} [CommRing R] (l : List α) (f g : α → R) :
    sumR (l.map (fun x => f x + g x)) = sumR (l.map f) + sumR (l.map g) := by
  induction l with
  | nil => simp [sumR]
  | cons a t ih =>
    simp only [List.map_cons, sumR, ih]
    rw [add_assoc (f a) (g a) (sumR (t.map f) + sumR (t.map g)),
        ← add_assoc (g a) (sumR (t.map f)) (sumR (t.map g)),
        add_comm (g a) (sumR (t.map f)),
        add_assoc (sumR (t.map f)) (g a) (sumR (t.map g)),
        ← add_assoc (f a) (sumR (t.map f)) (g a + sumR (t.map g))]

private theorem sumR_map_congr {α R : Type} [CommRing R] (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x = g x) : sumR (l.map f) = sumR (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumR]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumR_map_flatMap {α β R : Type} [CommRing R]
    (l : List α) (g : α → List β) (f : β → R) :
    sumR ((l.flatMap g).map f) = sumR (l.map (fun x => sumR ((g x).map f))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, sumR_append, List.map_cons, sumR, ih]

private theorem sumR_map_swap {α β R : Type} [CommRing R]
    (l₁ : List α) (l₂ : List β) (F : α → β → R) :
    sumR (l₁.map (fun x => sumR (l₂.map (fun y => F x y)))) =
      sumR (l₂.map (fun y => sumR (l₁.map (fun x => F x y)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, sumR]
    symm
    exact sumR_map_zero l₂
  | cons a t ih =>
    simp only [List.map_cons, sumR, ih, ← sumR_map_add]

private theorem evalCoeff_append {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (x y : PathLin Q R) (p : AnyPath Q) :
    evalCoeff (x ++ y) p = evalCoeff x p + evalCoeff y p := by
  simp only [evalCoeff, List.map_append, sumR_append]

private theorem evalCoeff_flatMap {α : Type} {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (l : List α) (f : α → PathLin Q R) (p : AnyPath Q) :
    evalCoeff (l.flatMap f) p = sumR (l.map (fun x => evalCoeff (f x) p)) := by
  simp only [evalCoeff, sumR_map_flatMap]

private theorem evalCoeff_op_mulTerm {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A]
    (t₁ t₂ : R × AnyPath Q) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (mulTerm t₁ t₂)) p =
      evalCoeff (mulTerm (t₂.1, opAnyPath t₂.2) (t₁.1, opAnyPath t₁.2)) p := by
  rcases t₁ with ⟨r₁, u₁, v₁, q₁⟩
  rcases t₂ with ⟨r₂, u₂, v₂, q₂⟩
  simp only [mulTerm, opAnyPath, opPathLin]
  by_cases h : v₂ = u₁
  · subst h
    simp only [↓reduceDIte, List.map_cons, List.map_nil, evalCoeff, sumR, add_zero]
    rw [path_rev_comp q₁ q₂, mul_comm r₁ r₂]
  · have h' : u₁ ≠ v₂ := fun heq => h heq.symm
    simp only [h, h', ↓reduceDIte, List.map_nil, evalCoeff, sumR]

private theorem evalCoeff_op_mulPathLin (Q : Quiver) (R : Type) [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (x y : PathLin Q R) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (mulPathLin x y)) p =
      evalCoeff (mulPathLin (opPathLin y) (opPathLin x)) p := by
  simp only [opPathLin, mulPathLin, List.map_flatMap, evalCoeff_flatMap, List.map_map,
    Function.comp_def]
  rw [sumR_map_swap]
  apply sumR_map_congr
  intro t₂ _
  apply sumR_map_congr
  intro t₁ _
  exact evalCoeff_op_mulTerm t₁ t₂ p

/-! ## Section 3: Splitting and Reversal of Cyclic Derivatives -/

private theorem cyclicDerivAux_comp {Q : Quiver} {R : Type} [DecidableEq Q.A]
    (coeff : R) (a : Q.A) :
    ∀ {u v w : Q.V} (q : Path Q w v) (r : Path Q u w) (pref : Path Q v u),
      cyclicDerivAux coeff a (q.comp r) pref =
        cyclicDerivAux coeff a q (r.comp pref) ++
        cyclicDerivAux coeff a r (pref.comp q)
  | _, _, _, .nil _, r, pref => by
    simp only [Path.comp, cyclicDerivAux, List.nil_append, path_comp_nil]
  | _, _, _, .cons b q', r, pref => by
    simp only [Path.comp, cyclicDerivAux]
    have ih := cyclicDerivAux_comp coeff a q' r (pref.comp (Path.cons b (Path.nil (Q.src b))))
    rw [ih]
    have h1 : r.comp (pref.comp (Path.cons b (Path.nil (Q.src b)))) =
        (r.comp pref).comp (Path.cons b (Path.nil (Q.src b))) :=
      (path_comp_assoc r pref _).symm
    have h2 : (pref.comp (Path.cons b (Path.nil (Q.src b)))).comp q' =
        pref.comp (Path.cons b q') := by
      rw [path_comp_assoc]
      simp only [Path.comp]
    rw [h1, h2]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, List.cons_append]
      rw [path_comp_assoc q' r pref]
    · simp only [hba, ↓reduceIte]

private theorem evalCoeff_op_cyclicDerivAux {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (coeff : R) (a : Q.A) :
    ∀ {u v : Q.V} (suf : Path Q u v) (pref : Path Q v u) (p : AnyPath Q.op),
      evalCoeff (opPathLin (cyclicDerivAux coeff a suf pref)) p =
        evalCoeff (cyclicDerivAux (Q := Q.op) coeff a suf.rev pref.rev) p
  | _, _, .nil _, _, _ => by simp [cyclicDerivAux, Path.rev, opPathLin]
  | _, _, .cons b q, pref, p => by
    simp only [Path.rev]
    rw [cyclicDerivAux_comp (Q := Q.op) coeff a q.rev
      (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))) pref.rev]
    rw [evalCoeff_append]
    have h1 : (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))).comp pref.rev =
        (pref.comp (Path.cons b (Path.nil (Q.src b)))).rev := by
      rw [path_rev_comp]
      simp only [Path.rev, Path.comp]
    rw [h1, ← evalCoeff_op_cyclicDerivAux coeff a q (pref.comp (Path.cons b (Path.nil (Q.src b)))) p]
    have hsingle :
        cyclicDerivAux (Q := Q.op) coeff a
          (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))) (pref.rev.comp q.rev) =
        if b = a then [(coeff, ⟨Q.src b, Q.tgt b, pref.rev.comp q.rev⟩)] else [] := by
      simp only [cyclicDerivAux, Path.comp]
    rw [hsingle, ← path_rev_comp q pref]
    simp only [cyclicDerivAux]
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, opPathLin, List.map_cons, List.map_nil, evalCoeff, sumR,
        opAnyPath, add_zero]
      rw [add_comm]
    · simp only [hba, ↓reduceIte, evalCoeff, List.map_nil, sumR, add_zero]

private theorem evalCoeff_op_cyclicDerivPot (Q : Quiver) (R : Type) [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (W : Potential Q R) (a : Q.A) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (cyclicDerivPot a W)) p =
      evalCoeff (cyclicDerivPot (Q := Q.op) a (opPotential W)) p := by
  simp only [opPathLin, cyclicDerivPot, opPotential, List.map_flatMap, evalCoeff_flatMap,
    List.flatMap_map]
  apply sumR_map_congr
  intro t _
  simpa only [Path.rev, opPathLin] using
    evalCoeff_op_cyclicDerivAux t.1 a t.2.2 (Path.nil t.2.1) p

/-! ## Section 4: Equivalence `RightJacMod Q R W S ≃ JacRep Q.op R (opPotential W) S` -/

private theorem rep_evalPath_comp {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R}
    (N : Rep Q R S) :
    ∀ {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) (x : (S u).carrier),
      N.evalPath (q.comp p) x = N.evalPath q (N.evalPath p x)
  | _, _, _, .nil _, _, _ => by simp [Path.comp, Rep.evalPath]
  | _, _, _, .cons a q', p, x => by
    simp only [Path.comp, Rep.evalPath]
    rw [rep_evalPath_comp N q' p x]

private theorem rep_evalPath_add {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R}
    (N : Rep Q R S) :
    ∀ {u v : Q.V} (p : Path Q u v) (x y : (S u).carrier),
      N.evalPath p ((S u).add x y) = (S v).add (N.evalPath p x) (N.evalPath p y)
  | _, _, .nil _, _, _ => by simp [Rep.evalPath]
  | _, _, .cons a p', x, y => by
    simp only [Rep.evalPath]
    rw [rep_evalPath_add N p' x y, N.arrMap_add]

private theorem rep_evalPath_smul {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R}
    (N : Rep Q R S) :
    ∀ {u v : Q.V} (p : Path Q u v) (r : R) (x : (S u).carrier),
      N.evalPath p ((S u).smul r x) = (S v).smul r (N.evalPath p x)
  | _, _, .nil _, _, _ => by simp [Rep.evalPath]
  | _, _, .cons a p', r, x => by
    simp only [Rep.evalPath]
    rw [rep_evalPath_smul N p' r x, N.arrMap_smul]

private theorem rightJacModToOpRep_evalPath {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] {W : Potential Q R} {S : Q.V → RMod R}
    (M : RightJacMod Q R W S) :
    ∀ {u v : Q.V} (p : Path Q u v) (x : (S v).carrier),
      (rightJacModToOpRep M).evalPath p.rev x = M.actR p x
  | _, _, .nil v, x => by
    simp only [Path.rev, Rep.evalPath]
    exact (M.actR_nil v x).symm
  | _, _, .cons a q, x => by
    simp only [Path.rev]
    rw [rep_evalPath_comp, rightJacModToOpRep_evalPath M q]
    simp only [Rep.evalPath, rightJacModToOpRep]
    have hcomp : Path.cons a q = (Path.cons a (Path.nil (Q.src a))).comp q := rfl
    rw [hcomp, M.actR_comp]

private theorem rep_evalLinAt_append {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V]
    {S : Q.V → RMod R} (N : Rep Q R S) (u v : Q.V) (L₁ L₂ : PathLin Q R) (x : (S u).carrier) :
    N.evalLinAt u v (L₁ ++ L₂) x = (S v).add (N.evalLinAt u v L₁ x) (N.evalLinAt u v L₂ x) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, Rep.evalLinAt, List.foldr_nil]
    exact ((S v).zero_add _).symm
  | cons t ts ih =>
    simp only [List.cons_append, Rep.evalLinAt, List.foldr_cons]
    by_cases h₁ : t.2.1 = u
    · by_cases h₂ : t.2.2.1 = v
      · simp only [h₁, h₂, ↓reduceDIte]
        rw [show List.foldr _ (S v).zero (ts ++ L₂) = N.evalLinAt u v (ts ++ L₂) x from rfl,
            ih, (S v).add_assoc]
        rfl
      · simp only [h₁, h₂, ↓reduceDIte]
        exact ih
    · simp only [h₁, ↓reduceDIte]
      exact ih

private def evalRightLinAt {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V]
    {S : Q.V → RMod R} (N : Rep Q.op R S) (u v : Q.V) (L : PathLin Q R)
    (x : (S v).carrier) : (S u).carrier :=
  L.foldr
    (fun t acc =>
      if h₁ : t.2.1 = u then
        if h₂ : t.2.2.1 = v then
          (S u).add ((S u).smul t.1 (h₁ ▸ opRepActR N t.2.2.2 (h₂ ▸ x))) acc
        else acc
      else acc)
    (S u).zero

private theorem evalRightLinAt_append {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V]
    {S : Q.V → RMod R} (N : Rep Q.op R S) (u v : Q.V) (L₁ L₂ : PathLin Q R)
    (x : (S v).carrier) :
    evalRightLinAt N u v (L₁ ++ L₂) x =
      (S u).add (evalRightLinAt N u v L₁ x) (evalRightLinAt N u v L₂ x) := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, evalRightLinAt, List.foldr_nil]
    exact ((S u).zero_add _).symm
  | cons t ts ih =>
    simp only [List.cons_append, evalRightLinAt, List.foldr_cons]
    by_cases h₁ : t.2.1 = u
    · by_cases h₂ : t.2.2.1 = v
      · simp only [h₁, h₂, ↓reduceDIte]
        rw [show List.foldr _ (S u).zero (ts ++ L₂) = evalRightLinAt N u v (ts ++ L₂) x from rfl,
            ih, (S u).add_assoc]
        rfl
      · simp only [h₁, h₂, ↓reduceDIte]
        exact ih
    · simp only [h₁, ↓reduceDIte]
      exact ih

private theorem evalRightLinAt_cyclicDerivAux {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] {S : Q.V → RMod R}
    (N : Rep Q.op R S) (coeff : R) (a : Q.A) :
    ∀ {u v : Q.V} (suf : Path Q u v) (pref : Path Q v u) (x : (S (Q.src a)).carrier),
      evalRightLinAt N (Q.tgt a) (Q.src a) (cyclicDerivAux coeff a suf pref) x =
        N.evalLinAt (Q.src a) (Q.tgt a) (cyclicDerivAux (Q := Q.op) coeff a suf.rev pref.rev) x
  | _, _, .nil _, _, _ => by simp [cyclicDerivAux, Path.rev, evalRightLinAt, Rep.evalLinAt]
  | _, _, .cons b q, pref, x => by
    simp only [Path.rev]
    rw [cyclicDerivAux_comp (Q := Q.op) coeff a q.rev
      (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))) pref.rev]
    rw [rep_evalLinAt_append]
    have h1 : (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))).comp pref.rev =
        (pref.comp (Path.cons b (Path.nil (Q.src b)))).rev := by
      rw [path_rev_comp]
      simp only [Path.rev, Path.comp]
    rw [h1, ← evalRightLinAt_cyclicDerivAux N coeff a q
      (pref.comp (Path.cons b (Path.nil (Q.src b)))) x]
    have hsingle :
        cyclicDerivAux (Q := Q.op) coeff a
          (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))) (pref.rev.comp q.rev) =
        if b = a then [(coeff, ⟨Q.src b, Q.tgt b, pref.rev.comp q.rev⟩)] else [] := by
      simp only [cyclicDerivAux, Path.comp]
    rw [hsingle, ← path_rev_comp q pref]
    simp only [cyclicDerivAux]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, ↓reduceDIte, evalRightLinAt, Rep.evalLinAt, List.foldr_cons,
        List.foldr_nil, opRepActR]
      rw [(S (Q.tgt b)).add_zero, (S (Q.tgt b)).add_comm]
    · simp only [hba, ↓reduceIte, Rep.evalLinAt, List.foldr_nil, (S (Q.tgt a)).add_zero]

private theorem evalRightLinAt_cyclicDerivPot {Q : Quiver} {R : Type} [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] {S : Q.V → RMod R}
    (N : Rep Q.op R S) (W : Potential Q R) (a : Q.A) (x : (S (Q.src a)).carrier) :
    evalRightLinAt N (Q.tgt a) (Q.src a) (cyclicDerivPot a W) x =
      N.evalLinAt (Q.src a) (Q.tgt a) (cyclicDerivPot (Q := Q.op) a (opPotential W)) x := by
  induction W with
  | nil => rfl
  | cons t ts ih =>
    change evalRightLinAt N (Q.tgt a) (Q.src a)
        (cyclicDerivAux t.1 a t.2.2 (Path.nil t.2.1) ++ cyclicDerivPot a ts) x =
      N.evalLinAt (Q.src a) (Q.tgt a)
        (cyclicDerivAux (Q := Q.op) t.1 a t.2.2.rev (Path.nil (Q := Q.op) t.2.1) ++
          cyclicDerivPot (Q := Q.op) a (opPotential ts)) x
    rw [evalRightLinAt_append, rep_evalLinAt_append,
        evalRightLinAt_cyclicDerivAux N t.1 a t.2.2 (Path.nil t.2.1) x, ih]
    simp only [Path.rev]

private def toOpFun {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R}
    (M : RightJacMod Q R W S) : JacRep Q.op R (opPotential W) S where
  toRep := rightJacModToOpRep M
  jac_zero a x := by
    let a' : Q.A := a
    rw [← evalRightLinAt_cyclicDerivPot (rightJacModToOpRep M) W a' x]
    have heq : evalRightLinAt (rightJacModToOpRep M) (Q.tgt a') (Q.src a') (cyclicDerivPot (Q := Q) a' W) x =
        (cyclicDerivPot (Q := Q) a' W).foldr
          (fun t acc =>
            if h₁ : t.2.1 = Q.tgt a then
              if h₂ : t.2.2.1 = Q.src a then
                (S (Q.tgt a)).add
                  ((S (Q.tgt a)).smul t.1 (h₁ ▸ M.actR t.2.2.2 (h₂ ▸ x)))
                  acc
              else acc
            else acc)
          (S (Q.tgt a)).zero := by
      simp only [evalRightLinAt, opRepActR]
      have hfn : (fun (t : R × AnyPath Q) (acc : (S (Q.tgt a)).carrier) =>
          if h₁ : t.2.1 = Q.tgt a then
            if h₂ : t.2.2.1 = Q.src a then
              (S (Q.tgt a)).add
                ((S (Q.tgt a)).smul t.1
                  (h₁ ▸ (rightJacModToOpRep M).evalPath t.2.2.2.rev (h₂ ▸ x)))
                acc
            else acc
          else acc) =
        (fun (t : R × AnyPath Q) (acc : (S (Q.tgt a)).carrier) =>
          if h₁ : t.2.1 = Q.tgt a then
            if h₂ : t.2.2.1 = Q.src a then
              (S (Q.tgt a)).add
                ((S (Q.tgt a)).smul t.1 (h₁ ▸ M.actR t.2.2.2 (h₂ ▸ x)))
                acc
            else acc
          else acc) := by
        funext t acc
        by_cases h₁ : t.2.1 = Q.tgt a
        · by_cases h₂ : t.2.2.1 = Q.src a
          · simp only [h₁, h₂, ↓reduceDIte]
            rw [rightJacModToOpRep_evalPath M t.2.2.2]
          · simp only [h₁, h₂, ↓reduceDIte]
        · simp only [h₁, ↓reduceDIte]
      rw [hfn]
    rw [heq]
    exact M.jac_zero a' x

private def ofOpFun {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R}
    (N : JacRep Q.op R (opPotential W) S) : RightJacMod Q R W S where
  actR p x := opRepActR N.toRep p x
  actR_add p x y := rep_evalPath_add N.toRep p.rev x y
  actR_smul p r x := rep_evalPath_smul N.toRep p.rev r x
  actR_nil _ _ := by simp [opRepActR, Path.rev, Rep.evalPath]
  actR_comp q p x := by
    simp only [opRepActR, path_rev_comp]
    exact rep_evalPath_comp N.toRep p.rev q.rev x
  jac_zero a x := by
    change evalRightLinAt N.toRep (Q.tgt a) (Q.src a) (cyclicDerivPot a W) x = (S (Q.tgt a)).zero
    rw [evalRightLinAt_cyclicDerivPot N.toRep W a x]
    exact N.jac_zero a x

private theorem rightJacMod_equiv_jacRep (Q : Quiver) (R : Type) [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (W : Potential Q R) (S : Q.V → RMod R) :
    ∃ (toOp : RightJacMod Q R W S → JacRep Q.op R (opPotential W) S)
      (ofOp : JacRep Q.op R (opPotential W) S → RightJacMod Q R W S),
      (∀ M, (toOp M).toRep = rightJacModToOpRep M) ∧
      (∀ N u v (p : Path Q u v) x, (ofOp N).actR p x = opRepActR N.toRep p x) ∧
      (∀ M, ofOp (toOp M) = M) ∧
      (∀ N, toOp (ofOp N) = N) := by
  refine ⟨toOpFun, ofOpFun, fun _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro M
    cases M with
    | mk actR actR_add actR_smul actR_nil actR_comp jac_zero =>
      simp only [ofOpFun, toOpFun, opRepActR]
      congr 1
      funext u v p x
      exact rightJacModToOpRep_evalPath
        ⟨actR, actR_add, actR_smul, actR_nil, actR_comp, jac_zero⟩ p x
  · intro N
    cases N with
    | mk toRep jac_zero =>
      cases toRep with
      | mk arrMap arrMap_add arrMap_smul =>
        simp only [toOpFun, ofOpFun, rightJacModToOpRep, opRepActR, Path.rev, Path.comp,
          Rep.evalPath]

/-! ## Section 5: Direction Reversal for `F(X) = Hom_C(T, X)` -/

private theorem rmod_add_left_cancel {R : Type} [CommRing R] (M : RMod R)
    {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h1
  exact h1

private theorem lincat_comp_zero_right {R : Type} [CommRing R] (C : LinCat R)
    {X Y Z : C.Obj} (g : (C.Hom Y Z).carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  have h : (C.Hom X Z).add (C.comp g (C.Hom X Y).zero) (C.comp g (C.Hom X Y).zero) =
      (C.Hom X Z).add (C.comp g (C.Hom X Y).zero) (C.Hom X Z).zero := by
    rw [← C.comp_add_right, (C.Hom X Y).add_zero, (C.Hom X Z).add_zero]
  exact rmod_add_left_cancel (C.Hom X Z) h

private theorem comp_evalEndPath_comp {Q : Quiver} {R : Type} [CommRing R] (C : LinCat R)
    (T : Q.V → C.Obj) (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)
    (X : C.Obj) :
    ∀ {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) (g : (C.Hom (T w) X).carrier),
      C.comp g (evalEndPath C T phi (q.comp p)) =
        C.comp (C.comp g (evalEndPath C T phi q)) (evalEndPath C T phi p)
  | _, _, _, .nil _, p, g => by
    simp only [Path.comp, evalEndPath, C.comp_id]
  | _, _, _, .cons a q', p, g => by
    simp only [Path.comp, evalEndPath]
    rw [C.comp_assoc g (phi a) (evalEndPath C T phi (q'.comp p)),
        comp_evalEndPath_comp C T phi X q' p (C.comp g (phi a)),
        ← C.comp_assoc g (phi a) (evalEndPath C T phi q')]

private theorem comp_evalEndLin {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V]
    (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)
    (X : C.Obj) (u v : Q.V) (L : PathLin Q R) (g : (C.Hom (T v) X).carrier) :
    L.foldr
      (fun t acc =>
        if h₁ : t.2.1 = u then
          if h₂ : t.2.2.1 = v then
            (C.Hom (T u) X).add
              ((C.Hom (T u) X).smul t.1
                (h₁ ▸ C.comp (h₂ ▸ g) (evalEndPath C T phi t.2.2.2)))
              acc
          else acc
        else acc)
      (C.Hom (T u) X).zero =
    C.comp g (evalEndLin C T phi u v L) := by
  induction L with
  | nil =>
    simp only [List.foldr_nil, evalEndLin]
    exact (lincat_comp_zero_right C g).symm
  | cons t ts ih =>
    have hev : evalEndLin C T phi u v (t :: ts) =
        if h₁ : t.2.1 = u then
          if h₂ : t.2.2.1 = v then
            (C.Hom (T u) (T v)).add
              ((C.Hom (T u) (T v)).smul t.1 (h₂ ▸ h₁ ▸ evalEndPath C T phi t.2.2.2))
              (evalEndLin C T phi u v ts)
          else evalEndLin C T phi u v ts
        else evalEndLin C T phi u v ts := rfl
    rw [List.foldr_cons, hev]
    by_cases h₁ : t.2.1 = u
    · by_cases h₂ : t.2.2.1 = v
      · simp only [h₁, h₂, ↓reduceDIte]
        rw [C.comp_add_right, C.comp_smul_right]
        have hts :
            ts.foldr
              (fun t acc =>
                if h₁ : t.2.1 = u then
                  if h₂ : t.2.2.1 = v then
                    (C.Hom (T u) X).add
                      ((C.Hom (T u) X).smul t.1
                        (h₁ ▸ C.comp (h₂ ▸ g) (evalEndPath C T phi t.2.2.2)))
                      acc
                  else acc
                else acc)
              (C.Hom (T u) X).zero =
            C.comp g (evalEndLin C T phi u v ts) := ih
        rw [hts]
        rcases t with ⟨r, u', v', p⟩
        simp only at h₁ h₂
        subst h₁
        subst h₂
        rfl
      · simp only [h₁, h₂, ↓reduceDIte]
        exact ih
    · simp only [h₁, ↓reduceDIte]
      exact ih

private theorem hom_functor_rightJacMod (Q : Quiver) (R : Type) [CommRing R]
    [DecidableEq Q.V] [DecidableEq Q.A] (W : Potential Q R)
    (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier)
    (hjac : ∀ a : Q.A,
      evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
        (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero)
    (X : C.Obj) :
    ∃ M : RightJacMod Q R W (fun v => C.Hom (T v) X),
      ∀ (a : Q.A) (g : (C.Hom (T (Q.tgt a)) X).carrier),
        (rightJacModToOpRep M).arrMap a g = C.comp g (phi a) := by
  let M : RightJacMod Q R W (fun v => C.Hom (T v) X) :=
    { actR := fun p g => C.comp g (evalEndPath C T phi p)
      actR_add := fun p x y => C.comp_add_left x y (evalEndPath C T phi p)
      actR_smul := fun p r x => C.comp_smul_left r x (evalEndPath C T phi p)
      actR_nil := fun v x => by simp only [evalEndPath, C.comp_id]
      actR_comp := fun q p x => comp_evalEndPath_comp C T phi X q p x
      jac_zero := fun a x => by
        rw [comp_evalEndLin C T phi X (Q.tgt a) (Q.src a) (cyclicDerivPot a W) x,
            hjac a, lincat_comp_zero_right] }
  refine ⟨M, fun a g => ?_⟩
  simp only [rightJacModToOpRep, M, evalEndPath, C.comp_id]

/-! ## Section 6: Explicit 3-Cycle Witness `(quiver3, pot3 R)` -/

private theorem quiver3_witness (R : Type) [CommRing R] :
    cyclicDerivPot A3.alpha (pot3 R) = [(1, pathGammaBeta)] ∧
    cyclicDerivPot A3.beta (pot3 R) = [(1, pathAlphaGamma)] ∧
    cyclicDerivPot A3.gamma (pot3 R) = [(1, pathBetaAlpha)] ∧
    ∃ N : JacRep quiver3.op R (opPotential (pot3 R)) (space3 R),
      ∀ x : R, N.arrMap A3.alpha x = x := by
  refine ⟨by simp [cyclicDerivPot, cyclicDerivAux, pot3, cycle3, pathGammaBeta, Path.comp],
          by simp [cyclicDerivPot, cyclicDerivAux, pot3, cycle3, pathAlphaGamma, Path.comp],
          by simp [cyclicDerivPot, cyclicDerivAux, pot3, cycle3, pathBetaAlpha, Path.comp], ?_⟩
  let baseRep : Rep quiver3.op R (space3 R) :=
    { arrMap := fun a =>
        match a with
        | .alpha => fun x => x
        | .beta => fun _ => (0 : R)
        | .gamma => fun _ => PUnit.unit
      arrMap_add := fun a x y =>
        match a with
        | .alpha => rfl
        | .beta => (add_zero (0 : R)).symm
        | .gamma => rfl
      arrMap_smul := fun a r x =>
        match a with
        | .alpha => rfl
        | .beta => (mul_zero r).symm
        | .gamma => rfl }
  refine ⟨⟨baseRep, ?_⟩, fun _ => rfl⟩
  intro a x
  cases a with
  | alpha =>
    simp [baseRep, Rep.evalLinAt, Rep.evalPath, cyclicDerivPot, cyclicDerivAux, opPotential,
      pot3, cycle3, Path.rev, Path.comp, space3, regRMod]
  | beta =>
    simp [baseRep, Rep.evalLinAt, cyclicDerivPot, cyclicDerivAux, opPotential,
      pot3, cycle3, Path.rev, Path.comp, space3, zeroRMod]
  | gamma =>
    simp [baseRep, Rep.evalLinAt, Rep.evalPath, cyclicDerivPot, cyclicDerivAux, opPotential,
      pot3, cycle3, Path.rev, Path.comp, space3, regRMod]

end OMA.P_mo_503994

theorem OMA.solution : type_of% @OMA.S_mo_503994.main :=
  ⟨OMA.P_mo_503994.evalCoeff_op_mulPathLin,
   OMA.P_mo_503994.evalCoeff_op_cyclicDerivPot,
   OMA.P_mo_503994.rightJacMod_equiv_jacRep,
   OMA.P_mo_503994.hom_functor_rightJacMod,
   OMA.P_mo_503994.quiver3_witness⟩
