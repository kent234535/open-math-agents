import OMAStatements.S_mo_346300

/-!
# Proof of MathOverflow 346300: The Limit of a Deformation of the Ring Structure on ℂ[G]

Purely constructive proof (zero `Classical.choice`, zero extra imports) of `OMA.S_mo_346300.main`:
1. Proves exponent-cancellation scaling for `evalAt` on `mulHom` and deduces associativity,
   commutativity, and unitality of `mulSum A q` for every `q ∈ R`.
2. Proves that `scaleSum A u` and `scaleSum A uInv` give an explicit `R`-algebra isomorphism
   `(A, ·_u) ≃ (A, ·_1)` for every unit `u ∈ R`.
3. Proves that at `q = 0`, `mulHom A 0` retains precisely `A.proj lam mu (W.add lam mu) f g`
   and vanishes at every `ω ≠ W.add lam mu`.
4. Proves all four `SL₂` Vinberg degeneration and Segre cone properties: degree-`n` basis
   rank `(n + 1)^2`, the relation `a ·_q d - b ·_q c = q^2 · 1`, the `q = 0` limit monoid
   isomorphism `(SL2Basis, mulSL2Limit) ≃ (SegreMon, SegreMon.mul)`, and singularity of
   `Spec(A_0)` at the origin versus nonsingularity of `Spec(A_1)`.
-/

namespace OMA.P_mo_346300

open OMA.S_mo_346300

private theorem mul_pow_ring {R : Type} [CommRing R] (a b : R) :
    ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow_ring a b n]
    rw [mul_assoc (a ^ n) (b ^ n) (a * b), ← mul_assoc (b ^ n) a b,
        mul_comm (b ^ n) a, mul_assoc a (b ^ n) b, ← mul_assoc (a ^ n) a]

private theorem zero_pow_ring {R : Type} [CommRing R] :
    ∀ {n : Nat}, n ≠ 0 → (0 : R) ^ n = 0
  | 0, h => absurd rfl h
  | n + 1, _ => by rw [pow_succ, mul_zero]

/-! ## Section 1: Finite Sums in RMod and evalAt Lemmas -/

private def sumMod {R : Type} [CommRing R] (M : RMod R) (l : List M.carrier) : M.carrier :=
  l.foldr M.add M.zero

private theorem sumMod_map_zero {α R : Type} [CommRing R] (M : RMod R) (l : List α) :
    sumMod M (l.map (fun _ => M.zero)) = M.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    simp only [List.map_cons, sumMod, List.foldr_cons]
    rw [show List.foldr M.add M.zero (t.map (fun _ => M.zero)) = sumMod M (t.map (fun _ => M.zero)) from rfl,
        ih, M.zero_add]

private theorem sumMod_map_add {α R : Type} [CommRing R] (M : RMod R)
    (l : List α) (f g : α → M.carrier) :
    sumMod M (l.map (fun x => M.add (f x) (g x))) =
      M.add (sumMod M (l.map f)) (sumMod M (l.map g)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, sumMod, List.foldr_nil]
    exact (M.add_zero M.zero).symm
  | cons a t ih =>
    simp only [List.map_cons, sumMod, List.foldr_cons]
    rw [show List.foldr M.add M.zero (t.map (fun x => M.add (f x) (g x))) =
          sumMod M (t.map (fun x => M.add (f x) (g x))) from rfl, ih]
    change M.add (M.add (f a) (g a)) (M.add (sumMod M (t.map f)) (sumMod M (t.map g))) =
      M.add (M.add (f a) (sumMod M (t.map f))) (M.add (g a) (sumMod M (t.map g)))
    rw [M.add_assoc (f a) (g a), ← M.add_assoc (g a) (sumMod M (t.map f)),
        M.add_comm (g a) (sumMod M (t.map f)), M.add_assoc (sumMod M (t.map f)) (g a),
        ← M.add_assoc (f a) (sumMod M (t.map f))]

private theorem sumMod_map_smul {α R : Type} [CommRing R] (M : RMod R)
    (r : R) (l : List α) (f : α → M.carrier) :
    sumMod M (l.map (fun x => M.smul r (f x))) = M.smul r (sumMod M (l.map f)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, sumMod, List.foldr_nil]
    have h0 : M.smul r M.zero = M.zero := by
      have h : M.smul r (M.smul 0 M.zero) = M.smul (r * 0) M.zero := (M.mul_smul r 0 M.zero).symm
      rw [M.zero_smul, mul_zero, M.zero_smul] at h
      exact h
    exact h0.symm
  | cons a t ih =>
    simp only [List.map_cons, sumMod, List.foldr_cons]
    rw [show List.foldr M.add M.zero (t.map (fun x => M.smul r (f x))) =
          sumMod M (t.map (fun x => M.smul r (f x))) from rfl, ih]
    exact (M.smul_add r (f a) (sumMod M (t.map f))).symm

private theorem sumMod_map_congr {α R : Type} [CommRing R] (M : RMod R)
    (l : List α) (f g : α → M.carrier) (h : ∀ x ∈ l, f x = g x) :
    sumMod M (l.map f) = sumMod M (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumMod, List.foldr_cons]
    rw [h a (List.mem_cons_self ..)]
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    exact congrArg (M.add (g a)) hrest

private theorem sumMod_map_swap {α β R : Type} [CommRing R] (M : RMod R)
    (l₁ : List α) (l₂ : List β) (F : α → β → M.carrier) :
    sumMod M (l₁.map (fun x => sumMod M (l₂.map (fun y => F x y)))) =
      sumMod M (l₂.map (fun y => sumMod M (l₁.map (fun x => F x y)))) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, sumMod, List.foldr_nil]
    exact (sumMod_map_zero M l₂).symm
  | cons a t ih =>
    simp only [List.map_cons]
    change M.add (sumMod M (l₂.map (fun y => F a y)))
        (sumMod M (t.map (fun x => sumMod M (l₂.map (fun y => F x y))))) =
      sumMod M (l₂.map (fun y => M.add (F a y) (sumMod M (t.map (fun x => F x y)))))
    rw [ih, sumMod_map_add]

private theorem evalAt_append {W : WeightMonoid} {R : Type} [CommRing R] [DecidableEq W.Λ]
    {V : W.Λ → RMod R} (ω : W.Λ) (x y : HomSum W V) :
    evalAt ω (x ++ y) = (V ω).add (evalAt ω x) (evalAt ω y) := by
  induction x with
  | nil =>
    simp only [List.nil_append, evalAt, List.foldr_nil]
    exact ((V ω).zero_add _).symm
  | cons t ts ih =>
    simp only [List.cons_append, evalAt, List.foldr_cons]
    by_cases h : t.1 = ω
    · simp only [h, ↓reduceDIte]
      change (V ω).add (h ▸ t.2) (evalAt ω (ts ++ y)) =
        (V ω).add ((V ω).add (h ▸ t.2) (evalAt ω ts)) (evalAt ω y)
      rw [ih, (V ω).add_assoc]
    · simp only [h, ↓reduceDIte]
      exact ih

private theorem evalAt_flatMap {α : Type} {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] {V : W.Λ → RMod R} (ω : W.Λ) (l : List α) (f : α → HomSum W V) :
    evalAt ω (l.flatMap f) = sumMod (V ω) (l.map (fun x => evalAt ω (f x))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, evalAt_append, List.map_cons]
    change (V ω).add (evalAt ω (f a)) (evalAt ω (t.flatMap f)) =
      (V ω).add (evalAt ω (f a)) (sumMod (V ω) (t.map (fun x => evalAt ω (f x))))
    rw [ih]

private theorem evalAt_map_smul_weight {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] {V : W.Λ → RMod R} (ω : W.Λ) (c : W.Λ → R) (x : HomSum W V) :
    evalAt ω (x.map (fun t => ⟨t.1, (V t.1).smul (c t.1) t.2⟩)) =
      (V ω).smul (c ω) (evalAt ω x) := by
  induction x with
  | nil =>
    simp only [List.map_nil, evalAt, List.foldr_nil]
    have h0 : (V ω).smul (c ω) (V ω).zero = (V ω).zero := by
      have h := ((V ω).mul_smul (c ω) 0 (V ω).zero).symm
      rw [(V ω).zero_smul, mul_zero, (V ω).zero_smul] at h
      exact h
    exact h0.symm
  | cons t ts ih =>
    simp only [List.map_cons, evalAt, List.foldr_cons]
    by_cases h : t.1 = ω
    · rcases t with ⟨lam, v⟩
      simp only at h
      subst h
      simp only [↓reduceDIte]
      change (V lam).add ((V lam).smul (c lam) v)
          (evalAt lam (ts.map (fun t => ⟨t.1, (V t.1).smul (c t.1) t.2⟩))) =
        (V lam).smul (c lam) ((V lam).add v (evalAt lam ts))
      rw [ih, (V lam).smul_add]
    · simp only [h, ↓reduceDIte]
      exact ih

/-! ## Section 2: Associativity, Commutativity, and Unitality of `mulSum A q` -/

private theorem evalAt_mulHom_eq_smul {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R) (lam mu ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt ω (mulHom A q lam mu f g) =
      (A.V ω).smul (q ^ (W.chi lam + W.chi mu - W.chi ω))
        (evalAt ω ((A.decomp lam mu).map (fun nu => ⟨nu, A.proj lam mu nu f g⟩))) := by
  have hmap : mulHom A q lam mu f g =
      ((A.decomp lam mu).map (fun nu => (⟨nu, A.proj lam mu nu f g⟩ : Σ k : W.Λ, (A.V k).carrier))).map
        (fun t => (⟨t.1, (A.V t.1).smul (q ^ (W.chi lam + W.chi mu - W.chi t.1)) t.2⟩ :
          Σ k : W.Λ, (A.V k).carrier)) := by
    simp only [mulHom, List.map_map, Function.comp_def]
  rw [hmap]
  exact evalAt_map_smul_weight ω (fun nu => q ^ (W.chi lam + W.chi mu - W.chi nu)) _

private theorem mulSum_comm_hom {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R) (lam mu ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt ω (mulHom A q lam mu f g) = evalAt ω (mulHom A q mu lam g f) := by
  rw [evalAt_mulHom_eq_smul, evalAt_mulHom_eq_smul, A.mul_comm_hom, Nat.add_comm (W.chi lam)]

private theorem mulSum_comm {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R)
    (x y : HomSum W A.V) (ω : W.Λ) :
    evalAt ω (mulSum A q x y) = evalAt ω (mulSum A q y x) := by
  simp only [mulSum, evalAt_flatMap]
  rw [sumMod_map_swap]
  apply sumMod_map_congr
  intro ty _
  apply sumMod_map_congr
  intro tx _
  exact mulSum_comm_hom A q tx.1 ty.1 ω tx.2 ty.2

private theorem mulHom_left_one {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R)
    (lam : W.Λ) (f : (A.V lam).carrier) :
    mulHom A q W.zero lam A.one f = [⟨lam, f⟩] := by
  simp only [mulHom, A.decomp_zero_left, List.map_cons, List.map_nil, W.chi_zero,
    Nat.zero_add, Nat.sub_self, pow_zero, A.proj_one_left, (A.V lam).one_smul]

private theorem mulHom_right_one {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R)
    (lam : W.Λ) (f : (A.V lam).carrier) :
    mulHom A q lam W.zero f A.one = [⟨lam, f⟩] := by
  simp only [mulHom, A.decomp_zero_right, List.map_cons, List.map_nil, W.chi_zero,
    Nat.add_zero, Nat.sub_self, pow_zero, A.proj_one_right, (A.V lam).one_smul]

private theorem evalAt_singleton_sum {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] {V : W.Λ → RMod R} (ω : W.Λ) (x : HomSum W V) :
    sumMod (V ω) (x.map (fun t => evalAt ω [t])) = evalAt ω x := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
    have hhead : evalAt ω [t] = if h : t.1 = ω then h ▸ t.2 else (V ω).zero := by
      simp only [evalAt, List.foldr_cons, List.foldr_nil]
      by_cases h : t.1 = ω
      · simp only [h, ↓reduceDIte, (V ω).add_zero]
      · simp only [h, ↓reduceDIte]
    change (V ω).add (evalAt ω [t]) (sumMod (V ω) (ts.map (fun t => evalAt ω [t]))) =
      if h : t.1 = ω then (V ω).add (h ▸ t.2) (evalAt ω ts) else evalAt ω ts
    rw [hhead, ih]
    by_cases h : t.1 = ω
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte, (V ω).zero_add]

private theorem mulSum_unit {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R)
    (x : HomSum W A.V) (ω : W.Λ) :
    evalAt ω (mulSum A q (oneSum A) x) = evalAt ω x ∧
    evalAt ω (mulSum A q x (oneSum A)) = evalAt ω x := by
  constructor
  · simp only [mulSum, oneSum, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalAt_flatMap]
    rw [sumMod_map_congr (A.V ω) x
      (fun ty => evalAt ω (mulHom A q W.zero ty.1 A.one ty.2))
      (fun ty => evalAt ω [ty])
      (fun ty _ => by rw [mulHom_left_one])]
    exact evalAt_singleton_sum ω x
  · simp only [mulSum, oneSum, evalAt_flatMap, List.map_cons, List.map_nil, sumMod,
      List.foldr_cons, List.foldr_nil, (A.V ω).add_zero]
    change sumMod (A.V ω) (x.map (fun tx => evalAt ω (mulHom A q tx.1 W.zero tx.2 A.one))) =
      evalAt ω x
    rw [sumMod_map_congr (A.V ω) x
      (fun tx => evalAt ω (mulHom A q tx.1 W.zero tx.2 A.one))
      (fun tx => evalAt ω [tx])
      (fun tx _ => by rw [mulHom_right_one])]
    exact evalAt_singleton_sum ω x

private theorem evalAt_mulHom_smul_left {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q r : R) (lam mu ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt ω (mulHom A q lam mu ((A.V lam).smul r f) g) =
      (A.V ω).smul r (evalAt ω (mulHom A q lam mu f g)) := by
  rw [evalAt_mulHom_eq_smul, evalAt_mulHom_eq_smul]
  have hmap : (A.decomp lam mu).map
        (fun nu => (⟨nu, A.proj lam mu nu ((A.V lam).smul r f) g⟩ : Σ k : W.Λ, (A.V k).carrier)) =
      ((A.decomp lam mu).map (fun nu => (⟨nu, A.proj lam mu nu f g⟩ : Σ k : W.Λ, (A.V k).carrier))).map
        (fun t => (⟨t.1, (A.V t.1).smul r t.2⟩ : Σ k : W.Λ, (A.V k).carrier)) := by
    simp only [List.map_map, Function.comp_def, A.proj_smul_left]
  rw [hmap, evalAt_map_smul_weight ω (fun _ => r), ← (A.V ω).mul_smul, ← (A.V ω).mul_smul,
      mul_comm r]

private theorem evalAt_mulHom_smul_right {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q r : R) (lam mu ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt ω (mulHom A q lam mu f ((A.V mu).smul r g)) =
      (A.V ω).smul r (evalAt ω (mulHom A q lam mu f g)) := by
  rw [mulSum_comm_hom, evalAt_mulHom_smul_left, mulSum_comm_hom]

private theorem evalAt_map_proj_smul_eq {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R) (lam mu rho ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) (h : (A.V rho).carrier) :
    evalAt ω ((mulHom A q lam mu f g).flatMap (fun t => mulHom A q t.1 rho t.2 h)) =
      (A.V ω).smul (q ^ (W.chi lam + W.chi mu + W.chi rho - W.chi ω))
        (evalAt ω ((A.decomp lam mu).flatMap (fun nu =>
          (A.decomp nu rho).map (fun tau => ⟨tau, A.proj nu rho tau (A.proj lam mu nu f g) h⟩)))) := by
  change evalAt ω (((A.decomp lam mu).map (fun nu =>
      (⟨nu, (A.V nu).smul (q ^ (W.chi lam + W.chi mu - W.chi nu)) (A.proj lam mu nu f g)⟩ :
        Σ k : W.Λ, (A.V k).carrier))).flatMap
      (fun t => mulHom A q t.1 rho t.2 h)) = _
  rw [List.flatMap_map, evalAt_flatMap, evalAt_flatMap, ← sumMod_map_smul]
  apply sumMod_map_congr
  intro nu hnu
  rw [evalAt_mulHom_smul_left, evalAt_mulHom_eq_smul, ← (A.V ω).mul_smul]
  have hchi : W.chi nu ≤ W.chi lam + W.chi mu := A.chi_le lam mu nu hnu
  by_cases hmem : ω ∈ A.decomp nu rho
  · have hchi2 : W.chi ω ≤ W.chi nu + W.chi rho := A.chi_le nu rho ω hmem
    have hexp : (W.chi lam + W.chi mu - W.chi nu) + (W.chi nu + W.chi rho - W.chi ω) =
        W.chi lam + W.chi mu + W.chi rho - W.chi ω := by omega
    rw [← pow_add, hexp]
  · have hzero : evalAt ω ((A.decomp nu rho).map
        (fun tau => ⟨tau, A.proj nu rho tau (A.proj lam mu nu f g) h⟩)) = (A.V ω).zero := by
      have aux : ∀ (l : List W.Λ), ω ∉ l →
          evalAt ω (l.map (fun tau => ⟨tau, A.proj nu rho tau (A.proj lam mu nu f g) h⟩)) =
            (A.V ω).zero := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a ts ih =>
          simp only [List.map_cons, evalAt, List.foldr_cons]
          have hne : a ≠ ω := fun heq => hl (heq ▸ List.mem_cons_self ..)
          simp only [hne, ↓reduceDIte]
          exact ih (fun hmem' => hl (List.mem_cons_of_mem a hmem'))
      exact aux (A.decomp nu rho) hmem
    rw [hzero]
    have hsmul0 : ∀ (r : R), (A.V ω).smul r (A.V ω).zero = (A.V ω).zero := fun r => by
      have h' := ((A.V ω).mul_smul r 0 (A.V ω).zero).symm
      rw [(A.V ω).zero_smul, mul_zero, (A.V ω).zero_smul] at h'
      exact h'
    rw [hsmul0, hsmul0]

private theorem evalAt_map_proj_smul_right_eq {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R) (lam mu rho ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) (h : (A.V rho).carrier) :
    evalAt ω ((mulHom A q mu rho g h).flatMap (fun t => mulHom A q lam t.1 f t.2)) =
      (A.V ω).smul (q ^ (W.chi lam + W.chi mu + W.chi rho - W.chi ω))
        (evalAt ω ((A.decomp mu rho).flatMap (fun nu =>
          (A.decomp lam nu).map (fun tau => ⟨tau, A.proj lam nu tau f (A.proj mu rho nu g h)⟩)))) := by
  change evalAt ω (((A.decomp mu rho).map (fun nu =>
      (⟨nu, (A.V nu).smul (q ^ (W.chi mu + W.chi rho - W.chi nu)) (A.proj mu rho nu g h)⟩ :
        Σ k : W.Λ, (A.V k).carrier))).flatMap
      (fun t => mulHom A q lam t.1 f t.2)) = _
  rw [List.flatMap_map, evalAt_flatMap, evalAt_flatMap, ← sumMod_map_smul]
  apply sumMod_map_congr
  intro nu hnu
  rw [evalAt_mulHom_smul_right, evalAt_mulHom_eq_smul, ← (A.V ω).mul_smul]
  have hchi : W.chi nu ≤ W.chi mu + W.chi rho := A.chi_le mu rho nu hnu
  by_cases hmem : ω ∈ A.decomp lam nu
  · have hchi2 : W.chi ω ≤ W.chi lam + W.chi nu := A.chi_le lam nu ω hmem
    have hexp : (W.chi mu + W.chi rho - W.chi nu) + (W.chi lam + W.chi nu - W.chi ω) =
        W.chi lam + W.chi mu + W.chi rho - W.chi ω := by omega
    rw [← pow_add, hexp]
  · have hzero : evalAt ω ((A.decomp lam nu).map
        (fun tau => ⟨tau, A.proj lam nu tau f (A.proj mu rho nu g h)⟩)) = (A.V ω).zero := by
      have aux : ∀ (l : List W.Λ), ω ∉ l →
          evalAt ω (l.map (fun tau => ⟨tau, A.proj lam nu tau f (A.proj mu rho nu g h)⟩)) =
            (A.V ω).zero := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a ts ih =>
          simp only [List.map_cons, evalAt, List.foldr_cons]
          have hne : a ≠ ω := fun heq => hl (heq ▸ List.mem_cons_self ..)
          simp only [hne, ↓reduceDIte]
          exact ih (fun hmem' => hl (List.mem_cons_of_mem a hmem'))
      exact aux (A.decomp lam nu) hmem
    rw [hzero]
    have hsmul0 : ∀ (r : R), (A.V ω).smul r (A.V ω).zero = (A.V ω).zero := fun r => by
      have h' := ((A.V ω).mul_smul r 0 (A.V ω).zero).symm
      rw [(A.V ω).zero_smul, mul_zero, (A.V ω).zero_smul] at h'
      exact h'
    rw [hsmul0, hsmul0]

private theorem mulSum_assoc {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (q : R)
    (x y z : HomSum W A.V) (ω : W.Λ) :
    evalAt ω (mulSum A q (mulSum A q x y) z) =
      evalAt ω (mulSum A q x (mulSum A q y z)) := by
  simp only [mulSum, List.flatMap_assoc, evalAt_flatMap]
  apply sumMod_map_congr
  intro tx _
  apply sumMod_map_congr
  intro ty _
  rw [sumMod_map_swap]
  apply sumMod_map_congr
  intro tz _
  rw [← evalAt_flatMap, ← evalAt_flatMap,
      evalAt_map_proj_smul_eq, evalAt_map_proj_smul_right_eq, A.mul_assoc_hom]

/-! ## Section 3: Weight-Scaling Isomorphism for Units `u ∈ R×` -/

private theorem scaleSum_mul_hom {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (u : R) (lam mu ω : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt ω (scaleSum A u (mulHom A u lam mu f g)) =
      evalAt ω (mulHom A 1 lam mu ((A.V lam).smul (u ^ W.chi lam) f)
        ((A.V mu).smul (u ^ W.chi mu) g)) := by
  simp only [scaleSum]
  rw [evalAt_map_smul_weight ω (fun nu => u ^ W.chi nu),
      evalAt_mulHom_eq_smul, ← (A.V ω).mul_smul,
      evalAt_mulHom_smul_left, evalAt_mulHom_smul_right,
      evalAt_mulHom_eq_smul, one_pow, (A.V ω).one_smul, ← (A.V ω).mul_smul]
  by_cases hmem : ω ∈ A.decomp lam mu
  · have hchi : W.chi ω ≤ W.chi lam + W.chi mu := A.chi_le lam mu ω hmem
    have hexp : W.chi ω + (W.chi lam + W.chi mu - W.chi ω) = W.chi lam + W.chi mu := by omega
    rw [← pow_add, hexp, pow_add]
  · have hzero : evalAt ω ((A.decomp lam mu).map (fun nu => ⟨nu, A.proj lam mu nu f g⟩)) =
        (A.V ω).zero := by
      have aux : ∀ (l : List W.Λ), ω ∉ l →
          evalAt ω (l.map (fun nu => ⟨nu, A.proj lam mu nu f g⟩)) = (A.V ω).zero := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a ts ih =>
          simp only [List.map_cons, evalAt, List.foldr_cons]
          have hne : a ≠ ω := fun heq => hl (heq ▸ List.mem_cons_self ..)
          simp only [hne, ↓reduceDIte]
          exact ih (fun hmem' => hl (List.mem_cons_of_mem a hmem'))
      exact aux (A.decomp lam mu) hmem
    rw [hzero]
    have hsmul0 : ∀ (r : R), (A.V ω).smul r (A.V ω).zero = (A.V ω).zero := fun r => by
      have h' := ((A.V ω).mul_smul r 0 (A.V ω).zero).symm
      rw [(A.V ω).zero_smul, mul_zero, (A.V ω).zero_smul] at h'
      exact h'
    rw [hsmul0, hsmul0]

private theorem scaleSum_iso {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (u uInv : R) (hu : u * uInv = 1) :
    (∀ (x y : HomSum W A.V) (ω : W.Λ),
      evalAt ω (scaleSum A u (mulSum A u x y)) =
        evalAt ω (mulSum A 1 (scaleSum A u x) (scaleSum A u y))) ∧
    (∀ (x : HomSum W A.V) (ω : W.Λ),
      evalAt ω (scaleSum A uInv (scaleSum A u x)) = evalAt ω x ∧
      evalAt ω (scaleSum A u (scaleSum A uInv x)) = evalAt ω x) := by
  constructor
  · intro x y ω
    simp only [scaleSum, mulSum, List.map_flatMap, List.flatMap_map, evalAt_flatMap]
    apply sumMod_map_congr
    intro tx _
    apply sumMod_map_congr
    intro ty _
    exact scaleSum_mul_hom A u tx.1 ty.1 ω tx.2 ty.2
  · intro x ω
    constructor
    · simp only [scaleSum]
      rw [evalAt_map_smul_weight ω (fun nu => uInv ^ W.chi nu),
          evalAt_map_smul_weight ω (fun nu => u ^ W.chi nu),
          ← (A.V ω).mul_smul, ← mul_pow_ring, mul_comm uInv u, hu, one_pow, (A.V ω).one_smul]
    · simp only [scaleSum]
      rw [evalAt_map_smul_weight ω (fun nu => u ^ W.chi nu),
          evalAt_map_smul_weight ω (fun nu => uInv ^ W.chi nu),
          ← (A.V ω).mul_smul, ← mul_pow_ring, hu, one_pow, (A.V ω).one_smul]

/-! ## Section 4: Exact Limit at `q = 0` (Highest-Weight Cartan Product) -/

private theorem evalAt_map_const_count_one {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] {V : W.Λ → RMod R} (ω : W.Λ) (F : ∀ nu : W.Λ, (V nu).carrier) :
    ∀ (l : List W.Λ), l.count ω = 1 →
      evalAt ω (l.map (fun nu => ⟨nu, F nu⟩)) = F ω
  | [], h => by simp at h
  | a :: ts, h => by
    simp only [List.map_cons, evalAt, List.foldr_cons]
    by_cases ha : a = ω
    · subst ha
      simp only [↓reduceDIte]
      have hcnt : ts.count a = 0 := by
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at h
        omega
      have hnotmem : a ∉ ts := List.count_eq_zero.mp hcnt
      have hzero : ∀ (m : List W.Λ), a ∉ m →
          evalAt a (m.map (fun nu => ⟨nu, F nu⟩)) = (V a).zero := by
        intro m hm
        induction m with
        | nil => rfl
        | cons b bs ih =>
          simp only [List.map_cons, evalAt, List.foldr_cons]
          have hne : b ≠ a := fun heq => hm (heq ▸ List.mem_cons_self ..)
          simp only [hne, ↓reduceDIte]
          exact ih (fun hmem => hm (List.mem_cons_of_mem b hmem))
      change (V a).add (F a) (evalAt a (ts.map (fun nu => ⟨nu, F nu⟩))) = F a
      rw [hzero ts hnotmem, (V a).add_zero]
    · simp only [ha, ↓reduceDIte]
      have hcnt : ts.count ω = 1 := by
        have hbeq : (a == ω) = false := beq_false_of_ne ha
        simp only [List.count_cons, hbeq] at h
        exact h
      exact evalAt_map_const_count_one ω F ts hcnt

private theorem limit_q_zero {W : WeightMonoid} {R : Type} [CommRing R]
    [DecidableEq W.Λ] (A : WeightDecompAlg W R) (lam mu : W.Λ)
    (f : (A.V lam).carrier) (g : (A.V mu).carrier) :
    evalAt (W.add lam mu) (mulHom A 0 lam mu f g) = A.proj lam mu (W.add lam mu) f g ∧
    ∀ ω : W.Λ, ω ≠ W.add lam mu → evalAt ω (mulHom A 0 lam mu f g) = (A.V ω).zero := by
  constructor
  · rw [evalAt_mulHom_eq_smul, W.chi_add, Nat.sub_self, pow_zero, (A.V (W.add lam mu)).one_smul]
    exact evalAt_map_const_count_one (W.add lam mu) (fun nu => A.proj lam mu nu f g)
      (A.decomp lam mu) (A.top_count lam mu)
  · intro ω hne
    rw [evalAt_mulHom_eq_smul]
    by_cases hmem : ω ∈ A.decomp lam mu
    · have hle : W.chi ω ≤ W.chi lam + W.chi mu := A.chi_le lam mu ω hmem
      have hlt : W.chi ω < W.chi lam + W.chi mu := by
        rcases Nat.lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso; exact hne (A.top_unique lam mu ω hmem heq)
      have hpos : W.chi lam + W.chi mu - W.chi ω ≠ 0 := by omega
      rw [zero_pow_ring hpos, (A.V ω).zero_smul]
    · have hzero : evalAt ω ((A.decomp lam mu).map (fun nu => ⟨nu, A.proj lam mu nu f g⟩)) =
          (A.V ω).zero := by
        have aux : ∀ (l : List W.Λ), ω ∉ l →
            evalAt ω (l.map (fun nu => ⟨nu, A.proj lam mu nu f g⟩)) = (A.V ω).zero := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a ts ih =>
            simp only [List.map_cons, evalAt, List.foldr_cons]
            have hne' : a ≠ ω := fun heq => hl (heq ▸ List.mem_cons_self ..)
            simp only [hne', ↓reduceDIte]
            exact ih (fun hmem' => hl (List.mem_cons_of_mem a hmem'))
        exact aux (A.decomp lam mu) hmem
      rw [hzero]
      have h' := ((A.V ω).mul_smul ((0 : R) ^ (W.chi lam + W.chi mu - W.chi ω)) 0 (A.V ω).zero).symm
      rw [(A.V ω).zero_smul, mul_zero, (A.V ω).zero_smul] at h'
      exact h'

/-! ## Section 5: Explicit SL₂ Vinberg Degeneration and Segre Cone -/

private theorem tri_flatMap_length (k : Nat) (F : Nat → Nat → SL2Basis) :
    2 * ((List.range k).flatMap (fun j => (List.range (k - j)).map (fun l => F j l))).length =
      k * (k + 1) := by
  induction k generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.length_append,
        List.length_map, List.length_range, Nat.sub_zero]
    have hshift :
        ((List.range m).flatMap (fun x => (List.range (m + 1 - (x + 1))).map (fun l => F (x + 1) l))).length =
        ((List.range m).flatMap (fun x => (List.range (m - x)).map (fun l => F (x + 1) l))).length := by
      have hfun : (fun x => (List.range (m + 1 - (x + 1))).map (fun l => F (x + 1) l)) =
          (fun x => (List.range (m - x)).map (fun l => F (x + 1) l)) := by
        funext x
        have hsub : m + 1 - (x + 1) = m - x := by omega
        rw [hsub]
      rw [hfun]
    rw [Nat.mul_add, hshift, ih (fun j l => F (j + 1) l)]
    have hmul : 2 * (m + 1) + m * (m + 1) = (m + 1) * (m + 1 + 1) := by
      rw [← Nat.add_mul, Nat.add_comm 2 m, Nat.mul_comm]
    exact hmul

private theorem sl2BasisOfDeg_spec (n : Nat) :
    (sl2BasisOfDeg n).length = (n + 1) * (n + 1) ∧
    ∀ b ∈ sl2BasisOfDeg n, b.deg = n := by
  constructor
  · cases n with
    | zero => rfl
    | succ m =>
      simp only [sl2BasisOfDeg, List.length_append]
      have hd := tri_flatMap_length (m + 1 + 1) (fun j k => SL2Basis.dSide j k (m + 1 - j - k))
      have ha := tri_flatMap_length (m + 1) (fun i j => SL2Basis.aSide i j (m - i - j))
      have hsum : 2 * (((List.range (m + 1 + 1)).flatMap (fun j =>
            (List.range (m + 1 + 1 - j)).map (fun k => SL2Basis.dSide j k (m + 1 - j - k)))).length +
          ((List.range (m + 1)).flatMap (fun i =>
            (List.range (m + 1 - i)).map (fun j => SL2Basis.aSide i j (m - i - j)))).length) =
          2 * ((m + 1 + 1) * (m + 1 + 1)) := by
        rw [Nat.mul_add, hd, ha]
        have h1 : (m + 1 + 1) * (m + 1 + 1 + 1) + (m + 1) * (m + 1 + 1) =
            2 * ((m + 1 + 1) * (m + 1 + 1)) := by
          rw [Nat.mul_comm (m + 1) (m + 1 + 1), ← Nat.mul_add]
          have h2 : (m + 1 + 1 + 1) + (m + 1) = 2 * (m + 1 + 1) := by omega
          rw [h2, ← Nat.mul_assoc, Nat.mul_comm (m + 1 + 1) 2, Nat.mul_assoc]
        exact h1
      omega
  · intro b hb
    simp only [sl2BasisOfDeg, List.mem_append] at hb
    rcases hb with hd | ha
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hd
      rcases hd with ⟨j, hj, k, hk, rfl⟩
      simp only [SL2Basis.deg]
      omega
    · cases n with
      | zero => simp at ha
      | succ m =>
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨i, hi, j, hj, rfl⟩
        simp only [SL2Basis.deg]
        omega

private theorem sl2_det_relation (R : Type) [CommRing R] (q : R) (b : SL2Basis) :
    sl2Coeff (mulSL2 q (genA R) (genD R)) b - sl2Coeff (mulSL2 q (genB R) (genC R)) b =
      q * q * sl2Coeff (genOne R) b := by
  simp only [mulSL2, mulSL2Basis, reduceSL2, genA, genB, genC, genD, genOne,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, sl2Coeff, List.foldr_cons, List.foldr_nil,
    one_mul, mul_one, add_zero]
  by_cases h1 : SL2Basis.dSide 1 1 0 = b
  · subst h1
    have hne : SL2Basis.dSide 0 0 0 ≠ SL2Basis.dSide 1 1 0 := by decide
    simp [hne]
  · by_cases h0 : SL2Basis.dSide 0 0 0 = b
    · subst h0
      simp [h1, sub_eq_add_neg]
    · simp [h1, h0]

private theorem sl2Coeff_append {R : Type} [CommRing R] (x y : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (x ++ y) b = sl2Coeff x b + sl2Coeff y b := by
  induction x with
  | nil => simp [sl2Coeff]
  | cons t ts ih =>
    simp only [List.cons_append, sl2Coeff, List.foldr_cons]
    by_cases h : t.2 = b
    · simp only [h, ↓reduceIte]
      change t.1 + sl2Coeff (ts ++ y) b = t.1 + sl2Coeff ts b + sl2Coeff y b
      rw [ih, add_assoc]
    · simp only [h, ↓reduceIte]
      exact ih

private theorem sl2Coeff_map_zero {R : Type} [CommRing R] (x : SL2Lin R) (b : SL2Basis) :
    sl2Coeff (x.map (fun t => ((0 : R), t.2))) b = 0 := by
  induction x with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, sl2Coeff, List.foldr_cons, zero_add]
    by_cases h : t.2 = b
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]; exact ih

private theorem sl2Coeff_reduceSL2_zero {R : Type} [CommRing R] :
    ∀ (A B C D : Nat) (b : SL2Basis),
      sl2Coeff (reduceSL2 (0 : R) A B C D) b =
        if (if D < A then SL2Basis.aSide (A - D - 1) (B + D) (C + D)
            else SL2Basis.dSide (B + A) (C + A) (D - A)) = b
        then 1 else 0
  | 0, B, C, D, b => by
    simp [reduceSL2, sl2Coeff]
  | A + 1, B, C, 0, b => by
    simp [reduceSL2, sl2Coeff]
  | A + 1, B, C, D + 1, b => by
    simp only [reduceSL2, sl2Coeff_append, zero_mul, sl2Coeff_map_zero, add_zero]
    rw [sl2Coeff_reduceSL2_zero A (B + 1) (C + 1) D b]
    by_cases h : D < A
    · have h' : D + 1 < A + 1 := by omega
      simp only [h, h', ↓reduceIte]
      have h1 : A - D - 1 = A + 1 - (D + 1) - 1 := by omega
      have h2 : B + 1 + D = B + (D + 1) := by omega
      have h3 : C + 1 + D = C + (D + 1) := by omega
      rw [h1, h2, h3]
    · have h' : ¬(D + 1 < A + 1) := by omega
      simp only [h, h', ↓reduceIte]
      have h1 : B + 1 + A = B + (A + 1) := by omega
      have h2 : C + 1 + A = C + (A + 1) := by omega
      have h3 : D - A = D + 1 - (A + 1) := by omega
      rw [h1, h2, h3]

private theorem sl2_limit_mul (R : Type) [CommRing R] (b₁ b₂ b : SL2Basis) :
    sl2Coeff (mulSL2Basis (R := R) 0 b₁ b₂) b = if mulSL2Limit b₁ b₂ = b then 1 else 0 := by
  cases b₁ <;> cases b₂ <;> simp only [mulSL2Basis, mulSL2Limit, sl2Coeff_reduceSL2_zero] <;> rfl

private def segreToSL2Fun (m : SegreMon) : SL2Basis :=
  if m.f2 < m.e1 then
    SL2Basis.aSide (m.e1 - m.f2 - 1) m.f2 m.e2
  else
    SL2Basis.dSide m.e1 m.f1 (m.f2 - m.e1)

private theorem segre_monoid_iso :
    ∃ segreToSL2 : SegreMon → SL2Basis,
      (∀ b, segreToSL2 (sl2ToSegre b) = b) ∧
      (∀ m, sl2ToSegre (segreToSL2 m) = m) ∧
      (∀ b₁ b₂, sl2ToSegre (mulSL2Limit b₁ b₂) = (sl2ToSegre b₁).mul (sl2ToSegre b₂)) := by
  refine ⟨segreToSL2Fun, ?_, ?_, ?_⟩
  · intro b
    cases b with
    | aSide i j k =>
      simp only [sl2ToSegre, segreToSL2Fun]
      have h : j < i + 1 + j := by omega
      simp only [h, ↓reduceIte]
      congr 1
      omega
    | dSide j k l =>
      simp only [sl2ToSegre, segreToSL2Fun]
      have h : ¬(j + l < j) := by omega
      simp only [h, ↓reduceIte]
      congr 1
      omega
  · intro m
    rcases m with ⟨e1, e2, f1, f2, bal⟩
    simp only [segreToSL2Fun]
    by_cases h : f2 < e1
    · simp only [h, ↓reduceIte, sl2ToSegre, SegreMon.mk.injEq]
      exact ⟨by omega, trivial, by omega, trivial⟩
    · simp only [h, ↓reduceIte, sl2ToSegre, SegreMon.mk.injEq]
      exact ⟨trivial, by omega, trivial, by omega⟩
  · intro b₁ b₂
    cases b₁ <;> cases b₂ <;> simp only [mulSL2Limit] <;> split <;>
      simp only [sl2ToSegre, SegreMon.mul, SegreMon.mk.injEq] <;>
      exact ⟨by omega, by omega, by omega, by omega⟩

private theorem sl2_spec_geometry (R : Type) [CommRing R] :
    (sl2Eq (0 : R) 0 0 0 0 = 0 ∧ sl2Grad (0 : R) 0 0 0 = (0, 0, 0, 0)) ∧
    ((1 : R) ≠ 0 → ∀ a b c d : R, sl2Eq 1 a b c d = 0 → sl2Grad a b c d ≠ (0, 0, 0, 0)) := by
  constructor
  · simp [sl2Eq, sl2Grad]
  · intro h10 a b c d heq hgrad
    simp only [sl2Grad, Prod.mk.injEq] at hgrad
    rcases hgrad with ⟨hd, hnc, hnb, ha⟩
    simp only [sl2Eq, ha, hd, mul_zero, zero_sub, mul_one] at heq
    have hb : b = 0 := by
      have h := congrArg (fun x => -x) hnb
      simpa using h
    rw [hb, zero_mul, neg_zero, zero_sub] at heq
    have h1 : (1 : R) = 0 := by
      have h := congrArg (fun x => -x) heq
      simpa using h
    exact h10 h1

end OMA.P_mo_346300

theorem OMA.solution : type_of% @OMA.S_mo_346300.main :=
  ⟨fun _ _ _ _ A q =>
      ⟨OMA.P_mo_346300.mulSum_assoc A q,
       OMA.P_mo_346300.mulSum_comm A q,
       OMA.P_mo_346300.mulSum_unit A q⟩,
   fun _ _ _ _ A u uInv hu => OMA.P_mo_346300.scaleSum_iso A u uInv hu,
   fun _ _ _ _ A lam mu f g => OMA.P_mo_346300.limit_q_zero A lam mu f g,
   ⟨OMA.P_mo_346300.sl2BasisOfDeg_spec,
    OMA.P_mo_346300.sl2_det_relation,
    OMA.P_mo_346300.sl2_limit_mul,
    OMA.P_mo_346300.segre_monoid_iso,
    OMA.P_mo_346300.sl2_spec_geometry⟩⟩
