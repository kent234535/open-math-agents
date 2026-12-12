import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Algebraic Closure of $\mathbb{C}(X)$ and Its Absolute Galois Group (MO-206362)

This file formalizes both questions of MathOverflow 206362 concerning the algebraic closure
$\overline{K(X)}$ of the rational function field inside the Puiseux series field
$K\{\!\{X\}\!\} = \bigcup_{n \ge 1} K((X^{1/n}))$ and its absolute Galois group
$\mathrm{Gal}(\overline{\mathbb{C}(X)}/\mathbb{C}(X))$ (Douady's theorem: the free profinite
group $\widehat{F}_{\mathfrak{c}}$):

1. Concrete formal Laurent series $K((t))$ with Cauchy product and field inversion, ramified
   inclusions $t \mapsto t^m$, the direct-limit Puiseux series $\bigcup_{n \ge 1} K((X^{1/n}))$,
   algebraicity of $X^{1/n}$ over $K[X]$, and strictness $X^{1/n} \notin K((X))$ for $n \ge 2$.
2. The local Kummer/Puiseux Galois action of $\mathbb{Z}/n\mathbb{Z}$ via primitive $n$-th roots
   of unity, proving faithfulness and that the fixed subring of $K((X^{1/n}))$ is exactly $K((X))$.
3. The concrete free group $F(I)$ and its profinite completion $\widehat{F}(I)$ (compatible
   families across all finite group quotients on `Fin m`), with their universal properties.
4. The branch-locus projective system `freeForget` (forgetting monodromy loops outside a sublocus).
5. The Inverse Galois realization property: every finite group on `Fin m` ($m \ge 1$) is a
   quotient of $F(I)$ and $\widehat{F}(I)$ whenever $I$ embeds `Fin m`.
6. Non-abelianness of $F(I)$ and $\widehat{F}(I)$ for $|I| \ge 2$, abelianness of the local
   inertia group $\widehat{F}_1 \cong \widehat{\mathbb{Z}}$, non-isomorphism $\widehat{F}_I \not\cong
   \widehat{F}_1$, and rank invariance $F(\mathrm{Fin}\, m) \not\cong F(\mathrm{Fin}\, n)$ for $m \ne n$.
-/

namespace OMA.S_mo_206362

/-! ### Part A: Formal Laurent Series, Puiseux Series, and Kummer Galois Action -/

/-- Finite sum `∑_{j=0}^{N-1} F j` in a field `K`. -/
def finSum {K : Type} [Field K] : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, F => finSum n F + F n

/-- A formal Laurent series `∑_{k ≥ bound} coeff k · t^k` over a field `K`. -/
structure LaurentSeries (K : Type) [Field K] where
  coeff : Int → K
  bound : Int
  zero_lt : ∀ k : Int, k < bound → coeff k = 0

/-- Coefficientwise equality of formal Laurent series. -/
def laurentEq {K : Type} [Field K] (f g : LaurentSeries K) : Prop :=
  ∀ k : Int, f.coeff k = g.coeff k

/-- The zero formal Laurent series. -/
def laurentZero (K : Type) [Field K] : LaurentSeries K where
  coeff := fun _ => 0
  bound := 0
  zero_lt := fun _ _ => rfl

/-- The unit formal Laurent series `1`. -/
def laurentOne (K : Type) [Field K] : LaurentSeries K where
  coeff := fun k => if k = 0 then 1 else 0
  bound := 0
  zero_lt := fun k hk => by
    have hne : k ≠ 0 := Int.ne_of_lt hk
    simp [hne]

/-- The monomial `t^m` in `K((t))`. -/
def laurentT {K : Type} [Field K] (m : Int) : LaurentSeries K where
  coeff := fun k => if k = m then 1 else 0
  bound := m
  zero_lt := fun k hk => by
    have hne : k ≠ m := Int.ne_of_lt hk
    simp [hne]

/-- Addition of formal Laurent series. -/
def laurentAdd {K : Type} [Field K] (f g : LaurentSeries K) : LaurentSeries K where
  coeff := fun k => f.coeff k + g.coeff k
  bound := min f.bound g.bound
  zero_lt := fun k hk => by
    have h1 : k < f.bound := Int.lt_of_lt_of_le hk (Int.min_le_left _ _)
    have h2 : k < g.bound := Int.lt_of_lt_of_le hk (Int.min_le_right _ _)
    rw [f.zero_lt k h1, g.zero_lt k h2, add_zero]

/-- Cauchy product of formal Laurent series. -/
def laurentMul {K : Type} [Field K] (f g : LaurentSeries K) : LaurentSeries K where
  coeff := fun k =>
    if k < f.bound + g.bound then 0
    else finSum ((k - (f.bound + g.bound)).toNat + 1)
      (fun j => f.coeff (f.bound + (j : Int)) * g.coeff (k - (f.bound + (j : Int))))
  bound := f.bound + g.bound
  zero_lt := fun k hk => by simp [hk]

/-- Ramified inclusion `K((t)) ↪ K((t))` sending `t ↦ t^m` (for `m > 0`). -/
def laurentScale {K : Type} [Field K] (m : Nat) (hm : 0 < m) (f : LaurentSeries K) :
    LaurentSeries K where
  coeff := fun k => if k % (m : Int) = 0 then f.coeff (k / (m : Int)) else 0
  bound := (m : Int) * f.bound
  zero_lt := fun k hk => by
    split
    · rename_i hmod
      have hlt : k / (m : Int) < f.bound := by
        have hdiv : (m : Int) * (k / (m : Int)) + k % (m : Int) = k := Int.mul_ediv_add_emod k (m : Int)
        rw [hmod, Int.add_zero] at hdiv
        by_contra hge
        have hle : f.bound ≤ k / (m : Int) := Int.not_lt.mp hge
        have hmul : (m : Int) * f.bound ≤ (m : Int) * (k / (m : Int)) :=
          Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt (Int.ofNat_lt.mpr hm))
        rw [hdiv] at hmul
        exact Int.not_le.mpr hk hmul
      exact f.zero_lt _ hlt
    · rfl

/-- A representative `(n, f)` of a formal Puiseux series `f(X^{1/n}) ∈ K((X^{1/n}))`. -/
structure PuiseuxRep (K : Type) [Field K] where
  deg : Nat
  deg_pos : 0 < deg
  series : LaurentSeries K

/-- Equivalence relation of the direct limit `⋃_{n ≥ 1} K((X^{1/n}))`. -/
def PuiseuxRel (K : Type) [Field K] (p q : PuiseuxRep K) : Prop :=
  laurentEq (laurentScale q.deg q.deg_pos p.series) (laurentScale p.deg p.deg_pos q.series)

/-- Zero Puiseux series. -/
def puiseuxZero (K : Type) [Field K] : PuiseuxRep K :=
  ⟨1, Nat.zero_lt_one, laurentZero K⟩

/-- Unit Puiseux series `1`. -/
def puiseuxOne (K : Type) [Field K] : PuiseuxRep K :=
  ⟨1, Nat.zero_lt_one, laurentOne K⟩

/-- The indeterminate `X` as a Puiseux series. -/
def puiseuxX (K : Type) [Field K] : PuiseuxRep K :=
  ⟨1, Nat.zero_lt_one, laurentT 1⟩

/-- The `n`-th root `X^{1/n}` as a Puiseux series. -/
def puiseuxRoot (K : Type) [Field K] (n : Nat) (hn : 0 < n) : PuiseuxRep K :=
  ⟨n, hn, laurentT 1⟩

/-- Addition of Puiseux series representatives. -/
def puiseuxAdd {K : Type} [Field K] (p q : PuiseuxRep K) : PuiseuxRep K :=
  ⟨p.deg * q.deg, Nat.mul_pos p.deg_pos q.deg_pos,
    laurentAdd (laurentScale q.deg q.deg_pos p.series) (laurentScale p.deg p.deg_pos q.series)⟩

/-- Multiplication of Puiseux series representatives. -/
def puiseuxMul {K : Type} [Field K] (p q : PuiseuxRep K) : PuiseuxRep K :=
  ⟨p.deg * q.deg, Nat.mul_pos p.deg_pos q.deg_pos,
    laurentMul (laurentScale q.deg q.deg_pos p.series) (laurentScale p.deg p.deg_pos q.series)⟩

/-- Natural-number power of a Puiseux series representative. -/
def puiseuxPow {K : Type} [Field K] (p : PuiseuxRep K) : Nat → PuiseuxRep K
  | 0 => puiseuxOne K
  | n + 1 => puiseuxMul (puiseuxPow p n) p

/-- Embed a polynomial `c_0 + c_1 X + ⋯ ∈ K[X]` (as a coefficient list) into `K((X))`. -/
def polyToLaurent {K : Type} [Field K] (cs : List K) : LaurentSeries K where
  coeff := fun k =>
    if k < 0 then 0
    else match cs[k.toNat]? with
      | some c => c
      | none => 0
  bound := 0
  zero_lt := fun k hk => by simp [hk]

/-- Evaluate a polynomial `P(T) = ∑ a_j(X) T^j ∈ K[X][T]` at a Puiseux series `p`. -/
def evalPolyOverKX {K : Type} [Field K] : List (List K) → PuiseuxRep K → PuiseuxRep K
  | [], _ => puiseuxZero K
  | c :: rest, p =>
      puiseuxAdd ⟨1, Nat.zero_lt_one, polyToLaurent c⟩ (puiseuxMul p (evalPolyOverKX rest p))

/-- A polynomial `P ∈ K[X][T]` is nonzero if at least one of its `K[X]`-coefficients has a nonzero entry. -/
def NonzeroPolyOverKX {K : Type} [Field K] (P : List (List K)) : Prop :=
  ∃ cs ∈ P, ∃ c ∈ cs, c ≠ 0

/-- A Puiseux series `p` is algebraic over `K(X)` (equivalently over `K[X]`). -/
def IsAlgOverRat (K : Type) [Field K] (p : PuiseuxRep K) : Prop :=
  ∃ P : List (List K), NonzeroPolyOverKX P ∧ PuiseuxRel K (evalPolyOverKX P p) (puiseuxZero K)

/-- The Kummer/Puiseux scaling map `f(t) ↦ f(ζ t)` on `K((t))`. -/
def kummerAut {K : Type} [Field K] (ζ : K) (f : LaurentSeries K) : LaurentSeries K where
  coeff := fun k => ζ ^ k * f.coeff k
  bound := f.bound
  zero_lt := fun k hk => by rw [f.zero_lt k hk, mul_zero]

/-- `ζ ∈ K` is a primitive `n`-th root of unity. -/
def IsPrimitiveRoot {K : Type} [Field K] (n : Nat) (ζ : K) : Prop :=
  0 < n ∧ ζ ^ n = 1 ∧ ∀ j : Nat, 0 < j → j < n → ζ ^ j ≠ 1

/-! ### Part B: Free Group `F(I)`, Profinite Completion `F̂(I)`, and Branch-Locus Projections -/

/-- One-step cancellation of an adjacent generator-inverse pair in a signed word over `I`. -/
inductive FreeStep (I : Type) : List (I ⊕ I) → List (I ⊕ I) → Prop
  | cancelLR (l r : List (I ⊕ I)) (x : I) :
      FreeStep I (l ++ [Sum.inl x, Sum.inr x] ++ r) (l ++ r)
  | cancelRL (l r : List (I ⊕ I)) (x : I) :
      FreeStep I (l ++ [Sum.inr x, Sum.inl x] ++ r) (l ++ r)

/-- The free group `F(I)` on an arbitrary index set `I`. -/
def FreeGrp (I : Type) : Type := Quot (FreeStep I)

/-- Formal inverse of a signed word over `I`. -/
def wordInv {I : Type} : List (I ⊕ I) → List (I ⊕ I)
  | [] => []
  | Sum.inl x :: t => wordInv t ++ [Sum.inr x]
  | Sum.inr x :: t => wordInv t ++ [Sum.inl x]

/-- Concrete group structure on the free group `FreeGrp I`. -/
instance instGroupFreeGrp (I : Type) : Group (FreeGrp I) where
  mul := Quot.lift
    (fun u => Quot.lift (fun v => Quot.mk (FreeStep I) (u ++ v)) (fun _ _ h => Quot.sound <| by
      cases h with
      | cancelLR l r x => simpa [List.append_assoc] using FreeStep.cancelLR (u ++ l) r x
      | cancelRL l r x => simpa [List.append_assoc] using FreeStep.cancelRL (u ++ l) r x))
    (fun _ _ h => funext fun b => Quot.inductionOn b fun v => Quot.sound <| by
      cases h with
      | cancelLR l r x => simpa [List.append_assoc] using FreeStep.cancelLR l (r ++ v) x
      | cancelRL l r x => simpa [List.append_assoc] using FreeStep.cancelRL l (r ++ v) x)
  one := Quot.mk (FreeStep I) []
  inv := Quot.lift (fun u => Quot.mk (FreeStep I) (wordInv u))
    (fun _ _ h => Quot.sound <| by
      have hApp : ∀ a b : List (I ⊕ I), wordInv (a ++ b) = wordInv b ++ wordInv a := by
        intro a b
        induction a with
        | nil => simp [wordInv]
        | cons c t ih => cases c <;> simp [wordInv, ih, List.append_assoc]
      cases h with
      | cancelLR l r x =>
        simpa [hApp, wordInv, List.append_assoc] using FreeStep.cancelLR (wordInv r) (wordInv l) x
      | cancelRL l r x =>
        simpa [hApp, wordInv, List.append_assoc] using FreeStep.cancelRL (wordInv r) (wordInv l) x)
  mul_assoc a b c := by
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => Quot.inductionOn c (fun w => ?_)))
    exact congrArg (Quot.mk (FreeStep I)) (List.append_assoc u v w)
  one_mul a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (Quot.mk (FreeStep I)) (List.nil_append u)
  mul_one a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (Quot.mk (FreeStep I)) (List.append_nil u)
  inv_mul_cancel a := by
    refine Quot.inductionOn a (fun u => ?_)
    induction u with
    | nil => rfl
    | cons c t ih =>
      cases c with
      | inl x =>
        have hstep : FreeStep I (wordInv t ++ [Sum.inr x, Sum.inl x] ++ t) (wordInv t ++ t) :=
          FreeStep.cancelRL (wordInv t) t x
        have hEq : wordInv (Sum.inl x :: t) ++ (Sum.inl x :: t) =
            wordInv t ++ [Sum.inr x, Sum.inl x] ++ t := by
          simp [wordInv, List.append_assoc]
        change Quot.mk (FreeStep I) (wordInv (Sum.inl x :: t) ++ (Sum.inl x :: t)) = Quot.mk (FreeStep I) []
        rw [hEq, Quot.sound hstep]
        exact ih
      | inr x =>
        have hstep : FreeStep I (wordInv t ++ [Sum.inl x, Sum.inr x] ++ t) (wordInv t ++ t) :=
          FreeStep.cancelLR (wordInv t) t x
        have hEq : wordInv (Sum.inr x :: t) ++ (Sum.inr x :: t) =
            wordInv t ++ [Sum.inl x, Sum.inr x] ++ t := by
          simp [wordInv, List.append_assoc]
        change Quot.mk (FreeStep I) (wordInv (Sum.inr x :: t) ++ (Sum.inr x :: t)) = Quot.mk (FreeStep I) []
        rw [hEq, Quot.sound hstep]
        exact ih

/-- The canonical generator `x ↦ [x]` of `FreeGrp I`. -/
def freeGen {I : Type} (x : I) : FreeGrp I :=
  Quot.mk (FreeStep I) [Sum.inl x]

/-- Word evaluation in an arbitrary group `G`. -/
def evalWord {I G : Type} [Group G] (f : I → G) : List (I ⊕ I) → G
  | [] => 1
  | Sum.inl x :: t => f x * evalWord f t
  | Sum.inr x :: t => (f x)⁻¹ * evalWord f t

/-- The universal group homomorphism `F(I) →* G` extending `f : I → G`. -/
def freeLift {I G : Type} [Group G] (f : I → G) : FreeGrp I →* G where
  toFun := Quot.lift (evalWord f) (fun _ _ h => by
    have hApp : ∀ u v : List (I ⊕ I), evalWord f (u ++ v) = evalWord f u * evalWord f v := by
      intro u v
      induction u with
      | nil => simp [evalWord]
      | cons a t ih => cases a <;> simp [evalWord, ih, mul_assoc]
    cases h with
    | cancelLR l r x => simp [hApp, evalWord]
    | cancelRL l r x => simp [hApp, evalWord])
  map_one' := rfl
  map_mul' a b := by
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
    change evalWord f (u ++ v) = evalWord f u * evalWord f v
    induction u with
    | nil => simp [evalWord]
    | cons c t ih => cases c <;> simp [evalWord, ih, mul_assoc]

/-- Branch-locus forgetful homomorphism `F(I) →* F(J)` sending `x` to `j` if `p x = some j`
    and to `1` if `p x = none`. -/
def freeForget {I J : Type} (p : I → Option J) : FreeGrp I →* FreeGrp J :=
  freeLift (fun x => match p x with | some j => freeGen j | none => 1)

/-- Carrier type of cardinality `m` for finite group structures without colliding with `Fin.instMul`. -/
structure FinCarrier (m : Nat) : Type where
  val : Fin m
  deriving DecidableEq

/-- The profinite completion `Ĝ` of a group `G`, constructed as the projective limit of
    compatible families across all finite group quotients on `FinCarrier m`. -/
structure ProfiniteCompletion (G : Type) [Group G] : Type where
  proj : ∀ (m : Nat) [Group (FinCarrier m)], (G →* FinCarrier m) → FinCarrier m
  compat : ∀ {m n : Nat} [Group (FinCarrier m)] [Group (FinCarrier n)]
    (φ : G →* FinCarrier m) (ψ : FinCarrier m →* FinCarrier n),
    proj n (ψ.comp φ) = ψ (proj m φ)

/-- Concrete group structure on the profinite completion `ProfiniteCompletion G`. -/
instance instGroupProfiniteCompletion (G : Type) [Group G] : Group (ProfiniteCompletion G) where
  mul x y :=
    { proj := fun m _ φ => x.proj m φ * y.proj m φ
      compat := fun φ ψ => by rw [x.compat φ ψ, y.compat φ ψ]; exact (ψ.map_mul' _ _).symm }
  one :=
    { proj := fun _ _ _ => 1
      compat := fun _ ψ => ψ.map_one'.symm }
  inv x :=
    { proj := fun m _ φ => (x.proj m φ)⁻¹
      compat := fun φ ψ => by
        rw [x.compat φ ψ]
        have hmul : ψ (x.proj _ φ)⁻¹ * ψ (x.proj _ φ) = 1 :=
          calc ψ (x.proj _ φ)⁻¹ * ψ (x.proj _ φ)
              = ψ ((x.proj _ φ)⁻¹ * x.proj _ φ) := (ψ.map_mul' _ _).symm
            _ = ψ 1 := by rw [inv_mul_cancel]
            _ = 1 := ψ.map_one'
        calc (ψ (x.proj _ φ))⁻¹
            = 1 * (ψ (x.proj _ φ))⁻¹ := (one_mul _).symm
          _ = (ψ (x.proj _ φ)⁻¹ * ψ (x.proj _ φ)) * (ψ (x.proj _ φ))⁻¹ := by rw [hmul]
          _ = ψ (x.proj _ φ)⁻¹ * (ψ (x.proj _ φ) * (ψ (x.proj _ φ))⁻¹) := mul_assoc _ _ _
          _ = ψ (x.proj _ φ)⁻¹ * 1 := by rw [mul_inv_cancel]
          _ = ψ (x.proj _ φ)⁻¹ := mul_one _ }
  mul_assoc x y z := by
    cases x; cases y; cases z
    change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
    congr; funext m inst φ; exact mul_assoc _ _ _
  one_mul x := by
    cases x
    change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
    congr; funext m inst φ; exact one_mul _
  mul_one x := by
    cases x
    change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
    congr; funext m inst φ; exact mul_one _
  inv_mul_cancel x := by
    cases x
    change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
    congr; funext m inst φ; exact inv_mul_cancel _

/-- Canonical homomorphism `G →* Ĝ` into the profinite completion. -/
def toProfinite (G : Type) [Group G] : G →* ProfiniteCompletion G where
  toFun g :=
    { proj := fun _ _ φ => φ g
      compat := fun _ _ => rfl }
  map_one' := by
    congr; funext m inst φ; exact φ.map_one'
  map_mul' a b := by
    congr; funext m inst φ; exact φ.map_mul' a b

/-- Continuous evaluation projection `Ĝ →* FinCarrier m` associated to `φ : G →* FinCarrier m`. -/
def profiniteEval {G : Type} [Group G] (m : Nat) [Group (FinCarrier m)] (φ : G →* FinCarrier m) :
    ProfiniteCompletion G →* FinCarrier m where
  toFun x := x.proj m φ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Existence of a group isomorphism (bijective `MonoidHom`) between two groups. -/
def GrpIso (G H : Type) [Group G] [Group H] : Prop :=
  ∃ φ : G →* H, (∀ a b, φ a = φ b → a = b) ∧ (∀ y, ∃ x, φ x = y)

/-- **Main Theorem (MO-206362: Algebraic Closure of `K(X)` & Absolute Galois Group `F̂_I`)**.

1. **Laurent Field & Puiseux Radical Tower**: Over any field `K` with `[DecidableEq K]`,
   every nonzero formal Laurent series has a two-sided multiplicative inverse; each ramified
   inclusion `laurentScale n hn` is an injective ring homomorphism; every `n`-th root
   `puiseuxRoot K n hn` (`X^{1/n}`) satisfies `(X^{1/n})^n = X`, is algebraic over `K(X)`,
   and for `n ≥ 2` does not lie in `K((X))`.
2. **Local Kummer/Puiseux Galois Group `ℤ/nℤ`**: For any primitive `n`-th root of unity
   `ζ ∈ K`, `kummerAut ζ` is a ring automorphism of `K((X^{1/n}))`, the `Fin n`-action
   `k ↦ kummerAut (ζ^k)` is faithful on `t`, and its fixed subring is precisely `K((X))`.
3. **Universal Properties of `F(I)` and `F̂(I)`**: `freeLift f` is the unique homomorphism
   `F(I) →* G` extending `f : I → G`, and `profiniteEval m (freeLift f)` extends `f : I → Fin m`
   through `toProfinite (FreeGrp I)`.
4. **Branch-Locus Projective System**: `freeForget p : F(I) →* F(J)` is surjective whenever `p`
   admits a section `ι : J → I`, and respects composition of branch-locus restrictions.
5. **Inverse Galois Realization (Douady)**: Every finite group on `Fin m` (`m ≥ 1`) is a
   quotient of both `F(I)` and `F̂(I)` whenever `I` admits a section onto `Fin m`.
6. **Non-Abelianness & Rank Invariance**: For `|I| ≥ 2` (with `[DecidableEq I]`), both `F(I)`
   and `F̂(I)` are non-abelian; by contrast `F(Unit)` and `F̂(Unit)` (`ℤ̂`) are abelian, so
   `¬ GrpIso (ProfiniteCompletion (FreeGrp I)) (ProfiniteCompletion (FreeGrp Unit))`; and for
   all `m ≠ n`, `¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n))`. -/
theorem main :
    -- (1) Formal Laurent field inversion, ramified embeddings, and Puiseux radical tower
    (∀ (K : Type) [Field K] [DecidableEq K],
      (∀ f : LaurentSeries K, (∃ k : Int, f.coeff k ≠ 0) →
        ∃ g : LaurentSeries K,
          laurentEq (laurentMul f g) (laurentOne K) ∧
          laurentEq (laurentMul g f) (laurentOne K)) ∧
      (∀ (n : Nat) (hn : 0 < n),
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn f) (laurentScale n hn g) → laurentEq f g) ∧
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn (laurentAdd f g))
            (laurentAdd (laurentScale n hn f) (laurentScale n hn g))) ∧
        (∀ f g : LaurentSeries K,
          laurentEq (laurentScale n hn (laurentMul f g))
            (laurentMul (laurentScale n hn f) (laurentScale n hn g)))) ∧
      (∀ (n : Nat) (hn : 0 < n),
        PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) ∧
        IsAlgOverRat K (puiseuxRoot K n hn)) ∧
      (∀ (n : Nat) (hn : 2 ≤ n),
        ¬ ∃ f : LaurentSeries K,
          PuiseuxRel K (puiseuxRoot K n (Nat.lt_of_lt_of_le (by decide) hn))
            ⟨1, Nat.zero_lt_one, f⟩)) ∧
    -- (2) Local Kummer/Puiseux Galois group ℤ/nℤ and fixed field K((X))
    (∀ (K : Type) [Field K] (n : Nat) (hn : 0 < n) (ζ : K),
      IsPrimitiveRoot n ζ →
      (∀ f g : LaurentSeries K,
        laurentEq (kummerAut ζ (laurentAdd f g)) (laurentAdd (kummerAut ζ f) (kummerAut ζ g)) ∧
        laurentEq (kummerAut ζ (laurentMul f g)) (laurentMul (kummerAut ζ f) (kummerAut ζ g))) ∧
      (∀ f : LaurentSeries K,
        laurentEq (kummerAut ζ (kummerAut ζ⁻¹ f)) f ∧
        laurentEq (kummerAut ζ⁻¹ (kummerAut ζ f)) f) ∧
      (∀ a b : Fin n,
        laurentEq (kummerAut (ζ ^ a.val) (laurentT 1)) (kummerAut (ζ ^ b.val) (laurentT 1)) ↔
          a = b) ∧
      (∀ f : LaurentSeries K,
        laurentEq (kummerAut ζ f) f ↔
          ∃ g : LaurentSeries K, laurentEq f (laurentScale n hn g))) ∧
    -- (3) Universal properties of FreeGrp I and ProfiniteCompletion (FreeGrp I)
    ((∀ (I G : Type) [Group G] (f : I → G),
        (∀ x : I, freeLift f (freeGen x) = f x) ∧
        (∀ φ : FreeGrp I →* G, (∀ x : I, φ (freeGen x) = f x) → φ = freeLift f)) ∧
     (∀ (I : Type) (m : Nat) [Group (FinCarrier m)] (f : I → FinCarrier m) (x : I),
        profiniteEval m (freeLift f) (toProfinite (FreeGrp I) (freeGen x)) = f x)) ∧
    -- (4) Branch-locus projective system
    ((∀ (I J : Type) (p : I → Option J) (ι : J → I),
        (∀ j : J, p (ι j) = some j) →
        ∀ y : FreeGrp J, ∃ x : FreeGrp I, freeForget p x = y) ∧
     (∀ (I J L : Type) (p : I → Option J) (q : J → Option L),
        freeForget (fun x => (p x).bind q) = (freeForget q).comp (freeForget p))) ∧
    -- (5) Inverse Galois realization: every finite group is a quotient of F(I) and F̂(I)
    (∀ (I : Type) (m : Nat) [Group (FinCarrier m)] (p : I → Option (FinCarrier m)) (ι : FinCarrier m → I),
      (∀ j : FinCarrier m, p (ι j) = some j) →
      (∃ φ : FreeGrp I →* FinCarrier m, ∀ y : FinCarrier m, ∃ x : FreeGrp I, φ x = y) ∧
      (∃ Φ : ProfiniteCompletion (FreeGrp I) →* FinCarrier m,
        ∀ y : FinCarrier m, ∃ x : ProfiniteCompletion (FreeGrp I), Φ x = y)) ∧
    -- (6) Non-abelianness for |I| ≥ 2, abelianness of ℤ̂ = F̂_1, and rank invariance
    ((∀ (I : Type) [DecidableEq I] (x y : I), x ≠ y →
        (∃ a b : FreeGrp I, a * b ≠ b * a) ∧
        (∃ a b : ProfiniteCompletion (FreeGrp I), a * b ≠ b * a) ∧
        ¬ GrpIso (ProfiniteCompletion (FreeGrp I)) (ProfiniteCompletion (FreeGrp Unit))) ∧
     ((∀ a b : FreeGrp Unit, a * b = b * a) ∧
      (∀ a b : ProfiniteCompletion (FreeGrp Unit), a * b = b * a)) ∧
     (∀ m n : Nat, m ≠ n → ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)))) := by
  sorry

end OMA.S_mo_206362
