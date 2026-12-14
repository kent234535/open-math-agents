import Mathlib.Logic.Basic

namespace OMA.S_mo_130132

/-- Coweight lattice `X_*(T) = ℤ^r` of a split reductive group of rank `r`
(equivalently, the weight lattice `X^*(T̂)` of the Langlands dual torus `T̂`). -/
abbrev Weight (r : Nat) := Fin r → Int

/-- Zero coweight in `ℤ^r`. -/
def wZero (r : Nat) : Weight r := fun _ => 0

/-- Addition of coweights in `ℤ^r`. -/
def wAdd {r : Nat} (x y : Weight r) : Weight r := fun i => x i + y i

/-- Negation of a coweight in `ℤ^r`. -/
def wNeg {r : Nat} (x : Weight r) : Weight r := fun i => -(x i)

/-- Subtraction of coweights in `ℤ^r`. -/
def wSub {r : Nat} (x y : Weight r) : Weight r := fun i => x i - y i

/-- Sum of a finite list of coweights in `ℤ^r`. -/
def wSum {r : Nat} : List (Weight r) → Weight r
  | [] => wZero r
  | x :: xs => wAdd x (wSum xs)

/-- Decidable equality on `Weight r = Fin r → Int`. -/
def wEqBool {r : Nat} (x y : Weight r) : Bool :=
  (List.finRange r).all (fun i => decide (x i = y i))

/-- Membership test for a coweight in a finite list of coweights. -/
def wMem {r : Nat} (x : Weight r) (l : List (Weight r)) : Bool :=
  l.any (fun y => wEqBool y x)

/-- Sum of a list of rational numbers. -/
def ratSum : List Rat → Rat
  | [] => 0
  | a :: as => a + ratSum as

/-- Product of a list of rational numbers. -/
def ratProd : List Rat → Rat
  | [] => 1
  | a :: as => a * ratProd as

/-- Natural-number power of a rational number. -/
def ratNPow (a : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => a * ratNPow a n

/-- Integer power of a rational number (`a^n` for `n : Int`). -/
def ratZPow (a : Rat) : Int → Rat
  | Int.ofNat n => ratNPow a n
  | Int.negSucc n => (ratNPow a (n + 1))⁻¹

/-- Positive roots of `posRoots` that remain positive under `act w`. -/
def posPart {r : Nat} {W : Type} (posRoots : List (Weight r))
    (act : W → Weight r → Weight r) (w : W) : List (Weight r) :=
  posRoots.filter (fun α => wMem (act w α) posRoots)

/-- Positive roots of `posRoots` sent to negative roots under `act w`. -/
def negPart {r : Nat} {W : Type} (posRoots : List (Weight r))
    (act : W → Weight r → Weight r) (w : W) : List (Weight r) :=
  posRoots.filter (fun α => !(wMem (act w α) posRoots))

/-- Combinatorial root-system data for a split reductive group `G` of rank `r`:
the finite Weyl group `W`, its linear action on the coweight lattice `X_*(T) = ℤ^r`,
the positive coroots `Φ^+ ⊂ X_*(T)` (= positive roots of the dual group `Ĝ`),
and the integer pairing `modExp λ = ⟨λ, 2ρ⟩` governing the modulus character
`δ_B(ϖ^λ)^{1/2} = q_0^{-⟨λ, 2ρ⟩}` where `q = q_0^2` is the residue field cardinality. -/
structure SplitRootSystem (r : Nat) where
  W : Type
  weylElems : List W
  mul : W → W → W
  posRoots : List (Weight r)
  act : W → Weight r → Weight r
  act_add : ∀ w x y, act w (wAdd x y) = wAdd (act w x) (act w y)
  act_mul : ∀ u w x, act (mul u w) x = act u (act w x)
  mul_perm : ∀ u, List.Perm (weylElems.map (mul u)) weylElems
  act_perm_pos : ∀ w,
    List.Perm
      ((posPart posRoots act w).map (act w) ++
        (negPart posRoots act w).map (fun α => wNeg (act w α)))
      posRoots
  modExp : Weight r → Int
  modExp_zero : modExp (wZero r) = 0

/-- A Satake parameter `t ∈ T̂(ℚ)` modeled as a multiplicative character
`t : X_*(T) → ℚˣ` on the coweight lattice. -/
structure SatakeParam (r : Nat) where
  val : Weight r → Rat
  val_ne_zero : ∀ x, val x ≠ 0
  val_add : ∀ x y, val (wAdd x y) = val x * val y

/-- Weyl group action on Satake parameters: `(u · t)(x) = t(u(x))`. -/
def actSatake {r : Nat} (R : SplitRootSystem r) (u : R.W) (t : SatakeParam r) :
    SatakeParam r where
  val := fun x => t.val (R.act u x)
  val_ne_zero := fun x => t.val_ne_zero (R.act u x)
  val_add := fun x y => by
    rw [R.act_add, t.val_add]

/-- Sum of positive roots `2ρ = ∑_{α ∈ Φ^+} α ∈ ℤ^r`. -/
def twoRho {r : Nat} (R : SplitRootSystem r) : Weight r :=
  wSum R.posRoots

/-- Inversion-set sum `δ(w) = ∑_{α ∈ Φ^+, w(α) ∈ -Φ^+} (-w(α)) ∈ ℤ^r`,
which satisfies `2 δ(w) = 2ρ - w(2ρ)` (so `δ(w) = ρ - w(ρ)` even when `ρ ∉ ℤ^r`). -/
def deltaWeight {r : Nat} (R : SplitRootSystem r) (w : R.W) : Weight r :=
  wSum ((negPart R.posRoots R.act w).map (fun α => wNeg (R.act w α)))

/-- Sign `ε(w) = (-1)^{|Inv(w)|}` of a Weyl group element `w`. -/
def weylSign {r : Nat} (R : SplitRootSystem r) (w : R.W) : Rat :=
  ratNPow (-1) (negPart R.posRoots R.act w).length

/-- Weyl denominator in product form: `Δ(t) = ∏_{α ∈ Φ^+} (1 - t(-α))`. -/
def weylDenomProd {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r) : Rat :=
  ratProd (R.posRoots.map (fun α => 1 - t.val (wNeg α)))

/-- Weyl-translated denominator `w(Δ(t)) = ∏_{α ∈ Φ^+} (1 - t(-w(α)))`. -/
def weylDenomProdAct {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r) (w : R.W) : Rat :=
  ratProd (R.posRoots.map (fun α => 1 - t.val (wNeg (R.act w α))))

/-- Weyl denominator in alternating-sum form: `∑_{w ∈ W} ε(w) t(-δ(w))`. -/
def weylDenomSum {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r) : Rat :=
  ratSum (R.weylElems.map (fun w => weylSign R w * t.val (wNeg (deltaWeight R w))))

/-- Weyl character numerator: `∑_{w ∈ W} ε(w) t(w(λ) - δ(w))`. -/
def weylNumSum {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r) (lam : Weight r) : Rat :=
  ratSum (R.weylElems.map (fun w => weylSign R w * t.val (wSub (R.act w lam) (deltaWeight R w))))

/-- Weyl character `χ_λ(t) = (∑_{w ∈ W} ε(w) t(w(λ) - δ(w))) / (∑_{w ∈ W} ε(w) t(-δ(w)))`
of the irreducible representation of `Ĝ` with highest weight `λ` evaluated at `t`. -/
def weylCharacter {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r) (lam : Weight r) : Rat :=
  weylNumSum R t lam / weylDenomSum R t

/-- Square root of the Borel modulus character `δ_B(ϖ^λ)^{1/2} = q_0^{-⟨λ, 2ρ⟩}`
where `q = q_0^2`. -/
def modSqrt {r : Nat} (R : SplitRootSystem r) (q0 : Rat) (lam : Weight r) : Rat :=
  ratZPow q0 (-(R.modExp lam))

/-- Gindikin-Karpelevich / Casselman-Shalika normalization factor
`c_{GK}(q, t) = ∏_{α ∈ Φ^+} (1 - q^{-1} t(-α))` with `q = q_0^2`. -/
def gkFactor {r : Nat} (R : SplitRootSystem r) (q0 : Rat) (t : SatakeParam r) : Rat :=
  ratProd (R.posRoots.map (fun α => 1 - (q0 * q0)⁻¹ * t.val (wNeg α)))

/-- The Weyl-orbit sum appearing in the Casselman-Shalika formula:
`∑_{w ∈ W} t(w(λ)) / ∏_{α ∈ Φ^+} (1 - t(-w(α)))`. -/
def casselmanShalikaSum {r : Nat} (R : SplitRootSystem r) (t : SatakeParam r)
    (lam : Weight r) : Rat :=
  ratSum (R.weylElems.map (fun w => t.val (R.act w lam) / weylDenomProdAct R t w))

/-- Unnormalized Casselman-Shalika spherical Whittaker function `W_t(ϖ^λ)`
for dominant coweight `λ`. -/
def casselmanShalikaRaw {r : Nat} (R : SplitRootSystem r) (q0 : Rat) (t : SatakeParam r)
    (lam : Weight r) : Rat :=
  modSqrt R q0 lam * gkFactor R q0 t * casselmanShalikaSum R t lam

/-- Normalized spherical Whittaker function `W̃_t(ϖ^λ) = W_t(ϖ^λ) / W_t(1)`
satisfying `W̃_t(1) = 1`. -/
def casselmanShalikaNorm {r : Nat} (R : SplitRootSystem r) (q0 : Rat) (t : SatakeParam r)
    (lam : Weight r) : Rat :=
  casselmanShalikaRaw R q0 t lam / casselmanShalikaRaw R q0 t (wZero r)

/-- Explicit 2-dimensional coweight `(a, b) ∈ ℤ^2` for `GL_2`. -/
def vec2 (a b : Int) : Weight 2 := fun i =>
  match i.1 with
  | 0 => a
  | _ => b

/-- Explicit 3-dimensional coweight `(a, b, c) ∈ ℤ^3` for `GL_3`. -/
def vec3 (a b c : Int) : Weight 3 := fun i =>
  match i.1 with
  | 0 => a
  | 1 => b
  | _ => c

/-- Explicit `GL_2` Schur polynomial `s_{(a, b)}(t_1, t_2) = ∑_{k=0}^{a-b} t_1^{a-k} t_2^{b+k}`
for a dominant coweight `a ≥ b`. -/
def gl2Schur (t1 t2 : Rat) (a b : Int) : Rat :=
  ratSum ((List.range ((a - b).toNat + 1)).map
    (fun (k : Nat) => ratZPow t1 (a - Int.ofNat k) * ratZPow t2 (b + Int.ofNat k)))

/-- Main theorem for `mo-130132` (*Casselman-Shalika formula for split reductive groups*):
1. **Inversion-sum and twisted Weyl denominator equivariance**: For any split root system
   `R`, any Satake parameter `t`, and any `w ∈ W`, the inversion sum satisfies
   `2 δ(w) = 2ρ - w(2ρ)` and the Weyl denominator transforms by
   `∏_{α ∈ Φ^+} (1 - t(-w(α))) = ε(w) t(δ(w)) ∏_{α ∈ Φ^+} (1 - t(-α))`.
2. **Casselman-Shalika–Weyl character evaluation in terms of the Satake parameter**:
   Whenever the Weyl denominator identity holds with `Δ(t) ≠ 0`, the Casselman-Shalika
   Weyl-orbit sum equals the Weyl character `χ_λ(t)`, so
   `W_t(ϖ^λ) = δ_B(ϖ^λ)^{1/2} · c_{GK}(q, t) · χ_λ(t)`,
   `W_t(1) = c_{GK}(q, t)`, the normalized Whittaker function evaluates to
   `W̃_t(ϖ^λ) = δ_B(ϖ^λ)^{1/2} · χ_λ(t)`, and `W̃_t(ϖ^λ)` is `W`-invariant in `t`.
3. **Explicit `GL_2` instantiation (type `A_1`)**: Constructing the `GL_2` root system
   from first principles, proving its Weyl denominator identity, and evaluating
   `W̃_{(t_1, t_2)}(ϖ^{(a, b)}) = q_0^{-(a-b)} ∑_{k=0}^{a-b} t_1^{a-k} t_2^{b+k}`
   for every regular Satake parameter `(t_1, t_2)` and every dominant coweight `a ≥ b`.
4. **Explicit `GL_3` instantiation (type `A_2`, `|W| = 6`)**: Constructing the full `S_3`
   root system of `GL_3`, proving its 6-term Weyl denominator identity, and evaluating
   `W̃_{(t_1, t_2, t_3)}(ϖ^{(1, 0, 0)}) = q_0^{-2} (t_1 + t_2 + t_3)` and
   `W̃_{(t_1, t_2, t_3)}(ϖ^{(1, 1, 0)}) = q_0^{-2} (t_1 t_2 + t_2 t_3 + t_1 t_3)`. -/
theorem main :
    -- Part 1: Inversion-sum identity and twisted W-equivariance of the Weyl denominator
    (∀ (r : Nat) (R : SplitRootSystem r) (t : SatakeParam r) (w : R.W),
      wAdd (deltaWeight R w) (deltaWeight R w) = wSub (twoRho R) (R.act w (twoRho R)) ∧
      weylDenomProdAct R t w = weylSign R w * t.val (deltaWeight R w) * weylDenomProd R t) ∧
    -- Part 2: Casselman-Shalika = δ_B^{1/2} · c_GK · χ_λ(t), normalization at λ = 0, and W-invariance
    (∀ (r : Nat) (R : SplitRootSystem r) (t : SatakeParam r) (q0 : Rat) (lam : Weight r),
      weylDenomSum R t = weylDenomProd R t →
      weylDenomProd R t ≠ 0 →
      casselmanShalikaSum R t lam = weylCharacter R t lam ∧
      casselmanShalikaRaw R q0 t lam =
        modSqrt R q0 lam * gkFactor R q0 t * weylCharacter R t lam ∧
      weylCharacter R t (wZero r) = 1 ∧
      casselmanShalikaRaw R q0 t (wZero r) = gkFactor R q0 t ∧
      (gkFactor R q0 t ≠ 0 →
        casselmanShalikaNorm R q0 t lam = modSqrt R q0 lam * weylCharacter R t lam) ∧
      (∀ u : R.W, gkFactor R q0 t ≠ 0 → gkFactor R q0 (actSatake R u t) ≠ 0 →
        casselmanShalikaNorm R q0 (actSatake R u t) lam = casselmanShalikaNorm R q0 t lam)) ∧
    -- Part 3: Concrete GL_2 (type A_1) root system, Weyl denominator, and Schur evaluation
    (∃ R2 : SplitRootSystem 2,
      R2.weylElems.length = 2 ∧
      R2.posRoots = [vec2 1 (-1)] ∧
      (∀ lam, R2.modExp lam = lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩) ∧
      ∀ (t1 t2 q0 : Rat), t1 ≠ 0 → t2 ≠ 0 → t1 ≠ t2 →
        ∃ t : SatakeParam 2,
          (∀ x, t.val x = ratZPow t1 (x ⟨0, by omega⟩) * ratZPow t2 (x ⟨1, by omega⟩)) ∧
          weylDenomSum R2 t = weylDenomProd R2 t ∧
          (gkFactor R2 q0 t ≠ 0 →
            ∀ (a b : Int), b ≤ a →
              casselmanShalikaNorm R2 q0 t (vec2 a b) =
                ratZPow q0 (-(a - b)) * gl2Schur t1 t2 a b)) ∧
    -- Part 4: Concrete GL_3 (type A_2, S_3) root system, 6-term Weyl denominator, and fundamental evaluations
    (∃ R3 : SplitRootSystem 3,
      R3.weylElems.length = 6 ∧
      R3.posRoots = [vec3 1 (-1) 0, vec3 0 1 (-1), vec3 1 0 (-1)] ∧
      (∀ lam, R3.modExp lam = 2 * (lam ⟨0, by omega⟩ - lam ⟨2, by omega⟩)) ∧
      ∀ (t1 t2 t3 q0 : Rat), t1 ≠ 0 → t2 ≠ 0 → t3 ≠ 0 →
        t1 ≠ t2 → t2 ≠ t3 → t1 ≠ t3 →
        ∃ t : SatakeParam 3,
          (∀ x, t.val x =
            ratZPow t1 (x ⟨0, by omega⟩) *
            ratZPow t2 (x ⟨1, by omega⟩) *
            ratZPow t3 (x ⟨2, by omega⟩)) ∧
          weylDenomSum R3 t = weylDenomProd R3 t ∧
          (gkFactor R3 q0 t ≠ 0 →
            casselmanShalikaNorm R3 q0 t (vec3 1 0 0) =
              ratZPow q0 (-2) * (t1 + t2 + t3) ∧
            casselmanShalikaNorm R3 q0 t (vec3 1 1 0) =
              ratZPow q0 (-2) * (t1 * t2 + t2 * t3 + t1 * t3))) := by
  sorry

end OMA.S_mo_130132
