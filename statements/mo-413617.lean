import Mathlib.Logic.Basic

/-!
# Counting Elliptic Curves over Finite Fields with a Prescribed Number of Points (`mo-413617`)

Deuring's classical formula states that the number of short Weierstrass elliptic curves
over a prime field $\mathbb{F}_p$ ($p \ge 5$) with exactly $N = p + 1 - t$ rational points is
$$\frac{p - 1}{2} H\bigl((p + 1 - N)^2 - 4p\bigr),$$
where $H(D)$ is the Hurwitz–Kronecker class number.

This formalizes the prime-power generalization (Waterhouse 1969, Schoof 1987 Theorem 4.6):

1. **General Weierstrass geometry and automorphism bridge over any field $K$ of
   characteristic $\neq 2, 3$**:
   - The singular Weierstrass locus $4A^3 + 27B^2 = 0$ is in bijection with $K$ via
     $t \mapsto (-3t^2, 2t^3)$ (hence over $\mathbb{F}_q$ there are exactly $q(q - 1)$
     nonsingular short Weierstrass models).
   - Scaling $(A, B) \mapsto (u^4 A, u^6 B)$ for $u \in K^\times$ preserves nonsingularity
     and induces a bijection $(x, y) \mapsto (u^2 x, u^3 y)$ on affine rational points.
   - The stabilizer $\mathrm{Aut}_K(E_{A,B}) = \{u \in K^\times \mid u^4 A = A,\; u^6 B = B\}$
     is characterized by $u^2 = 1$ (generic), $u^4 = 1$ ($B = 0$), and $u^6 = 1$ ($A = 0$),
     yielding the exact factor $\frac{q - 1}{2} \cdot \frac{2}{\#\mathrm{Aut}(E)}$ between
     Weierstrass equations and weighted isomorphism classes.

2. **Exact Deuring formula over the prime field $\mathbb{F}_5$**:
   Defining $6 \cdot H(D)$ directly from reduced positive-definite binary quadratic forms
   $(a, b, c)$ of discriminant $D = b^2 - 4ac < 0$, every trace $t \in [-4, 4]$ satisfies
   $12 \cdot \#\mathcal{W}_{6 - t}(\mathbb{F}_5) = (5 - 1) \cdot 6 H(t^2 - 20)$.

3. **Prime-power generalization and supersingular obstruction over $\mathbb{F}_{25} = \mathbb{F}_{5^2}$**:
   Constructing $\mathbb{F}_{25} = \mathbb{F}_5[i]/(i^2 - 2)$ from first principles:
   - For every **ordinary** trace $t \in [-10, 10]$ with $5 \nmid t$, Deuring's formula
     generalizes verbatim: $12 \cdot \#\mathcal{W}_{26 - t}(\mathbb{F}_{25}) = (25 - 1) \cdot 6 H(t^2 - 100)$.
   - For **supersingular** traces $5 \mid t$, the naive prime formula fails at $t = 0$
     ($0 \neq 30$) and $t = \pm 5$ ($8 \neq 28$), and takes Schoof's Theorem 4.6 values
     ($0$, $8$, and $4$ at the boundary traces $t = \pm 10$).
-/

namespace OMA.S_mo_413617

/-- First-principles commutative field structure on a carrier type `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- Natural-number embedding into `FieldData K`. -/
def ofNatK {K : Type} (F : FieldData K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNatK F n) F.one

/-- Natural-number power in `FieldData K`. -/
def powK {K : Type} (F : FieldData K) (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul a (powK F a n)

/-- Discriminant factor `4 A^3 + 27 B^2` of the short Weierstrass curve `y^2 = x^3 + A x + B`. -/
def weierDisc {K : Type} (F : FieldData K) (A B : K) : K :=
  F.add (F.mul (ofNatK F 4) (powK F A 3)) (F.mul (ofNatK F 27) (powK F B 2))

/-- A short Weierstrass pair `(A, B)` is nonsingular iff `4 A^3 + 27 B^2 ≠ 0`. -/
def IsNonsingular {K : Type} (F : FieldData K) (A B : K) : Prop :=
  weierDisc F A B ≠ F.zero

/-- Affine point relation `y^2 = x^3 + A x + B` on a short Weierstrass curve. -/
def OnWeierstrass {K : Type} (F : FieldData K) (A B x y : K) : Prop :=
  F.mul y y = F.add (F.add (powK F x 3) (F.mul A x)) B

/-- Explicit finite field `𝔽_5 = Fin 5`. -/
def f5Inv (a : Fin 5) : Fin 5 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

def f5Field : FieldData (Fin 5) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv := f5Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

/-- Exhaustive list of all 5 elements of `𝔽_5`. -/
def f5Elems : List (Fin 5) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]

/-- Explicit prime-power field `𝔽_{25} = 𝔽_5[i] / (i^2 - 2)` represented as `Fin 5 × Fin 5`. -/
def f25Add (x y : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (⟨(x.1.val + y.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.2.val + y.2.val) % 5, Nat.mod_lt _ (by decide)⟩)

def f25Mul (x y : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (⟨(x.1.val * y.1.val + 2 * x.2.val * y.2.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.1.val * y.2.val + x.2.val * y.1.val) % 5, Nat.mod_lt _ (by decide)⟩)

def f25Neg (x : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (⟨(5 - x.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(5 - x.2.val) % 5, Nat.mod_lt _ (by decide)⟩)

def f25Inv (x : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  let norm : Fin 5 :=
    ⟨(x.1.val * x.1.val + 3 * x.2.val * x.2.val) % 5, Nat.mod_lt _ (by decide)⟩
  let invN := f5Inv norm
  (⟨(x.1.val * invN.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨((5 - x.2.val) * invN.val) % 5, Nat.mod_lt _ (by decide)⟩)

def f25Field : FieldData (Fin 5 × Fin 5) where
  zero := (⟨0, by decide⟩, ⟨0, by decide⟩)
  one := (⟨1, by decide⟩, ⟨0, by decide⟩)
  add := f25Add
  mul := f25Mul
  neg := f25Neg
  inv := f25Inv
  add_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Add]; omega)
  add_comm := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Add]; omega)
  zero_add := by
    rintro ⟨a1, a2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Add]; omega)
  add_left_neg := by
    rintro ⟨a1, a2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Add, f25Neg]; omega)
  mul_assoc := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    have hmod : ∀ u v w : Nat, (u % 5 * v + w) % 5 = (u * v + w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hmod2 : ∀ u v w : Nat, (u + 2 * (v % 5) * w) % 5 = (u + 2 * v * w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod 2, ← Nat.mul_mod, ← Nat.add_mod]
    have hmod3 : ∀ u v w : Nat, (u * (v % 5) + w) % 5 = (u * v + w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hmod4 : ∀ u v w : Nat, (u + v * (w % 5)) % 5 = (u + v * w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod v, Nat.mod_mod, ← Nat.mul_mod v, ← Nat.add_mod]
    apply Prod.ext
    · apply Fin.ext; dsimp [f25Mul]
      rw [hmod, hmod2, hmod3, hmod4]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have h2 : a1.val * (2 * (b2.val * c2.val)) = 2 * (a1.val * (b2.val * c2.val)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm a1.val 2, Nat.mul_assoc]
      rw [h2]
      omega
    · apply Fin.ext; dsimp [f25Mul]
      rw [hmod, Nat.add_comm ((a1.val * b1.val + 2 * a2.val * b2.val) * c2.val), hmod,
          Nat.add_comm ((a1.val * b2.val + a2.val * b1.val) * c1.val),
          hmod3, Nat.add_comm (a1.val * (b1.val * c2.val + b2.val * c1.val)), hmod3,
          Nat.add_comm (a2.val * (b1.val * c1.val + 2 * b2.val * c2.val))]
      congr 1
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have h2 : a2.val * (2 * (b2.val * c2.val)) = 2 * (a2.val * (b2.val * c2.val)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm a2.val 2, Nat.mul_assoc]
      rw [h2]
      omega
  mul_comm := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Mul]; congr 1)
    · rw [Nat.mul_comm a1.val b1.val, Nat.mul_assoc 2, Nat.mul_comm a2.val b2.val, ← Nat.mul_assoc 2]
    · rw [Nat.mul_comm a1.val b2.val, Nat.mul_comm a2.val b1.val, Nat.add_comm]
  one_mul := by
    rintro ⟨a1, a2⟩
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Mul]; omega)
  left_distrib := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    have hmod1 : ∀ u v w : Nat, (u * (v % 5) + w) % 5 = (u * v + w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hmod2 : ∀ u v w : Nat, (u + v * (w % 5)) % 5 = (u + v * w) % 5 := by
      intro u v w
      rw [Nat.add_mod, Nat.mul_mod v, Nat.mod_mod, ← Nat.mul_mod v, ← Nat.add_mod]
    apply Prod.ext <;> (apply Fin.ext; dsimp [f25Add, f25Mul]; rw [hmod1, hmod2, Nat.add_mod (_ % 5), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; simp only [Nat.mul_add]; omega)
  zero_ne_one := by decide
  mul_inv_cancel := by
    rintro ⟨a1, a2⟩
    revert a1 a2; decide

/-- Exhaustive list of all 25 elements of `𝔽_{25}`. -/
def f25Elems : List (Fin 5 × Fin 5) :=
  f5Elems.flatMap (fun a => f5Elems.map (fun b => (a, b)))

/-- Exact projective point count `1 + #{(x, y) ∈ K^2 | y^2 = x^3 + A x + B}` over a finite field. -/
def curvePointCount {K : Type} [DecidableEq K] (F : FieldData K) (elems : List K)
    (A B : K) : Nat :=
  1 + elems.foldl (fun acc x =>
    let rhs := F.add (F.add (powK F x 3) (F.mul A x)) B
    acc + elems.foldl (fun acc2 y => if F.mul y y = rhs then acc2 + 1 else acc2) 0) 0

/-- Exact count of nonsingular short Weierstrass models `(A, B)` over `K` with `N` rational points. -/
def weierstrassCount {K : Type} [DecidableEq K] (F : FieldData K) (elems : List K)
    (N : Nat) : Nat :=
  elems.foldl (fun acc A =>
    acc + elems.foldl (fun acc2 B =>
      if weierDisc F A B ≠ F.zero ∧ curvePointCount F elems A B = N
      then acc2 + 1 else acc2) 0) 0

/-- Contribution of reduced positive-definite binary quadratic forms `(a, b, c)` with fixed `a`
    and discriminant `D = b^2 - 4 a c < 0`, weighted by `6 * (2 / w(a, b, c)) ∈ {6, 3, 2}`. -/
def hurwitzForA (D : Int) (a : Nat) : Nat :=
  let aI : Int := (a : Int)
  let rec loopB (rem : Nat) (b : Int) (acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
        let num := b * b - D
        let denom := 4 * aI
        let w : Nat :=
          if num % denom = 0 then
            let c := num / denom
            if aI < c ∨ (aI = c ∧ 0 ≤ b) then
              if aI = c ∧ b = 0 then 3
              else if aI = b ∧ b = c then 2
              else 6
            else 0
          else 0
        loopB r (b + 1) (acc + w)
  loopB (2 * a) (-(aI) + 1) 0

/-- Exact scaled Hurwitz–Kronecker class number `6 * H(D)` for negative discriminant `D < 0`. -/
def hurwitz6H (D : Int) : Nat :=
  if D < 0 then
    let bound : Nat := (-D).toNat
    let rec loopA (rem : Nat) (a : Nat) (acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | r + 1 =>
          if 3 * a * a ≤ bound then
            loopA r (a + 1) (acc + hurwitzForA D a)
          else acc
    loopA bound 1 0
  else 0

theorem main :
    -- Part 1: General short Weierstrass geometry and automorphism bridge over any field
    -- of characteristic ≠ 2, 3.
    (∀ (K : Type) (F : FieldData K),
      (∀ a : K, a = F.zero ∨ a ≠ F.zero) →
      ofNatK F 2 ≠ F.zero →
      ofNatK F 3 ≠ F.zero →
      -- (1a) Bijection t ↦ (-3 t^2, 2 t^3) from K onto singular Weierstrass pairs.
      (∀ t : K,
        weierDisc F (F.neg (F.mul (ofNatK F 3) (powK F t 2)))
          (F.mul (ofNatK F 2) (powK F t 3)) = F.zero) ∧
      (∀ A B : K, weierDisc F A B = F.zero →
        ∃ t : K,
          (A = F.neg (F.mul (ofNatK F 3) (powK F t 2)) ∧
           B = F.mul (ofNatK F 2) (powK F t 3)) ∧
          ∀ t' : K,
            A = F.neg (F.mul (ofNatK F 3) (powK F t' 2)) →
            B = F.mul (ofNatK F 2) (powK F t' 3) → t' = t) ∧
      -- (1b) Scaling (A, B) ↦ (u^4 A, u^6 B) preserves nonsingularity and rational points.
      (∀ u A B : K, u ≠ F.zero →
        weierDisc F (F.mul (powK F u 4) A) (F.mul (powK F u 6) B) =
          F.mul (powK F u 12) (weierDisc F A B) ∧
        (IsNonsingular F (F.mul (powK F u 4) A) (F.mul (powK F u 6) B) ↔
          IsNonsingular F A B) ∧
        ∀ x y : K,
          OnWeierstrass F A B x y ↔
            OnWeierstrass F (F.mul (powK F u 4) A) (F.mul (powK F u 6) B)
              (F.mul (powK F u 2) x) (F.mul (powK F u 3) y)) ∧
      -- (1c) Exact stabilizer / automorphism classification for nonsingular curves.
      (∀ A B u : K, IsNonsingular F A B → u ≠ F.zero →
        (A ≠ F.zero → B ≠ F.zero →
          ((F.mul (powK F u 4) A = A ∧ F.mul (powK F u 6) B = B) ↔ powK F u 2 = F.one)) ∧
        (B = F.zero →
          ((F.mul (powK F u 4) A = A ∧ F.mul (powK F u 6) B = B) ↔ powK F u 4 = F.one)) ∧
        (A = F.zero →
          ((F.mul (powK F u 4) A = A ∧ F.mul (powK F u 6) B = B) ↔ powK F u 6 = F.one)))) ∧
    -- Part 2: Exact Deuring prime-field formula over 𝔽_5 for all Hasse traces t ∈ [-4, 4].
    (ofNatK f5Field 2 ≠ f5Field.zero ∧ ofNatK f5Field 3 ≠ f5Field.zero ∧
      ∀ t : Int, -4 ≤ t → t ≤ 4 →
        12 * weierstrassCount f5Field f5Elems (6 - t).toNat =
          (5 - 1) * hurwitz6H (t * t - 20)) ∧
    -- Part 3: Prime-power generalization and supersingular correction over 𝔽_{25} = 𝔽_{5^2}.
    (ofNatK f25Field 2 ≠ f25Field.zero ∧ ofNatK f25Field 3 ≠ f25Field.zero ∧
      -- (3a) Ordinary traces (5 ∤ t): Deuring's formula generalizes verbatim to 𝔽_{25}.
      (∀ t : Int, -10 ≤ t → t ≤ 10 → t % 5 ≠ 0 →
        12 * weierstrassCount f25Field f25Elems (26 - t).toNat =
          (25 - 1) * hurwitz6H (t * t - 100)) ∧
      -- (3b) Supersingular traces (5 ∣ t): naive formula fails and Schoof Theorem 4.6 holds.
      (weierstrassCount f25Field f25Elems 26 = 0 ∧
        12 * weierstrassCount f25Field f25Elems 26 ≠ (25 - 1) * hurwitz6H (-100) ∧
       weierstrassCount f25Field f25Elems 21 = 8 ∧
       weierstrassCount f25Field f25Elems 31 = 8 ∧
        12 * weierstrassCount f25Field f25Elems 21 ≠ (25 - 1) * hurwitz6H (-75) ∧
       weierstrassCount f25Field f25Elems 16 = 4 ∧
       weierstrassCount f25Field f25Elems 36 = 4)) := by
  sorry

end OMA.S_mo_413617
