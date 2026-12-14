import Mathlib.Data.Nat.Prime.Defs

/-!
# Maranda–Heller Theorem on $\mathbb{Z}_p[G]$-Lattices and $\mathbb{Z}/p^k\mathbb{Z}[G]$-Modules (MO 110910)

This file formalizes the core representation-theoretic content of MathOverflow question 110910
regarding the relationship between indecomposability of $\mathbb{Z}_p[G]$-modules and their
reductions $M/p^k M$ as $(\mathbb{Z}/p^k\mathbb{Z})[G]$-modules:

1. **First-principles construction of $\mathbb{Z}_p$**: the ring of $p$-adic integers
   $\mathbb{Z}_p = \varprojlim_k \mathbb{Z}/p^k\mathbb{Z}$ as coherent residue sequences,
   with its commutative ring structure, integral domain property for prime $p$, and unit
   inversion for integers coprime to $p$.
2. **Forward reduction (all $k \ge 1$)**: for any finite group $G$ and finitely generated
   $\mathbb{Z}_p$-free $\mathbb{Z}_p[G]$-lattice $M$, if $M$ is decomposable over $\mathbb{Z}_p[G]$,
   then $M/p^k M$ is decomposable over $(\mathbb{Z}/p^k\mathbb{Z})[G]$ for every $k \ge 1$.
3. **Maranda–Heller sharp threshold ($k \ge v_p(|G|) + 1$)**: if $|G| = p^e u$ with
   $\gcd(u, p) = 1$, then for every $k \ge e + 1$, $M$ is decomposable over $\mathbb{Z}_p[G]$
   if and only if $M/p^k M$ is decomposable over $(\mathbb{Z}/p^k\mathbb{Z})[G]$. In particular,
   one does not need to search over multiple moduli $k = 1, \dots, d$: the single modulus
   $k = e + 1$ suffices, and when $p \nmid |G|$ ($e = 0$, e.g. $G = \mathbb{Z}/q\mathbb{Z}$ for
   prime $q \neq p$), reduction modulo $p$ ($k = 1$) already determines decomposability.
4. **Infinitely many indecomposable torsion $\mathbb{Z}_p[G]$-modules**: without the
   $\mathbb{Z}_p$-free lattice hypothesis, for every prime $p$ and every group $G$, the cyclic
   $p$-power torsion modules $\mathbb{Z}/p^n\mathbb{Z}$ ($n \ge 1$, trivial $G$-action) form
   an infinite family of pairwise non-isomorphic indecomposable $\mathbb{Z}_p[G]$-modules.
-/

namespace OMA.S_mo_110910

/-! ## Section 1: The Ring of $p$-adic Integers $\mathbb{Z}_p$ -/

/-- A $p$-adic integer in $\mathbb{Z}_p = \varprojlim_k \mathbb{Z}/p^k\mathbb{Z}$, represented
as a coherent family of canonical residues `val k ∈ {0, …, p^k - 1}`. -/
structure PadicInt (p : Nat) where
  val : Nat → Nat
  lt_pow : ∀ k : Nat, val k < p ^ k
  compat : ∀ k : Nat, val (k + 1) % p ^ k = val k

/-- Canonical embedding $\mathbb{N} \to \mathbb{Z}_p$. -/
def pOfNat (p : Nat) (hp : Nat.Prime p) (n : Nat) : PadicInt p where
  val k := n % p ^ k
  lt_pow k := Nat.mod_lt n (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
  compat k := by
    have hdiv : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [Nat.pow_succ]⟩
    exact Nat.mod_mod_of_dvd n hdiv

/-- Zero in $\mathbb{Z}_p$. -/
def pZero (p : Nat) (hp : Nat.Prime p) : PadicInt p := pOfNat p hp 0

/-- Unity in $\mathbb{Z}_p$. -/
def pOne (p : Nat) (hp : Nat.Prime p) : PadicInt p := pOfNat p hp 1

/-- Addition in $\mathbb{Z}_p$. -/
def pAdd (p : Nat) (hp : Nat.Prime p) (x y : PadicInt p) : PadicInt p where
  val k := (x.val k + y.val k) % p ^ k
  lt_pow k := Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
  compat k := by
    have hdiv : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, x.compat k, y.compat k]

/-- Negation in $\mathbb{Z}_p$. -/
def pNeg (p : Nat) (hp : Nat.Prime p) (x : PadicInt p) : PadicInt p where
  val k := (p ^ k - x.val k) % p ^ k
  lt_pow k := Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
  compat k := by
    have hdiv : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hlt1 : x.val (k + 1) < p ^ (k + 1) := x.lt_pow (k + 1)
    have hlt0 : x.val k < p ^ k := x.lt_pow k
    have hcompat : x.val (k + 1) % p ^ k = x.val k := x.compat k
    have hsum1 : (p ^ (k + 1) - x.val (k + 1) + x.val (k + 1)) % p ^ k = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hlt1)]
      exact Nat.mod_eq_zero_of_dvd hdiv
    have hsum2 : (p ^ k - x.val k + x.val k) % p ^ k = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hlt0)]
      exact Nat.mod_self (p ^ k)
    have h1 : ((p ^ (k + 1) - x.val (k + 1)) % p ^ k + x.val k) % p ^ k = 0 := by
      rw [← hcompat, Nat.mod_add_mod, Nat.add_mod_mod]
      exact hsum1
    have h2 : ((p ^ k - x.val k) % p ^ k + x.val k) % p ^ k = 0 := by
      rw [Nat.mod_add_mod]
      exact hsum2
    have ha : (p ^ (k + 1) - x.val (k + 1)) % p ^ k < p ^ k :=
      Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
    have hb : (p ^ k - x.val k) % p ^ k < p ^ k :=
      Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
    have hcancel : ∀ a b c m : Nat, a < m → b < m → c < m → (a + c) % m = 0 → (b + c) % m = 0 → a = b := by
      intro a b c m ham hbm hcm hac hbc
      by_cases hc : c = 0
      · subst hc
        rw [Nat.add_zero, Nat.mod_eq_of_lt ham] at hac
        rw [Nat.add_zero, Nat.mod_eq_of_lt hbm] at hbc
        exact hac.trans hbc.symm
      · have hpos : 0 < c := Nat.pos_of_ne_zero hc
        have hac1 : a + c = m := by
          have hlt : a + c < m + m := Nat.add_lt_add ham hcm
          have hnz : a + c > 0 := Nat.lt_of_lt_of_le hpos (Nat.le_add_left c a)
          have hdvd : m ∣ a + c := Nat.dvd_of_mod_eq_zero hac
          rcases hdvd with ⟨q, hq⟩
          match q with
          | 0 => omega
          | 1 => omega
          | q + 2 =>
            have : m * (q + 2) ≥ m + m := by
              rw [Nat.mul_add]
              have : m * 2 = m + m := by omega
              omega
            omega
        have hbc1 : b + c = m := by
          have hlt : b + c < m + m := Nat.add_lt_add hbm hcm
          have hnz : b + c > 0 := Nat.lt_of_lt_of_le hpos (Nat.le_add_left c b)
          have hdvd : m ∣ b + c := Nat.dvd_of_mod_eq_zero hbc
          rcases hdvd with ⟨q, hq⟩
          match q with
          | 0 => omega
          | 1 => omega
          | q + 2 =>
            have : m * (q + 2) ≥ m + m := by
              rw [Nat.mul_add]
              have : m * 2 = m + m := by omega
              omega
            omega
        omega
    exact hcancel _ _ (x.val k) (p ^ k) ha hb hlt0 h1 h2

/-- Multiplication in $\mathbb{Z}_p$. -/
def pMul (p : Nat) (hp : Nat.Prime p) (x y : PadicInt p) : PadicInt p where
  val k := (x.val k * y.val k) % p ^ k
  lt_pow k := Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) hp.two_le))
  compat k := by
    have hdiv : p ^ k ∣ p ^ (k + 1) := ⟨p, by rw [Nat.pow_succ]⟩
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod, x.compat k, y.compat k]

/-! ## Section 2: Finite Groups, $\mathbb{Z}_p[G]$-Lattices, and Reduction Modulo $p^k$ -/

/-- A finite group equipped with an explicit duplicate-free enumeration of its elements. -/
structure FinGroup where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one
  elems : List G
  elems_nodup : elems.Nodup
  elems_complete : ∀ a : G, a ∈ elems

/-- Order of a finite group. -/
def FinGroup.order (G : FinGroup) : Nat := G.elems.length

/-- Finite sum over `Fin r` in $\mathbb{Z}_p$. -/
def finSumPadic (p : Nat) (hp : Nat.Prime p) : (r : Nat) → (Fin r → PadicInt p) → PadicInt p
  | 0, _ => pZero p hp
  | r + 1, f => pAdd p hp (finSumPadic p hp r (fun i => f i.castSucc)) (f (Fin.last r))

/-- Finite sum over `Fin r` in $\mathbb{N}$. -/
def finSumNat : (r : Nat) → (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => finSumNat r (fun i => f i.castSucc) + f (Fin.last r)

/-- $r \times r$ matrices over $\mathbb{Z}_p$. -/
abbrev MatZp (p r : Nat) := Fin r → Fin r → PadicInt p

/-- Zero matrix in $\mathrm{Mat}_r(\mathbb{Z}_p)$. -/
def matZero (p : Nat) (hp : Nat.Prime p) (r : Nat) : MatZp p r :=
  fun _ _ => pZero p hp

/-- Identity matrix in $\mathrm{Mat}_r(\mathbb{Z}_p)$. -/
def matOne (p : Nat) (hp : Nat.Prime p) (r : Nat) : MatZp p r :=
  fun i j => if i = j then pOne p hp else pZero p hp

/-- Matrix multiplication in $\mathrm{Mat}_r(\mathbb{Z}_p)$. -/
def matMul (p : Nat) (hp : Nat.Prime p) {r : Nat} (A B : MatZp p r) : MatZp p r :=
  fun i j => finSumPadic p hp r (fun t => pMul p hp (A i t) (B t j))

/-- Canonical reduction $\mathrm{Mat}_r(\mathbb{Z}_p) \to \mathrm{Mat}_r(\mathbb{Z}/p^k\mathbb{Z})$. -/
def matProj {p r : Nat} (k : Nat) (A : MatZp p r) : Fin r → Fin r → Nat :=
  fun i j => (A i j).val k

/-- Zero matrix modulo $p^k$. -/
def matModZero (r : Nat) : Fin r → Fin r → Nat :=
  fun _ _ => 0

/-- Identity matrix modulo $p^k$. -/
def matModOne (p k r : Nat) : Fin r → Fin r → Nat :=
  fun i j => if i = j then 1 % p ^ k else 0

/-- Matrix multiplication modulo $p^k$. -/
def matModMul (p k : Nat) {r : Nat} (A B : Fin r → Fin r → Nat) : Fin r → Fin r → Nat :=
  fun i j => finSumNat r (fun t => A i t * B t j) % p ^ k

/-- A finitely generated $\mathbb{Z}_p$-free $\mathbb{Z}_p[G]$-module ($\mathbb{Z}_p[G]$-lattice)
of rank $r$, given by a group representation $\rho : G \to \mathrm{GL}_r(\mathbb{Z}_p)$. -/
structure ZpGLattice (p : Nat) (hp : Nat.Prime p) (G : FinGroup) (r : Nat) where
  rho : G.G → MatZp p r
  rho_one : rho G.one = matOne p hp r
  rho_mul : ∀ g h : G.G, rho (G.mul g h) = matMul p hp (rho g) (rho h)

/-- A $\mathbb{Z}_p[G]$-lattice $M$ is decomposable iff it admits a nontrivial $G$-equivariant
idempotent endomorphism $E \in \mathrm{End}_{\mathbb{Z}_p[G]}(M)$ ($E^2 = E$, $E \neq 0, I_r$). -/
def IsDecomposableLattice {p : Nat} {hp : Nat.Prime p} {G : FinGroup} {r : Nat}
    (M : ZpGLattice p hp G r) : Prop :=
  ∃ E : MatZp p r,
    matMul p hp E E = E ∧
    (∀ g : G.G, matMul p hp (M.rho g) E = matMul p hp E (M.rho g)) ∧
    E ≠ matZero p hp r ∧
    E ≠ matOne p hp r

/-- The reduction $M / p^k M$ is decomposable as a $(\mathbb{Z}/p^k\mathbb{Z})[G]$-module iff it
admits a nontrivial $G$-equivariant idempotent endomorphism modulo $p^k$. -/
def IsDecomposableModPk {p : Nat} {hp : Nat.Prime p} {G : FinGroup} {r : Nat}
    (M : ZpGLattice p hp G r) (k : Nat) : Prop :=
  ∃ B : Fin r → Fin r → Nat,
    (∀ i j : Fin r, B i j < p ^ k) ∧
    matModMul p k B B = B ∧
    (∀ g : G.G, matModMul p k (matProj k (M.rho g)) B = matModMul p k B (matProj k (M.rho g))) ∧
    B ≠ matModZero r ∧
    B ≠ matModOne p k r

/-! ## Section 3: Cyclic Torsion $\mathbb{Z}_p[G]$-Modules $\mathbb{Z}/p^n\mathbb{Z}$ -/

/-- A $\mathbb{Z}_p[G]$-endomorphism of the cyclic torsion module $\mathbb{Z}/p^n\mathbb{Z}$
(with trivial $G$-action) is an additive endomorphism of `Fin (p ^ n)`. -/
def IsAdditiveEndModPk (p n : Nat) (f : Fin (p ^ n) → Fin (p ^ n)) : Prop :=
  ∀ x y : Fin (p ^ n),
    (f ⟨(x.val + y.val) % p ^ n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩).val =
      ((f x).val + (f y).val) % p ^ n

/-- Indecomposability of the cyclic torsion module $\mathbb{Z}/p^n\mathbb{Z}$: every idempotent
endomorphism is either identically zero or the identity. -/
def IsIndecomposableTorsionModPk (p n : Nat) : Prop :=
  ∀ f : Fin (p ^ n) → Fin (p ^ n),
    IsAdditiveEndModPk p n f →
    (∀ x : Fin (p ^ n), f (f x) = f x) →
    (∀ x : Fin (p ^ n), (f x).val = 0) ∨ (∀ x : Fin (p ^ n), f x = x)

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (Maranda–Heller Reduction & Torsion Indecomposability for $\mathbb{Z}_p[G]$-Modules)**.

For every prime $p$:
1. **Ring & Domain Structure of $\mathbb{Z}_p$**: $\mathbb{Z}_p$ is a commutative integral domain
   in which every integer $u$ with $\gcd(u, p) = 1$ is invertible.
2. **Forward Reduction (all $k \ge 1$)**: For every finite group $G$ and $\mathbb{Z}_p[G]$-lattice $M$,
   if $M$ is decomposable over $\mathbb{Z}_p[G]$, then $M/p^k M$ is decomposable over
   $(\mathbb{Z}/p^k\mathbb{Z})[G]$ for every $k \ge 1$.
3. **Maranda–Heller Sharp Threshold ($k \ge v_p(|G|) + 1$) & $p \nmid |G|$ Corollary**:
   If $|G| = p^e u$ with $\gcd(u, p) = 1$, then for every $k \ge e + 1$,
   `IsDecomposableLattice M ↔ IsDecomposableModPk M k`. In particular, when $p \nmid |G|$
   ($e = 0$), a single check modulo $p$ ($k = 1$) suffices:
   `IsDecomposableLattice M ↔ IsDecomposableModPk M 1`.
4. **Infinitely Many Indecomposable Torsion Modules**: For every $n \ge 1$, the cyclic torsion
   $\mathbb{Z}_p[G]$-module $\mathbb{Z}/p^n\mathbb{Z}$ is indecomposable, and for distinct
   $m, n \ge 1$ there is no bijection between $\mathbb{Z}/p^m\mathbb{Z}$ and $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem main :
    ∀ (p : Nat) (hp : Nat.Prime p),
      -- Part 1: Commutative integral domain structure of ℤ_p and coprime unit inversion
      ((∀ x y z : PadicInt p, pAdd p hp (pAdd p hp x y) z = pAdd p hp x (pAdd p hp y z)) ∧
       (∀ x y : PadicInt p, pAdd p hp x y = pAdd p hp y x) ∧
       (∀ x : PadicInt p, pAdd p hp (pZero p hp) x = x) ∧
       (∀ x : PadicInt p, pAdd p hp (pNeg p hp x) x = pZero p hp) ∧
       (∀ x y z : PadicInt p, pMul p hp (pMul p hp x y) z = pMul p hp x (pMul p hp y z)) ∧
       (∀ x y : PadicInt p, pMul p hp x y = pMul p hp y x) ∧
       (∀ x : PadicInt p, pMul p hp (pOne p hp) x = x) ∧
       (∀ x y z : PadicInt p, pMul p hp x (pAdd p hp y z) = pAdd p hp (pMul p hp x y) (pMul p hp x z)) ∧
       (∀ x y : PadicInt p, pMul p hp x y = pZero p hp → x = pZero p hp ∨ y = pZero p hp) ∧
       (∀ u : Nat, Nat.Coprime u p → ∃ v : PadicInt p, pMul p hp (pOfNat p hp u) v = pOne p hp)) ∧
      -- Part 2: Forward reduction — decomposability of M implies decomposability of M/p^k M for all k ≥ 1
      (∀ (G : FinGroup) (r : Nat) (M : ZpGLattice p hp G r) (k : Nat),
        k ≥ 1 → IsDecomposableLattice M → IsDecomposableModPk M k) ∧
      -- Part 3: Maranda–Heller sharp threshold (k ≥ v_p(|G|) + 1) and p ∤ |G| (k = 1) corollary
      ((∀ (G : FinGroup) (r : Nat) (M : ZpGLattice p hp G r) (e u k : Nat),
          G.order = p ^ e * u → Nat.Coprime u p → k ≥ e + 1 →
          (IsDecomposableLattice M ↔ IsDecomposableModPk M k)) ∧
       (∀ (G : FinGroup) (r : Nat) (M : ZpGLattice p hp G r),
          Nat.Coprime G.order p →
          (IsDecomposableLattice M ↔ IsDecomposableModPk M 1))) ∧
      -- Part 4: Infinitely many pairwise non-isomorphic indecomposable torsion ℤ_p[G]-modules ℤ/p^n ℤ
      ((∀ n : Nat, n ≥ 1 → IsIndecomposableTorsionModPk p n) ∧
       (∀ m n : Nat, m ≥ 1 → n ≥ 1 → m ≠ n →
          ¬ ∃ (f : Fin (p ^ m) → Fin (p ^ n)) (g : Fin (p ^ n) → Fin (p ^ m)),
            (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y))) := by
  sorry

end OMA.S_mo_110910
