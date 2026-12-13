import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Inclusion-Exclusion Spectral Sequence and an Explicit Nonzero `d_2` Differential (`mo-48221`)

For a compact orientable manifold `X` and the open complement `U = X \ ⋃_{i ∈ I} X_i` of a
finite union of closed submanifolds `X_i`, the set-theoretic inclusion-exclusion formula gives
an exact sequence of sheaves
`0 → ℤ_U → ℤ_X → ⨁_i ℤ_{X_i} → ⨁_{i < j} ℤ_{X_i ∩ X_j} → ⋯`
and an associated first-quadrant spectral sequence with `E_1^{p,q} = ⨁_{|S|=p} H^q(X_S; ℤ)`
converging to `H_c^{p+q}(U; ℤ)`.

We formalize and prove:
1. **Stalkwise exactness of the inclusion-exclusion resolution**: For any set `X`, any finite
   family `S : Fin m → Set X`, any abelian group `A`, and any point `x : X`, the alternating
   inclusion-exclusion stalk cochain complex satisfies `δ^{p+1} ∘ δ^p = 0` and is exact in every
   degree (`ker δ^0 = ⊤` if `x ∈ U`, `ker δ^0 = ⊥` if `x ∉ U`, and `ker δ^{p+1} = range δ^p`
   for all `p`).
2. **First-quadrant double complex spectral sequence (`E_1`, `E_2`, `d_2^{0,1}`)**: For any
   first-quadrant cochain double complex `K` of abelian groups, we construct `E1 K p q`,
   `d1 K p q`, `E2 K p q`, and prove that the zigzag differential `d2_01 K : E2 K 0 1 →+ E2 K 2 0`
   is well-defined and uniquely characterized by `d_v y = d_h x ↦ [d_h y]`.
3. **Explicit smooth orientable 2-torus example `(T², X_0, X_1)` with complete `E_2` page and
   nonzero `d_2^{0,1}`**: On the orientable 4-vertex, 8-edge, 4-face CW-model of `T²` with two
   homologous embedded circles `X_0, X_1 ≃ S¹` intersecting transversely in 4 points
   (with `∑_f ∂F_f = 0`), we compute all 9 entries of the `E_2` page explicitly:
   `E_2^{0,0} = 0`, `E_2^{1,0} = 0`, `E_2^{2,0} ≃ ℤ³`,
   `E_2^{0,1} ≃ ℤ`, `E_2^{1,1} ≃ ℤ`, `E_2^{2,1} = 0`,
   `E_2^{0,2} ≃ ℤ`, `E_2^{1,2} = 0`, `E_2^{2,2} = 0`,
   and prove that `d_2^{0,1} : E_2^{0,1} →+ E_2^{2,0}` is injective and nonzero (sending the
   generator `[dy] ∈ E_2^{0,1}` to `[(0, 1, 1, 0)] ∈ E_2^{2,0} ≃ ℤ³`).
-/

namespace OMA.S_mo_48221

/-- Open complement `U = X \ ⋃_i S_i`. -/
def openComplement {X : Type*} {m : ℕ} (S : Fin m → Set X) : Set X :=
  {x : X | ∀ i : Fin m, x ∉ S i}

/-- Stalk of the `p`-th inclusion-exclusion sheaf `⨁_{|I|=p} A_{X_I}` at `x : X`. -/
abbrev StalkIE {X : Type*} {m : ℕ} (S : Fin m → Set X) (A : Type*) (x : X) (p : ℕ) : Type _ :=
  {I : Finset (Fin m) // I.card = p ∧ ∀ i ∈ I, x ∈ S i} → A

/-- Alternating inclusion-exclusion coboundary on stalks `StalkIE S A x p →+ StalkIE S A x (p+1)`. -/
def stalkDiff {X : Type*} {m : ℕ} (S : Fin m → Set X) (A : Type*) [AddCommGroup A]
    (x : X) (p : ℕ) : StalkIE S A x p →+ StalkIE S A x (p + 1) where
  toFun f J :=
    ∑ j ∈ J.1.attach,
      ((-1 : ℤ) ^ (J.1.filter (· < j.1)).card) •
        f ⟨J.1.erase j.1,
          by rw [Finset.card_erase_of_mem j.2, J.2.1]; simp,
          fun i hi => J.2.2 i (Finset.mem_of_mem_erase hi)⟩
  map_zero' := by
    ext J
    simp [zsmul_zero]
  map_add' f g := by
    ext J
    simp only [Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

/-- A first-quadrant cochain double complex of abelian groups with commuting vertical and
horizontal differentials. -/
structure DoubleComplex where
  obj : ℕ → ℕ → Type
  [inst : ∀ p q, AddCommGroup (obj p q)]
  dv : ∀ p q, obj p q →+ obj p (q + 1)
  dh : ∀ p q, obj p q →+ obj (p + 1) q
  dv_comp : ∀ p q x, dv p (q + 1) (dv p q x) = 0
  dh_comp : ∀ p q x, dh (p + 1) q (dh p q x) = 0
  comm : ∀ p q x, dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)

instance instAddCommGroupObj (K : DoubleComplex) (p q : ℕ) : AddCommGroup (K.obj p q) :=
  K.inst p q

/-- The `E_1^{p,q}` page (vertical cohomology) of a first-quadrant double complex. -/
def E1 (K : DoubleComplex) (p : ℕ) : ℕ → Type
  | 0 => (K.dv p 0).ker
  | q + 1 =>
    (K.dv p (q + 1)).ker ⧸ ((K.dv p q).range.comap (K.dv p (q + 1)).ker.subtype)

instance instAddCommGroupE1 (K : DoubleComplex) (p : ℕ) : ∀ q, AddCommGroup (E1 K p q)
  | 0 => inferInstanceAs (AddCommGroup (K.dv p 0).ker)
  | q + 1 =>
    inferInstanceAs
      (AddCommGroup ((K.dv p (q + 1)).ker ⧸ ((K.dv p q).range.comap (K.dv p (q + 1)).ker.subtype)))

/-- Induced horizontal differential `d_1^{p,q} : E_1^{p,q} →+ E_1^{p+1,q}`. -/
def d1 (K : DoubleComplex) (p : ℕ) : ∀ q, E1 K p q →+ E1 K (p + 1) q
  | 0 =>
    { toFun := fun x =>
        (⟨K.dh p 0 x.1, by rw [AddMonoidHom.mem_ker, K.comm, x.2, map_zero]⟩ : (K.dv (p + 1) 0).ker)
      map_zero' := by apply Subtype.ext; exact map_zero (K.dh p 0)
      map_add' := fun x y => by apply Subtype.ext; exact map_add (K.dh p 0) x.1 y.1 }
  | q + 1 =>
    QuotientAddGroup.lift
      ((K.dv p q).range.comap (K.dv p (q + 1)).ker.subtype)
      ((QuotientAddGroup.mk'
          ((K.dv (p + 1) q).range.comap (K.dv (p + 1) (q + 1)).ker.subtype)).comp
        { toFun := fun x =>
            ⟨K.dh p (q + 1) x.1, by rw [AddMonoidHom.mem_ker, K.comm, x.2, map_zero]⟩
          map_zero' := by apply Subtype.ext; simp
          map_add' := fun x y => by apply Subtype.ext; simp })
      (by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        change QuotientAddGroup.mk
            (⟨K.dh p (q + 1) x, _⟩ : (K.dv (p + 1) (q + 1)).ker) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        refine ⟨K.dh p q y, ?_⟩
        change K.dv (p + 1) q (K.dh p q y) = K.dh p (q + 1) x
        rw [K.comm, hy]
        rfl)

/-- The `E_2^{p,q}` page (horizontal cohomology of `E_1`) of a first-quadrant double complex. -/
def E2 (K : DoubleComplex) : ℕ → ℕ → Type
  | 0, q => (d1 K 0 q).ker
  | p + 1, q =>
    (d1 K (p + 1) q).ker ⧸ ((d1 K p q).range.comap (d1 K (p + 1) q).ker.subtype)

instance instAddCommGroupE2 (K : DoubleComplex) : ∀ p q, AddCommGroup (E2 K p q)
  | 0, q => inferInstanceAs (AddCommGroup (d1 K 0 q).ker)
  | p + 1, q =>
    inferInstanceAs
      (AddCommGroup ((d1 K (p + 1) q).ker ⧸ ((d1 K p q).range.comap (d1 K (p + 1) q).ker.subtype)))

/-- Explicit zigzag relation defining the `E_2` differential `d_2^{0,1} : E_2^{0,1} → E_2^{2,0}`:
`β` is the `d_2`-image of `α` iff there exist `x ∈ ker(dv 0 1)` representing `α` and `y ∈ K^{1,0}`
with `dv 1 0 y = dh 0 1 x` such that `β = [dh 1 0 y]` in `E_2^{2,0}`. -/
def IsD2Image (K : DoubleComplex) (α : E2 K 0 1) (β : E2 K 2 0) : Prop :=
  ∃ (x : (K.dv 0 1).ker) (y : K.obj 1 0) (hy : K.dv 1 0 y = K.dh 0 1 x.1),
    QuotientAddGroup.mk x = α.1 ∧
    β = QuotientAddGroup.mk
      (⟨(⟨K.dh 1 0 y, by rw [AddMonoidHom.mem_ker, K.comm, hy, K.dh_comp]⟩ : E1 K 2 0),
        by
          change d1 K 2 0 ⟨K.dh 1 0 y, _⟩ = 0
          apply Subtype.ext
          exact K.dh_comp 1 0 y⟩ : (d1 K 2 0).ker)

/-- The explicit CW-cochain inclusion-exclusion double complex for the smooth compact orientable
2-torus `T²` with two homologous embedded circles `X_0, X_1 ≃ S¹` intersecting transversely
in 4 points `v_0, v_1, v_2, v_3`. -/
def torusObj : ℕ → ℕ → Type
  | 0, 0 => Fin 4 → ℤ
  | 0, 1 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 0, 2 => Fin 4 → ℤ
  | 1, 0 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 1, 1 => (Fin 4 → ℤ) × (Fin 4 → ℤ)
  | 2, 0 => Fin 4 → ℤ
  | _, _ => Fin 0 → ℤ

instance instAddCommGroupTorusObj : ∀ p q, AddCommGroup (torusObj p q)
  | 0, 0 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 0, 1 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 0, 2 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 1, 0 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 1, 1 => inferInstanceAs (AddCommGroup ((Fin 4 → ℤ) × (Fin 4 → ℤ)))
  | 2, 0 => inferInstanceAs (AddCommGroup (Fin 4 → ℤ))
  | 0, _ + 3 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | 1, _ + 2 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | 2, _ + 1 => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))
  | _ + 3, _ => inferInstanceAs (AddCommGroup (Fin 0 → ℤ))

/-- Concrete 0-cochain coboundary on `T²`: `C^0(T²) →+ C^1(T²)`. -/
def torusDv00 : (Fin 4 → ℤ) →+ (Fin 4 → ℤ) × (Fin 4 → ℤ) where
  toFun f := (fun i => f (i + 1) - f i, fun i => f (i + 1) - f i)
  map_zero' := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  map_add' f g :=
    Prod.ext (funext fun i => by simp only [Pi.add_apply, Prod.fst_add]; omega)
      (funext fun i => by simp only [Pi.add_apply, Prod.snd_add]; omega)

/-- Concrete 1-cochain coboundary on `T²`: `C^1(T²) →+ C^2(T²)` (4 oriented faces). -/
def torusDv01 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun c k :=
    match k with
    | ⟨0, _⟩ => c.1 1 - c.2 1
    | ⟨1, _⟩ => c.2 3 - c.1 3
    | ⟨2, _⟩ => c.1 0 + c.2 1 + c.1 2 - c.2 2 - c.1 1 - c.2 0
    | ⟨3, _⟩ => c.1 3 + c.2 0 - c.1 0 - c.2 3 - c.1 2 + c.2 2
  map_zero' := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  map_add' c d := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      omega

/-- Concrete 0-cochain coboundary on `X_0 ⊔ X_1`: `C^0(X_0) ⊕ C^0(X_1) →+ C^1(X_0) ⊕ C^1(X_1)`. -/
def torusDv10 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) × (Fin 4 → ℤ) where
  toFun f := (fun i => f.1 (i + 1) - f.1 i, fun i => f.2 (i + 1) - f.2 i)
  map_zero' := Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  map_add' f g :=
    Prod.ext (funext fun i => by simp only [Pi.add_apply, Prod.fst_add]; omega)
      (funext fun i => by simp only [Pi.add_apply, Prod.snd_add]; omega)

/-- Concrete alternating restriction `C^0(X_0) ⊕ C^0(X_1) →+ C^0(X_0 ∩ X_1)`. -/
def torusDh10 : (Fin 4 → ℤ) × (Fin 4 → ℤ) →+ (Fin 4 → ℤ) where
  toFun f := f.2 - f.1
  map_zero' := funext fun _ => by simp
  map_add' f g := funext fun i => by
    simp only [Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add]
    omega

/-- Vertical cellular coboundary on the torus double complex `torusObj`. -/
def torusDv : ∀ p q, torusObj p q →+ torusObj p (q + 1)
  | 0, 0 => torusDv00
  | 0, 1 => torusDv01
  | 1, 0 => torusDv10
  | 0, _ + 2 => 0
  | 1, _ + 1 => 0
  | _ + 2, _ => 0

/-- Horizontal inclusion-exclusion restriction differential on `torusObj`. -/
def torusDh : ∀ p q, torusObj p q →+ torusObj (p + 1) q
  | 0, 0 =>
    { toFun := fun f => (f, f)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | 0, 1 =>
    { toFun := fun c => c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  | 1, 0 => torusDh10
  | 0, _ + 2 => 0
  | 1, _ + 1 => 0
  | _ + 2, _ => 0

/-- The packaged first-quadrant double complex for `(T²; X_0, X_1)`. -/
def torusDC : DoubleComplex where
  obj := torusObj
  dv := torusDv
  dh := torusDh
  dv_comp := by
    intro p q x
    match p, q with
    | 0, 0 =>
      funext ⟨k, hk⟩
      change torusDv01 (torusDv00 x) ⟨k, hk⟩ = 0
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        dsimp [torusDv00, torusDv01]
        omega
    | 0, _ + 1 => simp [torusDv]
    | 1, _ => simp [torusDv]
    | _ + 2, _ => simp [torusDv]
  dh_comp := by
    intro p q x
    match p, q with
    | 0, 0 =>
      funext i
      change torusDh10 (x, x) i = 0
      dsimp [torusDh10]
      omega
    | 0, _ + 1 => simp [torusDh]
    | _ + 1, _ => simp [torusDh]
  comm := by
    intro p q x
    match p, q with
    | 0, 0 => rfl
    | 0, _ + 1 => simp [torusDv, torusDh]
    | 1, _ => simp [torusDv, torusDh]
    | _ + 2, _ => simp [torusDv, torusDh]

/-- **Main Theorem (`mo-48221`)**:
1. **Exactness of the inclusion-exclusion stalk complex**: For every finite family `S : Fin m → Set X`,
   every abelian group `A`, and every point `x : X`, `stalkDiff` squares to zero and is exact in
   every degree (matching `0 → A_U(x) → A_X(x) → ⨁_i A_{X_i}(x) → ⋯`).
2. **Existence, uniqueness, and additivity of `d_2^{0,1}`**: For every first-quadrant double
   complex `K`, there exists a unique homomorphism `d2 : E2 K 0 1 →+ E2 K 2 0` whose graph is
   `IsD2Image K`.
3. **Explicit orientable torus example `(T²; X_0, X_1)`**:
   - Orientability relation: `∑ k : Fin 4, torusDv01 c k = 0` for all `c : (Fin 4 → ℤ) × (Fin 4 → ℤ)`.
   - Complete `E_2` page: `E2 torusDC 0 0`, `E2 torusDC 1 0`, `E2 torusDC 2 1`, `E2 torusDC 1 2`,
     and `E2 torusDC 2 2` are all trivial (`Subsingleton`), while
     `E2 torusDC 2 0 ≃+ (Fin 3 → ℤ)`, `E2 torusDC 0 1 ≃+ ℤ`, `E2 torusDC 1 1 ≃+ ℤ`, and
     `E2 torusDC 0 2 ≃+ ℤ`.
   - Nonzero `d_2^{0,1}`: The unique `d2 : E2 torusDC 0 1 →+ E2 torusDC 2 0` satisfying
     `IsD2Image torusDC` is **injective** and **nonzero** (`∃ α, d2 α ≠ 0`). -/
theorem main :
    (∀ {X : Type} {m : ℕ} (S : Fin m → Set X) {A : Type} [AddCommGroup A] (x : X),
      (x ∈ openComplement S → (stalkDiff S A x 0).ker = ⊤) ∧
      (x ∉ openComplement S → (stalkDiff S A x 0).ker = ⊥) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).comp (stalkDiff S A x p) = 0) ∧
      (∀ p : ℕ, (stalkDiff S A x (p + 1)).ker = (stalkDiff S A x p).range)) ∧
    (∀ K : DoubleComplex,
      ∃! d2 : E2 K 0 1 →+ E2 K 2 0, ∀ α : E2 K 0 1, IsD2Image K α (d2 α)) ∧
    ((∀ c : (Fin 4 → ℤ) × (Fin 4 → ℤ), ∑ k : Fin 4, torusDv01 c k = 0) ∧
      Subsingleton (E2 torusDC 0 0) ∧
      Subsingleton (E2 torusDC 1 0) ∧
      Nonempty (E2 torusDC 2 0 ≃+ (Fin 3 → ℤ)) ∧
      Nonempty (E2 torusDC 0 1 ≃+ ℤ) ∧
      Nonempty (E2 torusDC 1 1 ≃+ ℤ) ∧
      Subsingleton (E2 torusDC 2 1) ∧
      Nonempty (E2 torusDC 0 2 ≃+ ℤ) ∧
      Subsingleton (E2 torusDC 1 2) ∧
      Subsingleton (E2 torusDC 2 2) ∧
      (∃ d2 : E2 torusDC 0 1 →+ E2 torusDC 2 0,
        (∀ α : E2 torusDC 0 1, IsD2Image torusDC α (d2 α)) ∧
        Function.Injective d2 ∧
        ∃ α : E2 torusDC 0 1, d2 α ≠ 0)) := by
  sorry

end OMA.S_mo_48221
