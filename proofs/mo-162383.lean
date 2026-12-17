import OMAStatements.S_mo_162383

/-!
# Proof of MathOverflow 162383 — Third Cohomology of the Mapping Class Group

This file proves `OMA.S_mo_162383.main` completely constructively (zero `Classical.choice`):
1. Bar-complex `d3 ∘ d2 = 0`, `Cohom3Eq` equivalence, and functoriality in coefficients.
2. Bockstein connecting homomorphism properties for `0 → K → E →[π] Q → 0` with section `s`.
3. Genus-1 `SL₂(ℤ) ≅ C₄ *_{C₂} C₆` Mayer–Vietoris quotient `Fin 4 × Fin 6 → Fin 12`
   with exact kernel `{(0, 0), (2, 3)}` and torsion duality `Hom(ℤ/mℤ, A) ≃ A[m]`.
4. Explicit carry 3-cocycle `ω_m` on `C_m` of exact order `m` (and order `12` at `m = 12`)
   via the vanishing diagonal telescoping invariant of bar 3-coboundaries.
-/

open OMA.S_mo_162383

/-! ## Section 1: Elementary `AddCommGroup` Helpers & Part 1 (Bar Complex) -/

private lemma ab_neg_zero {A : Type} [AddCommGroup A] : -(0 : A) = 0 := by
  calc
    -(0 : A) = -(0 : A) + 0 := (add_zero _).symm
    _ = 0 := neg_add_cancel 0

private lemma ab_neg_neg {A : Type} [AddCommGroup A] (a : A) : -(-a) = a := by
  calc
    -(-a) = -(-a) + (-a + a) := by rw [neg_add_cancel, add_zero]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = a := by rw [neg_add_cancel, zero_add]

private lemma ab_neg_add {A : Type} [AddCommGroup A] (a b : A) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc
      (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
            ← add_assoc a (-a)]
      _ = 0 := by rw [add_neg_cancel, add_neg_cancel, add_zero]
  calc
    -(a + b) = -(a + b) + ((a + b) + (-a + -b)) := by rw [h, add_zero]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = -a + -b := by rw [neg_add_cancel, zero_add]

private lemma ab_hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (φ : AbHom A B) (a : A) : φ.toFun (-a) = -(φ.toFun a) := by
  have h : φ.toFun a + φ.toFun (-a) = 0 := by
    rw [← φ.map_add, add_neg_cancel, φ.map_zero]
  calc
    φ.toFun (-a) = 0 + φ.toFun (-a) := (zero_add _).symm
    _ = (-(φ.toFun a) + φ.toFun a) + φ.toFun (-a) := by rw [neg_add_cancel]
    _ = -(φ.toFun a) + (φ.toFun a + φ.toFun (-a)) := add_assoc _ _ _
    _ = -(φ.toFun a) := by rw [h, add_zero]

private lemma ab_pair_cancel {A : Type} [AddCommGroup A] (a b c : A) :
    (a + b) + (-a + c) = b + c := by
  calc
    (a + b) + (-a + c) = (a + -a) + (b + c) := by
      rw [add_assoc, ← add_assoc b (-a) c, add_comm b (-a), add_assoc (-a) b c, ← add_assoc]
    _ = b + c := by rw [add_neg_cancel, zero_add]

private lemma ab_bar_cancel {A : Type} [AddCommGroup A]
    (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : A) :
    (t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7) + (t2 + -t5 + t8 + -t9) +
      -(t3 + -t6 + t8 + -t10) + (t4 + -t7 + t9 + -t10) = 0 := by
  have h12 : (t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7) =
      (-t2 + t3 + -t4) + (t5 + -t6 + t7) := by
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
    rw [add_assoc t1 (-t2), add_assoc t1 (-t2 + t3)]
    rw [add_assoc (-t1) t5, add_assoc (-t1) (t5 + -t6)]
    rw [ab_pair_cancel]
  have h34 : (t2 + -t5 + t8 + -t9) + -(t3 + -t6 + t8 + -t10) =
      (t2 + -t5 + -t9) + (-t3 + t6 + t10) := by
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
    have hl : t2 + -t5 + t8 + -t9 = t8 + (t2 + -t5 + -t9) := by
      rw [add_comm (t2 + -t5) t8, add_assoc t8 (t2 + -t5) (-t9)]
    have hr : -t3 + t6 + -t8 + t10 = -t8 + (-t3 + t6 + t10) := by
      rw [add_comm (-t3 + t6) (-t8), add_assoc (-t8) (-t3 + t6) t10]
    rw [hl, hr, ab_pair_cancel]
  have h1234 : ((t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7)) +
      ((t2 + -t5 + t8 + -t9) + -(t3 + -t6 + t8 + -t10)) =
      (-t4 + t7) + (-t9 + t10) := by
    rw [h12, h34]
    have ha : (-t2 + t3 + -t4) + (t5 + -t6 + t7) =
        (-t2 + t3 + t5 + -t6) + (-t4 + t7) := by
      rw [add_assoc (-t2 + t3) (-t4), ← add_assoc (-t4) (t5 + -t6) t7,
          add_comm (-t4) (t5 + -t6), add_assoc (t5 + -t6) (-t4) t7,
          ← add_assoc (-t2 + t3) (t5 + -t6) (-t4 + t7), ← add_assoc (-t2 + t3) t5 (-t6)]
    have hb : (t2 + -t5 + -t9) + (-t3 + t6 + t10) =
        (t2 + -t3 + -t5 + t6) + (-t9 + t10) := by
      rw [add_assoc (t2 + -t5) (-t9), ← add_assoc (-t9) (-t3 + t6) t10,
          add_comm (-t9) (-t3 + t6), add_assoc (-t3 + t6) (-t9) t10,
          ← add_assoc (t2 + -t5) (-t3 + t6) (-t9 + t10)]
      congr 1
      rw [add_assoc t2 (-t5) (-t3 + t6), ← add_assoc (-t5) (-t3) t6,
          add_comm (-t5) (-t3), add_assoc (-t3) (-t5) t6, ← add_assoc t2 (-t3),
          ← add_assoc (t2 + -t3) (-t5) t6]
    have hc : (-t2 + t3 + t5 + -t6) + (t2 + -t3 + -t5 + t6) = 0 := by
      have hneg : -(t2 + -t3 + -t5 + t6) = -t2 + t3 + t5 + -t6 := by
        rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg]
      rw [← hneg, neg_add_cancel]
    rw [ha, hb]
    calc
      ((-t2 + t3 + t5 + -t6) + (-t4 + t7)) + ((t2 + -t3 + -t5 + t6) + (-t9 + t10))
          = ((-t2 + t3 + t5 + -t6) + (t2 + -t3 + -t5 + t6)) + ((-t4 + t7) + (-t9 + t10)) := by
            rw [add_assoc, ← add_assoc (-t4 + t7) (t2 + -t3 + -t5 + t6),
                add_comm (-t4 + t7) (t2 + -t3 + -t5 + t6),
                add_assoc (t2 + -t3 + -t5 + t6) (-t4 + t7), ← add_assoc]
      _ = (-t4 + t7) + (-t9 + t10) := by rw [hc, zero_add]
  have h5 : (t4 + -t7 + t9 + -t10) = -((-t4 + t7) + (-t9 + t10)) := by
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg, ← add_assoc]
  calc
    (t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7) + (t2 + -t5 + t8 + -t9) +
        -(t3 + -t6 + t8 + -t10) + (t4 + -t7 + t9 + -t10)
      = (((t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7)) +
          ((t2 + -t5 + t8 + -t9) + -(t3 + -t6 + t8 + -t10))) +
          (t4 + -t7 + t9 + -t10) := by
        rw [add_assoc ((t1 + -t2 + t3 + -t4) + -(t1 + -t5 + t6 + -t7))]
    _ = ((-t4 + t7) + (-t9 + t10)) + -((-t4 + t7) + (-t9 + t10)) := by rw [h1234, h5]
    _ = 0 := add_neg_cancel _

private lemma d3_d2_eq_zero {G A : Type} [Group G] [AddCommGroup A]
    (β : G → G → A) : IsThreeCocycle (d2 β) := by
  intro w x y z
  simp only [d3, d2, mul_assoc]
  exact ab_bar_cancel (β y z) (β (x * y) z) (β x (y * z)) (β x y)
    (β (w * (x * y)) z) (β (w * x) (y * z)) (β (w * x) y)
    (β w (x * (y * z))) (β w (x * y)) (β w x)

private lemma abHom_map_d2 {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    (φ : AbHom A B) (β : G → G → A) (x y z : G) :
    φ.toFun (d2 β x y z) = d2 (fun a b => φ.toFun (β a b)) x y z := by
  simp only [d2, φ.map_add, ab_hom_neg]

private lemma abHom_map_d3 {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    (φ : AbHom A B) (ω : G → G → G → A) (w x y z : G) :
    φ.toFun (d3 ω w x y z) = d3 (fun a b c => φ.toFun (ω a b c)) w x y z := by
  simp only [d3, φ.map_add, ab_hom_neg]

private lemma part1_proof :
    ∀ (G A B : Type) [Group G] [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B),
      (∀ (β : G → G → A), IsThreeCocycle (d2 β)) ∧
      (∀ (ω : G → G → G → A), Cohom3Eq ω ω) ∧
      (∀ (ω1 ω2 : G → G → G → A), Cohom3Eq ω1 ω2 → Cohom3Eq ω2 ω1) ∧
      (∀ (ω1 ω2 ω3 : G → G → G → A), Cohom3Eq ω1 ω2 → Cohom3Eq ω2 ω3 → Cohom3Eq ω1 ω3) ∧
      (∀ (ω : G → G → G → A), IsThreeCocycle ω →
        IsThreeCocycle (fun x y z => φ.toFun (ω x y z))) ∧
      (∀ (ω : G → G → G → A), IsThreeCobdry ω →
        IsThreeCobdry (fun x y z => φ.toFun (ω x y z))) := by
  intro G A B _ _ _ φ
  refine ⟨d3_d2_eq_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨fun _ _ => 0, fun x y z => ?_⟩
    simp only [d2, ab_neg_zero, add_zero, add_neg_cancel]
  · intro ω1 ω2 ⟨β, hβ⟩
    refine ⟨fun a b => -(β a b), fun x y z => ?_⟩
    have h1 := hβ x y z
    have hneg : ω2 x y z + -(ω1 x y z) = -(ω1 x y z + -(ω2 x y z)) := by
      rw [ab_neg_add, ab_neg_neg, add_comm]
    rw [hneg, h1]
    simp only [d2, ab_neg_add, ab_neg_neg]
  · intro ω1 ω2 ω3 ⟨β1, hβ1⟩ ⟨β2, hβ2⟩
    refine ⟨fun a b => β1 a b + β2 a b, fun x y z => ?_⟩
    have hsum : ω1 x y z + -(ω3 x y z) =
        (ω1 x y z + -(ω2 x y z)) + (ω2 x y z + -(ω3 x y z)) := by
      rw [add_assoc (ω1 x y z), ← add_assoc (-(ω2 x y z)) (ω2 x y z),
          neg_add_cancel, zero_add]
    rw [hsum, hβ1 x y z, hβ2 x y z]
    simp only [d2, ab_neg_add]
    have h4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : A,
        (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4) =
        (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) := by
      intro a1 a2 a3 a4 b1 b2 b3 b4
      have h2 : ∀ u1 u2 v1 v2 : A, (u1 + u2) + (v1 + v2) = (u1 + v1) + (u2 + v2) := by
        intro u1 u2 v1 v2
        rw [add_assoc, ← add_assoc u2 v1 v2, add_comm u2 v1,
            add_assoc v1 u2 v2, ← add_assoc]
      rw [h2 (a1 + a2 + a3) a4 (b1 + b2 + b3) b4,
          h2 (a1 + a2) a3 (b1 + b2) b3,
          h2 a1 a2 b1 b2]
    exact h4 _ _ _ _ _ _ _ _
  · intro ω hω w x y z
    rw [← abHom_map_d3 φ ω w x y z, hω w x y z, φ.map_zero]
  · intro ω ⟨β, hβ⟩
    refine ⟨fun a b => φ.toFun (β a b), fun x y z => ?_⟩
    rw [← abHom_map_d2 φ β x y z, hβ x y z]

/-! ## Section 2: Part 2 — Bockstein Connecting Homomorphism -/

private lemma d3_sub {G A : Type} [Group G] [AddCommGroup A]
    (f g : G → G → G → A) (w x y z : G) :
    d3 (fun a b c => f a b c + -(g a b c)) w x y z =
      d3 f w x y z + -(d3 g w x y z) := by
  simp only [d3, ab_neg_add, ab_neg_neg]
  have h5 : ∀ a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : A,
      (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) =
      (a1 + a2 + a3 + a4 + a5) + (b1 + b2 + b3 + b4 + b5) := by
    intro a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    have h2 : ∀ u1 u2 v1 v2 : A, (u1 + v1) + (u2 + v2) = (u1 + u2) + (v1 + v2) := by
      intro u1 u2 v1 v2
      rw [add_assoc, ← add_assoc v1 u2 v2, add_comm v1 u2,
          add_assoc u2 v1 v2, ← add_assoc]
    rw [h2 a1 a2 b1 b2,
        h2 (a1 + a2) a3 (b1 + b2) b3,
        h2 (a1 + a2 + a3) a4 (b1 + b2 + b3) b4,
        h2 (a1 + a2 + a3 + a4) a5 (b1 + b2 + b3 + b4) b5]
  exact h5 _ _ _ _ _ _ _ _ _ _

private lemma part2_proof :
    ∀ (G E Q : Type) [Group G] [AddCommGroup E] [AddCommGroup Q]
      (π : AbHom E Q) (s : Q → E),
      (∀ q, π.toFun (s q) = q) →
      (∀ (ω : G → G → G → Q), IsThreeCocycle ω →
        ∀ w x y z, π.toFun (d3 (fun a b c => s (ω a b c)) w x y z) = 0) ∧
      (∀ (β : G → G → Q),
        ∃ η : G → G → G → E,
          (∀ x y z, π.toFun (η x y z) = 0) ∧
          (∀ w x y z, d3 (fun a b c => s (d2 β a b c)) w x y z = d3 η w x y z)) := by
  intro G E Q _ _ _ π s hs
  refine ⟨?_, ?_⟩
  · intro ω hω w x y z
    rw [abHom_map_d3 π (fun a b c => s (ω a b c)) w x y z]
    have heq : (fun a b c => π.toFun (s (ω a b c))) = ω := by
      funext a b c; exact hs (ω a b c)
    rw [heq, hω w x y z]
  · intro β
    let η : G → G → G → E := fun a b c =>
      s (d2 β a b c) + -(d2 (fun u v => s (β u v)) a b c)
    refine ⟨η, ?_, ?_⟩
    · intro x y z
      simp only [η, π.map_add, ab_hom_neg, hs, abHom_map_d2 π (fun u v => s (β u v)) x y z]
      exact add_neg_cancel (d2 β x y z)
    · intro w x y z
      change d3 (fun a b c => s (d2 β a b c)) w x y z =
        d3 (fun a b c => s (d2 β a b c) + -(d2 (fun u v => s (β u v)) a b c)) w x y z
      rw [d3_sub, d3_d2_eq_zero (fun u v => s (β u v)) w x y z, ab_neg_zero, add_zero]

/-! ## Section 3: Part 3 — Genus-1 `SL₂(ℤ)` Mayer–Vietoris & Torsion Duality -/

private lemma oma_nsmulRec_add {A : Type} [AddCommGroup A] (k l : Nat) (a : A) :
    OMA.S_mo_162383.nsmulRec (k + l) a = OMA.S_mo_162383.nsmulRec k a + OMA.S_mo_162383.nsmulRec l a := by
  induction l with
  | zero => simp [OMA.S_mo_162383.nsmulRec]
  | succ l ih =>
    change OMA.S_mo_162383.nsmulRec (k + l) a + a = OMA.S_mo_162383.nsmulRec k a + (OMA.S_mo_162383.nsmulRec l a + a)
    rw [ih, add_assoc]

private lemma oma_nsmulRec_mul_zero {A : Type} [AddCommGroup A] (m : Nat) (a : A)
    (ha : OMA.S_mo_162383.nsmulRec m a = 0) (q : Nat) :
    OMA.S_mo_162383.nsmulRec (m * q) a = 0 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, oma_nsmulRec_add, ih, ha, add_zero]

private lemma oma_nsmulRec_mod {A : Type} [AddCommGroup A] (m : Nat) (a : A)
    (ha : OMA.S_mo_162383.nsmulRec m a = 0) (k : Nat) :
    OMA.S_mo_162383.nsmulRec (k % m) a = OMA.S_mo_162383.nsmulRec k a := by
  have hdiv : m * (k / m) + k % m = k := Nat.div_add_mod k m
  calc
    OMA.S_mo_162383.nsmulRec (k % m) a = 0 + OMA.S_mo_162383.nsmulRec (k % m) a := (zero_add _).symm
    _ = OMA.S_mo_162383.nsmulRec (m * (k / m)) a + OMA.S_mo_162383.nsmulRec (k % m) a := by rw [oma_nsmulRec_mul_zero m a ha]
    _ = OMA.S_mo_162383.nsmulRec (m * (k / m) + k % m) a := (oma_nsmulRec_add _ _ _).symm
    _ = OMA.S_mo_162383.nsmulRec k a := by rw [hdiv]

private lemma part3_proof :
    (∀ a1 a2 : Fin 4, ∀ b1 b2 : Fin 6,
      mvMap (⟨(a1.val + a2.val) % 4, Nat.mod_lt _ (by decide)⟩,
             ⟨(b1.val + b2.val) % 6, Nat.mod_lt _ (by decide)⟩) =
      ⟨((mvMap (a1, b1)).val + (mvMap (a2, b2)).val) % 12, Nat.mod_lt _ (by decide)⟩) ∧
    (∀ c : Fin 12, ∃ p : Fin 4 × Fin 6, mvMap p = c) ∧
    (∀ p : Fin 4 × Fin 6, mvMap p = 0 ↔ (p = (0, 0) ∨ p = (2, 3))) ∧
    (∀ (A : Type) [AddCommGroup A] (m : Nat) (hm : 0 < m),
      (∀ a : A, OMA.S_mo_162383.nsmulRec m a = 0 →
        ∃ f : Fin m → A,
          f ⟨0, hm⟩ = 0 ∧
          (∀ x y : Fin m, f (addMod m hm x y) = f x + f y) ∧
          (∀ h1 : 1 < m, f ⟨1, h1⟩ = a)) ∧
      (∀ f : Fin m → A,
        f ⟨0, hm⟩ = 0 →
        (∀ x y : Fin m, f (addMod m hm x y) = f x + f y) →
        ∀ h1 : 1 < m, OMA.S_mo_162383.nsmulRec m (f ⟨1, h1⟩) = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a1 a2 b1 b2
    apply Fin.ext
    dsimp only [mvMap]
    omega
  · intro c
    refine ⟨(⟨c.val % 4, Nat.mod_lt _ (by decide)⟩,
             ⟨(5 * c.val) % 6, Nat.mod_lt _ (by decide)⟩), ?_⟩
    apply Fin.ext
    dsimp only [mvMap]
    omega
  · intro p
    rcases p with ⟨a, b⟩
    constructor
    · intro h
      have hv : (3 * a.val + 2 * b.val) % 12 = 0 := congrArg Fin.val h
      have ha : a.val < 4 := a.isLt
      have hb : b.val < 6 := b.isLt
      by_cases h0 : a.val = 0
      · left
        have hb0 : b.val = 0 := by omega
        exact Prod.ext (Fin.ext h0) (Fin.ext hb0)
      · right
        have ha2 : a.val = 2 := by omega
        have hb3 : b.val = 3 := by omega
        exact Prod.ext (Fin.ext ha2) (Fin.ext hb3)
    · rintro (h | h)
      · rw [h]; rfl
      · rw [h]; rfl
  · intro A _ m hm
    refine ⟨?_, ?_⟩
    · intro a ha
      refine ⟨fun x => OMA.S_mo_162383.nsmulRec x.val a, rfl, ?_, ?_⟩
      · intro x y
        dsimp only [addMod]
        rw [oma_nsmulRec_mod m a ha, oma_nsmulRec_add]
      · intro _
        simp only [OMA.S_mo_162383.nsmulRec, zero_add]
    · intro f hf0 hfadd h1
      have hrec : ∀ k (hk : k < m), f ⟨k, hk⟩ = OMA.S_mo_162383.nsmulRec k (f ⟨1, h1⟩) := by
        intro k
        induction k with
        | zero =>
          intro hk
          exact hf0
        | succ k ih =>
          intro hk
          have hk' : k < m := by omega
          have heq : addMod m hm ⟨k, hk'⟩ ⟨1, h1⟩ = ⟨k + 1, hk⟩ := by
            apply Fin.ext
            dsimp only [addMod]
            exact Nat.mod_eq_of_lt hk
          rw [← heq, hfadd, ih hk']
          rfl
      have hm1 : m - 1 < m := by omega
      have hadd0 : addMod m hm ⟨m - 1, hm1⟩ ⟨1, h1⟩ = ⟨0, hm⟩ := by
        apply Fin.ext
        dsimp only [addMod]
        have hsum : m - 1 + 1 = m := by omega
        rw [hsum, Nat.mod_self]
      have hm_eq : m = (m - 1) + 1 := by omega
      have hstep : OMA.S_mo_162383.nsmulRec m (f ⟨1, h1⟩) =
          OMA.S_mo_162383.nsmulRec ((m - 1) + 1) (f ⟨1, h1⟩) :=
        congrArg (fun k => OMA.S_mo_162383.nsmulRec k (f ⟨1, h1⟩)) hm_eq
      rw [hstep]
      change OMA.S_mo_162383.nsmulRec (m - 1) (f ⟨1, h1⟩) + f ⟨1, h1⟩ = 0
      rw [← hrec (m - 1) hm1, ← hfadd, hadd0, hf0]

/-! ## Section 4: Part 4 — Explicit Order-`m` Carry 3-Cocycle on `C_m` -/

private lemma carryBit_cocycle (m : Nat) (hm : 0 < m) (x y z : Fin m) :
    carryBit m (addMod m hm x y) z + carryBit m x y =
      carryBit m x (addMod m hm y z) + carryBit m y z := by
  dsimp only [carryBit, addMod]
  have hL : ((x.val + y.val) % m + z.val) / m + (x.val + y.val) / m =
      (x.val + y.val + z.val) / m := by
    have hdiv := Nat.div_add_mod (x.val + y.val) m
    have heq : x.val + y.val + z.val =
        ((x.val + y.val) % m + z.val) + m * ((x.val + y.val) / m) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm]
  have hR : (x.val + (y.val + z.val) % m) / m + (y.val + z.val) / m =
      (x.val + y.val + z.val) / m := by
    have hdiv := Nat.div_add_mod (y.val + z.val) m
    have heq : x.val + y.val + z.val =
        (x.val + (y.val + z.val) % m) + m * ((y.val + z.val) / m) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hm]
  omega

private lemma cyclicCocycle_is_cocycle (m : Nat) (hm : 0 < m) (w x y z : Fin m) :
    d3Cyc m hm (cyclicCocycle m) w x y z % (m : Int) = 0 := by
  have hcar := carryBit_cocycle m hm x y z
  have hwx : (x.val : Int) - ((addMod m hm w x).val : Int) =
      (m : Int) * carryBit m w x - (w.val : Int) := by
    dsimp only [addMod, carryBit]
    have hdiv := Nat.div_add_mod (w.val + x.val) m
    omega
  have hexpand : d3Cyc m hm (cyclicCocycle m) w x y z =
      (m : Int) * (carryBit m w x * carryBit m y z) := by
    dsimp only [d3Cyc, cyclicCocycle]
    have h1 : (x.val : Int) * carryBit m y z - ((addMod m hm w x).val : Int) * carryBit m y z =
        ((x.val : Int) - ((addMod m hm w x).val : Int)) * carryBit m y z :=
      (Int.sub_mul _ _ _).symm
    have h2 : (w.val : Int) * carryBit m (addMod m hm x y) z -
        (w.val : Int) * carryBit m x (addMod m hm y z) +
        (w.val : Int) * carryBit m x y =
        (w.val : Int) * (carryBit m (addMod m hm x y) z -
          carryBit m x (addMod m hm y z) + carryBit m x y) := by
      rw [← Int.mul_sub, ← Int.mul_add]
    have h3 : carryBit m (addMod m hm x y) z -
        carryBit m x (addMod m hm y z) + carryBit m x y = carryBit m y z := by omega
    have h4 : ((m : Int) * carryBit m w x - (w.val : Int)) * carryBit m y z =
        (m : Int) * (carryBit m w x * carryBit m y z) - (w.val : Int) * carryBit m y z := by
      rw [Int.sub_mul, Int.mul_assoc]
    calc
      (x.val : Int) * carryBit m y z - ((addMod m hm w x).val : Int) * carryBit m y z +
          (w.val : Int) * carryBit m (addMod m hm x y) z -
          (w.val : Int) * carryBit m x (addMod m hm y z) +
          (w.val : Int) * carryBit m x y
        = ((x.val : Int) * carryBit m y z - ((addMod m hm w x).val : Int) * carryBit m y z) +
          ((w.val : Int) * carryBit m (addMod m hm x y) z -
            (w.val : Int) * carryBit m x (addMod m hm y z) +
            (w.val : Int) * carryBit m x y) := by omega
      _ = ((m : Int) * (carryBit m w x * carryBit m y z) - (w.val : Int) * carryBit m y z) +
          (w.val : Int) * carryBit m y z := by rw [h1, hwx, h4, h2, h3]
      _ = (m : Int) * (carryBit m w x * carryBit m y z) := by omega
  rw [hexpand, Int.mul_emod_right]

private lemma intSum_add (f g : Nat → Int) (n : Nat) :
    intSum (fun k => f k + g k) n = intSum f n + intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_sub_succ (f : Nat → Int) (n : Nat) :
    intSum (fun k => f k - f (k + 1)) n = f 0 - f n := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_succ_sub (f : Nat → Int) (n : Nat) :
    intSum (fun k => f (k + 1) - f k) n = f n - f 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum, ih]
    omega

private lemma intSum_congr (f g : Nat → Int) (n : Nat) (h : ∀ k, k < n → f k = g k) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intSum, ih (fun k hk => h k (by omega)), h n (by omega)]

private lemma d2Cyc_diag_sum_zero (m : Nat) (hm : 2 ≤ m) (β : Fin m → Fin m → Int) :
    intSum (fun k =>
      if hk : k < m then
        d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
      else 0) m = 0 := by
  have hm0 : 0 < m := by omega
  let g1 : Nat → Int := fun k => β ⟨k % m, Nat.mod_lt _ hm0⟩ ⟨1, by omega⟩
  let g2 : Nat → Int := fun k => β ⟨1, by omega⟩ ⟨k % m, Nat.mod_lt _ hm0⟩
  have hcongr : intSum (fun k =>
      if hk : k < m then
        d2Cyc m hm0 β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
      else 0) m =
      intSum (fun k => (g1 k - g1 (k + 1)) + (g2 (k + 1) - g2 k)) m := by
    refine intSum_congr _ _ m (fun k hk => ?_)
    rw [dif_pos hk]
    dsimp only [d2Cyc, g1, g2, addMod]
    have hkm : k % m = k := Nat.mod_eq_of_lt hk
    have h1k : (1 + k) % m = (k + 1) % m := by rw [Nat.add_comm]
    have hf1 : (⟨k % m, Nat.mod_lt _ hm0⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hkm
    have hf2 : (⟨(1 + k) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
        ⟨(k + 1) % m, Nat.mod_lt _ hm0⟩ := Fin.ext h1k
    rw [hf1, hf2]
    omega
  rw [hcongr, intSum_add, intSum_sub_succ, intSum_succ_sub]
  have hg1 : g1 m = g1 0 := by
    dsimp only [g1]
    congr 1
    exact Fin.ext (by simp)
  have hg2 : g2 m = g2 0 := by
    dsimp only [g2]
    congr 1
    exact Fin.ext (by simp)
  rw [hg1, hg2]
  omega

private lemma intSum_mod_zero (m : Nat) (f : Nat → Int) (n : Nat)
    (h : ∀ k, k < n → f k % (m : Int) = 0) :
    intSum f n % (m : Int) = 0 := by
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    simp only [intSum]
    rw [Int.add_emod, ih (fun k hk => h k (by omega)), h n (by omega)]
    simp

private lemma cyclicCocycle_diag_sum (m : Nat) (hm : 2 ≤ m) (r : Int) :
    intSum (fun k =>
      if hk : k < m then
        r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
      else 0) m = r := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hzero : intSum (fun k =>
      if hk : k < m then
        r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
      else 0) (m - 1) = 0 := by
    have h0 : intSum (fun _ => (0 : Int)) (m - 1) = 0 := by
      have : ∀ n, intSum (fun _ => (0 : Int)) n = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => simp [intSum, ih]
      exact this (m - 1)
    rw [← h0]
    refine intSum_congr _ _ (m - 1) (fun k hk => ?_)
    have hkm : k < m := by omega
    rw [dif_pos hkm]
    dsimp only [cyclicCocycle, carryBit]
    have hdiv : (k + 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
    simp
  have hlast : (if hk : m - 1 < m then
      r * cyclicCocycle m ⟨1, by omega⟩ ⟨m - 1, hk⟩ ⟨1, by omega⟩ else 0) = r := by
    have hlt : m - 1 < m := by omega
    rw [dif_pos hlt]
    dsimp only [cyclicCocycle, carryBit]
    have hsum : m - 1 + 1 = m := by omega
    rw [hsum, Nat.div_self (by omega)]
    omega
  let F : Nat → Int := fun k =>
    if hk : k < m then
      r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
    else 0
  have hstep : intSum F m = intSum F ((m - 1) + 1) := congrArg (intSum F) hm_eq
  change intSum F m = r
  rw [hstep]
  change intSum F (m - 1) + F (m - 1) = r
  have hF : F (m - 1) = r := hlast
  rw [hzero, hF, Int.zero_add]

private lemma cyclicCocycle_not_cobdry (m : Nat) (hm : 2 ≤ m) (r : Int)
    (hr1 : 1 ≤ r) (hr2 : r < (m : Int)) :
    ¬ ∃ β : Fin m → Fin m → Int,
      ∀ x y z : Fin m,
        (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : Int) = 0 := by
  rintro ⟨β, hβ⟩
  let f : Nat → Int := fun k =>
    if hk : k < m then
      r * cyclicCocycle m ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
    else 0
  let g : Nat → Int := fun k =>
    if hk : k < m then
      d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
    else 0
  have hdiff_mod : intSum (fun k => f k + -(g k)) m % (m : Int) = 0 := by
    refine intSum_mod_zero m _ m (fun k hk => ?_)
    dsimp only [f, g]
    rw [dif_pos hk, dif_pos hk]
    exact hβ ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
  have hsum_neg : intSum (fun k => -(g k)) m = -(intSum g m) := by
    have : ∀ n, intSum (fun k => -(g k)) n = -(intSum g n) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [intSum, ih]; omega
    exact this m
  rw [intSum_add, hsum_neg, cyclicCocycle_diag_sum m hm r, d2Cyc_diag_sum_zero m hm β] at hdiff_mod
  have hmod : r % (m : Int) = r := Int.emod_eq_of_lt (by omega) hr2
  have hr0 : r + -(0 : Int) = r := by omega
  rw [hr0, hmod] at hdiff_mod
  omega

private lemma part4_proof :
    (∀ (m : Nat) (hm : 0 < m) (w x y z : Fin m),
      d3Cyc m hm (cyclicCocycle m) w x y z % (m : Int) = 0) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (β : Fin m → Fin m → Int),
      intSum (fun k =>
        if hk : k < m then
          d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩
        else 0) m = 0) ∧
    (∀ (m : Nat) (hm : 2 ≤ m) (r : Int),
      1 ≤ r → r < (m : Int) →
      ¬ ∃ β : Fin m → Fin m → Int,
        ∀ x y z : Fin m,
          (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : Int) = 0) ∧
    (∀ r : Int, 1 ≤ r → r < 12 →
      ¬ ∃ β : Fin 12 → Fin 12 → Int,
        ∀ x y z : Fin 12,
          (r * cyclicCocycle 12 x y z - d2Cyc 12 (by decide) β x y z) % 12 = 0) := by
  refine ⟨cyclicCocycle_is_cocycle, d2Cyc_diag_sum_zero, cyclicCocycle_not_cobdry, ?_⟩
  intro r hr1 hr2
  exact cyclicCocycle_not_cobdry 12 (by decide) r hr1 hr2

/-! ## Section 5: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_162383.main :=
  ⟨part1_proof, part2_proof, part3_proof, part4_proof⟩
