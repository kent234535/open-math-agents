import OMAStatements.S_mo_180439
import Mathlib.Init

/-!
# Proof of MathOverflow 180439: Goldman–Millson Deformation Theory & Quadratic Obstructions

Complete first-principles proof (sole import `Mathlib.Init`, zero `Classical.choice`).
All helper lemmas are `private` and reachable from `OMA.solution`.
-/

namespace OMA.P_mo_180439

open OMA.S_mo_180439

/-! ### 1. Basic Abelian Group and dgLa Lemmas -/

private theorem ab_add_zero (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_eq_neg_of_add_eq_zero (A : AbGroup) {x y : A.Carrier}
    (h : A.add x y = A.zero) : y = A.neg x := by
  calc
    y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc (A.neg x) x y
    _ = A.add (A.neg x) A.zero := by rw [h]
    _ = A.neg x := ab_add_zero A (A.neg x)

private theorem ab_cancel_left (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  calc
    b = A.add A.zero b := (A.zero_add b).symm
    _ = A.add (A.add (A.neg a) a) b := by rw [A.add_left_neg]
    _ = A.add (A.neg a) (A.add a b) := A.add_assoc (A.neg a) a b
    _ = A.add (A.neg a) (A.add a c) := by rw [h]
    _ = A.add (A.add (A.neg a) a) c := (A.add_assoc (A.neg a) a c).symm
    _ = A.add A.zero c := by rw [A.add_left_neg]
    _ = c := A.zero_add c

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero A (A.zero_add A.zero)).symm

private theorem dgla_d_zero (L : DGLA) (k : Nat) :
    L.d k (L.L k).zero = (L.L (k + 1)).zero := by
  have h1 : (L.L (k + 1)).add (L.d k (L.L k).zero) (L.d k (L.L k).zero) =
      (L.L (k + 1)).add (L.d k (L.L k).zero) (L.L (k + 1)).zero := by
    calc
      (L.L (k + 1)).add (L.d k (L.L k).zero) (L.d k (L.L k).zero)
          = L.d k ((L.L k).add (L.L k).zero (L.L k).zero) := (L.d_add k _ _).symm
      _ = L.d k (L.L k).zero := by rw [(L.L k).zero_add]
      _ = (L.L (k + 1)).add (L.d k (L.L k).zero) (L.L (k + 1)).zero := (ab_add_zero _ _).symm
  exact ab_cancel_left (L.L (k + 1)) h1

private theorem dgla_d_neg (L : DGLA) (k : Nat) (x : (L.L k).Carrier) :
    L.d k ((L.L k).neg x) = (L.L (k + 1)).neg (L.d k x) := by
  apply ab_eq_neg_of_add_eq_zero (L.L (k + 1))
  calc
    (L.L (k + 1)).add (L.d k x) (L.d k ((L.L k).neg x))
        = L.d k ((L.L k).add x ((L.L k).neg x)) := (L.d_add k _ _).symm
    _ = L.d k ((L.L k).add ((L.L k).neg x) x) := by rw [(L.L k).add_comm]
    _ = L.d k (L.L k).zero := by rw [(L.L k).add_left_neg]
    _ = (L.L (k + 1)).zero := dgla_d_zero L k

private theorem dgla_br_zero_left (L : DGLA) {a b : Nat} (y : (L.L b).Carrier) :
    L.br (L.L a).zero y = (L.L (a + b)).zero := by
  have h1 : (L.L (a + b)).add (L.br (L.L a).zero y) (L.br (L.L a).zero y) =
      (L.L (a + b)).add (L.br (L.L a).zero y) (L.L (a + b)).zero := by
    calc
      (L.L (a + b)).add (L.br (L.L a).zero y) (L.br (L.L a).zero y)
          = L.br ((L.L a).add (L.L a).zero (L.L a).zero) y := (L.br_add_left _ _ _).symm
      _ = L.br (L.L a).zero y := by rw [(L.L a).zero_add]
      _ = (L.L (a + b)).add (L.br (L.L a).zero y) (L.L (a + b)).zero := (ab_add_zero _ _).symm
  exact ab_cancel_left (L.L (a + b)) h1

private theorem dgla_br_zero_right (L : DGLA) {a b : Nat} (x : (L.L a).Carrier) :
    L.br x (L.L b).zero = (L.L (a + b)).zero := by
  have h1 : (L.L (a + b)).add (L.br x (L.L b).zero) (L.br x (L.L b).zero) =
      (L.L (a + b)).add (L.br x (L.L b).zero) (L.L (a + b)).zero := by
    calc
      (L.L (a + b)).add (L.br x (L.L b).zero) (L.br x (L.L b).zero)
          = L.br x ((L.L b).add (L.L b).zero (L.L b).zero) := (L.br_add_right _ _ _).symm
      _ = L.br x (L.L b).zero := by rw [(L.L b).zero_add]
      _ = (L.L (a + b)).add (L.br x (L.L b).zero) (L.L (a + b)).zero := (ab_add_zero _ _).symm
  exact ab_cancel_left (L.L (a + b)) h1

private theorem sumAb_zero (A : AbGroup) :
    ∀ (n : Nat) (f : Fin n → A.Carrier), (∀ i, f i = A.zero) → sumAb A n f = A.zero
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp only [sumAb]
    rw [sumAb_zero A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _),
        hf ⟨n, Nat.lt_succ_self n⟩, A.zero_add]

/-! ### 2. Part 1: Maurer–Cartan Primary Obstruction & Cohomology Descent -/

private theorem mc_leading_obstruction (L : DGLA) (s : FormalMCSeries L) :
    IsCocycle1 L (s.α 1) ∧ IsCoboundary2 L (L.br (s.α 1) (s.α 1)) := by
  refine ⟨s.mc_one, ?_⟩
  have h2 := s.mc_higher 2 (Nat.le_refl 2)
  have hsum :
      sumAb (L.L 2) (2 - 1) (fun i => L.br (s.α (i.val + 1)) (s.α (2 - (i.val + 1)))) =
        L.br (s.α 1) (s.α 1) := by
    change (L.L 2).add (L.L 2).zero (L.br (s.α 1) (s.α 1)) = L.br (s.α 1) (s.α 1)
    exact (L.L 2).zero_add _
  rw [hsum] at h2
  refine ⟨(L.L 1).neg ((L.L 1).add (s.α 2) (s.α 2)), ?_⟩
  rw [dgla_d_neg, L.d_add]
  exact (ab_eq_neg_of_add_eq_zero (L.L 2) h2).symm

private theorem primary_obstructed_not_integrates (L : DGLA) (u : (L.L 1).Carrier)
    (hobs : IsPrimaryObstructed L u) : ¬ IntegratesToMC L u := by
  rintro ⟨s, hs⟩
  have hcb := (mc_leading_obstruction L s).2
  rw [hs] at hcb
  exact hobs.2 hcb

private theorem br_cocycle_cocycle (L : DGLA) (u v : (L.L 1).Carrier)
    (hu : IsCocycle1 L u) (hv : IsCocycle1 L v) :
    L.d 2 (L.br u v) = (L.L 3).zero := by
  rw [L.leibniz_11 u v, hu, hv, dgla_br_zero_left L v, dgla_br_zero_right L u,
      ab_neg_zero (L.L 3), (L.L 3).zero_add]

private theorem br_coboundary_cocycle (L : DGLA) (z : (L.L 0).Carrier) (u : (L.L 1).Carrier)
    (hu : IsCocycle1 L u) : IsCoboundary2 L (L.br (L.d 0 z) u) := by
  refine ⟨L.br z u, ?_⟩
  rw [L.leibniz_01 z u, hu, dgla_br_zero_right L z, ab_add_zero (L.L 2)]

/-! ### 3. Part 2: Goldman–Millson Quadratic Cone Characterization (Formal dgLas) -/

private theorem formal_integrates_iff_br_zero (L : DGLA) (hform : IsFormalDGLA L)
    (u : (L.L 1).Carrier) : IntegratesToMC L u ↔ L.br u u = (L.L 2).zero := by
  constructor
  · rintro ⟨s, hs⟩
    rcases (mc_leading_obstruction L s).2 with ⟨v, hv⟩
    rw [hs] at hv
    rw [← hv, hform 1 v]
  · intro hbr
    refine ⟨{
      α := fun k => if k = 1 then u else (L.L 1).zero
      α_zero := rfl
      mc_one := hform 1 u
      mc_higher := fun k _ => by
        rw [hform 1, (L.L 2).zero_add]
        have hsum :
            sumAb (L.L 2) (k - 1)
              (fun i => L.br (if i.val + 1 = 1 then u else (L.L 1).zero)
                             (if k - (i.val + 1) = 1 then u else (L.L 1).zero)) =
              (L.L 2).zero := by
          apply sumAb_zero
          intro i
          by_cases h1 : i.val + 1 = 1
          · simp only [h1, ↓reduceIte]
            by_cases h2 : k - 1 = 1
            · simp only [h2, ↓reduceIte]
              exact hbr
            · simp only [h2, ↓reduceIte]
              exact dgla_br_zero_right L u
          · simp only [h1, ↓reduceIte]
            exact dgla_br_zero_left L _
        rw [hsum, (L.L 2).zero_add]
    }, rfl⟩

/-! ### 4. Part 3: Polarization Equivalence -/

private theorem polarization_iff (L : DGLA) (htf : IsTwoTorsionFree (L.L 2)) :
    (∀ u : (L.L 1).Carrier, L.br u u = (L.L 2).zero) ↔
    (∀ u v : (L.L 1).Carrier, L.br u v = (L.L 2).zero) := by
  constructor
  · intro hq u v
    have hsum : L.br ((L.L 1).add u v) ((L.L 1).add u v) = (L.L 2).zero := hq _
    rw [L.br_add_left, L.br_add_right, L.br_add_right, hq u, hq v,
        (L.L 2).zero_add, ab_add_zero (L.L 2), L.br_symm_11 u v] at hsum
    exact htf (L.br u v) hsum
  · intro hb u
    exact hb u u

/-! ### 5. Part 4: Formal Kähler dgLa Properties & `sl₂` Jacobi Identity -/

private theorem kahlerSl2_formal : IsFormalDGLA kahlerSl2DGLA :=
  fun _ _ => rfl

private theorem kahlerSl2_two_torsion_free : IsTwoTorsionFree (kahlerSl2DGLA.L 2) := by
  intro x hx
  cases x
  simp only [kahlerSl2DGLA, kahlerSl2Ab, sl2AbGroup, sl2Add, sl2Zero, Sl2Int.mk.injEq] at hx ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem int_mul_cyc1 (a b c : Int) : b * (c * a) = a * (b * c) := by
  rw [Int.mul_comm b (c * a), Int.mul_assoc c a b, Int.mul_comm c (a * b), Int.mul_assoc a b c]

private theorem int_mul_cyc2 (a b c : Int) : c * (a * b) = a * (b * c) := by
  rw [Int.mul_comm c (a * b), Int.mul_assoc a b c]

private theorem int_mul_two_right (a b : Int) : a * (2 * b) = 2 * (a * b) := by
  rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]

private theorem sl2_jacobi (x y z : Sl2Int) :
    sl2Add (sl2Bracket x (sl2Bracket y z))
      (sl2Add (sl2Bracket y (sl2Bracket z x)) (sl2Bracket z (sl2Bracket x y))) = sl2Zero := by
  rcases x with ⟨hx, ex, fx⟩
  rcases y with ⟨hy, ey, fy⟩
  rcases z with ⟨hz, ez, fz⟩
  simp only [sl2Add, sl2Bracket, sl2Zero, Sl2Int.mk.injEq,
    Int.mul_sub, int_mul_two_right]
  refine ⟨?_, ?_, ?_⟩
  · rw [int_mul_cyc1 hx ey fz, int_mul_cyc1 fx ey hz,
        int_mul_cyc1 ex fy hz, int_mul_cyc1 hx fy ez,
        int_mul_cyc2 fx hy ez, int_mul_cyc2 hx fy ez,
        int_mul_cyc2 hx ey fz, int_mul_cyc2 ex hy fz]
    omega
  · rw [int_mul_cyc1 ex hy hz, int_mul_cyc1 hx hy ez,
        int_mul_cyc1 fx ey ez, int_mul_cyc1 ex ey fz,
        int_mul_cyc2 hx ey hz, int_mul_cyc2 ex hy hz,
        int_mul_cyc2 ex fy ez, int_mul_cyc2 fx ey ez]
    omega
  · rw [int_mul_cyc1 fx fy ez, int_mul_cyc1 ex fy fz,
        int_mul_cyc1 hx hy fz, int_mul_cyc1 fx hy hz,
        int_mul_cyc2 ex fy fz, int_mul_cyc2 fx ey fz,
        int_mul_cyc2 fx hy hz, int_mul_cyc2 hx fy hz]
    omega

/-! ### 6. Part 5: Explicit Obstructed vs. Unobstructed Deformations -/

private theorem obstructed_br_eq :
    kahlerSl2DGLA.br obstructedDef obstructedDef = ⟨0, 4, 0⟩ := rfl

private theorem obstructed_primary :
    IsPrimaryObstructed kahlerSl2DGLA obstructedDef := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, hv⟩
  change sl2Zero = ⟨0, 4, 0⟩ at hv
  simp only [sl2Zero, Sl2Int.mk.injEq] at hv
  omega

private theorem obstructed_not_integrates :
    ¬ IntegratesToMC kahlerSl2DGLA obstructedDef :=
  primary_obstructed_not_integrates kahlerSl2DGLA obstructedDef obstructed_primary

private theorem unobstructed_br_eq :
    kahlerSl2DGLA.br unobstructedDef unobstructedDef = sl2Zero := rfl

private theorem unobstructed_integrates :
    IntegratesToMC kahlerSl2DGLA unobstructedDef :=
  (formal_integrates_iff_br_zero kahlerSl2DGLA kahlerSl2_formal unobstructedDef).2
    unobstructed_br_eq

end OMA.P_mo_180439

theorem OMA.solution : type_of% @OMA.S_mo_180439.main :=
  ⟨⟨OMA.P_mo_180439.mc_leading_obstruction,
    OMA.P_mo_180439.primary_obstructed_not_integrates,
    OMA.P_mo_180439.br_cocycle_cocycle,
    OMA.P_mo_180439.br_coboundary_cocycle⟩,
   OMA.P_mo_180439.formal_integrates_iff_br_zero,
   OMA.P_mo_180439.polarization_iff,
   ⟨OMA.P_mo_180439.kahlerSl2_formal,
    OMA.P_mo_180439.kahlerSl2_two_torsion_free,
    OMA.P_mo_180439.sl2_jacobi⟩,
   ⟨OMA.P_mo_180439.obstructed_br_eq,
    OMA.P_mo_180439.obstructed_primary,
    OMA.P_mo_180439.obstructed_not_integrates,
    OMA.P_mo_180439.unobstructed_br_eq,
    OMA.P_mo_180439.unobstructed_integrates⟩⟩
