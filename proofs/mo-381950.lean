import OMAStatements.S_mo_381950

/-!
# Proof of mo-381950: Finite Groups Arising as Galois Groups of Maximal Unramified Extensions

Constructive proof (zero `Classical.choice`) of all four parts of
`OMA.S_mo_381950.main`.
-/

namespace OMA.S_mo_381950

-- ============================================================================
-- 1. Golod-Shafarevich / Shafarevich Finiteness Bounds
-- ============================================================================

private theorem part1_golod_shafarevich :
    (∀ (d r ρ δ : Nat), 4 * r > d * d → r ≤ d + ρ + δ →
      ((d : Int) - 2) * ((d : Int) - 2) < 4 * ((ρ : Int) + (δ : Int) + 1)) ∧
    (∀ (d r : Nat), 4 * r > d * d → r ≤ d → d ≤ 3) ∧
    (∀ (d r : Nat), 4 * r > d * d → r ≤ d + 1 → d ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d r ρ δ hgs hshaf
    have h1 : d * d < 4 * (d + ρ + δ) := by omega
    have h1z : ((d : Int) * (d : Int)) < 4 * ((d : Int) + (ρ : Int) + (δ : Int)) := by
      have : ((d * d : Nat) : Int) < ((4 * (d + ρ + δ) : Nat) : Int) := Int.ofNat_lt.mpr h1
      simpa [Int.natCast_mul, Int.natCast_add] using this
    have hexpand : ((d : Int) - 2) * ((d : Int) - 2) = (d : Int) * (d : Int) - 4 * (d : Int) + 4 := by
      have hsub : ∀ x : Int, (x - 2) * (x - 2) = x * x - 4 * x + 4 := by
        intro x
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      exact hsub (d : Int)
    rw [hexpand]
    omega
  · intro d r hgs hshaf
    have h1 : d * d < 4 * d := by omega
    cases d with
    | zero => omega
    | succ d' =>
        have : d' + 1 < 4 := by
          by_cases h4 : d' + 1 ≥ 4
          · have hge : (d' + 1) * (d' + 1) ≥ 4 * (d' + 1) := Nat.mul_le_mul_right (d' + 1) h4
            omega
          · omega
        omega
  · intro d r hgs hshaf
    have h1 : d * d < 4 * (d + 1) := by omega
    by_cases h5 : d ≥ 5
    · have hge : d * d ≥ 5 * d := Nat.mul_le_mul_right d h5
      omega
    · omega

-- ============================================================================
-- 2. Hilbert Class Field Tower & Derived Series
-- ============================================================================

private theorem grp_mul_left_cancel (G : Grp) (a b c : G.carrier)
    (h : G.mul a b = G.mul a c) : b = c := by
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.mul_left_inv]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.mul_left_inv]
    _ = c := G.one_mul c

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  apply grp_mul_left_cancel G G.one
  rw [G.one_mul, G.mul_one]
  exact (G.mul_one (G.inv G.one)).symm.trans (G.mul_left_inv G.one)

private theorem comm_eq_one_of_comm (G : Grp) (a b : G.carrier)
    (hab : G.mul a b = G.mul b a) : comm G a b = G.one := by
  dsimp only [comm]
  calc
    G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)
        = G.mul (G.mul (G.mul b a) (G.inv a)) (G.inv b) := by rw [hab]
    _ = G.mul (G.mul b (G.mul a (G.inv a))) (G.inv b) := by rw [G.mul_assoc b a (G.inv a)]
    _ = G.mul (G.mul b G.one) (G.inv b) := by
          have hri : G.mul a (G.inv a) = G.one := by
            apply grp_mul_left_cancel G (G.inv a)
            rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]
          rw [hri]
    _ = G.mul b (G.inv b) := by rw [G.mul_one]
    _ = G.one := by
          apply grp_mul_left_cancel G (G.inv b)
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]

private theorem comm_of_comm_eq_one (G : Grp) (a b : G.carrier)
    (h : comm G a b = G.one) : G.mul a b = G.mul b a := by
  have h1 : G.mul (comm G a b) (G.mul b a) = G.mul b a := by
    rw [h, G.one_mul]
  dsimp only [comm] at h1
  have h2 : G.mul (G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)) (G.mul b a) = G.mul a b := by
    calc
      G.mul (G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)) (G.mul b a)
          = G.mul (G.mul (G.mul a b) (G.inv a)) (G.mul (G.inv b) (G.mul b a)) := G.mul_assoc _ _ _
      _ = G.mul (G.mul (G.mul a b) (G.inv a)) (G.mul (G.mul (G.inv b) b) a) := by
            rw [← G.mul_assoc (G.inv b) b a]
      _ = G.mul (G.mul (G.mul a b) (G.inv a)) a := by rw [G.mul_left_inv, G.one_mul]
      _ = G.mul (G.mul a b) (G.mul (G.inv a) a) := G.mul_assoc _ _ _
      _ = G.mul a b := by rw [G.mul_left_inv, G.mul_one]
  rw [h2] at h1
  exact h1

private theorem commSub_mono (G : Grp) {S T : G.carrier → Prop}
    (hST : ∀ x, S x → T x) {x : G.carrier} (hx : CommSub G S x) :
    CommSub G T x := by
  induction hx with
  | one => exact CommSub.one
  | gen a b ha hb => exact CommSub.gen a b (hST a ha) (hST b hb)
  | mul _ _ ihx ihy => exact CommSub.mul ihx ihy
  | inv _ ihx => exact CommSub.inv ihx

private theorem part2_tower_derived :
    ∀ (G : Grp),
      ((∀ a b : G.carrier, G.mul a b = G.mul b a) ↔
       (∀ x : G.carrier, derivedSeries G 1 x → x = G.one)) ∧
      ((∀ x : G.carrier, derivedSeries G 1 x) → ∀ n x, derivedSeries G n x) := by
  intro G
  constructor
  · constructor
    · intro hab x hx
      induction hx with
      | one => rfl
      | gen a b _ _ => exact comm_eq_one_of_comm G a b (hab a b)
      | mul _ _ ihx ihy => rw [ihx, ihy, G.one_mul]
      | inv _ ihx => rw [ihx, grp_inv_one]
    · intro h1 a b
      exact comm_of_comm_eq_one G a b (h1 (comm G a b) (CommSub.gen a b trivial trivial))
  · intro hperf n
    induction n with
    | zero => intro _; exact trivial
    | succ k ih =>
        intro x
        exact commSub_mono G (fun y _ => ih y) (hperf x)

-- ============================================================================
-- 3. Concrete Non-Abelian Finite Groups S₃ (order 6) and Q₈ (order 8)
-- ============================================================================

private theorem s3_derived1 (x : S3Grp.carrier) :
    derivedSeries S3Grp 1 x ↔ x.val % 2 = 0 := by
  constructor
  · intro hx
    induction hx with
    | one => decide
    | gen a b _ _ =>
        have h : ∀ u v : Fin 6, (comm S3Grp u v).val % 2 = 0 := by decide
        exact h a b
    | mul _ _ ihx ihy =>
        have h : ∀ u v : Fin 6, u.val % 2 = 0 → v.val % 2 = 0 → (s3Mul u v).val % 2 = 0 := by decide
        exact h _ _ ihx ihy
    | inv _ ihx =>
        have h : ∀ u : Fin 6, u.val % 2 = 0 → (s3Inv u).val % 2 = 0 := by decide
        exact h _ ihx
  · intro heven
    rcases x with ⟨v, hv⟩
    dsimp only at heven
    have hv_cases : v = 0 ∨ v = 2 ∨ v = 4 := by omega
    rcases hv_cases with rfl | rfl | rfl
    · exact CommSub.one
    · have h2 : (⟨2, by omega⟩ : Fin 6) = comm S3Grp ⟨4, by omega⟩ ⟨1, by omega⟩ := rfl
      rw [h2]
      exact CommSub.gen _ _ trivial trivial
    · have h4 : (⟨4, by omega⟩ : Fin 6) = comm S3Grp ⟨2, by omega⟩ ⟨1, by omega⟩ := rfl
      rw [h4]
      exact CommSub.gen _ _ trivial trivial

private theorem q8_derived1 (x : Q8Grp.carrier) :
    derivedSeries Q8Grp 1 x ↔ x.val < 2 := by
  constructor
  · intro hx
    induction hx with
    | one => decide
    | gen a b _ _ =>
        have h : ∀ u v : Fin 8, (comm Q8Grp u v).val < 2 := by decide
        exact h a b
    | mul _ _ ihx ihy =>
        have h : ∀ u v : Fin 8, u.val < 2 → v.val < 2 → (q8Mul u v).val < 2 := by decide
        exact h _ _ ihx ihy
    | inv _ ihx =>
        have h : ∀ u : Fin 8, u.val < 2 → (q8Inv u).val < 2 := by decide
        exact h _ ihx
  · intro hlt
    rcases x with ⟨v, hv⟩
    dsimp only at hlt
    have hv_cases : v = 0 ∨ v = 1 := by omega
    rcases hv_cases with rfl | rfl
    · exact CommSub.one
    · have h1 : (⟨1, by omega⟩ : Fin 8) = comm Q8Grp ⟨2, by omega⟩ ⟨4, by omega⟩ := rfl
      rw [h1]
      exact CommSub.gen _ _ trivial trivial

private theorem part3_nonabelian_witnesses :
    (∃ a b : S3Grp.carrier, S3Grp.mul a b ≠ S3Grp.mul b a) ∧
    (∀ x : S3Grp.carrier, derivedSeries S3Grp 1 x ↔ x.val % 2 = 0) ∧
    (∀ x : S3Grp.carrier, derivedSeries S3Grp 2 x → x = S3Grp.one) ∧
    (∃ a b : Q8Grp.carrier, Q8Grp.mul a b ≠ Q8Grp.mul b a) ∧
    (∀ x : Q8Grp.carrier, derivedSeries Q8Grp 1 x ↔ x.val < 2) ∧
    (∀ x : Q8Grp.carrier, derivedSeries Q8Grp 2 x → x = Q8Grp.one) ∧
    (∀ x : Q8Grp.carrier, Q8Grp.mul (Q8Grp.mul x x) (Q8Grp.mul x x) = Q8Grp.one) := by
  refine ⟨?_, s3_derived1, ?_, ?_, q8_derived1, ?_, ?_⟩
  · exact ⟨⟨2, by omega⟩, ⟨1, by omega⟩, by dsimp only [S3Grp]; decide⟩
  · intro x hx
    induction hx with
    | one => rfl
    | gen a b ha hb =>
        have ha' := (s3_derived1 a).1 ha
        have hb' := (s3_derived1 b).1 hb
        have h : ∀ u v : Fin 6, u.val % 2 = 0 → v.val % 2 = 0 → comm S3Grp u v = S3Grp.one := by dsimp only [S3Grp, comm]; decide
        exact h a b ha' hb'
    | mul _ _ ihx ihy => rw [ihx, ihy, S3Grp.one_mul]
    | inv _ ihx => rw [ihx, grp_inv_one]
  · exact ⟨⟨2, by omega⟩, ⟨4, by omega⟩, by dsimp only [Q8Grp]; decide⟩
  · intro x hx
    induction hx with
    | one => rfl
    | gen a b ha hb =>
        have ha' := (q8_derived1 a).1 ha
        have hb' := (q8_derived1 b).1 hb
        have h : ∀ u v : Fin 8, u.val < 2 → v.val < 2 → comm Q8Grp u v = Q8Grp.one := by dsimp only [Q8Grp, comm]; decide
        exact h a b ha' hb'
    | mul _ _ ihx ihy => rw [ihx, ihy, Q8Grp.one_mul]
    | inv _ ihx => rw [ihx, grp_inv_one]
  · dsimp only [Q8Grp]; decide

-- ============================================================================
-- 4. Arbitrary Finite Cyclic Groups C_n (n ≥ 1)
-- ============================================================================

private theorem part4_cyclic :
    ∀ (n : Nat) (hn : n ≥ 1),
      (∀ a b : (cyclicGrp n hn).carrier, (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a) ∧
      (∀ x : (cyclicGrp n hn).carrier, derivedSeries (cyclicGrp n hn) 1 x → x = (cyclicGrp n hn).one) := by
  intro n hn
  have hcomm : ∀ a b : (cyclicGrp n hn).carrier, (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a := by
    intro a b
    apply Fin.ext
    dsimp only [cyclicGrp]
    rw [Nat.add_comm]
  exact ⟨hcomm, (part2_tower_derived (cyclicGrp n hn)).1.1 hcomm⟩

end OMA.S_mo_381950

theorem OMA.solution : type_of% @OMA.S_mo_381950.main := by
  refine ⟨OMA.S_mo_381950.part1_golod_shafarevich,
          OMA.S_mo_381950.part2_tower_derived,
          OMA.S_mo_381950.part3_nonabelian_witnesses,
          OMA.S_mo_381950.part4_cyclic⟩
