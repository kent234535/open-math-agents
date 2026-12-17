import OMAStatements.S_mo_290654

namespace OMA.S_mo_290654.Proof

open OMA.S_mo_290654

private lemma two_pow_inj : ∀ {a b : Nat}, 2 ^ a = 2 ^ b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h1 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
    omega
  | a + 1, 0, h => by
    have h1 : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
    have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    omega
  | a + 1, b + 1, h => by
    have ha : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
    have hb : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    rw [ha, hb] at h
    exact congrArg Nat.succ (two_pow_inj (by omega))

private lemma ratPow_two (n : Nat) : ratPow (2 : Rat) n = ((2 ^ n : Nat) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratPow, ih, Nat.pow_succ]
    change (((2 ^ n : Nat) : Int) : Rat) * ((2 : Int) : Rat) = (((2 ^ n * 2 : Nat) : Int) : Rat)
    rw [← Rat.intCast_mul]
    rfl

private lemma ratPow_one (n : Nat) : ratPow (1 : Rat) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ratPow, ih, Rat.mul_one]

private lemma rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide

private lemma rat_one_ne_zero : (1 : Rat) ≠ 0 := by decide

private lemma rat_inv_one : (1 : Rat)⁻¹ = 1 := by
  rw [← Rat.one_mul (1 : Rat)⁻¹]
  exact Rat.mul_inv_cancel 1 rat_one_ne_zero

private lemma rat_two_mul_half : (2 : Rat) * ((1 : Rat) / 2) = 1 := by
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.mul_inv_cancel 2 rat_two_ne_zero

private lemma rat_half_ne_zero : ((1 : Rat) / 2) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : Rat => (2 : Rat) * x) h
  rw [rat_two_mul_half, Rat.mul_zero] at h1
  exact rat_one_ne_zero h1

private lemma rat_half_inv : ((1 : Rat) / 2)⁻¹ = 2 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_inv]

private lemma rat_intCast_inj {a b : Int} (h : (a : Rat) = (b : Rat)) : a = b := by
  have hn := congrArg Rat.num h
  simpa using hn

private lemma part1_connected_complete :
    ∃ θ : Rat, θ ≠ 0 ∧ ∀ g₁ g₂ : Nat,
      frobGenus [θ] g₁ = frobGenus [θ] g₂ → g₁ = g₂ := by
  refine ⟨(1 : Rat) / 2, rat_half_ne_zero, ?_⟩
  intro g₁ g₂ h
  simp only [frobGenus, List.map_cons, List.map_nil, ratSum, rat_half_inv, ratPow_two] at h
  have h1 : ((1 : Rat) / 2) * ((2 ^ g₁ : Nat) : Rat) = ((1 : Rat) / 2) * ((2 ^ g₂ : Nat) : Rat) := by
    simpa [Rat.add_zero] using h
  have h2 := congrArg (fun x : Rat => (2 : Rat) * x) h1
  rw [← Rat.mul_assoc, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul, Rat.one_mul] at h2
  have hint : ((2 ^ g₁ : Nat) : Int) = ((2 ^ g₂ : Nat) : Int) := rat_intCast_inj h2
  exact two_pow_inj (by omega)

private lemma part2_1d_incomplete :
    ∀ θ : Rat, θ ≠ 0 → frobSurface [θ] [0, 2] = frobSurface [θ] [1, 1] := by
  intro θ hθ
  simp only [frobSurface, frobGenus, List.map_cons, List.map_nil, ratProd, ratSum, ratPow,
    Rat.add_zero, Rat.mul_one, Rat.one_mul]
  have hinv : θ * θ⁻¹ = 1 := Rat.mul_inv_cancel θ hθ
  calc θ * (θ * (θ⁻¹ * θ⁻¹))
      = θ * ((θ * θ⁻¹) * θ⁻¹) := by rw [← Rat.mul_assoc θ θ⁻¹ θ⁻¹]
    _ = θ * (1 * θ⁻¹) := by rw [hinv]
    _ = 1 := by rw [Rat.one_mul, hinv]
    _ = (θ * θ⁻¹) * (θ * θ⁻¹) := by rw [hinv, Rat.mul_one]

private lemma ratSum_append (xs ys : List Rat) :
    ratSum (xs ++ ys) = ratSum xs + ratSum ys := by
  induction xs with
  | nil => simp [ratSum]
  | cons x xs ih =>
    simp only [List.cons_append, ratSum, ih, Rat.add_assoc]

private lemma ratSum_replicate_one (t : Nat) :
    ratSum (List.replicate t (1 : Rat)) = (t : Rat) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [List.replicate_succ, ratSum, ih]
    change ((1 : Int) : Rat) + ((t : Int) : Rat) = (((t + 1 : Nat) : Int) : Rat)
    rw [← Rat.intCast_add]
    congr 1
    omega

private lemma frobGenus_two_ones (g : Nat) : frobGenus [1, 1] g = 2 := by
  simp only [frobGenus, List.map_cons, List.map_nil, ratSum, rat_inv_one, ratPow_one,
    Rat.mul_one, Rat.add_zero]
  change ((1 : Int) : Rat) + ((1 : Int) : Rat) = ((2 : Int) : Rat)
  rw [← Rat.intCast_add]
  rfl

private lemma frobSurface_two_ones (M : List Nat) :
    frobSurface [1, 1] M = ((2 ^ M.length : Nat) : Rat) := by
  induction M with
  | nil => rfl
  | cons g gs ih =>
    simp only [frobSurface, List.map_cons, ratProd, frobGenus_two_ones]
    change (2 : Rat) * frobSurface [1, 1] gs = ((2 ^ (gs.length + 1) : Nat) : Rat)
    rw [ih, Nat.pow_succ]
    change ((2 : Int) : Rat) * (((2 ^ gs.length : Nat) : Int) : Rat) =
      (((2 ^ gs.length * 2 : Nat) : Int) : Rat)
    rw [← Rat.intCast_mul]
    congr 1
    omega

private def intProd : List Int → Int
  | [] => 1
  | x :: xs => x * intProd xs

private lemma frobGenus_test (t g : Nat) :
    (2 : Rat) * frobGenus (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) g =
      (((2 * (t : Int) + (2 ^ g : Nat) : Int)) : Rat) := by
  unfold frobGenus
  rw [List.map_append, ratSum_append]
  have hrep : (List.replicate t (1 : Rat)).map (fun θ => θ * ratPow θ⁻¹ g) =
      List.replicate t (1 : Rat) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.replicate_succ, List.map_cons, ih, rat_inv_one, ratPow_one, Rat.mul_one]
  rw [hrep, ratSum_replicate_one]
  simp only [List.map_cons, List.map_nil, ratSum, rat_half_inv, ratPow_two, Rat.add_zero]
  rw [Rat.mul_add, ← Rat.mul_assoc, rat_two_mul_half, Rat.one_mul]
  change ((2 : Int) : Rat) * ((t : Int) : Rat) + (((2 ^ g : Nat) : Int) : Rat) =
    (((2 * (t : Int) + ((2 ^ g : Nat) : Int)) : Int) : Rat)
  rw [← Rat.intCast_mul, ← Rat.intCast_add]

private lemma frobSurface_test_scaled (t : Nat) (M : List Nat) :
    ratPow (2 : Rat) M.length *
      frobSurface (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) M =
      (intProd (M.map (fun g => 2 * (t : Int) + (2 ^ g : Nat))) : Rat) := by
  induction M with
  | nil =>
    simp [frobSurface, ratProd, ratPow, intProd]
  | cons g gs ih =>
    simp only [List.length_cons, ratPow, frobSurface, List.map_cons, ratProd, intProd]
    change (ratPow (2 : Rat) gs.length * 2) *
      (frobGenus (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) g *
        frobSurface (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) gs) = _
    have hrearr :
        (ratPow (2 : Rat) gs.length * 2) *
          (frobGenus (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) g *
            frobSurface (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) gs) =
        ((2 : Rat) * frobGenus (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) g) *
          (ratPow (2 : Rat) gs.length *
            frobSurface (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) gs) := by
      let p := ratPow (2 : Rat) gs.length
      let fg := frobGenus (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) g
      let fs := frobSurface (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]) gs
      calc (p * 2) * (fg * fs)
          = (2 * p) * (fg * fs) := by rw [Rat.mul_comm p 2]
        _ = 2 * (p * (fg * fs)) := by rw [Rat.mul_assoc]
        _ = 2 * ((p * fg) * fs) := by rw [← Rat.mul_assoc p fg fs]
        _ = 2 * ((fg * p) * fs) := by rw [Rat.mul_comm p fg]
        _ = 2 * (fg * (p * fs)) := by rw [Rat.mul_assoc fg p fs]
        _ = (2 * fg) * (p * fs) := by rw [← Rat.mul_assoc]
    rw [hrearr, frobGenus_test, ih, ← Rat.intCast_mul]

private def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

private def mulLinear (a : Int) : List Int → List Int
  | [] => []
  | c :: cs =>
    match mulLinear a cs with
    | [] => [a * c, c]
    | d :: ds => (a * c) :: (c + d) :: ds

private lemma evalPoly_mulLinear (a : Int) (p : List Int) (x : Int) :
    evalPoly (mulLinear a p) x = (x + a) * evalPoly p x := by
  induction p with
  | nil => simp [mulLinear, evalPoly]
  | cons c cs ih =>
    simp only [mulLinear, evalPoly]
    cases h : mulLinear a cs with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      have hzero : (x + a) * evalPoly cs x = 0 := ih.symm
      calc a * c + x * (c + x * 0)
          = a * c + x * c := by simp
        _ = (x + a) * c := by rw [Int.add_mul, Int.add_comm]
        _ = (x + a) * c + x * ((x + a) * evalPoly cs x) := by rw [hzero, Int.mul_zero, Int.add_zero]
        _ = (x + a) * c + (x + a) * (x * evalPoly cs x) := by rw [Int.mul_left_comm]
        _ = (x + a) * (c + x * evalPoly cs x) := by rw [← Int.mul_add]
    | cons d ds =>
      rw [h] at ih
      simp only [evalPoly] at ih ⊢
      calc a * c + x * (c + d + x * evalPoly ds x)
          = a * c + x * (c + (d + x * evalPoly ds x)) := by rw [Int.add_assoc]
        _ = a * c + x * (c + (x + a) * evalPoly cs x) := by rw [ih]
        _ = a * c + (x * c + x * ((x + a) * evalPoly cs x)) := by rw [Int.mul_add]
        _ = (a * c + x * c) + x * ((x + a) * evalPoly cs x) := by rw [← Int.add_assoc]
        _ = (x + a) * c + (x + a) * (x * evalPoly cs x) := by
            rw [Int.add_comm (a * c), ← Int.add_mul, Int.mul_left_comm]
        _ = (x + a) * (c + x * evalPoly cs x) := by rw [← Int.mul_add]

private def polyFromRoots : List Int → List Int
  | [] => [1]
  | a :: as => mulLinear a (polyFromRoots as)

private lemma evalPoly_polyFromRoots (L : List Int) (x : Int) :
    evalPoly (polyFromRoots L) x = intProd (L.map (fun a => x + a)) := by
  induction L with
  | nil => simp [polyFromRoots, evalPoly, intProd]
  | cons a as ih =>
    simp only [polyFromRoots, List.map_cons, intProd, evalPoly_mulLinear, ih]

private def polySub : List Int → List Int → List Int
  | [], [] => []
  | [], y :: ys => (-y) :: polySub [] ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

private lemma evalPoly_polySub (p q : List Int) (x : Int) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySub, evalPoly]
    | cons y ys ihq =>
      simp only [polySub, evalPoly, ihq, Int.zero_sub, Int.mul_neg]
      omega
  | cons a as ih =>
    cases q with
    | nil => simp [polySub, evalPoly]
    | cons b bs =>
      simp only [polySub, evalPoly, ih bs, Int.mul_sub]
      omega

private def divModLinear (r : Int) : List Int → List Int × Int
  | [] => ([], 0)
  | [c] => ([], c)
  | c :: d :: ds =>
    let res := divModLinear r (d :: ds)
    (res.2 :: res.1, c + r * res.2)

private lemma divModLinear_snd (r : Int) : ∀ p : List Int,
    (divModLinear r p).2 = evalPoly p r
  | [] => rfl
  | [c] => by simp [divModLinear, evalPoly]
  | c :: d :: ds => by
    simp only [divModLinear, evalPoly, divModLinear_snd r (d :: ds)]

private lemma divModLinear_len (r : Int) : ∀ (c : Int) (cs : List Int),
    (divModLinear r (c :: cs)).1.length = cs.length
  | _, [] => rfl
  | _, d :: ds => by
    simp only [divModLinear, List.length_cons]
    exact congrArg Nat.succ (divModLinear_len r d ds)

private lemma divModLinear_spec (r : Int) : ∀ (p : List Int) (x : Int),
    evalPoly p x = (x - r) * evalPoly (divModLinear r p).1 x + (divModLinear r p).2
  | [], x => by simp [divModLinear, evalPoly]
  | [c], x => by simp [divModLinear, evalPoly]
  | c :: d :: ds, x => by
    simp only [divModLinear, evalPoly]
    have ih := divModLinear_spec r (d :: ds) x
    simp only [evalPoly] at ih
    rw [ih]
    let q := evalPoly (divModLinear r (d :: ds)).1 x
    let v := (divModLinear r (d :: ds)).2
    calc c + x * ((x - r) * q + v)
        = c + (x * ((x - r) * q) + x * v) := by rw [Int.mul_add]
      _ = c + ((x - r) * (x * q) + x * v) := by rw [Int.mul_left_comm]
      _ = ((x - r) * (x * q) + (x - r) * v) + (c + r * v) := by
          rw [Int.sub_mul x r v]
          omega
      _ = (x - r) * (v + x * q) + (c + r * v) := by
          rw [← Int.mul_add, Int.add_comm (x * q) v]

private lemma evalPoly_eq_zero_of_arith_prog :
    ∀ (n : Nat) (p : List Int), p.length ≤ n →
      ∀ x0 : Int, (∀ t : Nat, evalPoly p (x0 + 2 * (t : Int)) = 0) →
      ∀ x : Int, evalPoly p x = 0
  | 0, [], _, _, _, _ => rfl
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | n + 1, [], _, _, _, _ => rfl
  | n + 1, c :: cs, hlen, x0, hzero, x => by
    have h0 : (divModLinear x0 (c :: cs)).2 = 0 := by
      rw [divModLinear_snd]
      simpa using hzero 0
    have hspec := divModLinear_spec x0 (c :: cs) x
    rw [h0, Int.add_zero] at hspec
    rw [hspec]
    have hq_len : (divModLinear x0 (c :: cs)).1.length ≤ n := by
      rw [divModLinear_len]
      simp at hlen
      omega
    have hq_zero : ∀ t : Nat,
        evalPoly (divModLinear x0 (c :: cs)).1 ((x0 + 2) + 2 * (t : Int)) = 0 := by
      intro t
      have ht := hzero (t + 1)
      have harg : x0 + 2 * ((t + 1 : Nat) : Int) = (x0 + 2) + 2 * (t : Int) := by omega
      rw [harg] at ht
      have hsp := divModLinear_spec x0 (c :: cs) ((x0 + 2) + 2 * (t : Int))
      rw [h0, Int.add_zero, ht] at hsp
      have hne : (x0 + 2) + 2 * (t : Int) - x0 ≠ 0 := by omega
      rcases Int.mul_eq_zero.mp hsp.symm with h1 | h2
      · exact absurd h1 hne
      · exact h2
    rw [evalPoly_eq_zero_of_arith_prog n _ hq_len (x0 + 2) hq_zero x, Int.mul_zero]

private lemma intProd_eq_zero_iff (L : List Int) : intProd L = 0 ↔ (0 : Int) ∈ L := by
  induction L with
  | nil => simp [intProd]
  | cons x xs ih =>
    simp only [intProd, List.mem_cons, Int.mul_eq_zero, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h

private lemma intProd_erase (a : Int) (L : List Int) (ha : a ∈ L) (x : Int) :
    intProd (L.map (fun b => x + b)) = (x + a) * intProd ((L.erase a).map (fun b => x + b)) := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    by_cases hba : b = a
    · subst hba
      simp [List.erase_cons_head, intProd]
    · have ha' : a ∈ bs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hba
        · exact h
      have hbeq : (b == a) = false := beq_false_of_ne hba
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, intProd]
      rw [ih ha', Int.mul_left_comm]

private lemma list_count_eq_of_prod_eq :
    ∀ (L₁ L₂ : List Int),
      (∀ x : Int, intProd (L₁.map (fun a => x + a)) = intProd (L₂.map (fun b => x + b))) →
      ∀ a : Int, L₁.count a = L₂.count a
  | [], [], _, _ => rfl
  | [], b :: bs, h, _ => by
    have hb := h (-b)
    simp only [List.map_nil, intProd, List.map_cons, Int.add_left_neg, Int.zero_mul] at hb
    omega
  | a :: as, L₂, h, y => by
    have ha0 : intProd (L₂.map (fun b => -a + b)) = 0 := by
      have ha := h (-a)
      simp only [List.map_cons, intProd, Int.add_left_neg, Int.zero_mul] at ha
      exact ha.symm
    have hmem0 : (0 : Int) ∈ L₂.map (fun b => -a + b) := (intProd_eq_zero_iff _).mp ha0
    rcases List.mem_map.mp hmem0 with ⟨b, hbL₂, hba⟩
    have hbeqa : b = a := by omega
    subst hbeqa
    have hrest_arith : ∀ t : Nat,
        evalPoly (polySub (polyFromRoots as) (polyFromRoots (L₂.erase b)))
          ((1 - b) + 2 * (t : Int)) = 0 := by
      intro t
      rw [evalPoly_polySub, evalPoly_polyFromRoots, evalPoly_polyFromRoots]
      have hx := h ((1 - b) + 2 * (t : Int))
      rw [intProd_erase b L₂ hbL₂] at hx
      simp only [List.map_cons, intProd] at hx
      have hne : ((1 - b) + 2 * (t : Int)) + b ≠ 0 := by omega
      have hmul : (((1 - b) + 2 * (t : Int)) + b) *
          (intProd (as.map (fun c => ((1 - b) + 2 * (t : Int)) + c)) -
           intProd ((L₂.erase b).map (fun c => ((1 - b) + 2 * (t : Int)) + c))) = 0 := by
        rw [Int.mul_sub, hx, Int.sub_self]
      rcases Int.mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 hne
      · exact h2
    have hrest_all : ∀ x : Int,
        intProd (as.map (fun c => x + c)) = intProd ((L₂.erase b).map (fun c => x + c)) := by
      intro x
      have h0 := evalPoly_eq_zero_of_arith_prog _ _ (Nat.le_refl _) (1 - b) hrest_arith x
      rw [evalPoly_polySub, evalPoly_polyFromRoots, evalPoly_polyFromRoots] at h0
      omega
    have hih := list_count_eq_of_prod_eq as (L₂.erase b) hrest_all y
    by_cases hyb : y = b
    · subst hyb
      rw [List.count_cons_self, hih, List.count_erase_self]
      have hpos : 0 < L₂.count y := List.count_pos_iff.mpr hbL₂
      omega
    · rw [List.count_cons_of_ne (Ne.symm hyb), hih, List.count_erase_of_ne hyb]

private lemma count_map_pow2 (M : List Nat) (g : Nat) :
    (M.map (fun k => ((2 ^ k : Nat) : Int))).count ((2 ^ g : Nat) : Int) = M.count g := by
  induction M with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons]
    by_cases hkg : k = g
    · subst hkg
      rw [List.count_cons_self, List.count_cons_self, ih]
    · have hne : ((2 ^ k : Nat) : Int) ≠ ((2 ^ g : Nat) : Int) := by
        intro h
        exact hkg (two_pow_inj (by omega))
      rw [List.count_cons_of_ne hne, List.count_cons_of_ne hkg, ih]

private lemma part3_all_2d_complete :
    ∀ M₁ M₂ : List Nat,
      (∀ weights : List Rat, (∀ θ ∈ weights, θ ≠ 0) →
        frobSurface weights M₁ = frobSurface weights M₂) →
      ∀ g : Nat, M₁.count g = M₂.count g := by
  intro M₁ M₂ hall g
  have hlen : M₁.length = M₂.length := by
    have h11 : ∀ θ ∈ ([1, 1] : List Rat), θ ≠ 0 := by
      intro θ hθ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
      rcases hθ with rfl | rfl <;> exact rat_one_ne_zero
    have heq := hall [1, 1] h11
    rw [frobSurface_two_ones, frobSurface_two_ones] at heq
    have hint : ((2 ^ M₁.length : Nat) : Int) = ((2 ^ M₂.length : Nat) : Int) := rat_intCast_inj heq
    exact two_pow_inj (by omega)
  let L₁ : List Int := M₁.map (fun k => ((2 ^ k : Nat) : Int))
  let L₂ : List Int := M₂.map (fun k => ((2 ^ k : Nat) : Int))
  have harith : ∀ t : Nat,
      evalPoly (polySub (polyFromRoots L₁) (polyFromRoots L₂)) (0 + 2 * (t : Int)) = 0 := by
    intro t
    have hwt : ∀ θ ∈ (List.replicate t (1 : Rat) ++ [(1 : Rat) / 2]), θ ≠ 0 := by
      intro θ hθ
      rcases List.mem_append.mp hθ with h1 | h2
      · rw [List.eq_of_mem_replicate h1]
        exact rat_one_ne_zero
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rw [h2]
        exact rat_half_ne_zero
    have heq := hall _ hwt
    have hsc := congrArg (fun x : Rat => ratPow (2 : Rat) M₁.length * x) heq
    rw [frobSurface_test_scaled t M₁] at hsc
    rw [hlen, frobSurface_test_scaled t M₂] at hsc
    have hint := rat_intCast_inj hsc
    rw [evalPoly_polySub, evalPoly_polyFromRoots, evalPoly_polyFromRoots]
    have hmap1 : L₁.map (fun a => (0 + 2 * (t : Int)) + a) =
        M₁.map (fun k => 2 * (t : Int) + ((2 ^ k : Nat) : Int)) := by
      simp [L₁, List.map_map]
    have hmap2 : L₂.map (fun a => (0 + 2 * (t : Int)) + a) =
        M₂.map (fun k => 2 * (t : Int) + ((2 ^ k : Nat) : Int)) := by
      simp [L₂, List.map_map]
    rw [hmap1, hmap2, hint, Int.sub_self]
  have hall_x : ∀ x : Int,
      intProd (L₁.map (fun a => x + a)) = intProd (L₂.map (fun b => x + b)) := by
    intro x
    have h0 := evalPoly_eq_zero_of_arith_prog _ _ (Nat.le_refl _) 0 harith x
    rw [evalPoly_polySub, evalPoly_polyFromRoots, evalPoly_polyFromRoots] at h0
    omega
  have hcnt := list_count_eq_of_prod_eq L₁ L₂ hall_x ((2 ^ g : Nat) : Int)
  rw [count_map_pow2, count_map_pow2] at hcnt
  exact hcnt

end OMA.S_mo_290654.Proof

theorem OMA.solution : type_of% @OMA.S_mo_290654.main :=
  ⟨OMA.S_mo_290654.Proof.part1_connected_complete,
   OMA.S_mo_290654.Proof.part2_1d_incomplete,
   OMA.S_mo_290654.Proof.part3_all_2d_complete⟩
