import OMAStatements.S_mo_106441

open OMA.S_mo_106441

/-!
# Proof of MO 106441: Simplicity of Reduced C*-Algebras and Steinberg Algebras for Non-Hausdorff Étale Groupoids

First-principles proof (importing only `OMAStatements.S_mo_106441`, which imports only `Mathlib.Init`):
- Section 1: Elementary groupoid, bisection, and Steinberg algebra laws (`sEval`, `sAdd`, `sSmul`, `sMul`).
- Section 2: Part 1 — Locally constant subbisection lemma, singular ideal `IsSingular G`, properness,
  and Hausdorff vanishing.
- Section 3: Part 2 — Full Clark–Exel–Pardo–Sims–Starling simplicity characterization
  (`IsSimpleSteinberg G ↔ IsMinimal G ∧ IsEffective G ∧ (∀ f, IsSingular G f → f = sZero G)`).
- Section 4: Part 3 — Explicit non-Hausdorff minimal, topologically principal ample
  étale groupoid `nhGroupoid = ℤ ⋉ H` over the binary Cantor odometer, with nonzero singular element
  surviving in `π_{0^∞}` while all singular elements vanish in `π_x` for every trivial-isotropy unit `x`.
-/

/-! ## Section 1: Basic Groupoid, Bisection, and Steinberg Algebra Lemmas -/

private theorem mul_congr_left (G : AmpleGroupoid) {u v : G.G} (huv : u = v) (b : G.G)
    (hu : G.src u = G.rng b) (hv : G.src v = G.rng b) :
    G.mul u b hu = G.mul v b hv := by
  subst huv; rfl

private theorem mul_congr_right (G : AmpleGroupoid) (a : G.G) {u v : G.G} (huv : u = v)
    (hu : G.src a = G.rng u) (hv : G.src a = G.rng v) :
    G.mul a u hu = G.mul a v hv := by
  subst huv; rfl

private theorem mul_unit_eq_self (G : AmpleGroupoid) (a : G.G) (x : G.U)
    (h : G.src a = G.rng (G.unit x)) : G.mul a (G.unit x) h = a := by
  have hx : G.src a = x := by rw [← G.rng_unit x]; exact h
  rw [mul_congr_right G a (congrArg G.unit hx.symm) h (G.rng_unit (G.src a)).symm, G.mul_unit]

private theorem unit_mul_eq_self (G : AmpleGroupoid) (x : G.U) (a : G.G)
    (h : G.src (G.unit x) = G.rng a) : G.mul (G.unit x) a h = a := by
  have hx : x = G.rng a := by rw [← G.src_unit x]; exact h
  rw [mul_congr_left G (congrArg G.unit hx) a h (G.src_unit (G.rng a)), G.unit_mul]

private theorem unit_inj (G : AmpleGroupoid) {x y : G.U} (h : G.unit x = G.unit y) : x = y := by
  have h1 := congrArg G.src h
  rw [G.src_unit, G.src_unit] at h1
  exact h1

private theorem inv_unit (G : AmpleGroupoid) (x : G.U) : G.inv (G.unit x) = G.unit x := by
  have h1 := G.inv_mul (G.unit x)
  have h2 : G.mul (G.inv (G.unit x)) (G.unit x) (G.src_inv (G.unit x)) =
      G.mul (G.inv (G.unit x)) (G.unit (G.src (G.inv (G.unit x))))
        (by rw [G.rng_unit]) := by
    apply mul_congr_right G
    rw [G.src_inv, G.rng_unit]
  rw [h2, G.mul_unit, G.src_unit] at h1
  exact h1

private theorem inv_inv (G : AmpleGroupoid) (a : G.G) : G.inv (G.inv a) = a := by
  have h1 : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a (G.src_inv a))
      (by rw [G.src_inv, G.rng_inv, G.rng_mul, G.rng_inv]) =
      G.mul (G.inv (G.inv a)) (G.unit (G.src a)) (by rw [G.src_inv, G.rng_inv, G.rng_unit]) :=
    mul_congr_right G _ (G.inv_mul a) _ _
  have h2 : G.mul (G.inv (G.inv a)) (G.unit (G.src a)) (by rw [G.src_inv, G.rng_inv, G.rng_unit]) =
      G.inv (G.inv a) := by
    have hr : G.unit (G.src a) = G.unit (G.src (G.inv (G.inv a))) := by
      rw [G.src_inv, G.rng_inv]
    rw [mul_congr_right G _ hr _ (by rw [G.rng_unit]), G.mul_unit]
  rw [h2] at h1
  rw [← G.mul_assoc (G.inv (G.inv a)) (G.inv a) a (G.src_inv (G.inv a)) (G.src_inv a)] at h1
  have h3 : G.mul (G.inv (G.inv a)) (G.inv a) (G.src_inv (G.inv a)) = G.unit (G.rng a) := by
    rw [G.inv_mul, G.src_inv]
  rw [mul_congr_left G h3 a _ (G.src_unit (G.rng a)), G.unit_mul] at h1
  exact h1.symm

private theorem mul_inv_cancel_right (G : AmpleGroupoid) (a b : G.G) (hab : G.src a = G.rng b) :
    G.mul (G.mul a b hab) (G.inv b) (by rw [G.src_mul, G.rng_inv]) = a := by
  rw [G.mul_assoc a b (G.inv b) hab (G.rng_inv b).symm]
  have h1 : G.mul b (G.inv b) (G.rng_inv b).symm = G.unit (G.src a) := by
    rw [G.mul_inv, hab]
  rw [mul_congr_right G a h1 _ (G.rng_unit (G.src a)).symm, G.mul_unit]

private theorem inv_mul_cancel_left (G : AmpleGroupoid) (a b : G.G) (hab : G.src a = G.rng b) :
    G.mul (G.inv a) (G.mul a b hab) (by rw [G.src_inv, G.rng_mul]) = b := by
  rw [← G.mul_assoc (G.inv a) a b (G.src_inv a) hab]
  have h1 : G.mul (G.inv a) a (G.src_inv a) = G.unit (G.rng b) := by
    rw [G.inv_mul, hab]
  rw [mul_congr_left G h1 b _ (G.src_unit (G.rng b)), G.unit_mul]

private theorem evalRep_append (G : AmpleGroupoid) (A B : List (Rat × G.Bisect)) (g : G.G) :
    evalRep G (A ++ B) g = evalRep G A g + evalRep G B g := by
  induction A with
  | nil => exact (Rat.zero_add _).symm
  | cons p rest ih =>
    open Classical in
    change (if G.bmem p.2 g then p.1 else 0) + evalRep G (rest ++ B) g =
      ((if G.bmem p.2 g then p.1 else 0) + evalRep G rest g) + evalRep G B g
    rw [ih, Rat.add_assoc]

private theorem evalRep_smul (G : AmpleGroupoid) (r : Rat) (L : List (Rat × G.Bisect)) (g : G.G) :
    evalRep G (L.map (fun p => (r * p.1, p.2))) g = r * evalRep G L g := by
  induction L with
  | nil => exact (Rat.mul_zero r).symm
  | cons p rest ih =>
    open Classical in
    change (if G.bmem p.2 g then r * p.1 else 0) + evalRep G (rest.map (fun q => (r * q.1, q.2))) g =
      r * ((if G.bmem p.2 g then p.1 else 0) + evalRep G rest g)
    rw [ih, Rat.mul_add]
    by_cases h : G.bmem p.2 g
    · simp [h]
    · simp [h, Rat.mul_zero]

private theorem sElem_ext (G : AmpleGroupoid) {f1 f2 : SteinbergElem G}
    (h : ∀ g, sEval G f1 g = sEval G f2 g) : f1 = f2 := by
  induction f1 using Quot.ind with
  | _ L1 =>
    induction f2 using Quot.ind with
    | _ L2 => exact Quot.sound h

private theorem sEval_zero (G : AmpleGroupoid) (g : G.G) : sEval G (sZero G) g = 0 := rfl

private theorem sEval_ind (G : AmpleGroupoid) (B : G.Bisect) (g : G.G) :
    sEval G (sInd G B) g = open Classical in if G.bmem B g then 1 else 0 := by
  open Classical in
  change (if G.bmem B g then (1 : Rat) else 0) + 0 = _
  exact Rat.add_zero _

private theorem sEval_one (G : AmpleGroupoid) (g : G.G) :
    sEval G (sOne G) g = open Classical in if G.bmem G.bunit g then 1 else 0 :=
  sEval_ind G G.bunit g

private theorem sEval_add (G : AmpleGroupoid) (f1 f2 : SteinbergElem G) (g : G.G) :
    sEval G (sAdd G f1 f2) g = sEval G f1 g + sEval G f2 g := by
  induction f1 using Quot.ind with
  | _ L1 =>
    induction f2 using Quot.ind with
    | _ L2 => exact evalRep_append G L1 L2 g

private theorem sEval_smul (G : AmpleGroupoid) (r : Rat) (f : SteinbergElem G) (g : G.G) :
    sEval G (sSmul G r f) g = r * sEval G f g := by
  induction f using Quot.ind with
  | _ L => exact evalRep_smul G r L g

private theorem sEval_mul_ind_left (G : AmpleGroupoid) (B : G.Bisect) (f : SteinbergElem G) (g : G.G) :
    (∀ a : G.G, G.bmem B a → (hr : G.rng a = G.rng g) →
      sEval G (sMul G (sInd G B) f) g = sEval G f (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr))) ∧
    ((∀ a : G.G, G.bmem B a → G.rng a ≠ G.rng g) → sEval G (sMul G (sInd G B) f) g = 0) := by
  induction f using Quot.ind with
  | _ L =>
    constructor
    · intro a ha hr
      have hiff : ∀ C : G.Bisect,
          G.bmem (G.bmul B C) g ↔ G.bmem C (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr)) := by
        intro C; rw [G.bmem_bmul]
        constructor
        · rintro ⟨a', b, hab, ha', hb, heq⟩
          have haeq : a' = a := G.bisect_rng_inj B a' a ha' ha (by rw [← G.rng_mul a' b hab, heq, hr])
          subst haeq; subst heq
          rw [inv_mul_cancel_left G a' b hab]; exact hb
        · intro hb
          refine ⟨a, G.mul (G.inv a) g (by rw [G.src_inv]; exact hr), by rw [G.rng_mul, G.rng_inv], ha, hb, ?_⟩
          rw [← G.mul_assoc a (G.inv a) g (G.rng_inv a).symm (by rw [G.src_inv]; exact hr)]
          have h1 : G.mul a (G.inv a) (G.rng_inv a).symm = G.unit (G.rng g) := by rw [G.mul_inv, hr]
          rw [mul_congr_left G h1 g _ (G.src_unit (G.rng g)), G.unit_mul]
      change evalRep G (L.map (fun q => (1 * q.1, G.bmul B q.2)) ++ []) g = evalRep G L _
      rw [List.append_nil]
      induction L with
      | nil => rfl
      | cons q rest ih =>
        open Classical in
        change (if G.bmem (G.bmul B q.2) g then 1 * q.1 else 0) +
            evalRep G (rest.map (fun q => (1 * q.1, G.bmul B q.2))) g =
          (if G.bmem q.2 (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr)) then q.1 else 0) +
            evalRep G rest (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr))
        rw [ih, Rat.one_mul]
        by_cases hq : G.bmem q.2 (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr))
        · have hq' : G.bmem (G.bmul B q.2) g := (hiff q.2).mpr hq
          simp [hq, hq']
        · have hq' : ¬ G.bmem (G.bmul B q.2) g := fun h => hq ((hiff q.2).mp h)
          simp [hq, hq']
    · intro hnone
      change evalRep G (L.map (fun q => (1 * q.1, G.bmul B q.2)) ++ []) g = 0
      rw [List.append_nil]
      induction L with
      | nil => rfl
      | cons q rest ih =>
        open Classical in
        change (if G.bmem (G.bmul B q.2) g then 1 * q.1 else 0) +
            evalRep G (rest.map (fun q => (1 * q.1, G.bmul B q.2))) g = 0
        have hnot : ¬ G.bmem (G.bmul B q.2) g := by
          rw [G.bmem_bmul]
          rintro ⟨a, b, hab, ha, _, heq⟩
          exact hnone a ha (by rw [← G.rng_mul a b hab, heq])
        simp only [hnot, ↓reduceIte, Rat.zero_add]
        exact ih

private theorem sEval_mul_ind_right (G : AmpleGroupoid) (f : SteinbergElem G) (C : G.Bisect) (g : G.G) :
    (∀ b : G.G, G.bmem C b → (hs : G.src b = G.src g) →
      sEval G (sMul G f (sInd G C)) g = sEval G f (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm))) ∧
    ((∀ b : G.G, G.bmem C b → G.src b ≠ G.src g) → sEval G (sMul G f (sInd G C)) g = 0) := by
  induction f using Quot.ind with
  | _ L =>
    constructor
    · intro b hb hs
      have hiff : ∀ B : G.Bisect,
          G.bmem (G.bmul B C) g ↔ G.bmem B (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) := by
        intro B; rw [G.bmem_bmul]
        constructor
        · rintro ⟨a, b', hab, ha, hb', heq⟩
          have hbeq : b' = b := G.bisect_src_inj C b' b hb' hb (by rw [← G.src_mul a b' hab, heq, hs])
          subst hbeq; subst heq
          rw [mul_inv_cancel_right G a b' hab]; exact ha
        · intro ha
          refine ⟨G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm), b, by rw [G.src_mul, G.src_inv], ha, hb, ?_⟩
          rw [G.mul_assoc g (G.inv b) b (by rw [G.rng_inv]; exact hs.symm) (G.src_inv b)]
          have h1 : G.mul (G.inv b) b (G.src_inv b) = G.unit (G.src g) := by rw [G.inv_mul, hs]
          rw [mul_congr_right G g h1 _ (G.rng_unit (G.src g)).symm, G.mul_unit]
      induction L with
      | nil => rfl
      | cons p rest ih =>
        open Classical in
        change evalRep G ([(p.1 * 1, G.bmul p.2 C)] ++ mulRep G rest [(1, C)]) g =
          (if G.bmem p.2 (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) then p.1 else 0) +
            evalRep G rest (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm))
        rw [evalRep_append]
        change ((if G.bmem (G.bmul p.2 C) g then p.1 * 1 else 0) + 0) + evalRep G (mulRep G rest [(1, C)]) g = _
        rw [Rat.add_zero, Rat.mul_one]
        change evalRep G (mulRep G rest [(1, C)]) g = evalRep G rest (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) at ih
        rw [ih]
        by_cases hp : G.bmem p.2 (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm))
        · have hp' : G.bmem (G.bmul p.2 C) g := (hiff p.2).mpr hp
          simp [hp, hp']
        · have hp' : ¬ G.bmem (G.bmul p.2 C) g := fun h => hp ((hiff p.2).mp h)
          simp [hp, hp']
    · intro hnone
      induction L with
      | nil => rfl
      | cons p rest ih =>
        open Classical in
        change evalRep G ([(p.1 * 1, G.bmul p.2 C)] ++ mulRep G rest [(1, C)]) g = 0
        rw [evalRep_append]
        change ((if G.bmem (G.bmul p.2 C) g then p.1 * 1 else 0) + 0) + evalRep G (mulRep G rest [(1, C)]) g = 0
        have hnot : ¬ G.bmem (G.bmul p.2 C) g := by
          rw [G.bmem_bmul]
          rintro ⟨a, b, hab, _, hb, heq⟩
          exact hnone b hb (by rw [← G.src_mul a b hab, heq])
        simp only [hnot, ↓reduceIte, Rat.add_zero, Rat.zero_add]
        exact ih

private theorem sMul_one_right (G : AmpleGroupoid) (f : SteinbergElem G) :
    sMul G f (sOne G) = f := by
  apply sElem_ext G; intro g
  have h := (sEval_mul_ind_right G f G.bunit g).1 (G.unit (G.src g))
    ((G.bmem_bunit _).mpr ⟨G.src g, rfl⟩) (G.src_unit (G.src g))
  rw [sOne, h]
  congr 1
  rw [mul_congr_right G g (inv_unit G (G.src g)) _ (G.rng_unit (G.src g)).symm, G.mul_unit]

private theorem sMul_ind_ind (G : AmpleGroupoid) (B C : G.Bisect) :
    sMul G (sInd G B) (sInd G C) = sInd G (G.bmul B C) := by
  apply sElem_ext G; intro g
  change evalRep G [(1 * 1, G.bmul B C)] g = evalRep G [(1, G.bmul B C)] g
  rw [Rat.one_mul]

private theorem sMul_add_left (G : AmpleGroupoid) (f1 f2 h : SteinbergElem G) :
    sMul G (sAdd G f1 f2) h = sAdd G (sMul G f1 h) (sMul G f2 h) := by
  induction f1 using Quot.ind with
  | _ L1 =>
    induction f2 using Quot.ind with
    | _ L2 =>
      induction h using Quot.ind with
      | _ L3 =>
        apply Quot.sound; intro g
        change evalRep G ((L1 ++ L2).flatMap _) g = evalRep G (mulRep G L1 L3 ++ mulRep G L2 L3) g
        rw [List.flatMap_append]; rfl

private theorem sMul_add_right (G : AmpleGroupoid) (h f1 f2 : SteinbergElem G) :
    sMul G h (sAdd G f1 f2) = sAdd G (sMul G h f1) (sMul G h f2) := by
  induction h using Quot.ind with
  | _ L =>
    induction f1 using Quot.ind with
    | _ L1 =>
      induction f2 using Quot.ind with
      | _ L2 =>
        apply Quot.sound; intro g
        induction L with
        | nil => rfl
        | cons p rest ih =>
          change evalRep G (((L1 ++ L2).map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest (L1 ++ L2)) g =
            evalRep G ((L1.map (fun q => (p.1 * q.1, G.bmul p.2 q.2)) ++ mulRep G rest L1) ++
              (L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2)) ++ mulRep G rest L2)) g
          rw [List.map_append, evalRep_append, evalRep_append, evalRep_append, evalRep_append,
            evalRep_append, ih]
          rw [evalRep_append]
          rw [Rat.add_assoc, ← Rat.add_assoc (evalRep G (L2.map _) g),
            Rat.add_comm (evalRep G (L2.map _) g) (evalRep G (mulRep G rest L1) g),
            Rat.add_assoc (evalRep G (mulRep G rest L1) g), ← Rat.add_assoc]

private theorem sMul_smul_left (G : AmpleGroupoid) (r : Rat) (f h : SteinbergElem G) :
    sMul G (sSmul G r f) h = sSmul G r (sMul G f h) := by
  induction f using Quot.ind with
  | _ L1 =>
    induction h using Quot.ind with
    | _ L2 =>
      apply Quot.sound; intro g
      induction L1 with
      | nil => rfl
      | cons p rest ih =>
        change evalRep G ((L2.map (fun q => (r * p.1 * q.1, G.bmul p.2 q.2))) ++
            mulRep G (rest.map (fun p => (r * p.1, p.2))) L2) g =
          evalRep G (((L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2).map
            (fun q => (r * q.1, q.2))) g
        rw [List.map_append, evalRep_append, evalRep_append, ih, List.map_map]
        congr 1
        · congr 1
          simp only [Function.comp_def, Rat.mul_assoc]

private theorem sMul_smul_right (G : AmpleGroupoid) (r : Rat) (h f : SteinbergElem G) :
    sMul G h (sSmul G r f) = sSmul G r (sMul G h f) := by
  induction h using Quot.ind with
  | _ L1 =>
    induction f using Quot.ind with
    | _ L2 =>
      apply Quot.sound; intro g
      induction L1 with
      | nil => rfl
      | cons p rest ih =>
        change evalRep G (((L2.map (fun q => (r * q.1, q.2))).map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++
            mulRep G rest (L2.map (fun q => (r * q.1, q.2)))) g =
          evalRep G (((L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2).map
            (fun q => (r * q.1, q.2))) g
        rw [List.map_append, evalRep_append, evalRep_append, ih, List.map_map, List.map_map]
        congr 1
        congr 1
        clear ih
        induction L2 with
        | nil => rfl
        | cons q rest2 ih2 =>
          simp only [List.map_cons, Function.comp_def]
          have hm : p.1 * (r * q.1) = r * (p.1 * q.1) := by
            rw [← Rat.mul_assoc, Rat.mul_comm p.1 r, Rat.mul_assoc]
          rw [hm]
          exact congrArg _ ih2

private theorem sElem_cons (G : AmpleGroupoid) (p : Rat × G.Bisect) (rest : List (Rat × G.Bisect)) :
    (Quot.mk (SameEval G) (p :: rest) : SteinbergElem G) =
      sAdd G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest : SteinbergElem G) := by
  apply sElem_ext G; intro g
  rw [sEval_add G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest) g,
    sEval_smul G p.1 (sInd G p.2) g, sEval_ind G p.2 g]
  open Classical in
  change (if G.bmem p.2 g then p.1 else 0) + evalRep G rest g =
    p.1 * (if G.bmem p.2 g then 1 else 0) + evalRep G rest g
  by_cases hm : G.bmem p.2 g <;> simp [hm, Rat.mul_one, Rat.mul_zero]

private theorem sMul_nil_left (G : AmpleGroupoid) (f : SteinbergElem G) :
    sMul G (Quot.mk (SameEval G) [] : SteinbergElem G) f = sZero G := by
  induction f using Quot.ind with
  | _ L => exact Quot.sound (fun _ => rfl)

private theorem sMul_nil_right (G : AmpleGroupoid) (f : SteinbergElem G) :
    sMul G f (Quot.mk (SameEval G) [] : SteinbergElem G) = sZero G := by
  induction f using Quot.ind with
  | _ L =>
    apply Quot.sound; intro g
    have hnil : ∀ M : List (Rat × G.Bisect), mulRep G M [] = [] := by
      intro M; induction M with | nil => rfl | cons _ _ ihM => exact ihM
    rw [hnil L]

private theorem sEval_mul_unit_left (G : AmpleGroupoid) (W : G.Bisect) (hW : IsUnitBisect G W)
    (f : SteinbergElem G) (g : G.G) :
    sEval G (sMul G (sInd G W) f) g =
      open Classical in if G.bmem W (G.unit (G.rng g)) then sEval G f g else 0 := by
  open Classical in
  by_cases hm : G.bmem W (G.unit (G.rng g))
  · simp only [hm, ↓reduceIte]
    have h := (sEval_mul_ind_left G W f g).1 (G.unit (G.rng g)) hm (G.rng_unit (G.rng g))
    rw [h]
    congr 1
    rw [mul_congr_left G (inv_unit G (G.rng g)) g _ (G.src_unit (G.rng g)), G.unit_mul]
  · simp only [hm, ↓reduceIte]
    apply (sEval_mul_ind_left G W f g).2
    intro a ha hr
    rcases (G.bmem_bunit a).mp (hW a ha) with ⟨x, rfl⟩
    rw [G.rng_unit] at hr; subst hr
    exact hm ha

private theorem sEval_mul_unit_right (G : AmpleGroupoid) (f : SteinbergElem G)
    (W : G.Bisect) (hW : IsUnitBisect G W) (g : G.G) :
    sEval G (sMul G f (sInd G W)) g =
      open Classical in if G.bmem W (G.unit (G.src g)) then sEval G f g else 0 := by
  open Classical in
  by_cases hm : G.bmem W (G.unit (G.src g))
  · simp only [hm, ↓reduceIte]
    have h := (sEval_mul_ind_right G f W g).1 (G.unit (G.src g)) hm (G.src_unit (G.src g))
    rw [h]
    congr 1
    rw [mul_congr_right G g (inv_unit G (G.src g)) _ (G.rng_unit (G.src g)).symm, G.mul_unit]
  · simp only [hm, ↓reduceIte]
    apply (sEval_mul_ind_right G f W g).2
    intro b hb hs
    rcases (G.bmem_bunit b).mp (hW b hb) with ⟨x, rfl⟩
    rw [G.src_unit] at hs; subst hs
    exact hm hb

private theorem bmem_bmul_unit_unit (G : AmpleGroupoid) (W1 W2 : G.Bisect)
    (h1 : IsUnitBisect G W1) (h2 : IsUnitBisect G W2) (g : G.G) :
    G.bmem (G.bmul W1 W2) g ↔ G.bmem W1 g ∧ G.bmem W2 g := by
  rw [G.bmem_bmul]
  constructor
  · rintro ⟨a, b, hab, ha, hb, heq⟩
    rcases (G.bmem_bunit a).mp (h1 a ha) with ⟨x, rfl⟩
    rcases (G.bmem_bunit b).mp (h2 b hb) with ⟨y, rfl⟩
    rw [G.src_unit, G.rng_unit] at hab; subst hab
    have hmu : G.mul (G.unit x) (G.unit x) (by rw [G.src_unit, G.rng_unit]) = G.unit x :=
      unit_mul_eq_self G x (G.unit x) (by rw [G.src_unit, G.rng_unit])
    rw [hmu] at heq; subst heq
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    rcases (G.bmem_bunit g).mp (h1 g ha) with ⟨x, rfl⟩
    refine ⟨G.unit x, G.unit x, by rw [G.src_unit, G.rng_unit], ha, hb, ?_⟩
    exact unit_mul_eq_self G x (G.unit x) (by rw [G.src_unit, G.rng_unit])

private theorem isUnitBisect_bsrc (G : AmpleGroupoid) (B : G.Bisect) : IsUnitBisect G (G.bsrc B) := by
  intro g hg
  rcases (G.bmem_bsrc B g).mp hg with ⟨a, _, rfl⟩
  exact (G.bmem_bunit _).mpr ⟨G.src a, rfl⟩

private theorem isUnitBisect_brng (G : AmpleGroupoid) (B : G.Bisect) : IsUnitBisect G (G.brng B) := by
  intro g hg
  rcases (G.bmem_brng B g).mp hg with ⟨a, _, rfl⟩
  exact (G.bmem_bunit _).mpr ⟨G.rng a, rfl⟩

private theorem isUnitBisect_bcompl (G : AmpleGroupoid) (W : G.Bisect) (hW : IsUnitBisect G W) :
    IsUnitBisect G (G.bcompl_unit W hW) := by
  intro g hg
  exact ((G.bmem_bcompl_unit W hW g).mp hg).1

private theorem isUnitBisect_bmul (G : AmpleGroupoid) (W1 W2 : G.Bisect)
    (h1 : IsUnitBisect G W1) (h2 : IsUnitBisect G W2) : IsUnitBisect G (G.bmul W1 W2) := by
  intro g hg
  exact h1 g ((bmem_bmul_unit_unit G W1 W2 h1 h2 g).mp hg).1

/-! ## Section 2: Part 1 — Singular Ideal and Hausdorff Vanishing -/

/-- Every Steinberg element is locally constant on a dense open subset: every nonempty
compact open bisection contains a nonempty compact open subbisection on which `f` is constant. -/
private theorem exists_const_subbisect (G : AmpleGroupoid) (f : SteinbergElem G) (B : G.Bisect)
    (g0 : G.G) (hg0 : G.bmem B g0) :
    ∃ (B' : G.Bisect) (c : Rat),
      (∃ g', G.bmem B' g') ∧ (∀ g, G.bmem B' g → G.bmem B g) ∧ (∀ g, G.bmem B' g → sEval G f g = c) := by
  induction f using Quot.ind with
  | _ L =>
    revert B g0 hg0
    induction L with
    | nil =>
      intro B g0 hg0
      exact ⟨B, 0, ⟨g0, hg0⟩, fun _ h => h, fun _ _ => rfl⟩
    | cons p rest ih =>
      intro B g0 hg0
      open Classical in
      by_cases hex : ∃ g1, G.bmem B g1 ∧ G.bmem p.2 g1
      · rcases hex with ⟨g1, hB1, hp1⟩
        rcases G.bisect_inter B p.2 g1 hB1 hp1 with ⟨B1, hB1g, hsub1⟩
        rcases ih B1 g1 hB1g with ⟨B2, c2, hne2, hsub2, hval2⟩
        refine ⟨B2, p.1 + c2, hne2, fun g hg => (hsub1 g (hsub2 g hg)).1, fun g hg => ?_⟩
        change (if G.bmem p.2 g then p.1 else 0) + evalRep G rest g = p.1 + c2
        have hpg : G.bmem p.2 g := (hsub1 g (hsub2 g hg)).2
        simp only [hpg, ↓reduceIte]
        exact congrArg (p.1 + ·) (hval2 g hg)
      · rcases ih B g0 hg0 with ⟨B2, c2, hne2, hsub2, hval2⟩
        refine ⟨B2, c2, hne2, hsub2, fun g hg => ?_⟩
        change (if G.bmem p.2 g then p.1 else 0) + evalRep G rest g = c2
        have hnp : ¬ G.bmem p.2 g := fun hp => hex ⟨g, hsub2 g hg, hp⟩
        simp only [hnp, ↓reduceIte, Rat.zero_add]
        exact hval2 g hg

private theorem isSingular_exists_zero_subbisect (G : AmpleGroupoid) (f : SteinbergElem G)
    (hf : IsSingular G f) (B : G.Bisect) (g0 : G.G) (hg0 : G.bmem B g0) :
    ∃ B' : G.Bisect, (∃ g', G.bmem B' g') ∧ (∀ g, G.bmem B' g → G.bmem B g) ∧
      (∀ g, G.bmem B' g → sEval G f g = 0) := by
  rcases exists_const_subbisect G f B g0 hg0 with ⟨B', c, ⟨g', hg'⟩, hsub, hval⟩
  open Classical in
  by_cases hc : c = 0
  · subst hc; exact ⟨B', ⟨g', hg'⟩, hsub, hval⟩
  · exfalso
    exact hf B' (fun g hg => by rw [hval g hg]; exact hc) g' hg'

private theorem isSingular_mul_ind_left (G : AmpleGroupoid) (C : G.Bisect) (f : SteinbergElem G)
    (hf : IsSingular G f) : IsSingular G (sMul G (sInd G C) f) := by
  intro B hnz g0 hg0
  have h1 := hnz g0 hg0
  open Classical in
  by_cases hex : ∃ a, G.bmem C a ∧ G.rng a = G.rng g0
  · rcases hex with ⟨a, ha, hr⟩
    -- `C⁻¹ · B` is a nonempty bisection on which `f` is nonzero
    have hmem : G.bmem (G.bmul (G.binv C) B) (G.mul (G.inv a) g0 (by rw [G.src_inv]; exact hr)) := by
      rw [G.bmem_bmul]
      refine ⟨G.inv a, g0, by rw [G.src_inv]; exact hr, (G.bmem_binv C _).mpr (by rw [inv_inv]; exact ha), hg0, rfl⟩
    refine hf (G.bmul (G.binv C) B) (fun g hg => ?_) _ hmem
    rw [G.bmem_bmul] at hg
    rcases hg with ⟨a', b, hab, ha', hb, heq⟩
    have haC : G.bmem C (G.inv a') := (G.bmem_binv C a').mp ha'
    have hrb : G.rng (G.inv a') = G.rng b := by rw [G.rng_inv]; exact hab
    have hev := (sEval_mul_ind_left G C f b).1 (G.inv a') haC hrb
    have harg : G.mul (G.inv (G.inv a')) b (by rw [G.src_inv]; exact hrb) = g := by
      rw [mul_congr_left G (inv_inv G a') b _ hab]; exact heq
    rw [harg] at hev
    rw [← hev]
    exact hnz b hb
  · exact h1 ((sEval_mul_ind_left G C f g0).2 (fun a ha hr => hex ⟨a, ha, hr⟩))

private theorem isSingular_mul_ind_right (G : AmpleGroupoid) (f : SteinbergElem G) (C : G.Bisect)
    (hf : IsSingular G f) : IsSingular G (sMul G f (sInd G C)) := by
  intro B hnz g0 hg0
  have h1 := hnz g0 hg0
  open Classical in
  by_cases hex : ∃ b, G.bmem C b ∧ G.src b = G.src g0
  · rcases hex with ⟨b, hb, hs⟩
    have hmem : G.bmem (G.bmul B (G.binv C)) (G.mul g0 (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) := by
      rw [G.bmem_bmul]
      refine ⟨g0, G.inv b, by rw [G.rng_inv]; exact hs.symm, hg0,
        (G.bmem_binv C _).mpr (by rw [inv_inv]; exact hb), rfl⟩
    refine hf (G.bmul B (G.binv C)) (fun g hg => ?_) _ hmem
    rw [G.bmem_bmul] at hg
    rcases hg with ⟨a, b', hab, ha, hb', heq⟩
    have hbC : G.bmem C (G.inv b') := (G.bmem_binv C b').mp hb'
    have hsa : G.src (G.inv b') = G.src a := by rw [G.src_inv]; exact hab.symm
    have hev := (sEval_mul_ind_right G f C a).1 (G.inv b') hbC hsa
    have harg : G.mul a (G.inv (G.inv b')) (by rw [G.rng_inv]; exact hsa.symm) = g := by
      rw [mul_congr_right G a (inv_inv G b') _ hab]; exact heq
    rw [harg] at hev
    rw [← hev]
    exact hnz a ha
  · exact h1 ((sEval_mul_ind_right G f C g0).2 (fun b hb hs => hex ⟨b, hb, hs⟩))

/-- Part (1a): `IsSingular G` is a two-sided ideal of `A_ℚ(G)`. -/
private theorem isSingular_ideal (G : AmpleGroupoid) : IsTwoSidedIdeal G (IsSingular G) := by
  have hadd : ∀ f1 f2, IsSingular G f1 → IsSingular G f2 → IsSingular G (sAdd G f1 f2) := by
    intro f1 f2 hf1 hf2 B hnz g0 hg0
    rcases isSingular_exists_zero_subbisect G f1 hf1 B g0 hg0 with ⟨B1, ⟨g1, hg1⟩, hsub1, hz1⟩
    rcases isSingular_exists_zero_subbisect G f2 hf2 B1 g1 hg1 with ⟨B2, ⟨g2, hg2⟩, hsub2, hz2⟩
    have h0 : sEval G (sAdd G f1 f2) g2 = 0 := by
      rw [sEval_add, hz1 g2 (hsub2 g2 hg2), hz2 g2 hg2, Rat.add_zero]
    exact hnz g2 (hsub1 g2 (hsub2 g2 hg2)) h0
  have hsmul : ∀ r f, IsSingular G f → IsSingular G (sSmul G r f) := by
    intro r f hf B hnz g0 hg0
    refine hf B (fun g hg hfg => hnz g hg (by rw [sEval_smul, hfg, Rat.mul_zero])) g0 hg0
  refine ⟨?_, hadd, hsmul, ?_, ?_⟩
  · intro B hnz g0 hg0
    exact hnz g0 hg0 (sEval_zero G g0)
  · intro h f hf
    induction h using Quot.ind with
    | _ L =>
      induction L with
      | nil =>
        rw [sMul_nil_left]
        intro B hnz g0 hg0
        exact hnz g0 hg0 (sEval_zero G g0)
      | cons p rest ih =>
        rw [sElem_cons G p rest, sMul_add_left G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest) f, sMul_smul_left G]
        exact hadd _ _ (hsmul p.1 _ (isSingular_mul_ind_left G p.2 f hf)) ih
  · intro f h hf
    induction h using Quot.ind with
    | _ L =>
      induction L with
      | nil =>
        rw [sMul_nil_right]
        intro B hnz g0 hg0
        exact hnz g0 hg0 (sEval_zero G g0)
      | cons p rest ih =>
        rw [sElem_cons G p rest, sMul_add_right G f (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest), sMul_smul_right G]
        exact hadd _ _ (hsmul p.1 _ (isSingular_mul_ind_right G f p.2 hf)) ih

/-- Part (1a'): Whenever `G^(0)` is nonempty, `1` is not singular. -/
private theorem not_isSingular_one (G : AmpleGroupoid) (hU : ∃ _ : G.U, True) :
    ¬ IsSingular G (sOne G) := by
  rcases hU with ⟨x, _⟩
  intro hsing
  refine hsing G.bunit (fun g hg => ?_) (G.unit x) ((G.bmem_bunit _).mpr ⟨x, rfl⟩)
  rw [sEval_one]
  open Classical in
  simp only [hg, ↓reduceIte]
  decide

/-- In a Hausdorff ample groupoid, every compact open bisection `C` is closed: any arrow
`g0 ∉ C` admits a compact open bisection neighborhood disjoint from `C`. -/
private theorem hausdorff_bisect_closed (G : AmpleGroupoid) (hH : IsHausdorff G)
    (B C : G.Bisect) (g0 : G.G) (hg0B : G.bmem B g0) (hg0C : ¬ G.bmem C g0) :
    ∃ B' : G.Bisect, G.bmem B' g0 ∧ (∀ g, G.bmem B' g → G.bmem B g) ∧ (∀ g, G.bmem B' g → ¬ G.bmem C g) := by
  open Classical in
  by_cases hsrc : G.bmem (G.bsrc C) (G.unit (G.src g0))
  · rcases (G.bmem_bsrc C _).mp hsrc with ⟨b0, hb0C, heq⟩
    have hs : G.src g0 = G.src b0 := unit_inj G heq
    have hne : g0 ≠ b0 := fun h => hg0C (h ▸ hb0C)
    rcases hH g0 b0 hne with ⟨D1, D2, hD1, hD2, hdisj⟩
    rcases G.bisect_inter B D1 g0 hg0B hD1 with ⟨E1, hE1, hsub1⟩
    rcases G.bisect_inter C D2 b0 hb0C hD2 with ⟨E2, hE2, hsub2⟩
    refine ⟨G.bmul E1 (G.bsrc E2), ?_, ?_, ?_⟩
    · rw [G.bmem_bmul]
      refine ⟨g0, G.unit (G.src g0), (G.rng_unit _).symm, hE1,
        (G.bmem_bsrc E2 _).mpr ⟨b0, hE2, congrArg G.unit hs⟩, G.mul_unit g0 _⟩
    · intro g hg
      rw [G.bmem_bmul] at hg
      rcases hg with ⟨a, u, hau, haE1, huE2, heqg⟩
      rcases (G.bmem_bsrc E2 u).mp huE2 with ⟨b, _, rfl⟩
      rw [mul_unit_eq_self G a (G.src b) hau] at heqg; subst heqg
      exact (hsub1 a haE1).1
    · intro g hg hgC
      rw [G.bmem_bmul] at hg
      rcases hg with ⟨a, u, hau, haE1, huE2, heqg⟩
      rcases (G.bmem_bsrc E2 u).mp huE2 with ⟨b, hbE2, rfl⟩
      rw [mul_unit_eq_self G a (G.src b) hau] at heqg; subst heqg
      rw [G.rng_unit] at hau
      have hab : a = b := G.bisect_src_inj C a b hgC (hsub2 b hbE2).1 hau
      subst hab
      exact hdisj a ⟨(hsub1 a haE1).2, (hsub2 a hbE2).2⟩
  · let W := G.bcompl_unit (G.bsrc C) (isUnitBisect_bsrc G C)
    refine ⟨G.bmul B W, ?_, ?_, ?_⟩
    · rw [G.bmem_bmul]
      refine ⟨g0, G.unit (G.src g0), (G.rng_unit _).symm, hg0B,
        (G.bmem_bcompl_unit _ _ _).mpr ⟨(G.bmem_bunit _).mpr ⟨G.src g0, rfl⟩, hsrc⟩, G.mul_unit g0 _⟩
    · intro g hg
      rw [G.bmem_bmul] at hg
      rcases hg with ⟨a, u, hau, haB, huW, heqg⟩
      rcases (G.bmem_bunit u).mp ((G.bmem_bcompl_unit _ _ u).mp huW).1 with ⟨x, rfl⟩
      rw [mul_unit_eq_self G a x hau] at heqg; subst heqg
      exact haB
    · intro g hg hgC
      rw [G.bmem_bmul] at hg
      rcases hg with ⟨a, u, hau, _, huW, heqg⟩
      rcases (G.bmem_bcompl_unit _ _ u).mp huW with ⟨huU, hnuC⟩
      rcases (G.bmem_bunit u).mp huU with ⟨x, rfl⟩
      rw [mul_unit_eq_self G a x hau] at heqg; subst heqg
      rw [G.rng_unit] at hau
      exact hnuC ((G.bmem_bsrc C _).mpr ⟨a, hgC, congrArg G.unit hau.symm⟩)

/-- Part (1b): If `G` is Hausdorff, every singular element of `A_ℚ(G)` is zero. -/
private theorem hausdorff_singular_eq_zero (G : AmpleGroupoid) (hH : IsHausdorff G)
    (f : SteinbergElem G) (hf : IsSingular G f) : f = sZero G := by
  apply sElem_ext G; intro g0
  rw [sEval_zero]
  open Classical in
  by_cases h0 : sEval G f g0 = 0
  · exact h0
  · exfalso
    rcases G.bisect_cover g0 with ⟨B0, hB0⟩
    have hloc : ∀ L : List (Rat × G.Bisect), ∀ B : G.Bisect, G.bmem B g0 →
        ∃ B' : G.Bisect, G.bmem B' g0 ∧ ∀ g, G.bmem B' g → evalRep G L g = evalRep G L g0 := by
      intro L
      induction L with
      | nil => intro B hB; exact ⟨B, hB, fun _ _ => rfl⟩
      | cons p rest ih =>
        intro B hB
        by_cases hp : G.bmem p.2 g0
        · rcases G.bisect_inter B p.2 g0 hB hp with ⟨B1, hB1, hsub1⟩
          rcases ih B1 hB1 with ⟨B2, hB2, hval2⟩
          rcases G.bisect_inter B1 B2 g0 hB1 hB2 with ⟨B3, hB3, hsub3⟩
          refine ⟨B3, hB3, fun g hg => ?_⟩
          change (if G.bmem p.2 g then p.1 else 0) + evalRep G rest g =
            (if G.bmem p.2 g0 then p.1 else 0) + evalRep G rest g0
          have hpg : G.bmem p.2 g := (hsub1 g (hsub3 g hg).1).2
          simp only [hp, hpg, ↓reduceIte]
          rw [hval2 g (hsub3 g hg).2]
        · rcases hausdorff_bisect_closed G hH B p.2 g0 hB hp with ⟨B1, hB1, _, hdisj1⟩
          rcases ih B1 hB1 with ⟨B2, hB2, hval2⟩
          rcases G.bisect_inter B1 B2 g0 hB1 hB2 with ⟨B3, hB3, hsub3⟩
          refine ⟨B3, hB3, fun g hg => ?_⟩
          change (if G.bmem p.2 g then p.1 else 0) + evalRep G rest g =
            (if G.bmem p.2 g0 then p.1 else 0) + evalRep G rest g0
          have hpg : ¬ G.bmem p.2 g := hdisj1 g (hsub3 g hg).1
          simp only [hp, hpg, ↓reduceIte]
          rw [hval2 g (hsub3 g hg).2]
    induction f using Quot.ind with
    | _ L =>
      rcases hloc L B0 hB0 with ⟨B', hB'g0, hconst⟩
      exact hf B' (fun g hg => by change evalRep G L g ≠ 0; rw [hconst g hg]; exact h0) g0 hB'g0

/-! ## Section 3: Part 2 — Clark–Exel–Pardo–Sims–Starling Simplicity Criterion -/

private theorem simple_implies_minimal (G : AmpleGroupoid) (hS : IsSimpleSteinberg G) :
    IsMinimal G := by
  intro W hW ⟨x0, hx0⟩ y
  open Classical in
  by_cases hy : ∃ g : G.G, G.rng g = y ∧ G.bmem W (G.unit (G.src g))
  · exact hy
  · exfalso
    let InSat : G.U → Prop := fun u => ∃ h : G.G, G.rng h = u ∧ G.bmem W (G.unit (G.src h))
    have hsat_inv : ∀ a : G.G, InSat (G.src a) ↔ InSat (G.rng a) := by
      intro a
      constructor
      · rintro ⟨h, hr, hWh⟩
        refine ⟨G.mul a h hr.symm, G.rng_mul a h hr.symm, ?_⟩
        rw [G.src_mul]; exact hWh
      · rintro ⟨h, hr, hWh⟩
        refine ⟨G.mul (G.inv a) h (by rw [G.src_inv]; exact hr.symm), by rw [G.rng_mul, G.rng_inv], ?_⟩
        rw [G.src_mul]; exact hWh
    let I : SteinbergElem G → Prop := fun f => ∀ g : G.G, sEval G f g ≠ 0 → InSat (G.rng g)
    have hI_ideal : IsTwoSidedIdeal G I := by
      have hadd : ∀ f1 f2, I f1 → I f2 → I (sAdd G f1 f2) := by
        intro f1 f2 hf1 hf2 g hnz
        rw [sEval_add] at hnz
        by_cases h1 : sEval G f1 g = 0
        · rw [h1, Rat.zero_add] at hnz; exact hf2 g hnz
        · exact hf1 g h1
      have hsmul : ∀ r f, I f → I (sSmul G r f) := by
        intro r f hf g hnz
        rw [sEval_smul] at hnz
        exact hf g (fun h0 => hnz (by rw [h0, Rat.mul_zero]))
      refine ⟨fun g hnz => absurd (sEval_zero G g) hnz, hadd, hsmul, ?_, ?_⟩
      · intro h f hf
        induction h using Quot.ind with
        | _ L =>
          induction L with
          | nil => rw [sMul_nil_left]; intro g hnz; exact absurd (sEval_zero G g) hnz
          | cons p rest ih =>
            rw [sElem_cons G p rest, sMul_add_left G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest) f, sMul_smul_left G]
            refine hadd _ _ (hsmul p.1 _ (fun g hnz => ?_)) ih
            by_cases hex : ∃ a, G.bmem p.2 a ∧ G.rng a = G.rng g
            · rcases hex with ⟨a, ha, hr⟩
              rw [(sEval_mul_ind_left G p.2 f g).1 a ha hr] at hnz
              have hsat := hf _ hnz
              rw [G.rng_mul, G.rng_inv] at hsat
              rw [← hr]; exact (hsat_inv a).mp hsat
            · exact absurd ((sEval_mul_ind_left G p.2 f g).2 (fun a ha hr => hex ⟨a, ha, hr⟩)) hnz
      · intro f h hf
        induction h using Quot.ind with
        | _ L =>
          induction L with
          | nil => rw [sMul_nil_right]; intro g hnz; exact absurd (sEval_zero G g) hnz
          | cons p rest ih =>
            rw [sElem_cons G p rest, sMul_add_right G f (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest), sMul_smul_right G]
            refine hadd _ _ (hsmul p.1 _ (fun g hnz => ?_)) ih
            by_cases hex : ∃ b, G.bmem p.2 b ∧ G.src b = G.src g
            · rcases hex with ⟨b, hb, hs⟩
              rw [(sEval_mul_ind_right G f p.2 g).1 b hb hs] at hnz
              have hsat := hf _ hnz
              rw [G.rng_mul] at hsat; exact hsat
            · exact absurd ((sEval_mul_ind_right G f p.2 g).2 (fun b hb hs => hex ⟨b, hb, hs⟩)) hnz
    have h1W_mem : I (sInd G W) := by
      intro g hnz
      rw [sEval_ind] at hnz
      by_cases hgW : G.bmem W g
      · rcases (G.bmem_bunit g).mp (hW g hgW) with ⟨x, rfl⟩
        exact ⟨G.unit x, rfl, by rw [G.src_unit]; exact hgW⟩
      · simp only [hgW, ↓reduceIte] at hnz; exact absurd rfl hnz
    have h1W_ne : sInd G W ≠ sZero G := by
      intro heq
      have hv := congrArg (fun f => sEval G f (G.unit x0)) heq
      rw [sEval_ind, sEval_zero] at hv
      simp only [hx0, ↓reduceIte] at hv
      exact absurd hv (by decide)
    have hOne_mem := hS.2 I hI_ideal ⟨sInd G W, h1W_mem, h1W_ne⟩ (sOne G)
    have hySat := hOne_mem (G.unit y) (by
      rw [sEval_one]
      have hu : G.bmem G.bunit (G.unit y) := (G.bmem_bunit _).mpr ⟨y, rfl⟩
      simp only [hu, ↓reduceIte]; decide)
    rw [G.rng_unit] at hySat
    exact hy hySat

/-- Trivial (unit-space) representation matrix entry `τ(L)_{x, y} = ∑_{g ∈ G_y^x} evalRep L g`. -/
private noncomputable def tauRep (G : AmpleGroupoid) (L : List (Rat × G.Bisect)) (x y : G.U) : Rat :=
  open Classical in
  L.foldr (fun p acc => (if ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) + acc) 0

private theorem tauRep_append (G : AmpleGroupoid) (A B : List (Rat × G.Bisect)) (x y : G.U) :
    tauRep G (A ++ B) x y = tauRep G A x y + tauRep G B x y := by
  induction A with
  | nil => exact (Rat.zero_add _).symm
  | cons p rest ih =>
    open Classical in
    change (if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) + tauRep G (rest ++ B) x y =
      ((if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) + tauRep G rest x y) + tauRep G B x y
    rw [ih, Rat.add_assoc]

private theorem tauRep_smul (G : AmpleGroupoid) (r : Rat) (L : List (Rat × G.Bisect)) (x y : G.U) :
    tauRep G (L.map (fun p => (r * p.1, p.2))) x y = r * tauRep G L x y := by
  induction L with
  | nil => exact (Rat.mul_zero r).symm
  | cons p rest ih =>
    open Classical in
    change (if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then r * p.1 else 0) +
        tauRep G (rest.map (fun q => (r * q.1, q.2))) x y =
      r * ((if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) + tauRep G rest x y)
    rw [ih, Rat.mul_add]
    by_cases h : ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y
    · simp [h]
    · simp [h, Rat.mul_zero]

private theorem tauRep_eq_sum_dedup (G : AmpleGroupoid) (L : List (Rat × G.Bisect)) (x y : G.U)
    (S : List G.G)
    (hnd : S.Nodup)
    (hS_xy : ∀ g ∈ S, G.rng g = x ∧ G.src g = y)
    (hS_cov : ∀ p ∈ L, ∀ a : G.G, G.bmem p.2 a → G.rng a = x → G.src a = y → a ∈ S) :
    tauRep G L x y = S.foldr (fun g acc => evalRep G L g + acc) 0 := by
  induction L with
  | nil =>
    have h0 : ∀ T : List G.G, T.foldr (fun _ acc => (0 : Rat) + acc) 0 = 0 := by
      intro T; induction T with | nil => rfl | cons _ _ ihT => rw [List.foldr_cons, ihT, Rat.add_zero]
    exact (h0 S).symm
  | cons p rest ih =>
    have hrest : tauRep G rest x y = S.foldr (fun g acc => evalRep G rest g + acc) 0 :=
      ih (fun q hq => hS_cov q (List.mem_cons_of_mem p hq))
    have hsum_add : ∀ (F1 F2 : G.G → Rat) (T : List G.G),
        T.foldr (fun g acc => (F1 g + F2 g) + acc) 0 =
        T.foldr (fun g acc => F1 g + acc) 0 + T.foldr (fun g acc => F2 g + acc) 0 := by
      intro F1 F2 T
      induction T with
      | nil => exact (Rat.add_zero 0).symm
      | cons g ts iht =>
        simp only [List.foldr_cons]
        rw [iht]
        rw [Rat.add_assoc, ← Rat.add_assoc (F2 g), Rat.add_comm (F2 g) (ts.foldr _ 0),
          Rat.add_assoc (ts.foldr _ 0), ← Rat.add_assoc]
    have hhead : (open Classical in if ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) =
        S.foldr (fun g acc => (open Classical in if G.bmem p.2 g then p.1 else 0) + acc) 0 := by
      open Classical in
      by_cases hex : ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y
      · rcases hex with ⟨a, ha, hax, hay⟩
        simp only [show ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y from ⟨a, ha, hax, hay⟩, ↓reduceIte]
        have haS : a ∈ S := hS_cov p (List.mem_cons_self ..) a ha hax hay
        have huniq : ∀ g ∈ S, G.bmem p.2 g ↔ g = a := by
          intro g hg
          constructor
          · intro hgp
            exact G.bisect_src_inj p.2 g a hgp ha ((hS_xy g hg).2.trans hay.symm)
          · intro heq; subst heq; exact ha
        have hfold_one : ∀ T : List G.G, T.Nodup → a ∈ T →
            (∀ g ∈ T, G.bmem p.2 g ↔ g = a) →
            T.foldr (fun g acc => (if G.bmem p.2 g then p.1 else 0) + acc) 0 = p.1 := by
          intro T hTnd haT hTu
          induction T with
          | nil => cases haT
          | cons t ts iht =>
            simp only [List.foldr_cons]
            rw [List.nodup_cons] at hTnd
            rcases List.mem_cons.mp haT with rfl | hmem
            · have htp : G.bmem p.2 a := (hTu a (List.mem_cons_self ..)).mpr rfl
              have hts0 : ts.foldr (fun g acc => (if G.bmem p.2 g then p.1 else 0) + acc) 0 = 0 := by
                have hno : ∀ g ∈ ts, ¬ G.bmem p.2 g := fun g hg hgp =>
                  hTnd.1 ((hTu g (List.mem_cons_of_mem a hg)).mp hgp ▸ hg)
                clear iht hTu hTnd haT
                induction ts with
                | nil => rfl
                | cons u us ihu =>
                  simp only [List.foldr_cons]
                  have hu : ¬ G.bmem p.2 u := hno u (List.mem_cons_self ..)
                  simp only [hu, ↓reduceIte, Rat.zero_add]
                  exact ihu (fun g hg => hno g (List.mem_cons_of_mem u hg))
              simp only [htp, ↓reduceIte, hts0, Rat.add_zero]
            · have hne : t ≠ a := fun heq => hTnd.1 (heq ▸ hmem)
              have hnt : ¬ G.bmem p.2 t := fun htp => hne ((hTu t (List.mem_cons_self ..)).mp htp)
              simp only [hnt, ↓reduceIte, Rat.zero_add]
              exact iht hTnd.2 hmem (fun g hg => hTu g (List.mem_cons_of_mem t hg))
        exact (hfold_one S hnd haS huniq).symm
      · simp only [hex, ↓reduceIte]
        have hno : ∀ g ∈ S, ¬ G.bmem p.2 g := fun g hg hgp => hex ⟨g, hgp, (hS_xy g hg).1, (hS_xy g hg).2⟩
        clear hnd hS_xy hS_cov hrest ih
        induction S with
        | nil => rfl
        | cons t ts iht =>
          simp only [List.foldr_cons]
          have hnt : ¬ G.bmem p.2 t := hno t (List.mem_cons_self ..)
          simp only [hnt, ↓reduceIte, Rat.zero_add]
          exact iht (fun g hg => hno g (List.mem_cons_of_mem t hg))
    change (open Classical in if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y then p.1 else 0) + tauRep G rest x y =
      S.foldr (fun g acc => ((open Classical in if G.bmem p.2 g then p.1 else 0) + evalRep G rest g) + acc) 0
    rw [hsum_add, hhead, hrest]

private theorem exists_nodup_cover (G : AmpleGroupoid) (L : List (Rat × G.Bisect)) (x y : G.U) :
    ∃ S : List G.G, S.Nodup ∧ (∀ g ∈ S, G.rng g = x ∧ G.src g = y) ∧
      (∀ p ∈ L, ∀ a : G.G, G.bmem p.2 a → G.rng a = x → G.src a = y → a ∈ S) := by
  induction L with
  | nil =>
    refine ⟨[], List.nodup_nil, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
  | cons p rest ih =>
    rcases ih with ⟨S, hnd, hxy, hcov⟩
    open Classical in
    by_cases hex : ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = y
    · rcases hex with ⟨a, ha, hax, hay⟩
      by_cases haS : a ∈ S
      · refine ⟨S, hnd, hxy, fun q hq a' ha' hx' hy' => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · have heq : a' = a := G.bisect_src_inj q.2 a' a ha' ha (hy'.trans hay.symm)
          rw [heq]; exact haS
        · exact hcov q hqr a' ha' hx' hy'
      · refine ⟨a :: S, List.nodup_cons.mpr ⟨haS, hnd⟩, ?_, ?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hgs
          · exact ⟨hax, hay⟩
          · exact hxy g hgs
        · intro q hq a' ha' hx' hy'
          rcases List.mem_cons.mp hq with rfl | hqr
          · have heq : a' = a := G.bisect_src_inj q.2 a' a ha' ha (hy'.trans hay.symm)
            rw [heq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hcov q hqr a' ha' hx' hy')
    · refine ⟨S, hnd, hxy, fun q hq a' ha' hx' hy' => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact absurd ⟨a', ha', hx', hy'⟩ hex
      · exact hcov q hqr a' ha' hx' hy'

private noncomputable def tauElem (G : AmpleGroupoid) (f : SteinbergElem G) (x y : G.U) : Rat :=
  Quot.lift (fun L => tauRep G L x y)
    (fun L1 L2 hEq => by
      rcases exists_nodup_cover G (L1 ++ L2) x y with ⟨S, hnd, hxy, hcov⟩
      rw [tauRep_eq_sum_dedup G L1 x y S hnd hxy (fun p hp => hcov p (List.mem_append_left L2 hp)),
        tauRep_eq_sum_dedup G L2 x y S hnd hxy (fun p hp => hcov p (List.mem_append_right L1 hp))]
      clear hnd hxy hcov
      induction S with
      | nil => rfl
      | cons g gs ih => simp only [List.foldr_cons]; rw [hEq g, ih])
    f

private theorem simple_implies_effective (G : AmpleGroupoid) (hS : IsSimpleSteinberg G) :
    IsEffective G := by
  intro B hiso g0 hg0
  open Classical in
  by_cases hU0 : G.bmem G.bunit g0
  · exact hU0
  · exfalso
    let K : SteinbergElem G → Prop := fun f => ∀ x y : G.U, tauElem G f x y = 0
    have hK_add : ∀ f1 f2, K f1 → K f2 → K (sAdd G f1 f2) := by
      intro f1 f2 hf1 hf2 x y
      induction f1 using Quot.ind with
      | _ L1 =>
        induction f2 using Quot.ind with
        | _ L2 =>
          have h1 : tauRep G L1 x y = 0 := hf1 x y
          have h2 : tauRep G L2 x y = 0 := hf2 x y
          change tauRep G (L1 ++ L2) x y = 0
          rw [tauRep_append, h1, h2, Rat.add_zero]
    have hK_smul : ∀ r f, K f → K (sSmul G r f) := by
      intro r f hf x y
      induction f using Quot.ind with
      | _ L =>
        have h1 : tauRep G L x y = 0 := hf x y
        change tauRep G (L.map (fun p => (r * p.1, p.2))) x y = 0
        rw [tauRep_smul, h1, Rat.mul_zero]
    have hK_mul_ind_left : ∀ C : G.Bisect, ∀ f, K f → K (sMul G (sInd G C) f) := by
      intro C f hf x y
      induction f using Quot.ind with
      | _ L =>
        change tauRep G (L.map (fun q => (1 * q.1, G.bmul C q.2)) ++ []) x y = 0
        rw [List.append_nil]
        by_cases hex : ∃ a : G.G, G.bmem C a ∧ G.rng a = x
        · rcases hex with ⟨a, ha, hax⟩
          have hiff : ∀ D : G.Bisect,
              (∃ g : G.G, G.bmem (G.bmul C D) g ∧ G.rng g = x ∧ G.src g = y) ↔
              (∃ b : G.G, G.bmem D b ∧ G.rng b = G.src a ∧ G.src b = y) := by
            intro D
            constructor
            · rintro ⟨g, hg, hgx, hgy⟩
              rcases (G.bmem_bmul C D g).mp hg with ⟨a', b, hab, ha', hb, heq⟩
              have haeq : a' = a := G.bisect_rng_inj C a' a ha' ha (by rw [← G.rng_mul a' b hab, heq, hgx, hax])
              subst haeq; subst heq
              exact ⟨b, hb, hab.symm, by rw [← G.src_mul a' b hab]; exact hgy⟩
            · rintro ⟨b, hb, hba, hby⟩
              refine ⟨G.mul a b hba.symm, (G.bmem_bmul C D _).mpr ⟨a, b, hba.symm, ha, hb, rfl⟩,
                by rw [G.rng_mul]; exact hax, by rw [G.src_mul]; exact hby⟩
          have heq : tauRep G (L.map (fun q => (1 * q.1, G.bmul C q.2))) x y = tauRep G L (G.src a) y := by
            clear hf
            induction L with
            | nil => rfl
            | cons q rest ih =>
              change (if ∃ g, G.bmem (G.bmul C q.2) g ∧ G.rng g = x ∧ G.src g = y then 1 * q.1 else 0) +
                  tauRep G (rest.map (fun q => (1 * q.1, G.bmul C q.2))) x y =
                (if ∃ b, G.bmem q.2 b ∧ G.rng b = G.src a ∧ G.src b = y then q.1 else 0) +
                  tauRep G rest (G.src a) y
              rw [ih, Rat.one_mul]
              by_cases hq : ∃ b, G.bmem q.2 b ∧ G.rng b = G.src a ∧ G.src b = y
              · have hq' := (hiff q.2).mpr hq; simp only [hq, hq', ↓reduceIte]
              · have hq' : ¬ ∃ g, G.bmem (G.bmul C q.2) g ∧ G.rng g = x ∧ G.src g = y :=
                  fun h => hq ((hiff q.2).mp h)
                simp only [hq, hq', ↓reduceIte]
          rw [heq]; exact hf (G.src a) y
        · clear hf
          induction L with
          | nil => rfl
          | cons q rest ih =>
            change (if ∃ g, G.bmem (G.bmul C q.2) g ∧ G.rng g = x ∧ G.src g = y then 1 * q.1 else 0) +
                tauRep G (rest.map (fun q => (1 * q.1, G.bmul C q.2))) x y = 0
            have hno : ¬ ∃ g, G.bmem (G.bmul C q.2) g ∧ G.rng g = x ∧ G.src g = y := by
              rintro ⟨g, hg, hgx, _⟩
              rcases (G.bmem_bmul C q.2 g).mp hg with ⟨a, b, hab, ha, _, heq⟩
              exact hex ⟨a, ha, by rw [← G.rng_mul a b hab, heq]; exact hgx⟩
            simp only [hno, ↓reduceIte, Rat.zero_add]; exact ih
    have hK_mul_ind_right : ∀ f, ∀ C : G.Bisect, K f → K (sMul G f (sInd G C)) := by
      intro f C hf x y
      induction f using Quot.ind with
      | _ L =>
        by_cases hex : ∃ b : G.G, G.bmem C b ∧ G.src b = y
        · rcases hex with ⟨b, hb, hby⟩
          have hiff : ∀ D : G.Bisect,
              (∃ g : G.G, G.bmem (G.bmul D C) g ∧ G.rng g = x ∧ G.src g = y) ↔
              (∃ a : G.G, G.bmem D a ∧ G.rng a = x ∧ G.src a = G.rng b) := by
            intro D
            constructor
            · rintro ⟨g, hg, hgx, hgy⟩
              rcases (G.bmem_bmul D C g).mp hg with ⟨a, b', hab, ha, hb', heq⟩
              have hbeq : b' = b := G.bisect_src_inj C b' b hb' hb (by rw [← G.src_mul a b' hab, heq, hgy, hby])
              subst hbeq; subst heq
              exact ⟨a, ha, by rw [← G.rng_mul a b' hab]; exact hgx, hab⟩
            · rintro ⟨a, ha, hax, hab⟩
              refine ⟨G.mul a b hab, (G.bmem_bmul D C _).mpr ⟨a, b, hab, ha, hb, rfl⟩,
                by rw [G.rng_mul]; exact hax, by rw [G.src_mul]; exact hby⟩
          have heq : tauRep G (mulRep G L [(1, C)]) x y = tauRep G L x (G.rng b) := by
            clear hf
            induction L with
            | nil => rfl
            | cons p rest ih =>
              change tauRep G ([(p.1 * 1, G.bmul p.2 C)] ++ mulRep G rest [(1, C)]) x y =
                (if ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = G.rng b then p.1 else 0) +
                  tauRep G rest x (G.rng b)
              rw [tauRep_append, ih]
              change ((if ∃ g, G.bmem (G.bmul p.2 C) g ∧ G.rng g = x ∧ G.src g = y then p.1 * 1 else 0) + 0) + _ = _
              rw [Rat.add_zero, Rat.mul_one]
              by_cases hp : ∃ a, G.bmem p.2 a ∧ G.rng a = x ∧ G.src a = G.rng b
              · have hp' := (hiff p.2).mpr hp; simp only [hp, hp', ↓reduceIte]
              · have hp' : ¬ ∃ g, G.bmem (G.bmul p.2 C) g ∧ G.rng g = x ∧ G.src g = y :=
                  fun h => hp ((hiff p.2).mp h)
                simp only [hp, hp', ↓reduceIte]
          change tauRep G (mulRep G L [(1, C)]) x y = 0
          rw [heq]; exact hf x (G.rng b)
        · change tauRep G (mulRep G L [(1, C)]) x y = 0
          clear hf
          induction L with
          | nil => rfl
          | cons p rest ih =>
            change tauRep G ([(p.1 * 1, G.bmul p.2 C)] ++ mulRep G rest [(1, C)]) x y = 0
            rw [tauRep_append, ih, Rat.add_zero]
            change (if ∃ g, G.bmem (G.bmul p.2 C) g ∧ G.rng g = x ∧ G.src g = y then p.1 * 1 else 0) + 0 = 0
            have hno : ¬ ∃ g, G.bmem (G.bmul p.2 C) g ∧ G.rng g = x ∧ G.src g = y := by
              rintro ⟨g, hg, _, hgy⟩
              rcases (G.bmem_bmul p.2 C g).mp hg with ⟨a, b, hab, _, hb, heq⟩
              exact hex ⟨b, hb, by rw [← G.src_mul a b hab, heq]; exact hgy⟩
            simp only [hno, ↓reduceIte, Rat.add_zero]
    have hK_ideal : IsTwoSidedIdeal G K := by
      refine ⟨fun _ _ => rfl, hK_add, hK_smul, ?_, ?_⟩
      · intro h f hf
        induction h using Quot.ind with
        | _ L =>
          induction L with
          | nil => rw [sMul_nil_left]; intro _ _; rfl
          | cons p rest ih =>
            rw [sElem_cons G p rest, sMul_add_left G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest) f, sMul_smul_left G]
            exact hK_add _ _ (hK_smul p.1 _ (hK_mul_ind_left p.2 f hf)) ih
      · intro f h hf
        induction h using Quot.ind with
        | _ L =>
          induction L with
          | nil => rw [sMul_nil_right]; intro _ _; rfl
          | cons p rest ih =>
            rw [sElem_cons G p rest, sMul_add_right G f (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest), sMul_smul_right G]
            exact hK_add _ _ (hK_smul p.1 _ (hK_mul_ind_right f p.2 hf)) ih
    let f := sAdd G (sInd G B) (sSmul G (-1) (sInd G (G.bsrc B)))
    have hf_mem : K f := by
      intro x y
      change tauRep G ([(1, B)] ++ [((-1) * 1, G.bsrc B)]) x y = 0
      rw [tauRep_append]
      change ((if ∃ a, G.bmem B a ∧ G.rng a = x ∧ G.src a = y then (1 : Rat) else 0) + 0) +
        ((if ∃ a, G.bmem (G.bsrc B) a ∧ G.rng a = x ∧ G.src a = y then (-1) * 1 else 0) + 0) = 0
      rw [Rat.add_zero, Rat.add_zero, Rat.mul_one]
      have hiff : (∃ a, G.bmem B a ∧ G.rng a = x ∧ G.src a = y) ↔
          (∃ a, G.bmem (G.bsrc B) a ∧ G.rng a = x ∧ G.src a = y) := by
        constructor
        · rintro ⟨a, ha, hax, hay⟩
          have hxy : x = y := by rw [← hax, ← hay]; exact (hiso a ha).symm
          subst hxy
          exact ⟨G.unit x, (G.bmem_bsrc B _).mpr ⟨a, ha, congrArg G.unit hay.symm⟩,
            G.rng_unit x, G.src_unit x⟩
        · rintro ⟨u, hu, hux, huy⟩
          rcases (G.bmem_bsrc B u).mp hu with ⟨a, ha, rfl⟩
          rw [G.rng_unit] at hux; rw [G.src_unit] at huy
          exact ⟨a, ha, by rw [← hiso a ha]; exact hux, huy⟩
      by_cases h1 : ∃ a, G.bmem B a ∧ G.rng a = x ∧ G.src a = y
      · have h2 := hiff.mp h1
        simp only [h1, h2, ↓reduceIte]
        rw [Rat.add_comm, Rat.neg_add_cancel]
      · have h2 : ¬ ∃ a, G.bmem (G.bsrc B) a ∧ G.rng a = x ∧ G.src a = y := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceIte, Rat.add_zero]
    have hf_ne : f ≠ sZero G := by
      intro heq
      have hv := congrArg (fun h => sEval G h g0) heq
      rw [sEval_add, sEval_smul, sEval_ind, sEval_ind, sEval_zero] at hv
      have hnsrc : ¬ G.bmem (G.bsrc B) g0 := fun h => hU0 (isUnitBisect_bsrc G B g0 h)
      simp only [hg0, hnsrc, ↓reduceIte, Rat.mul_zero, Rat.add_zero] at hv
      exact absurd hv (by decide)
    have hOne_K := hS.2 K hK_ideal ⟨f, hf_mem, hf_ne⟩ (sOne G)
    have hv := hOne_K (G.src g0) (G.src g0)
    change (if ∃ a, G.bmem G.bunit a ∧ G.rng a = G.src g0 ∧ G.src a = G.src g0 then (1 : Rat) else 0) + 0 = 0 at hv
    have hex : ∃ a, G.bmem G.bunit a ∧ G.rng a = G.src g0 ∧ G.src a = G.src g0 :=
      ⟨G.unit (G.src g0), (G.bmem_bunit _).mpr ⟨G.src g0, rfl⟩, G.rng_unit _, G.src_unit _⟩
    simp only [hex, ↓reduceIte, Rat.add_zero] at hv
    exact absurd hv (by decide)

/-- Key separation lemma for the converse: given a nonempty compact open unit bisection `W` and
a compact open bisection `C` in an effective ample groupoid, we can shrink `W` to a nonempty
compact open unit subbisection `W' ⊆ W` such that `W' · C · W' ⊆ G^(0)`. -/
private theorem shrink_bisect_to_unit (G : AmpleGroupoid) (hEff : IsEffective G)
    (W C : G.Bisect) (hW : IsUnitBisect G W) (x0 : G.U) (hx0 : G.bmem W (G.unit x0)) :
    ∃ (W' : G.Bisect) (x' : G.U),
      IsUnitBisect G W' ∧ G.bmem W' (G.unit x') ∧ (∀ g, G.bmem W' g → G.bmem W g) ∧
      (∀ g, G.bmem (G.bmul W' (G.bmul C W')) g → G.bmem G.bunit g) := by
  let WCW := G.bmul W (G.bmul C W)
  open Classical in
  by_cases hsub : ∀ g, G.bmem WCW g → G.bmem G.bunit g
  · exact ⟨W, x0, hW, hx0, fun _ h => h, hsub⟩
  · -- Since `WCW ⊈ G^(0)` and `G` is effective, `WCW` cannot lie inside `Iso(G)`
    have hnot_iso : ¬ (∀ g, G.bmem WCW g → G.src g = G.rng g) :=
      fun hiso => hsub (hEff WCW hiso)
    have hex_ne : ∃ g1, G.bmem WCW g1 ∧ G.src g1 ≠ G.rng g1 := by
      by_cases hex : ∃ g1, G.bmem WCW g1 ∧ G.src g1 ≠ G.rng g1
      · exact hex
      · exfalso; apply hnot_iso; intro g hg
        by_cases he : G.src g = G.rng g
        · exact he
        · exact absurd ⟨g, hg, he⟩ hex
    rcases hex_ne with ⟨g1, hg1, hsne⟩
    have hg1C : G.bmem C g1 := by
      rcases (G.bmem_bmul W (G.bmul C W) g1).mp hg1 with ⟨u1, ab, h1, hu1, hab, heq1⟩
      rcases (G.bmem_bunit u1).mp (hW u1 hu1) with ⟨x1, rfl⟩
      rw [unit_mul_eq_self G x1 ab h1] at heq1; subst heq1
      rcases (G.bmem_bmul C W ab).mp hab with ⟨c, u2, h2, hc, hu2, heq2⟩
      rcases (G.bmem_bunit u2).mp (hW u2 hu2) with ⟨x2, rfl⟩
      rw [mul_unit_eq_self G c x2 h2] at heq2; subst heq2; exact hc
    have hg1_srcW : G.bmem W (G.unit (G.src g1)) := by
      rcases (G.bmem_bmul W (G.bmul C W) g1).mp hg1 with ⟨u1, ab, h1, hu1, hab, heq1⟩
      rcases (G.bmem_bmul C W ab).mp hab with ⟨c, u2, h2, _, hu2, heq2⟩
      rcases (G.bmem_bunit u2).mp (hW u2 hu2) with ⟨x2, rfl⟩
      have hsg : G.src g1 = x2 := by
        rw [← heq1, G.src_mul, ← heq2, G.src_mul, G.src_unit]
      rw [hsg]; exact hu2
    -- Separate `src g1 ≠ rng g1` by disjoint compact open unit bisections `V1, V2`
    rcases G.unit_hausdorff (G.src g1) (G.rng g1) hsne with ⟨V1, V2, hV1, hV2, hV1s, hV2r, hdisj⟩
    -- Take `W' = W · V1 · bsrc(V2 · C)`
    let W1 := G.bmul W V1
    have hW1 : IsUnitBisect G W1 := isUnitBisect_bmul G W V1 hW hV1
    let S2 := G.bsrc (G.bmul V2 C)
    have hS2 : IsUnitBisect G S2 := isUnitBisect_bsrc G (G.bmul V2 C)
    let W' := G.bmul W1 S2
    have hW' : IsUnitBisect G W' := isUnitBisect_bmul G W1 S2 hW1 hS2
    have hx' : G.bmem W' (G.unit (G.src g1)) := by
      rw [bmem_bmul_unit_unit G W1 S2 hW1 hS2, bmem_bmul_unit_unit G W V1 hW hV1]
      refine ⟨⟨hg1_srcW, hV1s⟩, (G.bmem_bsrc _ _).mpr ⟨g1, ?_, rfl⟩⟩
      rw [G.bmem_bmul]
      exact ⟨G.unit (G.rng g1), g1, G.src_unit (G.rng g1), hV2r, hg1C, G.unit_mul g1 _⟩
    refine ⟨W', G.src g1, hW', hx', fun g hg => ?_, fun g hg => ?_⟩
    · exact ((bmem_bmul_unit_unit G W V1 hW hV1 g).mp ((bmem_bmul_unit_unit G W1 S2 hW1 hS2 g).mp hg).1).1
    · exfalso
      -- Any `g ∈ W' · C · W'` has `src g ∈ W' ⊆ S2` (so `rng g ∈ V2`) AND `rng g ∈ W' ⊆ V1`, contradiction!
      rcases (G.bmem_bmul W' (G.bmul C W') g).mp hg with ⟨u1, ab, h1, hu1, hab, heq1⟩
      rcases (G.bmem_bunit u1).mp (hW' u1 hu1) with ⟨x1, rfl⟩
      rw [unit_mul_eq_self G x1 ab h1] at heq1; subst heq1
      rw [G.src_unit] at h1
      rcases (G.bmem_bmul C W' ab).mp hab with ⟨c, u2, h2, hc, hu2, heq2⟩
      rcases (G.bmem_bunit u2).mp (hW' u2 hu2) with ⟨x2, rfl⟩
      rw [mul_unit_eq_self G c x2 h2] at heq2; subst heq2
      rw [G.rng_unit] at h2
      have hV1_x1 : G.bmem V1 (G.unit x1) :=
        ((bmem_bmul_unit_unit G W V1 hW hV1 _).mp ((bmem_bmul_unit_unit G W1 S2 hW1 hS2 _).mp hu1).1).2
      have hS2_x2 : G.bmem S2 (G.unit x2) :=
        ((bmem_bmul_unit_unit G W1 S2 hW1 hS2 _).mp hu2).2
      rcases (G.bmem_bsrc _ _).mp hS2_x2 with ⟨c', hc', hs2⟩
      rcases (G.bmem_bmul V2 C c').mp hc' with ⟨v2, c'', hvc, hv2, hc'', heqc'⟩
      rcases (G.bmem_bunit v2).mp (hV2 v2 hv2) with ⟨y2, rfl⟩
      rw [unit_mul_eq_self G y2 c'' hvc] at heqc'; subst heqc'
      rw [G.src_unit] at hvc
      have hs_eq : G.src c = G.src c'' := by rw [h2]; exact unit_inj G hs2
      have hcc : c = c'' := G.bisect_src_inj C c c'' hc hc'' hs_eq
      subst hcc
      have hxy : x1 = y2 := h1.trans hvc.symm
      subst hxy
      exact hdisj (G.unit x1) ⟨hV1_x1, hv2⟩

/-- Part (2, converse): Minimal + effective + no nonzero singular elements implies simplicity. -/
private theorem minimal_effective_noSingular_implies_simple (G : AmpleGroupoid)
    (hU : ∃ _ : G.U, True)
    (hMin : IsMinimal G) (hEff : IsEffective G)
    (hNoSing : ∀ f, IsSingular G f → f = sZero G) :
    IsSimpleSteinberg G := by
  constructor
  · intro h10
    have hsing1 : IsSingular G (sOne G) := by rw [h10]; exact (isSingular_ideal G).1
    exact not_isSingular_one G hU hsing1
  · intro I hI ⟨f, hfI, hfne⟩
    -- Step 1: `f` is not singular, so there is a nonempty bisection `B` on which `f ≠ 0`
    have hns : ¬ IsSingular G f := fun hs => hfne (hNoSing f hs)
    have hexB : ∃ (B : G.Bisect) (g0 : G.G), G.bmem B g0 ∧ ∀ g, G.bmem B g → sEval G f g ≠ 0 := by
      open Classical in
      by_cases hex : ∃ (B : G.Bisect) (g0 : G.G), G.bmem B g0 ∧ ∀ g, G.bmem B g → sEval G f g ≠ 0
      · exact hex
      · exfalso; apply hns; intro B hnz g0 hg0; exact hex ⟨B, g0, hg0, hnz⟩
    rcases hexB with ⟨B, g0, hg0B, hfnz⟩
    -- Step 2: `g1 = 1_{B⁻¹} * f ∈ I` is nonzero on all of `W0 = bsrc B`
    let g1 := sMul G (sInd G (G.binv B)) f
    have hg1I : I g1 := hI.2.2.2.1 (sInd G (G.binv B)) f hfI
    let W0 := G.bsrc B
    have hW0 : IsUnitBisect G W0 := isUnitBisect_bsrc G B
    have hx0 : G.bmem W0 (G.unit (G.src g0)) := (G.bmem_bsrc B _).mpr ⟨g0, hg0B, rfl⟩
    have hg1_nz : ∀ x : G.U, G.bmem W0 (G.unit x) → sEval G g1 (G.unit x) ≠ 0 := by
      intro x hx
      rcases (G.bmem_bsrc B _).mp hx with ⟨a, haB, heq⟩
      have hsx : x = G.src a := unit_inj G heq
      subst hsx
      have hinv_mem : G.bmem (G.binv B) (G.inv a) := (G.bmem_binv B _).mpr (by rw [inv_inv]; exact haB)
      have hev := (sEval_mul_ind_left G (G.binv B) f (G.unit (G.src a))).1 (G.inv a) hinv_mem
        (by rw [G.rng_inv, G.rng_unit])
      rw [hev]
      have harg : G.mul (G.inv (G.inv a)) (G.unit (G.src a))
          (by rw [G.src_inv, G.rng_inv, G.rng_unit]) = a := by
        rw [mul_congr_left G (inv_inv G a) _ _ (G.rng_unit (G.src a)).symm, G.mul_unit]
      rw [harg]
      exact hfnz a haB
    -- Step 3: Shrink `W0` iteratively over a list representation of `g1` so `1_W * g1 * 1_W` is supported in `G^(0)`
    have hshrink_list : ∀ L : List (Rat × G.Bisect), ∀ (W : G.Bisect) (x : G.U),
        IsUnitBisect G W → G.bmem W (G.unit x) →
        ∃ (W' : G.Bisect) (x' : G.U),
          IsUnitBisect G W' ∧ G.bmem W' (G.unit x') ∧ (∀ g, G.bmem W' g → G.bmem W g) ∧
          (∀ p ∈ L, ∀ g, G.bmem (G.bmul W' (G.bmul p.2 W')) g → G.bmem G.bunit g) := by
      intro L
      induction L with
      | nil => intro W x hW hx; exact ⟨W, x, hW, hx, fun _ h => h, fun _ h => by cases h⟩
      | cons p rest ih =>
        intro W x hW hx
        rcases shrink_bisect_to_unit G hEff W p.2 hW x hx with ⟨W1, x1, hW1, hx1, hsub1, hp1⟩
        rcases ih W1 x1 hW1 hx1 with ⟨W2, x2, hW2, hx2, hsub2, hrest2⟩
        refine ⟨W2, x2, hW2, hx2, fun g hg => hsub1 g (hsub2 g hg), fun q hq g hg => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · apply hp1 g
          rcases (G.bmem_bmul W2 (G.bmul q.2 W2) g).mp hg with ⟨u1, ab, h1, hu1, hab, heq1⟩
          rcases (G.bmem_bmul q.2 W2 ab).mp hab with ⟨c, u2, h2, hc, hu2, heq2⟩
          exact (G.bmem_bmul W1 (G.bmul q.2 W1) g).mpr
            ⟨u1, ab, h1, hsub2 u1 hu1, (G.bmem_bmul q.2 W1 ab).mpr ⟨c, u2, h2, hc, hsub2 u2 hu2, heq2⟩, heq1⟩
        · exact hrest2 q hqr g hg
    have hex_unit_elem : ∃ (V : G.Bisect) (xV : G.U),
        IsUnitBisect G V ∧ G.bmem V (G.unit xV) ∧ I (sInd G V) := by
      have hg1_supp : ∃ (W : G.Bisect) (xW : G.U),
          IsUnitBisect G W ∧ G.bmem W (G.unit xW) ∧ (∀ g, G.bmem W g → G.bmem W0 g) ∧
          (∀ g, sEval G (sMul G (sInd G W) (sMul G g1 (sInd G W))) g ≠ 0 → G.bmem G.bunit g) := by
        induction g1 using Quot.ind with
        | _ L =>
          rcases hshrink_list L W0 (G.src g0) hW0 hx0 with ⟨W, xW, hW, hxW, hsubW, hL⟩
          refine ⟨W, xW, hW, hxW, hsubW, fun g hnz => ?_⟩
          have hsupp_gen : ∀ M : List (Rat × G.Bisect),
              (∀ p ∈ M, ∀ g', G.bmem (G.bmul W (G.bmul p.2 W)) g' → G.bmem G.bunit g') →
              sEval G (sMul G (sInd G W) (sMul G (Quot.mk (SameEval G) M) (sInd G W))) g ≠ 0 →
              G.bmem G.bunit g := by
            intro M hM hMnz
            induction M with
            | nil =>
              rw [sMul_nil_left G, sZero, sMul_nil_right G, sEval_zero G] at hMnz
              exact absurd rfl hMnz
            | cons p rest ihM =>
              rw [sElem_cons G p rest,
                sMul_add_left G (sSmul G p.1 (sInd G p.2)) (Quot.mk (SameEval G) rest) (sInd G W),
                sMul_add_right G (sInd G W), sMul_smul_left G, sMul_smul_right G,
                sMul_ind_ind G, sMul_ind_ind G, sEval_add G, sEval_smul G, sEval_ind G] at hMnz
              open Classical in
              by_cases hp : G.bmem (G.bmul W (G.bmul p.2 W)) g
              · exact hM p (List.mem_cons_self ..) g hp
              · simp only [hp, ↓reduceIte, Rat.mul_zero, Rat.zero_add] at hMnz
                exact ihM (fun q hq => hM q (List.mem_cons_of_mem p hq)) hMnz
          exact hsupp_gen L hL hnz
      rcases hg1_supp with ⟨W, xW, hW, hxW, hsubW, hsupp⟩
      let h := sMul G (sInd G W) (sMul G g1 (sInd G W))
      have hhI : I h := hI.2.2.2.1 (sInd G W) _ (hI.2.2.2.2 g1 (sInd G W) hg1I)
      rcases exists_const_subbisect G h W (G.unit xW) hxW with ⟨V, c, ⟨gV, hgV⟩, hsubV, hvalV⟩
      have hV : IsUnitBisect G V := fun g hg => hW g (hsubV g hg)
      rcases (G.bmem_bunit gV).mp (hV gV hgV) with ⟨xV, rfl⟩
      have hc_ne : c ≠ 0 := by
        rw [← hvalV (G.unit xV) hgV]
        change sEval G (sMul G (sInd G W) (sMul G g1 (sInd G W))) (G.unit xV) ≠ 0
        rw [sEval_mul_unit_left G W hW, sEval_mul_unit_right G g1 W hW, G.rng_unit, G.src_unit]
        open Classical in
        have hxVW : G.bmem W (G.unit xV) := hsubV (G.unit xV) hgV
        simp only [hxVW, ↓reduceIte]
        exact hg1_nz xV (hsubW (G.unit xV) hxVW)
      have h1V_eq : sInd G V = sSmul G c⁻¹ (sMul G (sInd G V) h) := by
        apply sElem_ext G; intro g
        rw [sEval_smul, sEval_mul_unit_left G V hV, sEval_ind]
        open Classical in
        by_cases hgV' : G.bmem V g
        · rcases (G.bmem_bunit g).mp (hV g hgV') with ⟨y, rfl⟩
          rw [G.rng_unit]
          simp only [hgV', ↓reduceIte, hvalV (G.unit y) hgV']
          exact (Rat.inv_mul_cancel c hc_ne).symm
        · by_cases hrg : G.bmem V (G.unit (G.rng g))
          · simp only [hgV', hrg, ↓reduceIte]
            have hhg0 : sEval G h g = 0 := by
              by_cases hnz : sEval G h g = 0
              · exact hnz
              · exfalso
                rcases (G.bmem_bunit g).mp (hsupp g hnz) with ⟨y, rfl⟩
                rw [G.rng_unit] at hrg
                exact hgV' hrg
            rw [hhg0, Rat.mul_zero]
          · simp only [hgV', hrg, ↓reduceIte, Rat.mul_zero]
      refine ⟨V, xV, hV, hgV, ?_⟩
      rw [h1V_eq]
      exact hI.2.2.1 c⁻¹ _ (hI.2.2.2.1 (sInd G V) h hhI)
    -- Step 4: By minimality + compactness of `G^(0)`, `1_V ∈ I` generates `1 = sOne G ∈ I`
    rcases hex_unit_elem with ⟨V, xV, hV, hxV, h1VI⟩
    have hcov_pt : ∀ y : G.U, ∃ D : G.Bisect, G.bmem (G.brng D) (G.unit y) ∧
        ∀ g, G.bmem D g → G.bmem V (G.unit (G.src g)) := by
      intro y
      rcases hMin V hV ⟨xV, hxV⟩ y with ⟨a, hry, hsaV⟩
      rcases G.bisect_cover a with ⟨B1, hB1⟩
      refine ⟨G.bmul B1 V, ?_, ?_⟩
      · rw [G.bmem_brng]
        refine ⟨a, (G.bmem_bmul B1 V a).mpr ⟨a, G.unit (G.src a), (G.rng_unit _).symm, hB1, hsaV, G.mul_unit a _⟩,
          congrArg G.unit hry.symm⟩
      · intro g hg
        rcases (G.bmem_bmul B1 V g).mp hg with ⟨b, u, hbu, _, huV, heq⟩
        rcases (G.bmem_bunit u).mp (hV u huV) with ⟨z, rfl⟩
        have hsg : G.src g = z := by rw [← heq, G.src_mul, G.src_unit]
        rw [hsg]; exact huV
    -- Build a single covering function `F : U → Bisect` using choice on `hcov_pt`
    open Classical in
    let Dfun : G.U → G.Bisect := fun y => Classical.choose (hcov_pt y)
    have hDfun : ∀ y : G.U, G.bmem (G.brng (Dfun y)) (G.unit y) ∧
        ∀ g, G.bmem (Dfun y) g → G.bmem V (G.unit (G.src g)) :=
      fun y => Classical.choose_spec (hcov_pt y)
    rcases G.unit_compact (fun y => G.brng (Dfun y)) (fun y => ⟨isUnitBisect_brng G (Dfun y), (hDfun y).1⟩) with
      ⟨ys, hys_cov⟩
    -- For any unit bisection `U ⊆ brng (Dfun y)`, `1_U ∈ I`
    have hsub_in_I : ∀ (y : G.U) (U : G.Bisect), IsUnitBisect G U →
        (∀ g, G.bmem U g → G.bmem (G.brng (Dfun y)) g) → I (sInd G U) := by
      intro y U hU' hUsub
      let UD := G.bmul U (Dfun y)
      have h1U_eq : sInd G U = sMul G (sInd G UD) (sMul G (sInd G V) (sInd G (G.binv UD))) := by
        rw [sMul_ind_ind, sMul_ind_ind]
        apply sElem_ext G; intro g
        rw [sEval_ind, sEval_ind]
        have hiff : G.bmem U g ↔ G.bmem (G.bmul UD (G.bmul V (G.binv UD))) g := by
          constructor
          · intro hgU
            rcases (G.bmem_bunit g).mp (hU' g hgU) with ⟨z, rfl⟩
            rcases (G.bmem_brng (Dfun y) (G.unit z)).mp (hUsub (G.unit z) hgU) with ⟨a, haD, hza⟩
            have hrz : G.rng a = z := (unit_inj G hza).symm
            have haUD : G.bmem UD a := (G.bmem_bmul U (Dfun y) a).mpr
              ⟨G.unit z, a, by rw [G.src_unit, hrz], hgU, haD,
                by rw [mul_congr_left G (congrArg G.unit hrz.symm) a _ (G.src_unit (G.rng a)), G.unit_mul]⟩
            have haV : G.bmem V (G.unit (G.src a)) := (hDfun y).2 a haD
            have hinvUD : G.bmem (G.binv UD) (G.inv a) := (G.bmem_binv UD _).mpr (by rw [inv_inv]; exact haUD)
            rw [G.bmem_bmul]
            refine ⟨a, G.inv a, (G.rng_inv a).symm, haUD, ?_, by rw [G.mul_inv, hrz]⟩
            rw [G.bmem_bmul]
            refine ⟨G.unit (G.src a), G.inv a, by rw [G.src_unit, G.rng_inv], haV, hinvUD,
              by rw [mul_congr_left G (congrArg G.unit (G.rng_inv a).symm) (G.inv a) _ (G.src_unit (G.rng (G.inv a))),
                G.unit_mul]⟩
          · intro hg
            rcases (G.bmem_bmul UD (G.bmul V (G.binv UD)) g).mp hg with ⟨a, vb, h1, haUD, hvb, heq1⟩
            rcases (G.bmem_bmul V (G.binv UD) vb).mp hvb with ⟨v, b, h2, hvV, hbUD, heq2⟩
            rcases (G.bmem_bunit v).mp (hV v hvV) with ⟨w, rfl⟩
            rw [unit_mul_eq_self G w b h2] at heq2; subst heq2
            have hbUD' : G.bmem UD (G.inv b) := (G.bmem_binv UD b).mp hbUD
            have hseq : G.src a = G.src (G.inv b) := by rw [G.src_inv]; exact h1
            have hab : a = G.inv b := G.bisect_src_inj UD a (G.inv b) haUD hbUD' hseq
            have hba : b = G.inv a := by rw [hab, inv_inv]
            subst hba
            have hg_eq : g = G.unit (G.rng a) := by rw [← heq1, G.mul_inv]
            rw [hg_eq]
            rcases (G.bmem_bmul U (Dfun y) a).mp haUD with ⟨u, d, hud, huU, _, heqa⟩
            rcases (G.bmem_bunit u).mp (hU' u huU) with ⟨z, rfl⟩
            have hrz : G.rng a = z := by rw [← heqa, G.rng_mul, G.rng_unit]
            rw [hrz]; exact huU
        by_cases h1 : G.bmem U g
        · have h2 := hiff.mp h1; simp [h1, h2]
        · have h2 : ¬ G.bmem (G.bmul UD (G.bmul V (G.binv UD))) g := fun h => h1 (hiff.mpr h)
          simp [h1, h2]
      rw [h1U_eq]
      exact hI.2.2.2.1 (sInd G UD) _ (hI.2.2.2.2 (sInd G V) (sInd G (G.binv UD)) h1VI)
    -- Disjointify the finite cover `ys` to show `sOne G ∈ I`
    have hdisj_cover : ∀ (zs : List G.U) (R : G.Bisect) (hR : IsUnitBisect G R),
        (∀ u : G.U, G.bmem R (G.unit u) → ∃ y ∈ zs, G.bmem (G.brng (Dfun y)) (G.unit u)) →
        I (sInd G R) := by
      intro zs
      induction zs with
      | nil =>
        intro R hR hcov
        have hR0 : sInd G R = sZero G := by
          apply sElem_ext G; intro g
          rw [sEval_ind, sEval_zero]
          by_cases hg : G.bmem R g
          · rcases (G.bmem_bunit g).mp (hR g hg) with ⟨u, rfl⟩
            rcases hcov u hg with ⟨_, hmem, _⟩; cases hmem
          · simp [hg]
        rw [hR0]; exact hI.1
      | cons y rest ih =>
        intro R hR hcov
        let R1 := G.bmul R (G.brng (Dfun y))
        have hR1 : IsUnitBisect G R1 := isUnitBisect_bmul G R (G.brng (Dfun y)) hR (isUnitBisect_brng G (Dfun y))
        let R2 := G.bmul R (G.bcompl_unit (G.brng (Dfun y)) (isUnitBisect_brng G (Dfun y)))
        have hR2 : IsUnitBisect G R2 := isUnitBisect_bmul G R _ hR (isUnitBisect_bcompl G _ (isUnitBisect_brng G (Dfun y)))
        have hsplit : sInd G R = sAdd G (sInd G R1) (sInd G R2) := by
          apply sElem_ext G; intro g
          rw [sEval_add, sEval_ind, sEval_ind, sEval_ind]
          rw [bmem_bmul_unit_unit G R _ hR (isUnitBisect_brng G (Dfun y)),
            bmem_bmul_unit_unit G R _ hR (isUnitBisect_bcompl G _ (isUnitBisect_brng G (Dfun y))),
            G.bmem_bcompl_unit _ (isUnitBisect_brng G (Dfun y))]
          by_cases hgR : G.bmem R g
          · have hgU := hR g hgR
            by_cases hgD : G.bmem (G.brng (Dfun y)) g
            · simp [hgR, hgD, Rat.add_zero]
            · simp [hgR, hgD, hgU, Rat.zero_add]
          · simp [hgR, Rat.add_zero]
        rw [hsplit]
        refine hI.2.1 _ _ (hsub_in_I y R1 hR1 (fun g hg =>
          ((bmem_bmul_unit_unit G R _ hR (isUnitBisect_brng G (Dfun y)) g).mp hg).2)) ?_
        apply ih R2 hR2
        intro u hu
        rcases (bmem_bmul_unit_unit G R _ hR (isUnitBisect_bcompl G _ (isUnitBisect_brng G (Dfun y))) _).mp hu with
          ⟨huR, huC⟩
        have hnuD := ((G.bmem_bcompl_unit _ _ _).mp huC).2
        rcases hcov u huR with ⟨y', hy', hy'u⟩
        rcases List.mem_cons.mp hy' with rfl | hy'r
        · exact absurd hy'u hnuD
        · exact ⟨y', hy'r, hy'u⟩
    have hOneI : I (sOne G) :=
      hdisj_cover ys G.bunit (fun _ h => h) (fun u _ => hys_cov u)
    intro h
    rw [← sMul_one_right G h]
    exact hI.2.2.2.1 h (sOne G) hOneI

/-- Part (2): Exact CEPSS simplicity characterization for any ample étale groupoid with nonempty
compact Hausdorff unit space. -/
private theorem cepss_simplicity_iff (G : AmpleGroupoid) (hU : ∃ _ : G.U, True) :
    IsSimpleSteinberg G ↔ IsMinimal G ∧ IsEffective G ∧ (∀ f, IsSingular G f → f = sZero G) := by
  constructor
  · intro hS
    refine ⟨simple_implies_minimal G hS, simple_implies_effective G hS, fun f hf => ?_⟩
    open Classical in
    by_cases hf0 : f = sZero G
    · exact hf0
    · exfalso
      exact not_isSingular_one G hU (hS.2 (IsSingular G) (isSingular_ideal G) ⟨f, hf, hf0⟩ (sOne G))
  · rintro ⟨hMin, hEff, hNoSing⟩
    exact minimal_effective_noSingular_implies_simple G hU hMin hEff hNoSing

/-! ## Section 4: Part 3 — Non-Hausdorff Minimal Topologically Principal Counterexample `nhGroupoid` -/

private abbrev Cantor : Type := Nat → Bool

private def zeroSeq : Cantor := fun _ => false

/-- Binary value of the first `k` bits of `x : Cantor` (little-endian). -/
private def bitVal : Nat → Cantor → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * bitVal k (fun i => x (i + 1))

private theorem bitVal_lt (k : Nat) (x : Cantor) : bitVal k x < 2 ^ k := by
  induction k generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [bitVal, Nat.pow_succ]
    have h1 := ih (fun i => x (i + 1))
    cases hx : x 0 <;> simp <;> omega

private theorem bitVal_eq_of_agree {k : Nat} {x y : Cantor} (h : ∀ i < k, x i = y i) :
    bitVal k x = bitVal k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [bitVal]
    rw [h 0 (Nat.zero_lt_succ k), ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

private theorem agree_of_bitVal_eq {k : Nat} {x y : Cantor} (h : bitVal k x = bitVal k y) :
    ∀ i < k, x i = y i := by
  induction k generalizing x y with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [bitVal] at h
    have h0 : x 0 = y 0 := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy] at h ⊢ <;> omega
    have hrest : bitVal k (fun i => x (i + 1)) = bitVal k (fun i => y (i + 1)) := by
      rw [h0] at h; cases y 0 <;> simp at h <;> omega
    intro i hi
    cases i with
    | zero => exact h0
    | succ j => exact ih hrest j (Nat.lt_of_succ_lt_succ hi)

private theorem bitVal_mod (d1 d2 : Nat) (hle : d1 ≤ d2) (x : Cantor) :
    bitVal d1 x = bitVal d2 x % 2 ^ d1 := by
  induction d1 generalizing d2 x with
  | zero => simp [bitVal, Nat.mod_one]
  | succ d1 ih =>
    cases d2 with
    | zero => omega
    | succ d2 =>
      simp only [bitVal, Nat.pow_succ]
      have hrec := ih d2 (by omega) (fun i => x (i + 1))
      have hlt := bitVal_lt d1 (fun i => x (i + 1))
      have hdiv : (2 * bitVal d2 (fun i => x (i + 1))) % (2 ^ d1 * 2) =
          2 * (bitVal d2 (fun i => x (i + 1)) % 2 ^ d1) := by
        rw [Nat.mul_comm (2 ^ d1) 2, Nat.mul_mod_mul_left]
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [hdiv, hrec]
      · simp only [↓reduceIte]
        have hmod : (1 + 2 * bitVal d2 (fun i => x (i + 1))) % (2 ^ d1 * 2) =
            1 + 2 * (bitVal d2 (fun i => x (i + 1)) % 2 ^ d1) := by
          have hq := Nat.div_add_mod (bitVal d2 (fun i => x (i + 1))) (2 ^ d1)
          have hsp : 1 + 2 * bitVal d2 (fun i => x (i + 1)) =
              (1 + 2 * (bitVal d2 (fun i => x (i + 1)) % 2 ^ d1)) +
              (2 ^ d1 * 2) * (bitVal d2 (fun i => x (i + 1)) / 2 ^ d1) := by
            have h2 := congrArg (2 * ·) hq
            rw [Nat.mul_add] at h2
            rw [Nat.mul_comm (2 ^ d1) 2, Nat.mul_assoc]
            omega
          rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hrec]

/-- Binary odometer successor: add 1 with carry from index 0. -/
private def odomSuccAux : Cantor → Nat → Bool
  | x, 0 => !x 0
  | x, i + 1 => if x 0 then odomSuccAux (fun j => x (j + 1)) i else x (i + 1)

private def odomSucc (x : Cantor) : Cantor := odomSuccAux x

/-- Binary odometer predecessor: subtract 1 with borrow from index 0. -/
private def odomPredAux : Cantor → Nat → Bool
  | x, 0 => !x 0
  | x, i + 1 => if x 0 then x (i + 1) else odomPredAux (fun j => x (j + 1)) i

private def odomPred (x : Cantor) : Cantor := odomPredAux x

private theorem odomPred_odomSucc (x : Cantor) : odomPred (odomSucc x) = x := by
  funext i
  induction i generalizing x with
  | zero =>
    change (!(!x 0)) = x 0
    cases x 0 <;> rfl
  | succ i ih =>
    change (if !x 0 then odomSuccAux x (i + 1) else odomPredAux (fun j => odomSuccAux x (j + 1)) i) = x (i + 1)
    cases hx : x 0
    · simp [odomSuccAux, hx]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hshift : (fun j => odomSuccAux x (j + 1)) = odomSucc (fun j => x (j + 1)) := by
        funext j; simp [odomSucc, odomSuccAux, hx]
      rw [hshift]
      exact ih (fun j => x (j + 1))

private theorem odomSucc_odomPred (x : Cantor) : odomSucc (odomPred x) = x := by
  funext i
  induction i generalizing x with
  | zero =>
    change (!(!x 0)) = x 0
    cases x 0 <;> rfl
  | succ i ih =>
    change (if !x 0 then odomSuccAux (fun j => odomPredAux x (j + 1)) i else odomPredAux x (i + 1)) = x (i + 1)
    cases hx : x 0
    · simp only [Bool.not_false, ↓reduceIte]
      have hshift : (fun j => odomPredAux x (j + 1)) = odomPred (fun j => x (j + 1)) := by
        funext j; simp [odomPred, odomPredAux, hx]
      rw [hshift]
      exact ih (fun j => x (j + 1))
    · simp [odomPredAux, hx]

private theorem bitVal_odomSucc (k : Nat) (x : Cantor) :
    bitVal k (odomSucc x) = (bitVal k x + 1) % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bitVal]
  | succ k ih =>
    simp only [bitVal, Nat.pow_succ]
    have hlt := bitVal_lt k (fun i => x (i + 1))
    cases hx : x 0
    · have h0 : odomSucc x 0 = true := by simp [odomSucc, odomSuccAux, hx]
      have hsh : (fun i => odomSucc x (i + 1)) = (fun i => x (i + 1)) := by
        funext i; simp [odomSucc, odomSuccAux, hx]
      rw [h0, hsh]
      simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have h0 : odomSucc x 0 = false := by simp [odomSucc, odomSuccAux, hx]
      have hsh : (fun i => odomSucc x (i + 1)) = odomSucc (fun i => x (i + 1)) := by
        funext i; simp [odomSucc, odomSuccAux, hx]
      rw [h0, hsh, ih (fun i => x (i + 1))]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsp : 1 + 2 * bitVal k (fun i => x (i + 1)) + 1 =
          2 * (bitVal k (fun i => x (i + 1)) + 1) := by omega
      rw [hsp, Nat.mul_comm (2 ^ k) 2, Nat.mul_mod_mul_left]

private def odomPowNat : Nat → Cantor → Cantor
  | 0, x => x
  | n + 1, x => odomSucc (odomPowNat n x)

private def odomNegPowNat : Nat → Cantor → Cantor
  | 0, x => x
  | n + 1, x => odomPred (odomNegPowNat n x)

private def odomPow (m : Int) (x : Cantor) : Cantor :=
  match m with
  | Int.ofNat n => odomPowNat n x
  | Int.negSucc n => odomNegPowNat (n + 1) x

private theorem odomPow_zero (x : Cantor) : odomPow 0 x = x := rfl

private theorem odomSucc_odomPow (m : Int) (x : Cantor) :
    odomSucc (odomPow m x) = odomPow (m + 1) x := by
  cases m with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact odomSucc_odomPred x
    | succ n =>
      change odomSucc (odomPred (odomNegPowNat (n + 1) x)) = odomNegPowNat (n + 1) x
      exact odomSucc_odomPred _

private theorem odomPred_odomPow (m : Int) (x : Cantor) :
    odomPred (odomPow m x) = odomPow (m - 1) x := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      rw [hsub]
      exact odomPred_odomSucc (odomPowNat n x)
  | negSucc n => rfl

private theorem odomPow_add (m1 m2 : Int) (x : Cantor) :
    odomPow m1 (odomPow m2 x) = odomPow (m1 + m2) x := by
  cases m1 with
  | ofNat n =>
    induction n with
    | zero => simp [odomPow, odomPowNat]
    | succ n ih =>
      rw [Int.ofNat_eq_natCast] at ih
      change odomSucc (odomPow (n : Int) (odomPow m2 x)) = odomPow (((n + 1 : Nat) : Int) + m2) x
      rw [ih, odomSucc_odomPow]
      congr 1; omega
  | negSucc n =>
    induction n with
    | zero =>
      change odomPred (odomPow m2 x) = odomPow (-1 + m2) x
      rw [odomPred_odomPow]; congr 1; omega
    | succ n ih =>
      change odomPred (odomPow (Int.negSucc n) (odomPow m2 x)) = odomPow (Int.negSucc (n + 1) + m2) x
      rw [ih, odomPred_odomPow]
      congr 1; omega

private theorem bitVal_odomPow (k : Nat) (m : Int) (x : Cantor) :
    ((bitVal k (odomPow m x) : Int)) = ((bitVal k x : Int) + m) % ((2 ^ k : Nat) : Int) := by
  have hstep_succ : ∀ y : Cantor, ((bitVal k (odomSucc y) : Int)) =
      ((bitVal k y : Int) + 1) % ((2 ^ k : Nat) : Int) := by
    intro y; rw [bitVal_odomSucc]; exact Int.natCast_emod (bitVal k y + 1) (2 ^ k)
  have hstep_pred : ∀ y : Cantor, ((bitVal k (odomPred y) : Int)) =
      ((bitVal k y : Int) - 1) % ((2 ^ k : Nat) : Int) := by
    intro y
    have h1 := hstep_succ (odomPred y)
    rw [odomSucc_odomPred] at h1
    have hlt : (bitVal k (odomPred y) : Int) < ((2 ^ k : Nat) : Int) :=
      Int.ofNat_lt.mpr (bitVal_lt k (odomPred y))
    have hnn : (0 : Int) ≤ (bitVal k (odomPred y) : Int) := Int.natCast_nonneg _
    have hmod : ((bitVal k (odomPred y) : Int) + 1 - 1) % ((2 ^ k : Nat) : Int) =
        (bitVal k (odomPred y) : Int) := by
      have hsimp : (bitVal k (odomPred y) : Int) + 1 - 1 = (bitVal k (odomPred y) : Int) := by omega
      rw [hsimp, Int.emod_eq_of_lt hnn hlt]
    rw [← hmod]
    rw [Int.sub_emod ((bitVal k (odomPred y) : Int) + 1), Int.sub_emod (bitVal k y : Int), h1, Int.emod_emod]
  cases m with
  | ofNat n =>
    induction n with
    | zero =>
      simp only [odomPow, odomPowNat, Int.ofNat_eq_natCast, Int.natCast_zero, Int.add_zero]
      exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (bitVal_lt k x))).symm
    | succ n ih =>
      rw [Int.ofNat_eq_natCast] at ih
      change (bitVal k (odomSucc (odomPow (n : Int) x)) : Int) = ((bitVal k x : Int) + ((n + 1 : Nat) : Int)) % ((2 ^ k : Nat) : Int)
      rw [hstep_succ, ih]
      have h1 : ((bitVal k x : Int) + (n : Int) + 1) = (bitVal k x : Int) + ((n + 1 : Nat) : Int) := by omega
      rw [← h1, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  | negSucc n =>
    induction n with
    | zero =>
      change (bitVal k (odomPred x) : Int) = _
      rw [hstep_pred]; congr 1
    | succ n ih =>
      change (bitVal k (odomPred (odomPow (Int.negSucc n) x)) : Int) = _
      rw [hstep_pred, ih]
      have h1 : ((bitVal k x : Int) + Int.negSucc n - 1) = (bitVal k x : Int) + Int.negSucc (n + 1) := by omega
      rw [← h1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private theorem odomPow_free (m : Int) (x : Cantor) (h : odomPow m x = x) : m = 0 := by
  by_cases hm : m = 0
  · exact hm
  · exfalso
    let k := m.natAbs + 1
    have hlt_pow : m.natAbs < 2 ^ k := by
      have h1 : ∀ n : Nat, n < 2 ^ n := by
        intro n; induction n with
        | zero => decide
        | succ n ihn => simp [Nat.pow_succ]; omega
      have h2 := h1 k; omega
    have hbv := bitVal_odomPow k m x
    rw [h] at hbv
    have hbx_lt : (bitVal k x : Int) < ((2 ^ k : Nat) : Int) := Int.ofNat_lt.mpr (bitVal_lt k x)
    have hbx_nn : (0 : Int) ≤ (bitVal k x : Int) := Int.natCast_nonneg _
    have hmod_zero : m % ((2 ^ k : Nat) : Int) = 0 := by
      have h1 : (((bitVal k x : Int) + m) - (bitVal k x : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
        rw [Int.sub_emod, ← hbv, Int.emod_eq_of_lt hbx_nn hbx_lt, Int.sub_self, Int.zero_emod]
      have h2 : (bitVal k x : Int) + m - (bitVal k x : Int) = m := by omega
      rw [h2] at h1; exact h1
    have hm_pos_or_neg : (0 < m ∧ m < ((2 ^ k : Nat) : Int)) ∨
        (-((2 ^ k : Nat) : Int) < m ∧ m < 0) := by omega
    rcases hm_pos_or_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Int.emod_eq_of_lt (by omega) h2] at hmod_zero; omega
    · have h3 : (m + ((2 ^ k : Nat) : Int)) % ((2 ^ k : Nat) : Int) = 0 := by
        rw [Int.add_emod_right, hmod_zero]
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at h3; omega

/-- Every point in the orbit of `zeroSeq` is eventually constant. -/
private theorem odomPow_zeroSeq_evConst (k : Int) :
    ∃ (N : Nat) (b : Bool), ∀ i ≥ N, odomPow k zeroSeq i = b := by
  have hsucc : ∀ (y : Cantor) (N : Nat) (b : Bool),
      (∀ i ≥ N, y i = b) → ∃ (N' : Nat) (b' : Bool), ∀ i ≥ N', odomSucc y i = b' := by
    intro y N
    induction N generalizing y with
    | zero =>
      intro b hb
      cases b
      · refine ⟨1, false, fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j =>
          have h0 : y 0 = false := hb 0 (Nat.zero_le _)
          simp [odomSucc, odomSuccAux, h0, hb (j + 1) (Nat.zero_le _)]
      · refine ⟨0, false, fun i _ => ?_⟩
        have hall : ∀ n : Nat, ∀ z : Cantor, (∀ j, z j = true) → odomSucc z n = false := by
          intro n; induction n with
          | zero => intro z hz; simp [odomSucc, odomSuccAux, hz 0]
          | succ n ihn =>
            intro z hz
            simp only [odomSucc, odomSuccAux, hz 0, ↓reduceIte]
            exact ihn (fun j => z (j + 1)) (fun j => hz (j + 1))
        exact hall i y (fun j => hb j (Nat.zero_le _))
    | succ N ih =>
      intro b hb
      cases hy0 : y 0
      · refine ⟨N + 1, b, fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j => simp [odomSucc, odomSuccAux, hy0, hb (j + 1) hi]
      · rcases ih (fun j => y (j + 1)) b (fun j hj => hb (j + 1) (Nat.succ_le_succ hj)) with ⟨N', b', hN'⟩
        refine ⟨N' + 1, b', fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j =>
          simp only [odomSucc, odomSuccAux, hy0, ↓reduceIte]
          exact hN' j (Nat.le_of_succ_le_succ hi)
  have hpred : ∀ (y : Cantor) (N : Nat) (b : Bool),
      (∀ i ≥ N, y i = b) → ∃ (N' : Nat) (b' : Bool), ∀ i ≥ N', odomPred y i = b' := by
    intro y N
    induction N generalizing y with
    | zero =>
      intro b hb
      cases b
      · refine ⟨0, true, fun i _ => ?_⟩
        have hall : ∀ n : Nat, ∀ z : Cantor, (∀ j, z j = false) → odomPred z n = true := by
          intro n; induction n with
          | zero => intro z hz; simp [odomPred, odomPredAux, hz 0]
          | succ n ihn =>
            intro z hz
            simp only [odomPred, odomPredAux, hz 0, Bool.false_eq_true, ↓reduceIte]
            exact ihn (fun j => z (j + 1)) (fun j => hz (j + 1))
        exact hall i y (fun j => hb j (Nat.zero_le _))
      · refine ⟨1, true, fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j =>
          have h0 : y 0 = true := hb 0 (Nat.zero_le _)
          simp [odomPred, odomPredAux, h0, hb (j + 1) (Nat.zero_le _)]
    | succ N ih =>
      intro b hb
      cases hy0 : y 0
      · rcases ih (fun j => y (j + 1)) b (fun j hj => hb (j + 1) (Nat.succ_le_succ hj)) with ⟨N', b', hN'⟩
        refine ⟨N' + 1, b', fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j =>
          simp only [odomPred, odomPredAux, hy0, Bool.false_eq_true, ↓reduceIte]
          exact hN' j (Nat.le_of_succ_le_succ hi)
      · refine ⟨N + 1, b, fun i hi => ?_⟩
        cases i with
        | zero => omega
        | succ j => simp [odomPred, odomPredAux, hy0, hb (j + 1) hi]
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact ⟨0, false, fun _ _ => rfl⟩
    | succ n ih =>
      rcases ih with ⟨N, b, hNb⟩
      exact hsucc _ N b hNb
  | negSucc n =>
    induction n with
    | zero => exact hpred zeroSeq 0 false (fun _ _ => rfl)
    | succ n ih =>
      rcases ih with ⟨N, b, hNb⟩
      exact hpred _ N b hNb

/-- Alternating extension of `x` past depth `d`: never eventually constant, hence outside the orbit of `zeroSeq`. -/
private def altExt (d : Nat) (x : Cantor) : Cantor :=
  fun i => if i < d then x i else decide (i % 2 = 0)

private theorem altExt_not_in_orbit (d : Nat) (x : Cantor) (k : Int) :
    altExt d x ≠ odomPow k zeroSeq := by
  intro heq
  rcases odomPow_zeroSeq_evConst k with ⟨N, b, hNb⟩
  let j := max d N
  have h1 : altExt d x (2 * j) = b := by rw [heq]; exact hNb (2 * j) (by omega)
  have h2 : altExt d x (2 * j + 1) = b := by rw [heq]; exact hNb (2 * j + 1) (by omega)
  have hlt1 : ¬ (2 * j < d) := by omega
  have hlt2 : ¬ (2 * j + 1 < d) := by omega
  simp only [altExt, hlt1, hlt2, ↓reduceIte] at h1 h2
  have hm1 : (2 * j) % 2 = 0 := by omega
  have hm2 : (2 * j + 1) % 2 ≠ 0 := by omega
  rw [decide_eq_true hm1] at h1
  rw [decide_eq_false hm2] at h2
  rw [← h1] at h2; cases h2

private theorem altExt_agree (d : Nat) (x : Cantor) : ∀ i < d, altExt d x i = x i := by
  intro i hi; simp [altExt, hi]

/-- Clopen subsets of the Cantor set, represented by a depth `d` and a Boolean mask on `bitVal d x`. -/
private structure ClopenC where
  depth : Nat
  mask : Nat → Bool

private def ClopenC.eval (W : ClopenC) (x : Cantor) : Bool :=
  W.mask (bitVal W.depth x)

private def ClopenC.empty : ClopenC := ⟨0, fun _ => false⟩
private def ClopenC.full : ClopenC := ⟨0, fun _ => true⟩
private def ClopenC.compl (W : ClopenC) : ClopenC := ⟨W.depth, fun n => !(W.mask n)⟩

private def ClopenC.inter (W1 W2 : ClopenC) : ClopenC :=
  ⟨max W1.depth W2.depth, fun n => W1.mask (n % 2 ^ W1.depth) && W2.mask (n % 2 ^ W2.depth)⟩

private theorem ClopenC.eval_inter (W1 W2 : ClopenC) (x : Cantor) :
    (W1.inter W2).eval x = (W1.eval x && W2.eval x) := by
  simp only [ClopenC.eval, ClopenC.inter]
  rw [← bitVal_mod W1.depth (max W1.depth W2.depth) (Nat.le_max_left _ _) x,
    ← bitVal_mod W2.depth (max W1.depth W2.depth) (Nat.le_max_right _ _) x]

private def ClopenC.shift (m : Int) (W : ClopenC) : ClopenC :=
  ⟨W.depth, fun n => W.mask (Int.toNat (((n : Int) - m) % ((2 ^ W.depth : Nat) : Int)))⟩

private theorem ClopenC.eval_shift (m : Int) (W : ClopenC) (x : Cantor) :
    (W.shift m).eval x = W.eval (odomPow (-m) x) := by
  simp only [ClopenC.eval, ClopenC.shift]
  congr 1
  have h1 := bitVal_odomPow W.depth (-m) x
  have h2 : (bitVal W.depth x : Int) + -m = (bitVal W.depth x : Int) - m := by omega
  rw [h2] at h1
  rw [← h1]
  exact Int.toNat_natCast _

private def ClopenC.cyl (k : Nat) (x : Cantor) : ClopenC :=
  ⟨k, fun n => decide (n = bitVal k x)⟩

/-- Compactness of `Cantor` via König's lemma on the binary tree. -/
private theorem cantor_compact (F : Cantor → ClopenC) (hcov : ∀ x : Cantor, (F x).eval x = true) :
    ∃ xs : List Cantor, ∀ y : Cantor, ∃ x ∈ xs, (F x).eval y = true := by
  -- A prefix of length `n` is represented as `List Bool` of length `n`
  let Extends : List Bool → Cantor → Prop := fun p y =>
    ∀ i (hi : i < p.length), y i = p[i]
  let FinCov : List Bool → Prop := fun p =>
    ∃ xs : List Cantor, ∀ y : Cantor, Extends p y → ∃ x ∈ xs, (F x).eval y = true
  open Classical in
  by_cases hroot : FinCov []
  · rcases hroot with ⟨xs, hxs⟩
    exact ⟨xs, fun y => hxs y (fun _ hi => by cases hi)⟩
  · exfalso
    -- Construct an infinite branch `b : Nat → List Bool` of uncovered prefixes
    have hsplit : ∀ p : List Bool, ¬ FinCov p →
        ¬ FinCov (p ++ [false]) ∨ ¬ FinCov (p ++ [true]) := by
      intro p hnp
      by_cases hf : FinCov (p ++ [false])
      · by_cases ht : FinCov (p ++ [true])
        · exfalso; apply hnp
          rcases hf with ⟨xsf, hxsf⟩
          rcases ht with ⟨xst, hxst⟩
          refine ⟨xsf ++ xst, fun y hy => ?_⟩
          cases hy_len : y p.length
          · rcases hxsf y (fun i hi => by
              rw [List.length_append] at hi
              by_cases hilt : i < p.length
              · rw [List.getElem_append_left hilt]; exact hy i hilt
              · have hieq : i = p.length := by simp at hi; omega
                subst hieq; simp [hy_len]) with ⟨x, hx, hev⟩
            exact ⟨x, List.mem_append_left _ hx, hev⟩
          · rcases hxst y (fun i hi => by
              rw [List.length_append] at hi
              by_cases hilt : i < p.length
              · rw [List.getElem_append_left hilt]; exact hy i hilt
              · have hieq : i = p.length := by simp at hi; omega
                subst hieq; simp [hy_len]) with ⟨x, hx, hev⟩
            exact ⟨x, List.mem_append_right _ hx, hev⟩
        · exact Or.inr ht
      · exact Or.inl hf
    let branch : Nat → List Bool := fun n =>
      Nat.rec [] (fun _ p => if ¬ FinCov (p ++ [false]) then p ++ [false] else p ++ [true]) n
    have hbr_succ : ∀ n, branch (n + 1) =
        if ¬ FinCov (branch n ++ [false]) then branch n ++ [false] else branch n ++ [true] := fun _ => rfl
    have hbr_len : ∀ n, (branch n).length = n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [hbr_succ]
        split <;> simp [ih]
    have hbr_uncov : ∀ n, ¬ FinCov (branch n) := by
      intro n; induction n with
      | zero => exact hroot
      | succ n ih =>
        rw [hbr_succ]
        split
        · rename_i hf; exact hf
        · rename_i hf
          rcases hsplit (branch n) ih with h1 | h2
          · exact absurd h1 hf
          · exact h2
    have hbr_step : ∀ n (i : Nat) (hi : i < n),
        (branch (n + 1))[i]'(by rw [hbr_len (n + 1)]; omega) = (branch n)[i]'(by rw [hbr_len n]; exact hi) := by
      intro n i hi
      have hilt : i < (branch n).length := by rw [hbr_len n]; exact hi
      have hsucc := hbr_succ n
      by_cases hf : ¬ FinCov (branch n ++ [false])
      · have heq : branch (n + 1) = branch n ++ [false] := by rw [hsucc]; exact if_pos hf
        simp only [heq]; exact List.getElem_append_left hilt
      · have heq : branch (n + 1) = branch n ++ [true] := by rw [hsucc]; exact if_neg hf
        simp only [heq]; exact List.getElem_append_left hilt
    let z : Cantor := fun i => (branch (i + 1))[i]'(by rw [hbr_len (i + 1)]; omega)
    have hz_ext : ∀ n, Extends (branch n) z := by
      intro n
      induction n with
      | zero => intro i hi; rw [hbr_len 0] at hi; omega
      | succ n ih =>
        intro i hi
        have hi' : i < n + 1 := by rw [hbr_len (n + 1)] at hi; exact hi
        by_cases hilt : i < n
        · rw [hbr_step n i hilt]
          exact ih i (by rw [hbr_len n]; exact hilt)
        · have hieq : i = n := by omega
          subst hieq; rfl
    let d := (F z).depth
    apply hbr_uncov d
    refine ⟨[z], fun y hy => ⟨z, List.mem_cons_self .., ?_⟩⟩
    have hag : ∀ i < d, y i = z i := fun i hi => by
      have hi' : i < (branch d).length := by rw [hbr_len]; exact hi
      rw [hy i hi', hz_ext d i hi']
    simp only [ClopenC.eval]
    rw [bitVal_eq_of_agree hag]
    exact hcov z

/-- Arrows of `nhGroupoid = ℤ ⋉ H`: triples `(m, x, a)` where `a = true` only along the orbit of `zeroSeq`. -/
private structure NHArrow where
  shift : Int
  pt : Cantor
  flag : Bool
  flag_valid : flag = true → ∃ k : Int, pt = odomPow k zeroSeq

private theorem NHArrow.ext {a b : NHArrow} (h1 : a.shift = b.shift) (h2 : a.pt = b.pt)
    (h3 : a.flag = b.flag) : a = b := by
  cases a; cases b; simp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

/-- Compact open bisections of `nhGroupoid`: `(m, W, E)` with shift `m`, clopen domain `W`,
and finite list `E` of exceptional orbit indices where `flag = true`. -/
private structure NHBisect where
  shift : Int
  dom : ClopenC
  exc : List Int

private def nhBmem (B : NHBisect) (g : NHArrow) : Prop :=
  g.shift = B.shift ∧ B.dom.eval g.pt = true ∧
    (g.flag = true ↔ ∃ k ∈ B.exc, g.pt = odomPow k zeroSeq)

private def listSymDiff (A B : List Int) : List Int :=
  (A.filter (fun k => !(B.contains k))) ++ (B.filter (fun k => !(A.contains k)))

private theorem list_contains_false_iff (L : List Int) (k : Int) :
    L.contains k = false ↔ k ∉ L := by
  induction L with
  | nil => exact Iff.intro (fun _ h => by cases h) (fun _ => rfl)
  | cons a as ih =>
    change (match k == a with | true => true | false => as.contains k) = false ↔ k ∉ a :: as
    rw [List.mem_cons, not_or]
    by_cases h : k = a
    · subst h
      have hbeq : (k == k) = true := beq_self_eq_true k
      rw [hbeq]
      exact Iff.intro (fun hc => by cases hc) (fun ⟨hne, _⟩ => absurd rfl hne)
    · have hb : (k == a) = false := by
        cases h' : (k == a)
        · rfl
        · exact absurd (beq_iff_eq.mp h') h
      rw [hb]
      exact Iff.intro (fun he => ⟨h, ih.mp he⟩) (fun ⟨_, hna⟩ => ih.mpr hna)

private theorem mem_listSymDiff (A B : List Int) (k : Int) :
    k ∈ listSymDiff A B ↔ ((k ∈ A ∧ k ∉ B) ∨ (k ∈ B ∧ k ∉ A)) := by
  simp only [listSymDiff, List.mem_append, List.mem_filter, Bool.not_eq_true',
    list_contains_false_iff]

private theorem xor_eq_true_iff (a b : Bool) :
    (xor a b = true) ↔ ((a = true ∧ b ≠ true) ∨ (b = true ∧ a ≠ true)) := by
  cases a <;> cases b <;> decide

/-- The non-Hausdorff minimal, topologically principal ample étale groupoid `ℤ ⋉ H`. -/
private def nhGroupoid : AmpleGroupoid where
  G := NHArrow
  U := Cantor
  src g := g.pt
  rng g := odomPow g.shift g.pt
  unit x := ⟨0, x, false, fun h => by cases h⟩
  mul a b h :=
    ⟨a.shift + b.shift, b.pt, xor a.flag b.flag, fun hx => by
      rcases (xor_eq_true_iff a.flag b.flag).mp hx with ⟨ha, _⟩ | ⟨hb, _⟩
      · rcases a.flag_valid ha with ⟨k, hk⟩
        refine ⟨k - b.shift, ?_⟩
        have h1 : odomPow (-b.shift) (odomPow b.shift b.pt) = odomPow (-b.shift) (odomPow k zeroSeq) := by
          rw [← h, hk]
        rw [odomPow_add, odomPow_add] at h1
        have h0 : -b.shift + b.shift = 0 := by omega
        have hsub : -b.shift + k = k - b.shift := by omega
        rw [h0, odomPow_zero, hsub] at h1
        exact h1
      · exact b.flag_valid hb⟩
  inv a :=
    ⟨-a.shift, odomPow a.shift a.pt, a.flag, fun ha => by
      rcases a.flag_valid ha with ⟨k, hk⟩
      refine ⟨a.shift + k, ?_⟩
      rw [hk, odomPow_add]⟩
  src_unit _ := rfl
  rng_unit _ := rfl
  src_mul _ _ _ := rfl
  rng_mul a b h := by
    change odomPow (a.shift + b.shift) b.pt = odomPow a.shift a.pt
    rw [← odomPow_add, ← h]
  mul_assoc a b c hab hbc := by
    apply NHArrow.ext
    · exact Int.add_assoc a.shift b.shift c.shift
    · rfl
    · exact Bool.xor_assoc a.flag b.flag c.flag
  unit_mul a _ := by
    apply NHArrow.ext
    · exact Int.zero_add a.shift
    · rfl
    · exact Bool.false_xor a.flag
  mul_unit a _ := by
    apply NHArrow.ext
    · exact Int.add_zero a.shift
    · rfl
    · exact Bool.xor_false a.flag
  src_inv _ := rfl
  rng_inv a := by
    change odomPow (-a.shift) (odomPow a.shift a.pt) = a.pt
    rw [odomPow_add]
    have h0 : -a.shift + a.shift = 0 := by omega
    rw [h0, odomPow_zero]
  inv_mul a := by
    apply NHArrow.ext
    · change -a.shift + a.shift = 0; omega
    · rfl
    · exact Bool.xor_self a.flag
  mul_inv a := by
    apply NHArrow.ext
    · change a.shift + -a.shift = 0; omega
    · rfl
    · exact Bool.xor_self a.flag
  Bisect := NHBisect
  bmem := nhBmem
  bisect_src_inj B a b ha hb hs := by
    apply NHArrow.ext (ha.1.trans hb.1.symm) hs
    cases haf : a.flag <;> cases hbf : b.flag
    · rfl
    · exfalso
      have h1 := hb.2.2.mp hbf
      rw [← hs] at h1
      have h2 := ha.2.2.mpr h1
      rw [haf] at h2; cases h2
    · exfalso
      have h1 := ha.2.2.mp haf
      rw [hs] at h1
      have h2 := hb.2.2.mpr h1
      rw [hbf] at h2; cases h2
    · rfl
  bisect_rng_inj B a b ha hb hr := by
    have hsh : a.shift = b.shift := ha.1.trans hb.1.symm
    have hpt : a.pt = b.pt := by
      have h1 : odomPow (-a.shift) (odomPow a.shift a.pt) = odomPow (-a.shift) (odomPow b.shift b.pt) :=
        congrArg (odomPow (-a.shift)) hr
      rw [odomPow_add, odomPow_add, hsh] at h1
      have h0 : -b.shift + b.shift = 0 := by omega
      rw [h0, odomPow_zero] at h1
      exact h1
    apply NHArrow.ext hsh hpt
    cases haf : a.flag <;> cases hbf : b.flag
    · rfl
    · exfalso; have h1 := hb.2.2.mp hbf; rw [← hpt] at h1; have h2 := ha.2.2.mpr h1; rw [haf] at h2; cases h2
    · exfalso; have h1 := ha.2.2.mp haf; rw [hpt] at h1; have h2 := hb.2.2.mpr h1; rw [hbf] at h2; cases h2
    · rfl
  bempty := ⟨0, ClopenC.empty, []⟩
  bmem_empty g h := by cases h.2.1
  bunit := ⟨0, ClopenC.full, []⟩
  bmem_bunit g := by
    constructor
    · rintro ⟨hsh, _, hfl⟩
      refine ⟨g.pt, NHArrow.ext hsh rfl ?_⟩
      cases hg : g.flag
      · rfl
      · rcases hfl.mp hg with ⟨_, hmem, _⟩; cases hmem
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, rfl, Iff.intro (fun h => by cases h) (fun ⟨_, h, _⟩ => by cases h)⟩
  bmul B C :=
    ⟨B.shift + C.shift, C.dom.inter (B.dom.shift (-C.shift)),
      listSymDiff (B.exc.map (fun j => j - C.shift)) C.exc⟩
  bmem_bmul B C g := by
    constructor
    · rintro ⟨hsh, hdom, hfl⟩
      rw [ClopenC.eval_inter, Bool.and_eq_true, ClopenC.eval_shift, Int.neg_neg] at hdom
      open Classical in
      let af : Bool := decide (∃ j ∈ B.exc, odomPow C.shift g.pt = odomPow j zeroSeq)
      let bf : Bool := decide (∃ k ∈ C.exc, g.pt = odomPow k zeroSeq)
      have ha_val : af = true → ∃ j : Int, odomPow C.shift g.pt = odomPow j zeroSeq := by
        intro h; rcases of_decide_eq_true h with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      have hb_val : bf = true → ∃ k : Int, g.pt = odomPow k zeroSeq := by
        intro h; rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩
      let a : NHArrow := ⟨B.shift, odomPow C.shift g.pt, af, ha_val⟩
      let b : NHArrow := ⟨C.shift, g.pt, bf, hb_val⟩
      refine ⟨a, b, rfl, ⟨rfl, hdom.2, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩,
        ⟨rfl, hdom.1, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩, ?_⟩
      refine NHArrow.ext hsh.symm rfl ?_
      have hxor : (xor af bf = true) ↔ (g.flag = true) := by
        rw [xor_eq_true_iff, hfl]
        have haf_iff : af = true ↔ ∃ k ∈ B.exc.map (fun j => j - C.shift), g.pt = odomPow k zeroSeq := by
          simp only [af, decide_eq_true_eq, List.mem_map]
          constructor
          · rintro ⟨j, hj, hjeq⟩
            refine ⟨j - C.shift, ⟨j, hj, rfl⟩, ?_⟩
            have h1 := congrArg (odomPow (-C.shift)) hjeq
            rw [odomPow_add, odomPow_add] at h1
            have h0 : -C.shift + C.shift = 0 := by omega
            have hs : -C.shift + j = j - C.shift := by omega
            rw [h0, odomPow_zero, hs] at h1; exact h1
          · rintro ⟨k, ⟨j, hj, rfl⟩, hkeq⟩
            refine ⟨j, hj, ?_⟩
            rw [hkeq, odomPow_add]; congr 1; omega
        have hbf_iff : bf = true ↔ ∃ k ∈ C.exc, g.pt = odomPow k zeroSeq := by
          simp only [bf, decide_eq_true_eq]
        constructor
        · rintro (⟨ha, hnb⟩ | ⟨hb, hna⟩)
          · rcases haf_iff.mp ha with ⟨k, hk, hkeq⟩
            refine ⟨k, (mem_listSymDiff _ _ k).mpr (Or.inl ⟨hk, fun hkC => hnb (hbf_iff.mpr ⟨k, hkC, hkeq⟩)⟩), hkeq⟩
          · rcases hbf_iff.mp hb with ⟨k, hk, hkeq⟩
            refine ⟨k, (mem_listSymDiff _ _ k).mpr (Or.inr ⟨hk, fun hkB => hna (haf_iff.mpr ⟨k, hkB, hkeq⟩)⟩), hkeq⟩
        · rintro ⟨k, hk, hkeq⟩
          rcases (mem_listSymDiff _ _ k).mp hk with ⟨hkB, hnkC⟩ | ⟨hkC, hnkB⟩
          · refine Or.inl ⟨haf_iff.mpr ⟨k, hkB, hkeq⟩, fun hb => ?_⟩
            rcases hbf_iff.mp hb with ⟨k', hk', hk'eq⟩
            have hkk' : k = k' := by
              have h1 := congrArg (odomPow (-k')) (hkeq.symm.trans hk'eq)
              rw [odomPow_add, odomPow_add] at h1
              have h0 : -k' + k' = 0 := by omega
              rw [h0, odomPow_zero] at h1
              have hz := odomPow_free (-k' + k) zeroSeq h1
              omega
            subst hkk'; exact hnkC hk'
          · refine Or.inr ⟨hbf_iff.mpr ⟨k, hkC, hkeq⟩, fun ha => ?_⟩
            rcases haf_iff.mp ha with ⟨k', hk', hk'eq⟩
            have hkk' : k = k' := by
              have h1 := congrArg (odomPow (-k')) (hkeq.symm.trans hk'eq)
              rw [odomPow_add, odomPow_add] at h1
              have h0 : -k' + k' = 0 := by omega
              rw [h0, odomPow_zero] at h1
              have hz := odomPow_free (-k' + k) zeroSeq h1
              omega
            subst hkk'; exact hnkB hk'
      change xor af bf = g.flag
      exact Bool.eq_iff_iff.mpr hxor
    · rintro ⟨a, b, hab, ⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3⟩, heq⟩
      subst heq
      refine ⟨by change a.shift + b.shift = B.shift + C.shift; rw [ha1, hb1], ?_, ?_⟩
      · change (C.dom.inter (B.dom.shift (-C.shift))).eval b.pt = true
        rw [ClopenC.eval_inter, Bool.and_eq_true, ClopenC.eval_shift, Int.neg_neg]
        refine ⟨hb2, ?_⟩
        rw [← hb1, ← hab]; exact ha2
      · change (xor a.flag b.flag = true) ↔ ∃ k ∈ listSymDiff (B.exc.map (fun j => j - C.shift)) C.exc, b.pt = odomPow k zeroSeq
        rw [xor_eq_true_iff]
        have ha3' : a.flag = true ↔ ∃ k ∈ B.exc.map (fun j => j - C.shift), b.pt = odomPow k zeroSeq := by
          rw [ha3]; simp only [List.mem_map]
          constructor
          · rintro ⟨j, hj, hjeq⟩
            refine ⟨j - C.shift, ⟨j, hj, rfl⟩, ?_⟩
            have h1 : odomPow C.shift b.pt = odomPow j zeroSeq := by
              rw [← hb1]; exact (hab.symm).trans hjeq
            have h2 := congrArg (odomPow (-C.shift)) h1
            rw [odomPow_add, odomPow_add] at h2
            have h0 : -C.shift + C.shift = 0 := by omega
            have hs : -C.shift + j = j - C.shift := by omega
            rw [h0, odomPow_zero, hs] at h2; exact h2
          · rintro ⟨k, ⟨j, hj, rfl⟩, hkeq⟩
            refine ⟨j, hj, ?_⟩
            have h1 : a.pt = odomPow C.shift b.pt := by rw [← hb1]; exact hab
            rw [h1, hkeq, odomPow_add]; congr 1; omega
        constructor
        · rintro (⟨ha, hnb⟩ | ⟨hb, hna⟩)
          · rcases ha3'.mp ha with ⟨k, hk, hkeq⟩
            exact ⟨k, (mem_listSymDiff _ _ k).mpr (Or.inl ⟨hk, fun hkC => hnb (hb3.mpr ⟨k, hkC, hkeq⟩)⟩), hkeq⟩
          · rcases hb3.mp hb with ⟨k, hk, hkeq⟩
            exact ⟨k, (mem_listSymDiff _ _ k).mpr (Or.inr ⟨hk, fun hkB => hna (ha3'.mpr ⟨k, hkB, hkeq⟩)⟩), hkeq⟩
        · rintro ⟨k, hk, hkeq⟩
          rcases (mem_listSymDiff _ _ k).mp hk with ⟨hkB, hnkC⟩ | ⟨hkC, hnkB⟩
          · refine Or.inl ⟨ha3'.mpr ⟨k, hkB, hkeq⟩, fun hb => ?_⟩
            rcases hb3.mp hb with ⟨k', hk', hk'eq⟩
            have hkk' : k = k' := by
              have h1 := congrArg (odomPow (-k')) (hkeq.symm.trans hk'eq)
              rw [odomPow_add, odomPow_add] at h1
              have h0 : -k' + k' = 0 := by omega
              rw [h0, odomPow_zero] at h1
              have hz := odomPow_free (-k' + k) zeroSeq h1; omega
            subst hkk'; exact hnkC hk'
          · refine Or.inr ⟨hb3.mpr ⟨k, hkC, hkeq⟩, fun ha => ?_⟩
            rcases ha3'.mp ha with ⟨k', hk', hk'eq⟩
            have hkk' : k = k' := by
              have h1 := congrArg (odomPow (-k')) (hkeq.symm.trans hk'eq)
              rw [odomPow_add, odomPow_add] at h1
              have h0 : -k' + k' = 0 := by omega
              rw [h0, odomPow_zero] at h1
              have hz := odomPow_free (-k' + k) zeroSeq h1; omega
            subst hkk'; exact hnkB hk'
  binv B := ⟨-B.shift, B.dom.shift B.shift, B.exc.map (fun k => k + B.shift)⟩
  bmem_binv B g := by
    simp only [nhBmem, ClopenC.eval_shift]
    constructor
    · rintro ⟨hsh, hdom, hfl⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [hsh]; exact hdom
      · rw [hfl]; simp only [List.mem_map]
        constructor
        · rintro ⟨j, ⟨k, hk, rfl⟩, hjeq⟩
          refine ⟨k, hk, ?_⟩
          rw [hjeq, hsh, odomPow_add]; congr 1; omega
        · rintro ⟨k, hk, hkeq⟩
          refine ⟨k + B.shift, ⟨k, hk, rfl⟩, ?_⟩
          have h1 := congrArg (odomPow B.shift) hkeq
          rw [hsh, odomPow_add, odomPow_add] at h1
          have h0 : B.shift + -B.shift = 0 := by omega
          have hs : B.shift + k = k + B.shift := by omega
          rw [h0, odomPow_zero, hs] at h1; exact h1
    · rintro ⟨hsh, hdom, hfl⟩
      have hsh' : g.shift = -B.shift := by change -g.shift = B.shift at hsh; omega
      refine ⟨hsh', ?_, ?_⟩
      · rw [← hsh']; exact hdom
      · rw [hfl]; simp only [List.mem_map]
        constructor
        · rintro ⟨k, hk, hkeq⟩
          refine ⟨k + B.shift, ⟨k, hk, rfl⟩, ?_⟩
          have h1 := congrArg (odomPow B.shift) hkeq
          rw [hsh', odomPow_add, odomPow_add] at h1
          have h0 : B.shift + -B.shift = 0 := by omega
          have hs : B.shift + k = k + B.shift := by omega
          rw [h0, odomPow_zero, hs] at h1; exact h1
        · rintro ⟨j, ⟨k, hk, rfl⟩, hjeq⟩
          refine ⟨k, hk, ?_⟩
          rw [hjeq, hsh', odomPow_add]; congr 1; omega
  bsrc B := ⟨0, B.dom, []⟩
  bmem_bsrc B g := by
    simp only [nhBmem]
    constructor
    · rintro ⟨hsh, hdom, hfl⟩
      open Classical in
      let af : Bool := decide (∃ k ∈ B.exc, g.pt = odomPow k zeroSeq)
      have hgf : g.flag = false := by
        cases h : g.flag
        · rfl
        · rcases hfl.mp h with ⟨_, hm, _⟩; cases hm
      refine ⟨⟨B.shift, g.pt, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩,
        ⟨rfl, hdom, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩,
        NHArrow.ext hsh rfl hgf⟩
    · rintro ⟨a, ⟨_, ha2, _⟩, rfl⟩
      exact ⟨rfl, ha2, Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
  brng B := ⟨0, B.dom.shift B.shift, []⟩
  bmem_brng B g := by
    simp only [nhBmem, ClopenC.eval_shift]
    constructor
    · rintro ⟨hsh, hdom, hfl⟩
      open Classical in
      let x := odomPow (-B.shift) g.pt
      let af : Bool := decide (∃ k ∈ B.exc, x = odomPow k zeroSeq)
      have hgf : g.flag = false := by
        cases h : g.flag
        · rfl
        · rcases hfl.mp h with ⟨_, hm, _⟩; cases hm
      refine ⟨⟨B.shift, x, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩,
        ⟨rfl, hdom, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩,
        NHArrow.ext hsh (by
          change g.pt = odomPow B.shift (odomPow (-B.shift) g.pt)
          rw [odomPow_add]
          have h0 : B.shift + -B.shift = 0 := by omega
          rw [h0, odomPow_zero]) hgf⟩
    · rintro ⟨a, ⟨ha1, ha2, _⟩, rfl⟩
      refine ⟨rfl, ?_, Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
      change B.dom.eval (odomPow (-B.shift) (odomPow a.shift a.pt)) = true
      rw [ha1, odomPow_add]
      have h0 : -B.shift + B.shift = 0 := by omega
      rw [h0, odomPow_zero]
      exact ha2
  bcompl_unit W _ := ⟨0, W.dom.compl, []⟩
  bmem_bcompl_unit W hW g := by
    simp only [nhBmem, ClopenC.eval, ClopenC.compl, ClopenC.full]
    constructor
    · rintro ⟨hsh, hndom, hfl⟩
      refine ⟨⟨hsh, trivial, hfl⟩, fun hgW => ?_⟩
      rw [hgW.2.1] at hndom; cases hndom
    · rintro ⟨⟨hsh, _, hfl⟩, hngW⟩
      refine ⟨hsh, ?_, hfl⟩
      cases hd : W.dom.mask (bitVal W.dom.depth g.pt)
      · rfl
      · exfalso; apply hngW
        -- `g` is a unit, and `W.dom.eval g.pt = true`; we must check `W.shift = 0` and `W.exc`
        have hg_f : g.flag = false := by
          cases h : g.flag
          · rfl
          · rcases hfl.mp h with ⟨_, hm, _⟩; cases hm
        -- Any arrow in `W` has `shift = 0` and `flag = false` by `hW`
        open Classical in
        let af : Bool := decide (∃ k ∈ W.exc, g.pt = odomPow k zeroSeq)
        let a : NHArrow := ⟨W.shift, g.pt, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩
        have haW : nhBmem W a := ⟨rfl, hd, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
        have haU := hW a haW
        have haf : af = false := by
          cases h : af
          · rfl
          · rcases haU.2.2.mp h with ⟨_, hm, _⟩; cases hm
        have hga : g = a := NHArrow.ext (hsh.trans haU.1.symm) rfl (hg_f.trans haf.symm)
        rw [hga]; exact haW
  bisect_inter B1 B2 g h1 h2 := by
    -- Find a cylinder around `g.pt` disjoint from all `odomPow k zeroSeq` with `k ∈ listSymDiff B1.exc B2.exc`
    let diff := listSymDiff B1.exc B2.exc
    have hnot_diff : ∀ k ∈ diff, g.pt ≠ odomPow k zeroSeq := by
      intro k hk heq
      rcases (mem_listSymDiff B1.exc B2.exc k).mp hk with ⟨hk1, hnk2⟩ | ⟨hk2, hnk1⟩
      · have hfl : g.flag = true := h1.2.2.mpr ⟨k, hk1, heq⟩
        rcases h2.2.2.mp hfl with ⟨k', hk', hk'eq⟩
        have hkk' : k = k' := by
          have h3 := congrArg (odomPow (-k')) (heq.symm.trans hk'eq)
          rw [odomPow_add, odomPow_add] at h3
          have h0 : -k' + k' = 0 := by omega
          rw [h0, odomPow_zero] at h3
          have hz := odomPow_free (-k' + k) zeroSeq h3; omega
        subst hkk'; exact hnk2 hk'
      · have hfl : g.flag = true := h2.2.2.mpr ⟨k, hk2, heq⟩
        rcases h1.2.2.mp hfl with ⟨k', hk', hk'eq⟩
        have hkk' : k = k' := by
          have h3 := congrArg (odomPow (-k')) (heq.symm.trans hk'eq)
          rw [odomPow_add, odomPow_add] at h3
          have h0 : -k' + k' = 0 := by omega
          rw [h0, odomPow_zero] at h3
          have hz := odomPow_free (-k' + k) zeroSeq h3; omega
        subst hkk'; exact hnk1 hk'
    have hex_sep : ∀ L : List Int, (∀ k ∈ L, g.pt ≠ odomPow k zeroSeq) →
        ∃ d : Nat, ∀ k ∈ L, bitVal d g.pt ≠ bitVal d (odomPow k zeroSeq) := by
      intro L hL
      induction L with
      | nil => exact ⟨0, fun _ h => by cases h⟩
      | cons k rest ih =>
        rcases ih (fun j hj => hL j (List.mem_cons_of_mem k hj)) with ⟨d1, hd1⟩
        have hne := hL k (List.mem_cons_self ..)
        have hex_i : ∃ i : Nat, g.pt i ≠ odomPow k zeroSeq i := by
          open Classical in
          by_cases h : ∃ i, g.pt i ≠ odomPow k zeroSeq i
          · exact h
          · exfalso; apply hne; funext i
            by_cases hi : g.pt i = odomPow k zeroSeq i
            · exact hi
            · exact absurd ⟨i, hi⟩ h
        rcases hex_i with ⟨i, hi⟩
        refine ⟨max d1 (i + 1), fun j hj heq => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hjr
        · exact hi (agree_of_bitVal_eq heq i (by omega))
        · exact hd1 j hjr (bitVal_eq_of_agree (fun t ht => agree_of_bitVal_eq heq t (by omega)))
    rcases hex_sep diff hnot_diff with ⟨dsep, hdsep⟩
    let W3 := (B1.dom.inter B2.dom).inter (ClopenC.cyl dsep g.pt)
    refine ⟨⟨B1.shift, W3, B1.exc⟩, ?_, ?_⟩
    · refine ⟨h1.1, ?_, h1.2.2⟩
      change W3.eval g.pt = true
      rw [ClopenC.eval_inter, ClopenC.eval_inter, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨h1.2.1, h2.2.1⟩, ?_⟩
      simp only [ClopenC.eval, ClopenC.cyl, decide_eq_true_eq]
    · intro x hx
      have hdom : W3.eval x.pt = true := hx.2.1
      rw [ClopenC.eval_inter, ClopenC.eval_inter, Bool.and_eq_true, Bool.and_eq_true] at hdom
      have hcyl : bitVal dsep x.pt = bitVal dsep g.pt := by
        have hc := hdom.2
        simp only [ClopenC.eval, ClopenC.cyl, decide_eq_true_eq] at hc
        exact hc
      refine ⟨⟨hx.1, hdom.1.1, hx.2.2⟩, ⟨hx.1.trans (h1.1.symm.trans h2.1), hdom.1.2, ?_⟩⟩
      rw [hx.2.2]
      constructor
      · rintro ⟨k, hk1, hkeq⟩
        open Classical in
        by_cases hk2 : k ∈ B2.exc
        · exact ⟨k, hk2, hkeq⟩
        · exfalso
          have hkd : k ∈ diff := (mem_listSymDiff B1.exc B2.exc k).mpr (Or.inl ⟨hk1, hk2⟩)
          exact hdsep k hkd (hcyl.symm.trans (congrArg (bitVal dsep) hkeq))
      · rintro ⟨k, hk2, hkeq⟩
        open Classical in
        by_cases hk1 : k ∈ B1.exc
        · exact ⟨k, hk1, hkeq⟩
        · exfalso
          have hkd : k ∈ diff := (mem_listSymDiff B1.exc B2.exc k).mpr (Or.inr ⟨hk2, hk1⟩)
          exact hdsep k hkd (hcyl.symm.trans (congrArg (bitVal dsep) hkeq))
  bisect_cover g := by
    cases hfl : g.flag
    · exact ⟨⟨g.shift, ClopenC.full, []⟩, rfl, rfl, Iff.intro (fun h => by rw [hfl] at h; cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
    · rcases g.flag_valid hfl with ⟨k, hk⟩
      refine ⟨⟨g.shift, ClopenC.full, [k]⟩, rfl, rfl, ?_⟩
      constructor
      · intro _; exact ⟨k, List.mem_cons_self .., hk⟩
      · intro _; exact hfl
  unit_hausdorff x y hne := by
    have hex_i : ∃ i : Nat, x i ≠ y i := by
      open Classical in
      by_cases h : ∃ i, x i ≠ y i
      · exact h
      · exfalso; apply hne; funext i
        by_cases hi : x i = y i
        · exact hi
        · exact absurd ⟨i, hi⟩ h
    rcases hex_i with ⟨i, hi⟩
    let W1 : NHBisect := ⟨0, ClopenC.cyl (i + 1) x, []⟩
    let W2 : NHBisect := ⟨0, (ClopenC.cyl (i + 1) x).compl, []⟩
    refine ⟨W1, W2, fun g hg => ⟨hg.1, rfl, hg.2.2⟩, fun g hg => ⟨hg.1, rfl, hg.2.2⟩, ?_, ?_, ?_⟩
    · exact ⟨rfl, by simp [W1, ClopenC.eval, ClopenC.cyl], Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
    · refine ⟨rfl, ?_, Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
      simp only [W2, ClopenC.eval, ClopenC.compl, ClopenC.cyl, Bool.not_eq_true', decide_eq_false_iff_not]
      intro heq; exact hi (agree_of_bitVal_eq heq i (Nat.lt_succ_self i)).symm
    · intro g ⟨h1, h2⟩
      have h1d := h1.2.1; have h2d := h2.2.1
      simp only [W1, W2, ClopenC.eval, ClopenC.compl] at h1d h2d
      rw [h1d] at h2d; cases h2d
  unit_compact F hF := by
    have hcov : ∀ x : Cantor, (F x).dom.eval x = true := fun x => (hF x).2.2.1
    rcases cantor_compact (fun x => (F x).dom) hcov with ⟨xs, hxs⟩
    refine ⟨xs, fun y => ?_⟩
    rcases hxs y with ⟨x, hx, hev⟩
    -- Since `(F x)` is a unit bisection containing `unit x`, `shift = 0` and `exc` doesn't hit `y`?
    -- Wait: `(F x)` is a unit bisection, so `∀ g, nhBmem (F x) g → g.shift = 0 ∧ g.flag = false`!
    refine ⟨x, hx, ?_⟩
    open Classical in
    let af : Bool := decide (∃ k ∈ (F x).exc, y = odomPow k zeroSeq)
    let a : NHArrow := ⟨(F x).shift, y, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩
    have haF : nhBmem (F x) a := ⟨rfl, hev, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
    have haU := (hF x).1 a haF
    have haf : af = false := by
      cases h : af
      · rfl
      · rcases haU.2.2.mp h with ⟨_, hm, _⟩; cases hm
    have hya : (⟨0, y, false, fun h => by cases h⟩ : NHArrow) = a :=
      NHArrow.ext haU.1.symm rfl haf.symm
    rw [hya]; exact haF

private theorem nhGroupoid_minimal : IsMinimal nhGroupoid := by
  intro W hW ⟨x0, hx0⟩ y
  let d := W.dom.depth
  let m : Int := (bitVal d y : Int) - (bitVal d x0 : Int)
  let x := odomPow (-m) y
  have hx_bv : bitVal d x = bitVal d x0 := by
    have h1 := bitVal_odomPow d (-m) y
    have h2 : (bitVal d y : Int) + -m = (bitVal d x0 : Int) := by omega
    rw [h2, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (bitVal_lt d x0))] at h1
    exact Int.ofNat.inj h1
  have hdom_x : W.dom.eval x = true := by
    change W.dom.mask (bitVal d x) = true
    rw [hx_bv]; exact hx0.2.1
  refine ⟨⟨m, x, false, fun h => by cases h⟩, ?_, ?_⟩
  · change odomPow m (odomPow (-m) y) = y
    rw [odomPow_add m (-m) y]
    have h0 : m + -m = 0 := by omega
    rw [h0, odomPow_zero y]
  · open Classical in
    let af : Bool := decide (∃ k ∈ W.exc, x = odomPow k zeroSeq)
    let a : NHArrow := ⟨W.shift, x, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩
    have haW : nhBmem W a := ⟨rfl, hdom_x, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
    have haU := hW a haW
    have haf : af = false := by
      cases h : af
      · rfl
      · rcases haU.2.2.mp h with ⟨_, hm, _⟩; cases hm
    have hxa : nhGroupoid.unit x = a := NHArrow.ext haU.1.symm rfl haf.symm
    change nhGroupoid.bmem W (nhGroupoid.unit x)
    rw [hxa]; exact haW

private theorem nhGroupoid_trivIso_of_not_orbit (y : Cantor)
    (hy : ∀ k : Int, y ≠ odomPow k zeroSeq) : TrivialIsotropy nhGroupoid y := by
  intro g hsrc hrng
  have hsh : g.shift = 0 := odomPow_free g.shift g.pt (hrng.trans hsrc.symm)
  have hfl : g.flag = false := by
    cases h : g.flag
    · rfl
    · rcases g.flag_valid h with ⟨k, hk⟩
      exact absurd (hsrc.symm.trans hk) (hy k)
  exact NHArrow.ext hsh hsrc hfl

private theorem nhGroupoid_topPrincipal : IsTopologicallyPrincipal nhGroupoid := by
  intro W hW ⟨x0, hx0⟩
  let y := altExt W.dom.depth x0
  have hdom_y : W.dom.eval y = true := by
    change W.dom.mask (bitVal W.dom.depth y) = true
    rw [bitVal_eq_of_agree (altExt_agree W.dom.depth x0)]
    exact hx0.2.1
  have hyW : nhGroupoid.bmem W (nhGroupoid.unit y) := by
    open Classical in
    let af : Bool := decide (∃ k ∈ W.exc, y = odomPow k zeroSeq)
    let a : NHArrow := ⟨W.shift, y, af, fun h => by rcases of_decide_eq_true h with ⟨k, _, hk⟩; exact ⟨k, hk⟩⟩
    have haW : nhBmem W a := ⟨rfl, hdom_y, ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩⟩
    have haU := hW a haW
    have haf : af = false := by
      cases h : af
      · rfl
      · rcases haU.2.2.mp h with ⟨_, hm, _⟩; cases hm
    have hya : nhGroupoid.unit y = a := NHArrow.ext haU.1.symm rfl haf.symm
    rw [hya]; exact haW
  exact ⟨y, hyW, nhGroupoid_trivIso_of_not_orbit y (altExt_not_in_orbit W.dom.depth x0)⟩

private theorem nhGroupoid_not_hausdorff : ¬ IsHausdorff nhGroupoid := by
  intro hH
  let g1 : NHArrow := nhGroupoid.unit zeroSeq
  let g2 : NHArrow := ⟨0, zeroSeq, true, fun _ => ⟨0, by rw [odomPow_zero]⟩⟩
  have hne : g1 ≠ g2 := by
    intro h
    have hfl : g1.flag = g2.flag := congrArg NHArrow.flag h
    cases hfl
  rcases hH g1 g2 hne with ⟨B1, B2, h1, h2, hdisj⟩
  let d := max B1.dom.depth B2.dom.depth
  let y := altExt d zeroSeq
  have hy_orb : ∀ k : Int, y ≠ odomPow k zeroSeq := altExt_not_in_orbit d zeroSeq
  have hdom1 : B1.dom.eval y = true := by
    change B1.dom.mask (bitVal B1.dom.depth y) = true
    rw [bitVal_eq_of_agree (fun i hi => altExt_agree d zeroSeq i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))]
    exact h1.2.1
  have hdom2 : B2.dom.eval y = true := by
    change B2.dom.mask (bitVal B2.dom.depth y) = true
    rw [bitVal_eq_of_agree (fun i hi => altExt_agree d zeroSeq i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
    exact h2.2.1
  have hy1 : nhBmem B1 (nhGroupoid.unit y) := by
    refine ⟨h1.1, hdom1, ?_⟩
    exact Iff.intro (fun h => by cases h) (fun ⟨k, _, hk⟩ => absurd hk (hy_orb k))
  have hy2 : nhBmem B2 (nhGroupoid.unit y) := by
    refine ⟨h2.1, hdom2, ?_⟩
    exact Iff.intro (fun h => by cases h) (fun ⟨k, _, hk⟩ => absurd hk (hy_orb k))
  exact hdisj (nhGroupoid.unit y) ⟨hy1, hy2⟩

private def nhSingBisect : nhGroupoid.Bisect := ⟨0, ClopenC.full, [0]⟩

private def nhSingElem : SteinbergElem nhGroupoid :=
  sAdd nhGroupoid (sInd nhGroupoid nhGroupoid.bunit)
    (sSmul nhGroupoid (-1) (sInd nhGroupoid nhSingBisect))

private theorem nhSingElem_eval_zero (g : nhGroupoid.G) (hpt : g.pt ≠ zeroSeq) :
    sEval nhGroupoid nhSingElem g = 0 := by
  rw [nhSingElem, sEval_add nhGroupoid, sEval_smul nhGroupoid, sEval_ind nhGroupoid, sEval_ind nhGroupoid]
  have hiff : nhBmem nhGroupoid.bunit g ↔ nhBmem nhSingBisect g := by
    constructor
    · rintro ⟨hsh, _, hfl⟩
      refine ⟨hsh, rfl, ?_⟩
      constructor
      · intro ht; rcases hfl.mp ht with ⟨_, hm, _⟩; cases hm
      · rintro ⟨k, hk, hptk⟩
        have hk0 : k = 0 := by
          simp only [nhSingBisect, List.mem_cons, List.not_mem_nil, or_false] at hk
          exact hk
        subst hk0; rw [odomPow_zero] at hptk; exact absurd hptk hpt
    · rintro ⟨hsh, _, hfl⟩
      refine ⟨hsh, rfl, ?_⟩
      constructor
      · intro ht
        rcases hfl.mp ht with ⟨k, hk, hptk⟩
        have hk0 : k = 0 := by
          simp only [nhSingBisect, List.mem_cons, List.not_mem_nil, or_false] at hk
          exact hk
        subst hk0; rw [odomPow_zero] at hptk; exact absurd hptk hpt
      · rintro ⟨_, hm, _⟩; cases hm
  open Classical in
  by_cases hm : nhBmem nhGroupoid.bunit g
  · have hm' := hiff.mp hm
    change (if nhBmem nhGroupoid.bunit g then (1 : Rat) else 0) +
      (-1 : Rat) * (if nhBmem nhSingBisect g then 1 else 0) = 0
    simp only [hm, hm', ↓reduceIte, Rat.mul_one, Rat.add_neg_cancel]
  · have hm' : ¬ nhBmem nhSingBisect g := fun h => hm (hiff.mpr h)
    change (if nhBmem nhGroupoid.bunit g then (1 : Rat) else 0) +
      (-1 : Rat) * (if nhBmem nhSingBisect g then 1 else 0) = 0
    simp only [hm, hm', ↓reduceIte, Rat.mul_zero, Rat.add_zero]

private theorem nhSingElem_eval_unit_zeroSeq :
    sEval nhGroupoid nhSingElem (nhGroupoid.unit zeroSeq) = 1 := by
  rw [nhSingElem, sEval_add nhGroupoid, sEval_smul nhGroupoid, sEval_ind nhGroupoid, sEval_ind nhGroupoid]
  have h1 : nhBmem nhGroupoid.bunit (nhGroupoid.unit zeroSeq) :=
    ⟨rfl, rfl, Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
  have h2 : ¬ nhBmem nhSingBisect (nhGroupoid.unit zeroSeq) := by
    intro hm
    have ht : (nhGroupoid.unit zeroSeq).flag = true :=
      hm.2.2.mpr ⟨0, List.mem_cons_self .., by rw [odomPow_zero]; rfl⟩
    cases ht
  open Classical in
  change (if nhBmem nhGroupoid.bunit (nhGroupoid.unit zeroSeq) then (1 : Rat) else 0) +
    (-1 : Rat) * (if nhBmem nhSingBisect (nhGroupoid.unit zeroSeq) then 1 else 0) = 1
  simp only [h1, h2, ↓reduceIte, Rat.mul_zero, Rat.add_zero]

private theorem nhSingElem_singular : IsSingular nhGroupoid nhSingElem := by
  intro B hB g hg
  let y := altExt B.dom.depth g.pt
  have hy_orb : ∀ k : Int, y ≠ odomPow k zeroSeq := altExt_not_in_orbit B.dom.depth g.pt
  have hdom_y : B.dom.eval y = true := by
    change B.dom.mask (bitVal B.dom.depth y) = true
    rw [bitVal_eq_of_agree (altExt_agree B.dom.depth g.pt)]
    exact hg.2.1
  let a : NHArrow := ⟨B.shift, y, false, fun h => by cases h⟩
  have haB : nhBmem B a :=
    ⟨rfl, hdom_y, Iff.intro (fun h => by cases h) (fun ⟨k, _, hk⟩ => absurd hk (hy_orb k))⟩
  have hne : sEval nhGroupoid nhSingElem a ≠ 0 := hB a haB
  have hy0 : y ≠ zeroSeq := by
    have h0 := hy_orb 0; rw [odomPow_zero] at h0; exact h0
  exact hne (nhSingElem_eval_zero a hy0)

private theorem nhSingElem_ne_zero : nhSingElem ≠ sZero nhGroupoid := by
  intro heq
  have h1 := nhSingElem_eval_unit_zeroSeq
  rw [heq, sEval_zero] at h1
  exact absurd h1 (by decide)

private theorem nhGroupoid_not_simple : ¬ IsSimpleSteinberg nhGroupoid := by
  intro hS
  have h0 : nhSingElem = sZero nhGroupoid :=
    ((cepss_simplicity_iff nhGroupoid ⟨zeroSeq, trivial⟩).mp hS).2.2 nhSingElem nhSingElem_singular
  exact nhSingElem_ne_zero h0

private theorem nhSingElem_leftReg_nonzero :
    ¬ LeftRegVanishes nhGroupoid zeroSeq nhSingElem := by
  intro hv
  have h0 := hv (nhGroupoid.unit zeroSeq) (nhGroupoid.unit zeroSeq) rfl rfl
  have hmul : nhGroupoid.mul (nhGroupoid.unit zeroSeq) (nhGroupoid.inv (nhGroupoid.unit zeroSeq))
      (by rw [nhGroupoid.rng_inv]) = nhGroupoid.unit zeroSeq := by
    rw [mul_congr_right nhGroupoid (nhGroupoid.unit zeroSeq) (inv_unit nhGroupoid zeroSeq) _
      ((nhGroupoid.src_unit zeroSeq).trans (nhGroupoid.rng_unit zeroSeq).symm),
      mul_unit_eq_self nhGroupoid (nhGroupoid.unit zeroSeq) zeroSeq]
  rw [hmul, nhSingElem_eval_unit_zeroSeq] at h0
  exact absurd h0 (by decide)

private theorem clopen_avoid_list (x : Cantor) (hx : ∀ k : Int, x ≠ odomPow k zeroSeq)
    (ks : List Int) :
    ∃ D : ClopenC, D.eval x = true ∧ ∀ k ∈ ks, ∀ y : Cantor, D.eval y = true → y ≠ odomPow k zeroSeq := by
  induction ks with
  | nil =>
    exact ⟨ClopenC.full, rfl, fun _ hm => by cases hm⟩
  | cons k rest ih =>
    rcases ih with ⟨D, hDx, hDavoid⟩
    have hne : x ≠ odomPow k zeroSeq := hx k
    have hex_i : ∃ i : Nat, x i ≠ odomPow k zeroSeq i := by
      open Classical in
      by_cases h : ∃ i, x i ≠ odomPow k zeroSeq i
      · exact h
      · exfalso; apply hne; funext i
        by_cases hi : x i = odomPow k zeroSeq i
        · exact hi
        · exact absurd ⟨i, hi⟩ h
    rcases hex_i with ⟨i, hi⟩
    refine ⟨D.inter (ClopenC.cyl (i + 1) x), ?_, ?_⟩
    · rw [ClopenC.eval_inter, hDx]
      simp [ClopenC.eval, ClopenC.cyl]
    · intro k' hk' y hy
      rw [ClopenC.eval_inter] at hy
      have hyD : D.eval y = true := by
        cases h1 : D.eval y <;> simp [h1] at hy; rfl
      have hyC : (ClopenC.cyl (i + 1) x).eval y = true := by
        cases h2 : (ClopenC.cyl (i + 1) x).eval y <;> simp [h2] at hy; rfl
      simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hmem
      · intro heq; subst heq
        simp only [ClopenC.eval, ClopenC.cyl, decide_eq_true_eq] at hyC
        exact hi (agree_of_bitVal_eq hyC i (Nat.lt_succ_self i)).symm
      · exact hDavoid k' hmem y hyD

private theorem nhGroupoid_local_const_off_orbit (L : List (Rat × NHBisect)) (δ : NHArrow)
    (hδ : ∀ k : Int, δ.pt ≠ odomPow k zeroSeq) :
    ∃ D : ClopenC, D.eval δ.pt = true ∧
      ∀ a : NHArrow, nhBmem ⟨δ.shift, D, []⟩ a → evalRep nhGroupoid L a = evalRep nhGroupoid L δ := by
  have hδfl : δ.flag = false := by
    cases h : δ.flag
    · rfl
    · rcases δ.flag_valid h with ⟨k, hk⟩; exact absurd hk (hδ k)
  induction L with
  | nil =>
    exact ⟨ClopenC.full, rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases ih with ⟨D1, hD1x, hD1eq⟩
    rcases clopen_avoid_list δ.pt hδ p.2.exc with ⟨D2, hD2x, hD2avoid⟩
    let D0 := D1.inter D2
    have hD0x : D0.eval δ.pt = true := by rw [ClopenC.eval_inter, hD1x, hD2x]; rfl
    by_cases hsh : p.2.shift = δ.shift
    · cases hdom : p.2.dom.eval δ.pt
      · refine ⟨D0.inter p.2.dom.compl, ?_, ?_⟩
        · rw [ClopenC.eval_inter, hD0x]
          change (true && !(p.2.dom.eval δ.pt)) = true
          rw [hdom]; rfl
        · intro a ha
          have haD : (D0.inter p.2.dom.compl).eval a.pt = true := ha.2.1
          rw [ClopenC.eval_inter] at haD
          have haD0 : D0.eval a.pt = true := by
            cases h1 : D0.eval a.pt <;> simp [h1] at haD; rfl
          have haCompl : p.2.dom.compl.eval a.pt = true := by
            cases h2 : p.2.dom.compl.eval a.pt <;> simp [h2] at haD; rfl
          rw [ClopenC.eval_inter] at haD0
          have haD1 : D1.eval a.pt = true := by
            cases h1 : D1.eval a.pt <;> simp [h1] at haD0; rfl
          have ha1 : nhBmem ⟨δ.shift, D1, []⟩ a := ⟨ha.1, haD1, ha.2.2⟩
          have hno_a : ¬ nhBmem p.2 a := by
            intro hpa
            have h1 : p.2.dom.mask (bitVal p.2.dom.depth a.pt) = true := hpa.2.1
            simp only [ClopenC.eval, ClopenC.compl] at haCompl
            rw [h1] at haCompl; cases haCompl
          have hno_δ : ¬ nhBmem p.2 δ := by
            intro hpδ
            have h1 := hpδ.2.1
            rw [hdom] at h1; cases h1
          open Classical in
          change (if nhBmem p.2 a then p.1 else 0) + evalRep nhGroupoid rest a =
            (if nhBmem p.2 δ then p.1 else 0) + evalRep nhGroupoid rest δ
          rw [hD1eq a ha1]
          simp [hno_a, hno_δ]
      · refine ⟨D0.inter p.2.dom, ?_, ?_⟩
        · rw [ClopenC.eval_inter, hD0x, hdom]; rfl
        · intro a ha
          have haD : (D0.inter p.2.dom).eval a.pt = true := ha.2.1
          rw [ClopenC.eval_inter] at haD
          have haD0 : D0.eval a.pt = true := by
            cases h1 : D0.eval a.pt <;> simp [h1] at haD; rfl
          have haDom : p.2.dom.eval a.pt = true := by
            cases h2 : p.2.dom.eval a.pt <;> simp [h2] at haD; rfl
          rw [ClopenC.eval_inter] at haD0
          have haD1 : D1.eval a.pt = true := by
            cases h1 : D1.eval a.pt <;> simp [h1] at haD0; rfl
          have haD2 : D2.eval a.pt = true := by
            cases h2 : D2.eval a.pt <;> simp [h2] at haD0; rfl
          have ha1 : nhBmem ⟨δ.shift, D1, []⟩ a := ⟨ha.1, haD1, ha.2.2⟩
          have hafl : a.flag = false := by
            cases hf : a.flag
            · rfl
            · rcases ha.2.2.mp hf with ⟨_, hm, _⟩; cases hm
          have hyes_a : nhBmem p.2 a :=
            ⟨ha.1.trans hsh.symm, haDom,
              Iff.intro (fun hf => by rw [hafl] at hf; cases hf)
                (fun ⟨k, hk, heq⟩ => absurd heq (hD2avoid k hk a.pt haD2))⟩
          have hyes_δ : nhBmem p.2 δ :=
            ⟨hsh.symm, hdom,
              Iff.intro (fun hf => by rw [hδfl] at hf; cases hf)
                (fun ⟨k, _, heq⟩ => absurd heq (hδ k))⟩
          open Classical in
          change (if nhBmem p.2 a then p.1 else 0) + evalRep nhGroupoid rest a =
            (if nhBmem p.2 δ then p.1 else 0) + evalRep nhGroupoid rest δ
          rw [hD1eq a ha1]
          simp [hyes_a, hyes_δ]
    · refine ⟨D1, hD1x, ?_⟩
      intro a ha
      have hno_a : ¬ nhBmem p.2 a := fun hpa => hsh (hpa.1.symm.trans ha.1)
      have hno_δ : ¬ nhBmem p.2 δ := fun hpδ => hsh hpδ.1.symm
      open Classical in
      change (if nhBmem p.2 a then p.1 else 0) + evalRep nhGroupoid rest a =
        (if nhBmem p.2 δ then p.1 else 0) + evalRep nhGroupoid rest δ
      rw [hD1eq a ha]
      simp [hno_a, hno_δ]

private theorem nhGroupoid_trivIso_singular_vanishes (x : Cantor)
    (hx : TrivialIsotropy nhGroupoid x) (g : SteinbergElem nhGroupoid)
    (hg : IsSingular nhGroupoid g) : LeftRegVanishes nhGroupoid x g := by
  have hx_orb : ∀ k : Int, x ≠ odomPow k zeroSeq := by
    intro k hk
    let iso : NHArrow := ⟨0, x, true, fun _ => ⟨k, hk⟩⟩
    have hsrc : nhGroupoid.src iso = x := rfl
    have hrng : nhGroupoid.rng iso = x := by change odomPow 0 x = x; exact odomPow_zero x
    have heq := hx iso hsrc hrng
    have hfl : iso.flag = (nhGroupoid.unit x).flag := congrArg NHArrow.flag heq
    cases hfl
  intro γ β hγ hβ
  let δ := nhGroupoid.mul γ (nhGroupoid.inv β) (by rw [nhGroupoid.rng_inv]; exact hγ.trans hβ.symm)
  have hδ_orb : ∀ k : Int, δ.pt ≠ odomPow k zeroSeq := by
    intro k hk
    have hpt : δ.pt = odomPow β.shift x := by
      change (nhGroupoid.inv β).pt = odomPow β.shift x
      have hβpt : β.pt = x := hβ
      change odomPow β.shift β.pt = odomPow β.shift x
      rw [hβpt]
    rw [hpt] at hk
    have h1 := congrArg (odomPow (-β.shift)) hk
    rw [odomPow_add, odomPow_add] at h1
    have h0 : -β.shift + β.shift = 0 := by omega
    rw [h0, odomPow_zero] at h1
    exact hx_orb (-β.shift + k) h1
  induction g using Quot.ind with
  | _ L =>
    open Classical in
    by_cases hval : evalRep nhGroupoid L δ = 0
    · exact hval
    · exfalso
      rcases nhGroupoid_local_const_off_orbit L δ hδ_orb with ⟨D, hDδ, hconst⟩
      have hδfl : δ.flag = false := by
        cases h : δ.flag
        · rfl
        · rcases δ.flag_valid h with ⟨k, hk⟩; exact absurd hk (hδ_orb k)
      have hδmem : nhBmem ⟨δ.shift, D, []⟩ δ :=
        ⟨rfl, hDδ, Iff.intro (fun h => by rw [hδfl] at h; cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
      exact hg ⟨δ.shift, D, []⟩ (fun a ha => by
        change evalRep nhGroupoid L a ≠ 0
        rw [hconst a ha]; exact hval) δ hδmem

private theorem nhGroupoid_trivIso_one_nonzero (x : Cantor) :
    ¬ LeftRegVanishes nhGroupoid x (sOne nhGroupoid) := by
  intro hv
  have h0 := hv (nhGroupoid.unit x) (nhGroupoid.unit x) rfl rfl
  have hmul : nhGroupoid.mul (nhGroupoid.unit x) (nhGroupoid.inv (nhGroupoid.unit x))
      (by rw [nhGroupoid.rng_inv]) = nhGroupoid.unit x := by
    rw [mul_congr_right nhGroupoid (nhGroupoid.unit x) (inv_unit nhGroupoid x) _
      ((nhGroupoid.src_unit x).trans (nhGroupoid.rng_unit x).symm),
      mul_unit_eq_self nhGroupoid (nhGroupoid.unit x) x]
  rw [hmul, sOne, sEval_ind nhGroupoid] at h0
  have h1 : nhBmem nhGroupoid.bunit (nhGroupoid.unit x) :=
    ⟨rfl, rfl, Iff.intro (fun h => by cases h) (fun ⟨_, hm, _⟩ => by cases hm)⟩
  open Classical in
  change (if nhBmem nhGroupoid.bunit (nhGroupoid.unit x) then (1 : Rat) else 0) = 0 at h0
  simp [h1] at h0

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_106441.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    exact ⟨isSingular_ideal G, not_isSingular_one G, hausdorff_singular_eq_zero G⟩
  · intro G hU
    exact cepss_simplicity_iff G hU
  · exact ⟨nhGroupoid, ⟨zeroSeq, trivial⟩, nhGroupoid_minimal, nhGroupoid_topPrincipal,
      nhGroupoid_not_hausdorff, nhGroupoid_not_simple,
      nhSingElem, nhSingElem_singular, nhSingElem_ne_zero,
      ⟨zeroSeq, nhSingElem_leftReg_nonzero⟩,
      fun x hx => ⟨nhGroupoid_trivIso_singular_vanishes x hx, nhGroupoid_trivIso_one_nonzero x⟩⟩
