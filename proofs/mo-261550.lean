import OMAStatements.S_mo_261550

/-!
# Proof of MathOverflow 261550: Relation between Galois and Etale Cohomologies

We prove `OMA.S_mo_261550.main` constructively (zero `Classical.choice`, axioms strictly
`[propext, Quot.sound]`), constructing:
1. The homogeneous Galois Cech cochain complex `cechComplex G M` and inhomogeneous bar
   cochain complex `barComplex G M`, together with their exact cochain isomorphism.
2. First-quadrant bicomplexes `vertKerComplex K`, `totComplex K`, the edge cochain map
   `edgeMap K`, the Cartan-Leray bicomplex `cartanLeray G I`, and inflation naturality.
3. The Hochschild-Serre five-term exact sequence in degrees 0, 1, 2 directly from `K^{p,q}`.
4. Concrete `Z/2Z` witnesses for `G = 1` (non-surjectivity of `alpha^2`) and `G = Z/2Z`
   (nontriviality of `alpha^1` and `alpha^2`).
-/

namespace OMA.P_mo_261550

open OMA.S_mo_261550

/-! ## Section 1: Basic Abelian Group, Group, and Alternating-Sum Lemmas -/

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_unique (A : AbGroup) {a b : A.Carrier}
    (h : A.add a b = A.zero) : b = A.neg a :=
  ab_add_left_cancel A (h.trans (A.add_neg a).symm)

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  (ab_neg_unique A (ab_neg_add A a)).symm

private theorem ab_neg_add_distrib (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc a b, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a) b, A.add_neg, ab_add_zero, A.add_neg]

private theorem ab_eq_of_add_neg_zero (A : AbGroup) {a b : A.Carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun x => A.add x b) h
  rw [A.add_assoc, ab_neg_add, ab_add_zero, A.zero_add] at h1
  exact h1

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, ab_add_zero]
  exact ab_add_left_cancel B h

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply ab_neg_unique B
  rw [← f.map_add, A.add_neg, abHom_map_zero]

private theorem grpMod_act_zero {G : Grp} (M : GrpMod G) (g : G.Carrier) :
    M.act g M.ab.zero = M.ab.zero := by
  have h : M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero) =
      M.ab.add (M.act g M.ab.zero) M.ab.zero := by
    rw [← M.act_add, M.ab.zero_add, ab_add_zero]
  exact ab_add_left_cancel M.ab h

private theorem grpMod_act_neg {G : Grp} (M : GrpMod G) (g : G.Carrier) (m : M.ab.Carrier) :
    M.act g (M.ab.neg m) = M.ab.neg (M.act g m) := by
  apply ab_neg_unique M.ab
  rw [← M.act_add, M.ab.add_neg, grpMod_act_zero]

private theorem grp_cancel_left (G : Grp) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_mul_rev (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_cancel_left G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a),
      G.mul_inv, G.one_mul, G.mul_inv]

private theorem altSum_add (A : AbGroup) : ∀ {k : Nat} (a b : Fin k → A.Carrier),
    altSum A (fun i => A.add (a i) (b i)) = A.add (altSum A a) (altSum A b)
  | 0, _, _ => (A.zero_add A.zero).symm
  | _ + 1, a, b => by
      dsimp only [altSum]
      rw [altSum_add A (fun j => a j.succ) (fun j => b j.succ), ab_neg_add_distrib]
      rw [A.add_assoc (a ⟨0, _⟩), ← A.add_assoc (b ⟨0, _⟩) (A.neg _),
          A.add_comm (b ⟨0, _⟩) (A.neg _), A.add_assoc (A.neg _), ← A.add_assoc (a ⟨0, _⟩)]

private theorem altSum_neg (A : AbGroup) : ∀ {k : Nat} (a : Fin k → A.Carrier),
    altSum A (fun i => A.neg (a i)) = A.neg (altSum A a)
  | 0, _ => (ab_neg_zero A).symm
  | _ + 1, a => by
      dsimp only [altSum]
      rw [altSum_neg A (fun j => a j.succ), ab_neg_add_distrib]

private theorem altSum_map {A B : AbGroup} (φ : AbHom A B) :
    ∀ {k : Nat} (a : Fin k → A.Carrier),
      φ.toFun (altSum A a) = altSum B (fun i => φ.toFun (a i))
  | 0, _ => abHom_map_zero φ
  | _ + 1, a => by
      dsimp only [altSum]
      rw [φ.map_add, abHom_map_neg, altSum_map φ (fun j => a j.succ)]

private theorem altSum_act {G : Grp} (M : GrpMod G) (g : G.Carrier) :
    ∀ {k : Nat} (a : Fin k → M.ab.Carrier),
      M.act g (altSum M.ab a) = altSum M.ab (fun i => M.act g (a i))
  | 0, _ => grpMod_act_zero M g
  | _ + 1, a => by
      dsimp only [altSum]
      rw [M.act_add, grpMod_act_neg, altSum_act M g (fun j => a j.succ)]

private theorem altSum_congr (A : AbGroup) {k : Nat} {a b : Fin k → A.Carrier}
    (h : ∀ i, a i = b i) : altSum A a = altSum A b := by
  rw [funext h]

/-- Simplicial cancellation: `sum_i (-1)^i sum_j (-1)^j M(i, j) = 0` whenever
`M(i, j) = M(j.succ, i)` for all `i <= j`. -/
private theorem altSum_simplicial_zero (A : AbGroup) :
    ∀ (k : Nat) (M : Fin (k + 1) → Fin k → A.Carrier),
      (∀ (i : Fin (k + 1)) (j : Fin k) (h : i.val ≤ j.val),
        M i j = M j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩) →
      altSum A (fun i => altSum A (fun j => M i j)) = A.zero
  | 0, _, _ => by
      dsimp only [altSum]
      rw [ab_neg_zero, A.zero_add]
  | k + 1, M, hsym => by
      have hstep :
          altSum A (fun i : Fin (k + 2) => altSum A (fun j : Fin (k + 1) => M i j)) =
          A.add (altSum A (fun j : Fin (k + 1) => M ⟨0, Nat.zero_lt_succ (k + 1)⟩ j))
            (A.neg (altSum A (fun i' : Fin (k + 1) =>
              A.add (M i'.succ ⟨0, Nat.zero_lt_succ k⟩)
                (A.neg (altSum A (fun j' : Fin k => M i'.succ j'.succ)))))) := rfl
      rw [hstep, altSum_add, altSum_neg, ab_neg_add_distrib, ab_neg_neg]
      have hrow0 : (fun j : Fin (k + 1) => M ⟨0, Nat.zero_lt_succ (k + 1)⟩ j) =
          (fun i' : Fin (k + 1) => M i'.succ ⟨0, Nat.zero_lt_succ k⟩) := by
        funext j
        exact hsym ⟨0, Nat.zero_lt_succ (k + 1)⟩ j (Nat.zero_le j.val)
      rw [hrow0, ← A.add_assoc, A.add_neg, A.zero_add]
      exact altSum_simplicial_zero A k (fun i' j' => M i'.succ j'.succ) (fun i' j' hij => by
        have h := hsym i'.succ j'.succ (Nat.succ_le_succ hij)
        exact h)

private theorem skipFin_comm {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2))
    (hij : i.val ≤ j.val) (t : Fin (n + 1)) :
    skipFin i (skipFin j t) =
      skipFin j.succ (skipFin ⟨i.val, Nat.lt_of_le_of_lt hij j.isLt⟩ t) := by
  apply Fin.ext
  have hjv : j.succ.val = j.val + 1 := rfl
  unfold skipFin
  dsimp only
  if htj : t.val < j.val then
    rw [dif_pos htj]
    if hti : t.val < i.val then
      rw [dif_pos hti, dif_pos hti, dif_pos (by dsimp only; omega)]
    else
      rw [dif_neg hti, dif_neg hti, dif_pos (by dsimp only; omega)]
  else
    rw [dif_neg htj]
    have hti : ¬ (t.val < i.val) := by omega
    rw [dif_neg hti, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega)]

/-! ## Section 2: Homogeneous Cech Complex, Inhomogeneous Bar Complex & Exact Isomorphism -/

private def cechComplex (G : Grp) (M : GrpMod G) : CochainComplexOn (cechAb G M) where
  d n :=
    { toFun := fun F =>
        ⟨cechDiffFun G M n F, fun g x => by
          dsimp only [cechDiffFun]
          rw [altSum_act]
          apply altSum_congr
          intro i
          exact F.2 g (fun j => x (skipFin i j))⟩
      map_add := fun F1 F2 => by
        apply Subtype.ext
        funext x
        dsimp only [cechAb, cechDiffFun]
        exact altSum_add M.ab _ _ }
  d_sq n F := by
    apply Subtype.ext
    change (fun x => cechDiffFun G M (n + 1) _ x) = (fun _ => M.ab.zero)
    funext x
    dsimp only [cechDiffFun]
    exact altSum_simplicial_zero M.ab (n + 2)
      (fun i j => F.1 (fun t => x (skipFin i (skipFin j t))))
      (fun i j hij => by
        apply congrArg F.1
        funext t
        exact congrArg x (skipFin_comm i j hij t))

/-- Prefix product `g_0 * ... * g_{k-1}` for `g : Fin n -> G`. -/
private def prefixProd (G : Grp) {n : Nat} (g : Fin n → G.Carrier) : ∀ (k : Nat), k < n + 1 → G.Carrier
  | 0, _ => G.one
  | k + 1, hk => G.mul (prefixProd G g k (Nat.lt_of_succ_lt hk)) (g ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

private theorem prefixProd_inv_next (G : Grp) {n : Nat} (g : Fin n → G.Carrier) (j : Fin n) :
    G.mul (G.inv (prefixProd G g j.val (Nat.lt_succ_of_lt j.isLt)))
          (prefixProd G g (j.val + 1) (Nat.succ_lt_succ j.isLt)) = g j := by
  dsimp only [prefixProd]
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private theorem prefixProd_of_ratios (G : Grp) {n : Nat} (x : Fin (n + 1) → G.Carrier) :
    ∀ (k : Nat) (hk : k < n + 1),
      prefixProd G (fun j : Fin n =>
        G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
              (x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) k hk =
      G.mul (G.inv (x ⟨0, Nat.zero_lt_succ n⟩)) (x ⟨k, hk⟩)
  | 0, _ => (G.inv_mul (x ⟨0, Nat.zero_lt_succ n⟩)).symm
  | k + 1, hk => by
      dsimp only [prefixProd]
      rw [prefixProd_of_ratios G x k (Nat.lt_of_succ_lt hk),
          G.mul_assoc, ← G.mul_assoc (x ⟨k, _⟩), G.mul_inv, G.one_mul]

/-- Forward map `inhomToHom : Bar^n(G, M) -> Cech^n(G, M)`. -/
private def inhomToHom (G : Grp) (M : GrpMod G) (n : Nat) :
    AbHom (barAb G M n) (cechAb G M n) where
  toFun f :=
    ⟨fun x =>
      M.act (x ⟨0, Nat.zero_lt_succ n⟩)
        (f (fun j => G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                           (x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))),
     fun g x => by
      dsimp only
      rw [M.act_mul]
      apply congrArg (M.act g)
      apply congrArg (M.act (x ⟨0, Nat.zero_lt_succ n⟩))
      apply congrArg f
      funext j
      rw [grp_inv_mul_rev, G.mul_assoc, ← G.mul_assoc (G.inv g) g, G.inv_mul, G.one_mul]⟩
  map_add f1 f2 := by
    apply Subtype.ext
    funext x
    dsimp only [barAb, cechAb]
    exact M.act_add _ _ _

/-- Backward map `homToInhom : Cech^n(G, M) -> Bar^n(G, M)`. -/
private def homToInhom (G : Grp) (M : GrpMod G) (n : Nat) :
    AbHom (cechAb G M n) (barAb G M n) where
  toFun F g := F.1 (fun k => prefixProd G g k.val k.isLt)
  map_add _ _ := rfl

private theorem homToInhom_inhomToHom (G : Grp) (M : GrpMod G) (n : Nat) (f : BarCochain G M n) :
    (homToInhom G M n).toFun ((inhomToHom G M n).toFun f) = f := by
  funext g
  dsimp only [homToInhom, inhomToHom, prefixProd]
  rw [M.act_one]
  congr 1
  funext j
  exact prefixProd_inv_next G g j

private theorem inhomToHom_homToInhom (G : Grp) (M : GrpMod G) (n : Nat) (F : CechCochain G M n) :
    (inhomToHom G M n).toFun ((homToInhom G M n).toFun F) = F := by
  apply Subtype.ext
  change (fun x => _) = F.1
  funext x
  dsimp only [inhomToHom, homToInhom]
  have hr : (fun k : Fin (n + 1) =>
      prefixProd G (fun j : Fin n =>
        G.mul (G.inv (x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
              (x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) k.val k.isLt) =
      (fun k : Fin (n + 1) => G.mul (G.inv (x ⟨0, Nat.zero_lt_succ n⟩)) (x k)) := by
    funext k
    exact prefixProd_of_ratios G x k.val k.isLt
  rw [hr, F.2 (G.inv (x ⟨0, Nat.zero_lt_succ n⟩)) x, ← M.act_mul, G.mul_inv, M.act_one]

private theorem inhomToHom_diff_comm (G : Grp) (M : GrpMod G) (n : Nat) (f : BarCochain G M n) :
    ((cechComplex G M).d n).toFun ((inhomToHom G M n).toFun f) =
      (inhomToHom G M (n + 1)).toFun (barDiffFun G M n f) := by
  apply Subtype.ext
  funext x
  dsimp only [cechComplex, cechDiffFun, inhomToHom, barDiffFun]
  rw [altSum_act]
  apply altSum_congr
  intro i
  if hi0 : i.val = 0 then
    rw [dif_pos hi0]
    have hs0 : skipFin i ⟨0, Nat.zero_lt_succ n⟩ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := by
      unfold skipFin
      rw [dif_neg (by omega)]
    rw [hs0, ← M.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul]
    congr 1
    congr 1
    funext j
    have hsj1 : skipFin i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt j.isLt)⟩ := by
      unfold skipFin; rw [dif_neg (by dsimp only; omega)]
    have hsj2 : skipFin i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨j.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩ := by
      unfold skipFin; rw [dif_neg (by dsimp only; omega)]
    rw [hsj1, hsj2]
    rfl
  else
    rw [dif_neg hi0]
    have hs0 : skipFin i ⟨0, Nat.zero_lt_succ n⟩ = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := by
      unfold skipFin; rw [dif_pos (by dsimp only; omega)]
    rw [hs0]
    congr 1
    if hilast : i.val = n + 1 then
      rw [dif_pos hilast]
      congr 1
      funext j
      have hj := j.isLt
      have hsj1 : skipFin i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ := by
        unfold skipFin; rw [dif_pos (by dsimp only; omega)]
      have hsj2 : skipFin i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩ := by
        unfold skipFin; rw [dif_pos (by dsimp only; omega)]
      rw [hsj1, hsj2]
    else
      rw [dif_neg hilast]
      congr 1
      funext j
      have hj := j.isLt
      if hlt : j.val + 1 < i.val then
        rw [dif_pos hlt]
        have hsj1 : skipFin i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ := by
          unfold skipFin; rw [dif_pos (by dsimp only; omega)]
        have hsj2 : skipFin i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩ := by
          unfold skipFin; rw [dif_pos (by dsimp only; omega)]
        rw [hsj1, hsj2]
      else
        rw [dif_neg hlt]
        if heq : j.val + 1 = i.val then
          rw [dif_pos heq]
          have hsj1 : skipFin i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ := by
            unfold skipFin; rw [dif_pos (by dsimp only; omega)]
          have hsj2 : skipFin i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨j.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩ := by
            unfold skipFin; rw [dif_neg (by dsimp only; omega)]
          rw [hsj1, hsj2, G.mul_assoc, ← G.mul_assoc (x ⟨j.val + 1, _⟩), G.mul_inv, G.one_mul]
        else
          rw [dif_neg heq]
          have hsj1 : skipFin i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = ⟨j.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ j.isLt)⟩ := by
            unfold skipFin; rw [dif_neg (by dsimp only; omega)]
          have hsj2 : skipFin i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = ⟨j.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt)⟩ := by
            unfold skipFin; rw [dif_neg (by dsimp only; omega)]
          rw [hsj1, hsj2]

private def barComplex (G : Grp) (M : GrpMod G) : CochainComplexOn (barAb G M) where
  d n :=
    { toFun := barDiffFun G M n
      map_add := fun f1 f2 => by
        funext g
        dsimp only [barAb, barDiffFun]
        have h := altSum_add M.ab
          (fun i : Fin (n + 2) =>
            if _ : i.val = 0 then M.act (g ⟨0, Nat.zero_lt_succ n⟩) (f1 (fun j => g j.succ))
            else if _ : i.val = n + 1 then f1 (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            else f1 (fun j =>
              if _ : j.val + 1 < i.val then g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              else if _ : j.val + 1 = i.val then G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              else g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
          (fun i : Fin (n + 2) =>
            if _ : i.val = 0 then M.act (g ⟨0, Nat.zero_lt_succ n⟩) (f2 (fun j => g j.succ))
            else if _ : i.val = n + 1 then f2 (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            else f2 (fun j =>
              if _ : j.val + 1 < i.val then g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              else if _ : j.val + 1 = i.val then G.mul (g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              else g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
        rw [← h]
        apply altSum_congr
        intro i
        split
        · exact M.act_add _ _ _
        · split <;> rfl }
  d_sq n f := by
    have h1 : ((cechComplex G M).d (n + 1)).toFun ((inhomToHom G M (n + 1)).toFun (barDiffFun G M n f)) =
        (inhomToHom G M (n + 2)).toFun (barDiffFun G M (n + 1) (barDiffFun G M n f)) :=
      inhomToHom_diff_comm G M (n + 1) (barDiffFun G M n f)
    rw [← inhomToHom_diff_comm G M n f, (cechComplex G M).d_sq n] at h1
    have h2 := congrArg (homToInhom G M (n + 2)).toFun h1.symm
    exact (homToInhom_inhomToHom G M (n + 2) _).symm.trans (h2.trans (abHom_map_zero _))

private def barCechIso (G : Grp) (M : GrpMod G) :
    CochainIso (barComplex G M).toCC (cechComplex G M).toCC where
  toMap :=
    { f := inhomToHom G M
      comm := fun n f => inhomToHom_diff_comm G M n f }
  invMap :=
    { f := homToInhom G M
      comm := fun n F => by
        have h := inhomToHom_diff_comm G M n ((homToInhom G M n).toFun F)
        rw [inhomToHom_homToInhom G M n F] at h
        have h2 := congrArg (homToInhom G M (n + 1)).toFun h
        exact (homToInhom_inhomToHom G M (n + 1) _).symm.trans h2.symm }
  left_inv := homToInhom_inhomToHom G M
  right_inv := inhomToHom_homToInhom G M

/-! ## Section 3: Bicomplexes, Total Complex, Edge Map & Cartan-Leray Inflation -/

private def vertKerAb (K : FirstQuadBicomplex) (p : Nat) : AbGroup where
  Carrier := { x : (K.obj p 0).Carrier // (K.dv p 0).toFun x = (K.obj p 1).zero }
  zero := ⟨(K.obj p 0).zero, abHom_map_zero (K.dv p 0)⟩
  add a b := ⟨(K.obj p 0).add a.1 b.1, by
    rw [(K.dv p 0).map_add, a.2, b.2, (K.obj p 1).zero_add]⟩
  neg a := ⟨(K.obj p 0).neg a.1, by
    rw [abHom_map_neg, a.2, ab_neg_zero]⟩
  add_assoc a b c := Subtype.ext ((K.obj p 0).add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext ((K.obj p 0).add_comm a.1 b.1)
  zero_add a := Subtype.ext ((K.obj p 0).zero_add a.1)
  add_neg a := Subtype.ext ((K.obj p 0).add_neg a.1)

private def vertKerComplex (K : FirstQuadBicomplex) : CochainComplex where
  obj := vertKerAb K
  d p :=
    { toFun := fun a => ⟨(K.dh p 0).toFun a.1, by
        rw [K.comm p 0 a.1, a.2, abHom_map_zero]⟩
      map_add := fun a b => Subtype.ext ((K.dh p 0).map_add a.1 b.1) }
  d_sq p a := Subtype.ext (K.dh_sq p 0 a.1)

private def totAb (K : FirstQuadBicomplex) (n : Nat) : AbGroup where
  Carrier := TotObj K n
  zero := fun p q _ => (K.obj p q).zero
  add x y := fun p q hpq => (K.obj p q).add (x p q hpq) (y p q hpq)
  neg x := fun p q hpq => (K.obj p q).neg (x p q hpq)
  add_assoc a b c := funext fun p => funext fun q => funext fun hpq =>
    (K.obj p q).add_assoc (a p q hpq) (b p q hpq) (c p q hpq)
  add_comm a b := funext fun p => funext fun q => funext fun hpq =>
    (K.obj p q).add_comm (a p q hpq) (b p q hpq)
  zero_add a := funext fun p => funext fun q => funext fun hpq =>
    (K.obj p q).zero_add (a p q hpq)
  add_neg a := funext fun p => funext fun q => funext fun hpq =>
    (K.obj p q).add_neg (a p q hpq)

private def signedDv (K : FirstQuadBicomplex) (p q : Nat) (a : (K.obj p q).Carrier) :
    (K.obj p (q + 1)).Carrier :=
  if p % 2 = 0 then (K.dv p q).toFun a else (K.obj p (q + 1)).neg ((K.dv p q).toFun a)

private theorem signedDv_add (K : FirstQuadBicomplex) (p q : Nat) (a b : (K.obj p q).Carrier) :
    signedDv K p q ((K.obj p q).add a b) =
      (K.obj p (q + 1)).add (signedDv K p q a) (signedDv K p q b) := by
  unfold signedDv
  split
  · exact (K.dv p q).map_add a b
  · rw [(K.dv p q).map_add, ab_neg_add_distrib]

private theorem signedDv_zero (K : FirstQuadBicomplex) (p q : Nat) :
    signedDv K p q (K.obj p q).zero = (K.obj p (q + 1)).zero := by
  unfold signedDv
  split
  · exact abHom_map_zero (K.dv p q)
  · rw [abHom_map_zero, ab_neg_zero]

private theorem signedDv_sq (K : FirstQuadBicomplex) (p q : Nat) (a : (K.obj p q).Carrier) :
    signedDv K p (q + 1) (signedDv K p q a) = (K.obj p (q + 2)).zero := by
  unfold signedDv
  split
  · exact K.dv_sq p q a
  · rw [abHom_map_neg, K.dv_sq p q a, ab_neg_zero, ab_neg_zero]

private theorem dh_signedDv_add_signedDv_dh (K : FirstQuadBicomplex) (p q : Nat)
    (a : (K.obj p q).Carrier) :
    (K.obj (p + 1) (q + 1)).add
      ((K.dh p (q + 1)).toFun (signedDv K p q a))
      (signedDv K (p + 1) q ((K.dh p q).toFun a)) = (K.obj (p + 1) (q + 1)).zero := by
  unfold signedDv
  if hp : p % 2 = 0 then
    have hp1 : ¬ ((p + 1) % 2 = 0) := by omega
    rw [if_pos hp, if_neg hp1, K.comm p q a, (K.obj (p + 1) (q + 1)).add_neg]
  else
    have hp1 : (p + 1) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp1, abHom_map_neg, K.comm p q a, ab_neg_add]

private def totDiffFun (K : FirstQuadBicomplex) (n : Nat) (x : TotObj K n) : TotObj K (n + 1) :=
  fun p q hpq =>
    let hPart := match p, hpq with
      | 0, _ => (K.obj 0 q).zero
      | p' + 1, hpq => (K.dh p' q).toFun (x p' q (by omega))
    let vPart := match q, hpq with
      | 0, _ => (K.obj p 0).zero
      | q' + 1, hpq => signedDv K p q' (x p q' (by omega))
    (K.obj p q).add hPart vPart

private def totComplex (K : FirstQuadBicomplex) : CochainComplex where
  obj := totAb K
  d n :=
    { toFun := totDiffFun K n
      map_add := fun x y => by
        funext p q hpq
        dsimp only [totAb, totDiffFun]
        cases p with
        | zero =>
            cases q with
            | zero => omega
            | succ q' =>
                dsimp only
                rw [(K.obj 0 (q' + 1)).zero_add, (K.obj 0 (q' + 1)).zero_add,
                    (K.obj 0 (q' + 1)).zero_add, signedDv_add]
        | succ p' =>
            cases q with
            | zero =>
                dsimp only
                rw [ab_add_zero, ab_add_zero, ab_add_zero, (K.dh p' 0).map_add]
            | succ q' =>
                dsimp only
                rw [(K.dh p' (q' + 1)).map_add, signedDv_add]
                let A := K.obj (p' + 1) (q' + 1)
                rw [A.add_assoc ((K.dh p' (q' + 1)).toFun (x p' (q' + 1) _)),
                    ← A.add_assoc ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)),
                    A.add_comm ((K.dh p' (q' + 1)).toFun (y p' (q' + 1) _)) (signedDv K (p' + 1) q' (x (p' + 1) q' _)),
                    A.add_assoc (signedDv K (p' + 1) q' (x (p' + 1) q' _)),
                    ← A.add_assoc ((K.dh p' (q' + 1)).toFun (x p' (q' + 1) _))] }
  d_sq n x := by
    funext p q hpq
    dsimp only [totAb, totDiffFun]
    cases p with
    | zero =>
        cases q with
        | zero => omega
        | succ q' =>
            cases q' with
            | zero => omega
            | succ q'' =>
                dsimp only
                rw [(K.obj 0 (q'' + 2)).zero_add, (K.obj 0 (q'' + 1)).zero_add, signedDv_sq]
    | succ p' =>
        cases p' with
        | zero =>
            cases q with
            | zero => omega
            | succ q' =>
                cases q' with
                | zero =>
                    dsimp only
                    rw [(K.obj 0 1).zero_add, ab_add_zero, dh_signedDv_add_signedDv_dh]
                | succ q'' =>
                    dsimp only
                    rw [(K.obj 0 (q'' + 2)).zero_add, signedDv_add, signedDv_sq, ab_add_zero,
                        dh_signedDv_add_signedDv_dh]
        | succ p'' =>
            cases q with
            | zero =>
                dsimp only
                rw [ab_add_zero, ab_add_zero, K.dh_sq]
            | succ q' =>
                cases q' with
                | zero =>
                    dsimp only
                    rw [ab_add_zero, (K.dh (p'' + 1) 1).map_add, K.dh_sq,
                        (K.obj (p'' + 2) 1).zero_add, dh_signedDv_add_signedDv_dh]
                | succ q'' =>
                    dsimp only
                    rw [(K.dh (p'' + 1) (q'' + 2)).map_add, K.dh_sq,
                        (K.obj (p'' + 2) (q'' + 2)).zero_add, signedDv_add, signedDv_sq,
                        ab_add_zero, dh_signedDv_add_signedDv_dh]

private def edgeMap (K : FirstQuadBicomplex) : CochainMap (vertKerComplex K) (totComplex K) where
  f n :=
    { toFun := fun a p q hpq =>
        match q, hpq with
        | 0, rfl => a.1
        | _ + 1, _ => (K.obj p _).zero
      map_add := fun a b => by
        funext p q hpq
        cases q with
        | zero =>
            cases hpq
            rfl
        | succ q' =>
            dsimp only [totAb]
            exact ((K.obj p (q' + 1)).zero_add _).symm }
  comm n a := by
    funext p q hpq
    dsimp only [totComplex, vertKerComplex, totDiffFun]
    cases q with
    | zero =>
        cases hpq
        dsimp only
        rw [ab_add_zero]
    | succ q' =>
        cases q' with
        | zero =>
            cases p with
            | zero =>
                dsimp only
                have h0 : n = 0 := by omega
                subst h0
                rw [(K.obj 0 1).zero_add]
                unfold signedDv
                rw [if_pos rfl, a.2]
            | succ p' =>
                dsimp only
                have h1 : p' + 1 = n := by omega
                subst h1
                rw [abHom_map_zero, (K.obj (p' + 1) 1).zero_add]
                unfold signedDv
                split
                · exact a.2
                · rw [a.2, ab_neg_zero]
        | succ q'' =>
            cases p with
            | zero =>
                dsimp only
                rw [(K.obj 0 (q'' + 2)).zero_add, signedDv_zero]
            | succ p' =>
                dsimp only
                rw [abHom_map_zero, signedDv_zero, (K.obj (p' + 1) (q'' + 2)).zero_add]

private def cartanLeray (G : Grp) (I : GrpModComplex G) :
    FirstQuadBicomplexOn (fun p q => barAb G (I.obj q) p) where
  dh p q := (barComplex G (I.obj q)).d p
  dv p q :=
    { toFun := fun f g => (I.d q).toAbHom.toFun (f g)
      map_add := fun f1 f2 => funext fun g => (I.d q).toAbHom.map_add (f1 g) (f2 g) }
  dh_sq p q f := (barComplex G (I.obj q)).d_sq p f
  dv_sq p q f := funext fun g => I.d_sq q (f g)
  comm p q f := by
    funext g
    dsimp only [barComplex, barDiffFun]
    rw [altSum_map (I.d q).toAbHom]
    apply altSum_congr
    intro i
    split
    · exact (I.d q).map_act _ _
    · split <;> rfl

private def inflationBicomplex {G' G : Grp} (phi : GrpHom G' G) (I : GrpModComplex G) :
    BicomplexMap (cartanLeray G I).toBC (cartanLeray G' (restrictModComplex phi I)).toBC where
  f p q :=
    { toFun := fun f g => f (fun i => phi.toFun (g i))
      map_add := fun _ _ => rfl }
  comm_h p q f := by
    funext g
    dsimp only [FirstQuadBicomplexOn.toBC, cartanLeray, barComplex, barDiffFun,
      restrictModComplex, restrictMod]
    apply altSum_congr
    intro i
    split
    · rfl
    · split
      · rfl
      · congr 1
        funext j
        split
        · rfl
        · split
          · exact phi.map_mul _ _
          · rfl
  comm_v _ _ _ := rfl

private def bcVertKerMap {K L : FirstQuadBicomplex} (Φ : BicomplexMap K L) :
    CochainMap (vertKerComplex K) (vertKerComplex L) where
  f p :=
    { toFun := fun a => ⟨(Φ.f p 0).toFun a.1, by
        rw [Φ.comm_v p 0 a.1, a.2, abHom_map_zero]⟩
      map_add := fun a b => Subtype.ext ((Φ.f p 0).map_add a.1 b.1) }
  comm p a := Subtype.ext (Φ.comm_h p 0 a.1)

private def bcTotMap {K L : FirstQuadBicomplex} (Φ : BicomplexMap K L) :
    CochainMap (totComplex K) (totComplex L) where
  f n :=
    { toFun := fun x p q hpq => (Φ.f p q).toFun (x p q hpq)
      map_add := fun x y => funext fun p => funext fun q => funext fun hpq =>
        (Φ.f p q).map_add (x p q hpq) (y p q hpq) }
  comm n x := by
    funext p q hpq
    dsimp only [totComplex, totDiffFun]
    rw [(Φ.f p q).map_add]
    congr 1
    · cases p with
      | zero => exact (abHom_map_zero (Φ.f 0 q)).symm
      | succ p' => exact Φ.comm_h p' q (x p' q (by omega))
    · cases q with
      | zero => exact (abHom_map_zero (Φ.f p 0)).symm
      | succ q' =>
          unfold signedDv
          split
          · exact Φ.comm_v p q' (x p q' (by omega))
          · dsimp only
            rw [Φ.comm_v p q' (x p q' (by omega)), ← abHom_map_neg]

private theorem bcTotMap_edgeMap_comm {K L : FirstQuadBicomplex} (Φ : BicomplexMap K L)
    (n : Nat) (c : Cohomology (vertKerComplex K) n) :
    cohomologyMap (bcTotMap Φ) n (cohomologyMap (edgeMap K) n c) =
      cohomologyMap (edgeMap L) n (cohomologyMap (bcVertKerMap Φ) n c) := by
  induction c using Quot.ind with | _ z =>
  apply congrArg (Quot.mk (Cohomologous (totComplex L) n))
  apply Subtype.ext
  funext p q hpq
  dsimp only [bcTotMap, edgeMap, bcVertKerMap]
  cases q with
  | zero =>
      cases hpq
      rfl
  | succ q' =>
      exact abHom_map_zero (Φ.f p (q' + 1))

/-! ## Section 4: Hochschild-Serre Five-Term Exact Sequence (Part 3) -/

private theorem cohomologous_refl (C : CochainComplex) (n : Nat) (z : Cocycle C n) :
    Cohomologous C n z z := by
  cases n with
  | zero => rfl
  | succ k =>
      exact ⟨(C.obj k).zero, by rw [abHom_map_zero, (C.obj (k + 1)).add_neg]⟩

private theorem cohomologous_symm (C : CochainComplex) (n : Nat) {z1 z2 : Cocycle C n}
    (h : Cohomologous C n z1 z2) : Cohomologous C n z2 z1 := by
  cases n with
  | zero => exact h.symm
  | succ k =>
      rcases h with ⟨b, hb⟩
      refine ⟨(C.obj k).neg b, ?_⟩
      rw [abHom_map_neg, hb, ab_neg_add_distrib, ab_neg_neg, (C.obj (k + 1)).add_comm]

private theorem cohomologous_trans (C : CochainComplex) (n : Nat) {z1 z2 z3 : Cocycle C n}
    (h12 : Cohomologous C n z1 z2) (h23 : Cohomologous C n z2 z3) :
    Cohomologous C n z1 z3 := by
  cases n with
  | zero => exact h12.trans h23
  | succ k =>
      rcases h12 with ⟨b1, hb1⟩
      rcases h23 with ⟨b2, hb2⟩
      refine ⟨(C.obj k).add b1 b2, ?_⟩
      rw [(C.d k).map_add, hb1, hb2]
      let A := C.obj (k + 1)
      rw [A.add_assoc z1.1, ← A.add_assoc (A.neg z2.1) z2.1, ab_neg_add, A.zero_add]

private theorem cohomology_exact {C : CochainComplex} {n : Nat} {z1 z2 : Cocycle C n}
    (h : Quot.mk (Cohomologous C n) z1 = Quot.mk (Cohomologous C n) z2) :
    Cohomologous C n z1 z2 := by
  let P : Cohomology C n → Prop :=
    Quot.lift (fun z => Cohomologous C n z1 z)
      (fun _ _ hab => propext ⟨fun h1a => cohomologous_trans C n h1a hab,
                               fun h1b => cohomologous_trans C n h1b (cohomologous_symm C n hab)⟩)
  exact Eq.mp (congrArg P h) (cohomologous_refl C n z1)

private def res1 (K : FirstQuadBicomplex) : Cohomology (totComplex K) 1 → E201 K :=
  fun u =>
    ⟨Quot.lift
      (fun z => Quot.mk (Cohomologous (colComplex K 0) 1)
        ⟨z.1 0 1 rfl, by
          have h02 := congrFun (congrFun (congrFun z.2 0) 2) rfl
          dsimp only [totComplex, totAb, totDiffFun, signedDv] at h02
          rw [(K.obj 0 2).zero_add, if_pos rfl] at h02
          exact h02⟩)
      (fun z1 z2 h => by
        rcases h with ⟨b, hb⟩
        apply Quot.sound
        refine ⟨b 0 0 rfl, ?_⟩
        have h01 := congrFun (congrFun (congrFun hb 0) 1) rfl
        dsimp only [totComplex, totAb, totDiffFun, signedDv] at h01
        rw [(K.obj 0 1).zero_add, if_pos rfl] at h01
        exact h01) u,
     by
      induction u using Quot.ind with | _ z =>
      apply Quot.sound
      refine ⟨z.1 1 0 rfl, ?_⟩
      have h11 := congrFun (congrFun (congrFun z.2 1) 1) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv] at h11
      rw [if_neg (by decide)] at h11
      have heq := ab_eq_of_add_neg_zero (K.obj 1 1) h11
      dsimp only [colComplex]
      rw [ab_neg_zero, ab_add_zero]
      exact heq.symm⟩

/-- Transgression relation `d_2^{0,1}(c) = z` directly on `K^{p,q}`. -/
private def transgressionRel (K : FirstQuadBicomplex) (c : E201 K)
    (z : Cohomology (vertKerComplex K) 2) : Prop :=
  ∃ (y : Cocycle (colComplex K 0) 1) (w : (K.obj 1 0).Carrier)
    (hw : (K.dv 1 0).toFun w = (K.dh 0 1).toFun y.1),
    Quot.mk (Cohomologous (colComplex K 0) 1) y = c.1 ∧
    z = Quot.mk (Cohomologous (vertKerComplex K) 2)
      ⟨⟨(K.dh 1 0).toFun w, by rw [K.comm 1 0 w, hw]; exact K.dh_sq 0 1 y.1⟩,
       Subtype.ext (K.dh_sq 1 0 w)⟩

private theorem part3_five_term (K : FirstQuadBicomplex) :
    let a0 := cohomologyMap (edgeMap K) 0
    let a1 := cohomologyMap (edgeMap K) 1
    let a2 := cohomologyMap (edgeMap K) 2
    (∀ x y, a0 x = a0 y → x = y) ∧
    (∀ y, ∃ x, a0 x = y) ∧
    (∀ x y, a1 x = a1 y → x = y) ∧
    (∀ u, (∃ x, a1 x = u) ↔ (res1 K u).1 = cohZero (colComplex K 0) 1) ∧
    (∀ c : E201 K, ∃ z : Cohomology (vertKerComplex K) 2,
      transgressionRel K c z ∧ ∀ z', transgressionRel K c z' → z' = z) ∧
    (∀ c : E201 K, (∃ u, res1 K u = c) ↔
      transgressionRel K c (cohZero (vertKerComplex K) 2)) ∧
    (∀ z : Cohomology (vertKerComplex K) 2,
      a2 z = cohZero (totComplex K) 2 ↔ ∃ c : E201 K, transgressionRel K c z) ∧
    ((∀ c : Cohomology (colComplex K 0) 1, c = cohZero (colComplex K 0) 1) →
      (∀ u, ∃ x, a1 x = u) ∧ (∀ z1 z2, a2 z1 = a2 z2 → z1 = z2)) := by
  intro a0 a1 a2
  -- (3a) a0 injective & surjective
  have ha0_inj : ∀ x y, a0 x = a0 y → x = y := by
    intro x y
    induction x using Quot.ind with | _ zx =>
    induction y using Quot.ind with | _ zy =>
    intro heq
    have h0 := cohomology_exact heq
    have h00 := congrFun (congrFun (congrFun h0 0) 0) rfl
    apply Quot.sound
    exact Subtype.ext h00
  have ha0_surj : ∀ y, ∃ x, a0 x = y := by
    intro y
    induction y using Quot.ind with | _ zy =>
    have hdv : (K.dv 0 0).toFun (zy.1 0 0 rfl) = (K.obj 0 1).zero := by
      have h01 := congrFun (congrFun (congrFun zy.2 0) 1) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv] at h01
      rw [(K.obj 0 1).zero_add, if_pos rfl] at h01
      exact h01
    have hdh : (K.dh 0 0).toFun (zy.1 0 0 rfl) = (K.obj 1 0).zero := by
      have h10 := congrFun (congrFun (congrFun zy.2 1) 0) rfl
      dsimp only [totComplex, totAb, totDiffFun] at h10
      rw [ab_add_zero] at h10
      exact h10
    refine ⟨Quot.mk _ ⟨⟨zy.1 0 0 rfl, hdv⟩, Subtype.ext hdh⟩, ?_⟩
    apply Quot.sound
    funext p q hpq
    cases p with
    | zero =>
        cases q with
        | zero => rfl
        | succ _ => omega
    | succ _ => omega
  -- (3b) a1 injective & im(a1) = ker(res1)
  have ha1_inj : ∀ x y, a1 x = a1 y → x = y := by
    intro x y
    induction x using Quot.ind with | _ zx =>
    induction y using Quot.ind with | _ zy =>
    intro heq
    rcases cohomology_exact heq with ⟨b, hb⟩
    have h01 := congrFun (congrFun (congrFun hb 0) 1) rfl
    dsimp only [totComplex, totAb, totDiffFun, signedDv, edgeMap] at h01
    rw [(K.obj 0 1).zero_add, if_pos rfl, ab_neg_zero, (K.obj 0 1).zero_add] at h01
    have h10 := congrFun (congrFun (congrFun hb 1) 0) rfl
    dsimp only [totComplex, totAb, totDiffFun, edgeMap] at h10
    rw [ab_add_zero] at h10
    apply Quot.sound
    refine ⟨⟨b 0 0 rfl, h01⟩, Subtype.ext h10⟩
  have him_a1 : ∀ u, (∃ x, a1 x = u) ↔ (res1 K u).1 = cohZero (colComplex K 0) 1 := by
    intro u
    induction u using Quot.ind with | _ zu =>
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quot.ind with | _ zx =>
      apply Quot.sound
      exact ⟨(K.obj 0 0).zero, by
        dsimp only [colComplex, edgeMap]
        rw [abHom_map_zero, ab_neg_zero, (K.obj 0 1).zero_add]⟩
    · intro hres
      rcases cohomology_exact hres with ⟨b0, hb0⟩
      change (K.obj 0 0).Carrier at b0
      dsimp only [colComplex] at hb0
      rw [ab_neg_zero, ab_add_zero] at hb0
      let x10 : (K.obj 1 0).Carrier :=
        (K.obj 1 0).add (zu.1 1 0 rfl) ((K.obj 1 0).neg ((K.dh 0 0).toFun b0))
      have hdv_x10 : (K.dv 1 0).toFun x10 = (K.obj 1 1).zero := by
        dsimp only [x10]
        rw [(K.dv 1 0).map_add, abHom_map_neg, K.comm 0 0 b0, hb0]
        have h11 := congrFun (congrFun (congrFun zu.2 1) 1) rfl
        dsimp only [totComplex, totAb, totDiffFun, signedDv] at h11
        rw [if_neg (by decide)] at h11
        have heq := ab_eq_of_add_neg_zero (K.obj 1 1) h11
        rw [← heq, (K.obj 1 1).add_neg]
      have hdh_x10 : (K.dh 1 0).toFun x10 = (K.obj 2 0).zero := by
        dsimp only [x10]
        rw [(K.dh 1 0).map_add, abHom_map_neg, K.dh_sq 0 0 b0, ab_neg_zero, ab_add_zero]
        have h20 := congrFun (congrFun (congrFun zu.2 2) 0) rfl
        dsimp only [totComplex, totAb, totDiffFun] at h20
        rw [ab_add_zero] at h20
        exact h20
      refine ⟨Quot.mk _ ⟨⟨x10, hdv_x10⟩, Subtype.ext hdh_x10⟩, ?_⟩
      apply Quot.sound
      refine ⟨(fun p q (hpq : p + q = 0) =>
        match p, q, hpq with
        | 0, 0, rfl => (K.obj 0 0).neg b0
        | _ + 1, _, hpq => False.elim (by omega)
        | 0, _ + 1, hpq => False.elim (by omega) : TotObj K 0), ?_⟩
      funext p q hpq
      match p, q, hpq with
      | 0, 1, rfl =>
          change (K.obj 0 1).add (K.obj 0 1).zero (signedDv K 0 0 ((K.obj 0 0).neg b0)) =
            (K.obj 0 1).add (K.obj 0 1).zero ((K.obj 0 1).neg (zu.1 0 1 rfl))
          dsimp only [signedDv]
          rw [(K.obj 0 1).zero_add, if_pos rfl, abHom_map_neg, hb0, (K.obj 0 1).zero_add]
      | 1, 0, rfl =>
          change (K.obj 1 0).add ((K.dh 0 0).toFun ((K.obj 0 0).neg b0)) (K.obj 1 0).zero =
            (K.obj 1 0).add x10 ((K.obj 1 0).neg (zu.1 1 0 rfl))
          dsimp only [x10]
          rw [ab_add_zero, abHom_map_neg]
          let A := K.obj 1 0
          rw [A.add_assoc (zu.1 1 0 rfl), A.add_comm (A.neg ((K.dh 0 0).toFun b0)),
              ← A.add_assoc (zu.1 1 0 rfl), A.add_neg, A.zero_add]
      | 0, 0, hpq => cases hpq
      | 0, _ + 2, hpq => cases hpq
      | 1, n + 1, hpq => exact False.elim ((by omega : 1 + (n + 1) ≠ 1) hpq)
      | n + 2, q', hpq => exact False.elim ((by omega : (n + 2) + q' ≠ 1) hpq)
  -- (3c) transgression existence & uniqueness, exactness at E201 and E220
  have htrans_eu : ∀ c : E201 K, ∃ z : Cohomology (vertKerComplex K) 2,
      transgressionRel K c z ∧ ∀ z', transgressionRel K c z' → z' = z := by
    intro c
    rcases c with ⟨cval, hc⟩
    induction cval using Quot.ind with | _ y =>
    have hdh : ∃ w : (K.obj 1 0).Carrier, (K.dv 1 0).toFun w = (K.dh 0 1).toFun y.1 := by
      rcases cohomology_exact hc with ⟨w, hw⟩
      dsimp only [colComplex] at hw
      rw [ab_neg_zero, ab_add_zero] at hw
      exact ⟨w, hw⟩
    rcases hdh with ⟨w, hw⟩
    let z0 : Cohomology (vertKerComplex K) 2 :=
      Quot.mk (Cohomologous (vertKerComplex K) 2)
        ⟨⟨(K.dh 1 0).toFun w, by rw [K.comm 1 0 w, hw]; exact K.dh_sq 0 1 y.1⟩, Subtype.ext (K.dh_sq 1 0 w)⟩
    refine ⟨z0, ⟨y, w, hw, rfl, rfl⟩, ?_⟩
    rintro z' ⟨y', w', hw', hy', hz'⟩
    rw [hz']
    rcases cohomology_exact hy' with ⟨b0, hb0⟩
    dsimp only [colComplex] at hb0
    let wdiff : (K.obj 1 0).Carrier :=
      (K.obj 1 0).add ((K.obj 1 0).add w' ((K.obj 1 0).neg w))
        ((K.obj 1 0).neg ((K.dh 0 0).toFun b0))
    have hdv_diff : (K.dv 1 0).toFun wdiff = (K.obj 1 1).zero := by
      dsimp only [wdiff]
      rw [(K.dv 1 0).map_add, (K.dv 1 0).map_add, abHom_map_neg, abHom_map_neg,
          K.comm 0 0 b0, hb0, (K.dh 0 1).map_add, abHom_map_neg, hw', hw, (K.obj 1 1).add_neg]
    apply Quot.sound
    refine ⟨⟨wdiff, hdv_diff⟩, ?_⟩
    apply Subtype.ext
    dsimp only [vertKerComplex, vertKerAb, wdiff]
    rw [(K.dh 1 0).map_add, (K.dh 1 0).map_add, abHom_map_neg, abHom_map_neg,
        K.dh_sq 0 0 b0, ab_neg_zero, ab_add_zero]
  have him_res1 : ∀ c : E201 K, (∃ u, res1 K u = c) ↔
      transgressionRel K c (cohZero (vertKerComplex K) 2) := by
    intro c
    constructor
    · rintro ⟨u, hu⟩
      induction u using Quot.ind with | _ zu =>
      have hw : (K.dv 1 0).toFun (zu.1 1 0 rfl) = (K.dh 0 1).toFun (zu.1 0 1 rfl) := by
        have h11 := congrFun (congrFun (congrFun zu.2 1) 1) rfl
        dsimp only [totComplex, totAb, totDiffFun, signedDv] at h11
        rw [if_neg (by decide)] at h11
        exact (ab_eq_of_add_neg_zero (K.obj 1 1) h11).symm
      refine ⟨⟨zu.1 0 1 rfl, by
        have h02 := congrFun (congrFun (congrFun zu.2 0) 2) rfl
        dsimp only [totComplex, totAb, totDiffFun, signedDv] at h02
        rw [(K.obj 0 2).zero_add, if_pos rfl] at h02
        exact h02⟩, zu.1 1 0 rfl, hw, congrArg Subtype.val hu, ?_⟩
      apply Quot.sound
      refine ⟨(vertKerAb K 1).zero, ?_⟩
      apply Subtype.ext
      dsimp only [vertKerComplex, vertKerAb]
      have h20 := congrFun (congrFun (congrFun zu.2 2) 0) rfl
      dsimp only [totComplex, totAb, totDiffFun] at h20
      rw [ab_add_zero] at h20
      rw [abHom_map_zero, h20, ab_neg_zero, (K.obj 2 0).zero_add]
    · rintro ⟨y, w, hw, hy, hz0⟩
      rcases cohomology_exact hz0 with ⟨v, hv⟩
      have hv_val : (K.dh 1 0).toFun v.1 = (K.obj 2 0).neg ((K.dh 1 0).toFun w) := by
        have h := congrArg Subtype.val hv
        dsimp only [vertKerComplex, vertKerAb] at h
        rw [(K.obj 2 0).zero_add] at h
        exact h
      let w' : (K.obj 1 0).Carrier := (K.obj 1 0).add w v.1
      have htot_cocycle : ((totComplex K).d 1).toFun
          (fun p q hpq =>
            match p, q, hpq with
            | 1, 0, rfl => w'
            | 0, 1, rfl => y.1
            | 0, 0, hpq => False.elim (by omega)
            | 0, _ + 2, hpq => False.elim (by omega)
            | 1, _ + 1, hpq => False.elim (by omega)
            | _ + 2, _, hpq => False.elim (by omega)) = ((totComplex K).obj 2).zero := by
        funext p q hpq
        dsimp only [totComplex, totAb, totDiffFun]
        cases p with
        | zero =>
            cases q with
            | zero => omega
            | succ q' =>
                cases q' with
                | zero => omega
                | succ q'' =>
                    cases q'' with
                    | zero =>
                        dsimp only [signedDv]
                        rw [(K.obj 0 2).zero_add, if_pos rfl]
                        exact y.2
                    | succ _ => omega
        | succ p' =>
            cases p' with
            | zero =>
                cases q with
                | zero => omega
                | succ q' =>
                    cases q' with
                    | zero =>
                        dsimp only [signedDv, w']
                        rw [if_neg (by decide), (K.dv 1 0).map_add, hw, v.2, ab_add_zero,
                            (K.obj 1 1).add_neg]
                    | succ _ => omega
            | succ p'' =>
                cases p'' with
                | zero =>
                    cases q with
                    | zero =>
                        dsimp only [w']
                        rw [ab_add_zero, (K.dh 1 0).map_add, hv_val, (K.obj 2 0).add_neg]
                    | succ _ => omega
                | succ _ => omega
      refine ⟨Quot.mk _ ⟨fun p q hpq =>
        match p, q, hpq with
        | 1, 0, rfl => w'
        | 0, 1, rfl => y.1
        | 0, 0, hpq => False.elim (by omega)
        | 0, _ + 2, hpq => False.elim (by omega)
        | 1, _ + 1, hpq => False.elim (by omega)
        | _ + 2, _, hpq => False.elim (by omega), htot_cocycle⟩, ?_⟩
      apply Subtype.ext
      exact hy
  have hker_a2 : ∀ z : Cohomology (vertKerComplex K) 2,
      a2 z = cohZero (totComplex K) 2 ↔ ∃ c : E201 K, transgressionRel K c z := by
    intro z
    induction z using Quot.ind with | _ zz =>
    constructor
    · intro ha2
      rcases cohomology_exact ha2 with ⟨u, hu⟩
      have h02 := congrFun (congrFun (congrFun hu 0) 2) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv, edgeMap] at h02
      rw [(K.obj 0 2).zero_add, if_pos rfl, ab_neg_zero, (K.obj 0 2).zero_add] at h02
      have h11 := congrFun (congrFun (congrFun hu 1) 1) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv, edgeMap] at h11
      rw [if_neg (by decide), ab_neg_zero, (K.obj 1 1).zero_add] at h11
      have h11' : (K.dv 1 0).toFun (u 1 0 rfl) = (K.dh 0 1).toFun (u 0 1 rfl) :=
        (ab_eq_of_add_neg_zero (K.obj 1 1) h11).symm
      have h20 := congrFun (congrFun (congrFun hu 2) 0) rfl
      dsimp only [totComplex, totAb, totDiffFun, edgeMap] at h20
      rw [ab_add_zero, ab_neg_zero, ab_add_zero] at h20
      let y : Cocycle (colComplex K 0) 1 := ⟨u 0 1 rfl, h02⟩
      let c : E201 K := ⟨Quot.mk _ y, by
        apply Quot.sound
        refine ⟨u 1 0 rfl, ?_⟩
        dsimp only [colComplex]
        rw [ab_neg_zero, ab_add_zero]
        exact h11'⟩
      refine ⟨c, y, u 1 0 rfl, h11', rfl, ?_⟩
      apply congrArg (Quot.mk (Cohomologous (vertKerComplex K) 2))
      apply Subtype.ext
      apply Subtype.ext
      exact h20.symm
    · rintro ⟨c, y, w, hw, _, hz⟩
      rw [hz]
      apply Quot.sound
      refine ⟨(fun p q (hpq : p + q = 1) =>
        match p, q, hpq with
        | 1, 0, rfl => w
        | 0, 1, rfl => y.1
        | 0, 0, hpq => False.elim (by omega)
        | 0, _ + 2, hpq => False.elim (by omega)
        | 1, _ + 1, hpq => False.elim (by omega)
        | _ + 2, _, hpq => False.elim (by omega) : TotObj K 1), ?_⟩
      funext p q hpq
      match p, q, hpq with
      | 0, 2, rfl =>
          change (K.obj 0 2).add (K.obj 0 2).zero (signedDv K 0 1 y.1) =
            (K.obj 0 2).add (K.obj 0 2).zero ((K.obj 0 2).neg (K.obj 0 2).zero)
          dsimp only [signedDv]
          rw [(K.obj 0 2).zero_add, if_pos rfl, ab_neg_zero, (K.obj 0 2).zero_add]
          exact y.2
      | 1, 1, rfl =>
          change (K.obj 1 1).add ((K.dh 0 1).toFun y.1) (signedDv K 1 0 w) =
            (K.obj 1 1).add (K.obj 1 1).zero ((K.obj 1 1).neg (K.obj 1 1).zero)
          dsimp only [signedDv]
          rw [if_neg (by decide), hw, (K.obj 1 1).add_neg, ab_neg_zero, (K.obj 1 1).zero_add]
      | 2, 0, rfl =>
          change (K.obj 2 0).add ((K.dh 1 0).toFun w) (K.obj 2 0).zero =
            (K.obj 2 0).add ((K.dh 1 0).toFun w) ((K.obj 2 0).neg (K.obj 2 0).zero)
          rw [ab_add_zero, ab_neg_zero, ab_add_zero]
      | 0, 0, hpq => cases hpq
      | 0, 1, hpq => cases hpq
      | 0, _ + 3, hpq => cases hpq
      | 1, 0, hpq => cases hpq
      | 1, n + 2, hpq => exact False.elim ((by omega : 1 + (n + 2) ≠ 2) hpq)
      | 2, n + 1, hpq => exact False.elim ((by omega : 2 + (n + 1) ≠ 2) hpq)
      | n + 3, q', hpq => exact False.elim ((by omega : (n + 3) + q' ≠ 2) hpq)
  -- (3d) Universal-cover corollary
  have huniv : (∀ c : Cohomology (colComplex K 0) 1, c = cohZero (colComplex K 0) 1) →
      (∀ u, ∃ x, a1 x = u) ∧ (∀ z1 z2, a2 z1 = a2 z2 → z1 = z2) := by
    intro hvan
    constructor
    · intro u
      exact (him_a1 u).mpr (hvan (res1 K u).1)
    · intro z1 z2
      induction z1 using Quot.ind with | _ zz1 =>
      induction z2 using Quot.ind with | _ zz2 =>
      intro heq
      rcases cohomology_exact heq with ⟨u, hu⟩
      have h02 := congrFun (congrFun (congrFun hu 0) 2) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv, edgeMap] at h02
      rw [(K.obj 0 2).zero_add, if_pos rfl, ab_neg_zero, (K.obj 0 2).zero_add] at h02
      have htriv := cohomology_exact (hvan (Quot.mk _ ⟨u 0 1 rfl, h02⟩))
      rcases htriv with ⟨b0, hb0⟩
      dsimp only [colComplex] at hb0
      rw [ab_neg_zero, ab_add_zero] at hb0
      have h11 := congrFun (congrFun (congrFun hu 1) 1) rfl
      dsimp only [totComplex, totAb, totDiffFun, signedDv, edgeMap] at h11
      rw [if_neg (by decide), ab_neg_zero, (K.obj 1 1).zero_add] at h11
      have h11' : (K.dv 1 0).toFun (u 1 0 rfl) = (K.dh 0 1).toFun (u 0 1 rfl) :=
        (ab_eq_of_add_neg_zero (K.obj 1 1) h11).symm
      have h20 := congrFun (congrFun (congrFun hu 2) 0) rfl
      dsimp only [totComplex, totAb, totDiffFun, edgeMap] at h20
      rw [ab_add_zero] at h20
      let w' : (K.obj 1 0).Carrier :=
        (K.obj 1 0).add (u 1 0 rfl) ((K.obj 1 0).neg ((K.dh 0 0).toFun b0))
      have hdv_w' : (K.dv 1 0).toFun w' = (K.obj 1 1).zero := by
        dsimp only [w']
        rw [(K.dv 1 0).map_add, abHom_map_neg, K.comm 0 0 b0, hb0, h11', (K.obj 1 1).add_neg]
      apply Quot.sound
      refine ⟨⟨w', hdv_w'⟩, ?_⟩
      apply Subtype.ext
      dsimp only [vertKerComplex, vertKerAb, w']
      rw [(K.dh 1 0).map_add, abHom_map_neg, K.dh_sq 0 0 b0, ab_neg_zero, ab_add_zero]
      exact h20
  exact ⟨ha0_inj, ha0_surj, ha1_inj, him_a1, htrans_eu, him_res1, hker_a2, huniv⟩

/-! ## Section 5: Concrete `Z/2Z` Witnesses (Part 4) -/

private def unitAb : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_neg := fun _ => rfl

private def zeroModHom {G : Grp} (M N : GrpMod G) : GrpModHom M N where
  toAbHom :=
    { toFun := fun _ => N.ab.zero
      map_add := fun _ _ => (N.ab.zero_add N.ab.zero).symm }
  map_act := fun g _ => (grpMod_act_zero N g).symm

/-- Witness 1 (`G = 1`, `H^2_v = Z/2Z`): `alpha^2` is injective yet not surjective. -/
private def witnessI1 : GrpModComplex unitGrp where
  obj := fun q =>
    match q with
    | 0 => trivialMod unitGrp z2Ab
    | 2 => trivialMod unitGrp z2Ab
    | _ => trivialMod unitGrp unitAb
  d := fun _ => zeroModHom _ _
  d_sq := fun _ _ => rfl

private theorem part4_witness1 :
    ∃ I1 : GrpModComplex unitGrp,
      let K1 := (cartanLeray unitGrp I1).toBC
      (∀ z : Cohomology (vertKerComplex K1) 2, z = cohZero (vertKerComplex K1) 2) ∧
      (∃ u : Cohomology (totComplex K1) 2, u ≠ cohZero (totComplex K1) 2) := by
  refine ⟨witnessI1, ?_, ?_⟩
  · intro z
    induction z using Quot.ind with | _ zz =>
    apply Quot.sound
    refine ⟨⟨fun _ => zz.1.1 (fun _ => ()), rfl⟩, ?_⟩
    apply Subtype.ext
    funext g
    have hg : g = fun _ => () := funext fun _ => rfl
    rw [hg]
    change barDiffFun unitGrp (trivialMod unitGrp z2Ab) 1 (fun _ => zz.1.1 (fun _ => ())) (fun _ => ()) =
      xor (zz.1.1 (fun _ => ())) false
    dsimp only [barDiffFun, trivialMod, altSum, z2Ab]
    cases zz.1.1 (fun _ => ()) <;> rfl
  · let u0 : TotObj (cartanLeray unitGrp witnessI1).toBC 2 :=
      fun p q hpq =>
        match p, q, hpq with
        | 0, 2, rfl => fun _ => true
        | 1, 1, rfl => fun _ => ()
        | 2, 0, rfl => fun _ => false
        | 0, 0, hpq => False.elim (by omega)
        | 0, 1, hpq => False.elim (by omega)
        | 0, _ + 3, hpq => False.elim (by omega)
        | 1, 0, hpq => False.elim (by omega)
        | 1, _ + 2, hpq => False.elim (by omega)
        | 2, _ + 1, hpq => False.elim (by omega)
        | _ + 3, _, hpq => False.elim (by omega)
    have hu0 : ((totComplex (cartanLeray unitGrp witnessI1).toBC).d 2).toFun u0 =
        ((totComplex (cartanLeray unitGrp witnessI1).toBC).obj 3).zero := by
      funext p q hpq
      dsimp only [totComplex, totAb, totDiffFun, FirstQuadBicomplexOn.toBC, cartanLeray]
      cases p with
      | zero =>
          cases q with
          | zero => omega
          | succ q' =>
              cases q' with
              | zero => omega
              | succ q'' =>
                  cases q'' with
                  | zero => omega
                  | succ q''' =>
                      cases q''' with
                      | zero => funext _; rfl
                      | succ _ => omega
      | succ p' =>
          cases p' with
          | zero =>
              cases q with
              | zero => omega
              | succ q' =>
                  cases q' with
                  | zero => omega
                  | succ q'' =>
                      cases q'' with
                      | zero =>
                          funext g
                          dsimp only [barComplex, barDiffFun, witnessI1, trivialMod,
                            signedDv, altSum, z2Ab, zeroModHom, u0]
                          rfl
                      | succ _ => omega
          | succ p'' =>
              cases p'' with
              | zero =>
                  cases q with
                  | zero => omega
                  | succ q' =>
                      cases q' with
                      | zero => funext _; rfl
                      | succ _ => omega
              | succ p''' =>
                  cases p''' with
                  | zero =>
                      cases q with
                      | zero =>
                          funext g
                          dsimp only [barComplex, barDiffFun, witnessI1, trivialMod,
                            altSum, z2Ab, u0]
                          rfl
                      | succ _ => omega
                  | succ _ => omega
    refine ⟨Quot.mk _ ⟨u0, hu0⟩, fun h => ?_⟩
    rcases cohomology_exact h with ⟨b, hb⟩
    have h02 := congrFun (congrFun (congrFun (congrFun hb 0) 2) rfl) (fun i => i.elim0)
    dsimp only [totComplex, totAb, totDiffFun, signedDv, FirstQuadBicomplexOn.toBC,
      cartanLeray, witnessI1, trivialMod, zeroModHom, z2Ab, u0] at h02
    exact nomatch h02

/-- Witness 2 (`G = Z/2Z`, `I^0 = Z/2Z` trivial, `I^{q+1} = 0`):
both `alpha^1` and `alpha^2` are nontrivial on `H^1(Z/2, Z/2)` and `H^2(Z/2, Z/2)`. -/
private def witnessI2 : GrpModComplex z2Grp where
  obj := fun q =>
    match q with
    | 0 => trivialMod z2Grp z2Ab
    | _ => trivialMod z2Grp unitAb
  d := fun _ => zeroModHom _ _
  d_sq := fun _ _ => rfl

private theorem part4_witness2 :
    ∃ I2 : GrpModComplex z2Grp,
      let K2 := (cartanLeray z2Grp I2).toBC
      I2.obj 0 = trivialMod z2Grp z2Ab ∧
      (∃ z1 : Cohomology (vertKerComplex K2) 1,
        cohomologyMap (edgeMap K2) 1 z1 ≠ cohZero (totComplex K2) 1) ∧
      (∃ z2 : Cohomology (vertKerComplex K2) 2,
        cohomologyMap (edgeMap K2) 2 z2 ≠ cohZero (totComplex K2) 2) := by
  refine ⟨witnessI2, rfl, ?_, ?_⟩
  · -- Nontrivial 1-cocycle `id : Z/2 -> Z/2`
    let f1 : BarCochain z2Grp (trivialMod z2Grp z2Ab) 1 := fun g => g ⟨0, Nat.zero_lt_one⟩
    have hf1 : ((vertKerComplex (cartanLeray z2Grp witnessI2).toBC).d 1).toFun ⟨f1, rfl⟩ =
        ((vertKerComplex (cartanLeray z2Grp witnessI2).toBC).obj 2).zero := by
      apply Subtype.ext
      funext g
      have hg : g = (fun i : Fin 2 => if i.val = 0 then g ⟨0, by omega⟩ else g ⟨1, by omega⟩) := by
        funext i
        rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ => rfl
        | 1, _ => rfl
      rw [hg]
      have hdec : ∀ a b : Bool,
          barDiffFun z2Grp (trivialMod z2Grp z2Ab) 1 f1
            (fun i : Fin 2 => if i.val = 0 then a else b) = false := by
        intro a b; cases a <;> cases b <;> rfl
      exact hdec (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
    refine ⟨Quot.mk _ ⟨⟨f1, rfl⟩, hf1⟩, fun h => ?_⟩
    rcases cohomology_exact h with ⟨b, hb⟩
    have h10 := congrFun (congrFun (congrFun (congrFun hb 1) 0) rfl) (fun _ => true)
    have h10' : xor (barDiffFun z2Grp (trivialMod z2Grp z2Ab) 0 (b 0 0 rfl) (fun _ => true)) false = true := h10
    have hzero : ∀ (c : (Fin 0 → Bool) → Bool),
        xor (barDiffFun z2Grp (trivialMod z2Grp z2Ab) 0 c (fun _ => true)) false = false := by
      intro c
      have hc : c = (fun _ => c (fun i => i.elim0)) := funext fun i => congrArg c (funext fun j => j.elim0)
      rw [hc]
      cases c (fun i => i.elim0) <;> rfl
    rw [hzero (b 0 0 rfl)] at h10'
    exact nomatch h10'
  · -- Nontrivial 2-cocycle `(a, b) |-> a && b` (extension `Z/4`)
    let f2 : BarCochain z2Grp (trivialMod z2Grp z2Ab) 2 :=
      fun g => g ⟨0, Nat.zero_lt_succ 1⟩ && g ⟨1, Nat.lt_succ_self 1⟩
    have hf2 : ((vertKerComplex (cartanLeray z2Grp witnessI2).toBC).d 2).toFun ⟨f2, rfl⟩ =
        ((vertKerComplex (cartanLeray z2Grp witnessI2).toBC).obj 3).zero := by
      apply Subtype.ext
      funext g
      have hg : g = (fun i : Fin 3 =>
          if i.val = 0 then g ⟨0, by omega⟩
          else if i.val = 1 then g ⟨1, by omega⟩
          else g ⟨2, by omega⟩) := by
        funext i
        rcases i with ⟨iv, hi⟩
        match iv, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [hg]
      have hdec : ∀ a b c : Bool,
          barDiffFun z2Grp (trivialMod z2Grp z2Ab) 2 f2
            (fun i : Fin 3 => if i.val = 0 then a else if i.val = 1 then b else c) = false := by
        intro a b c; cases a <;> cases b <;> cases c <;> rfl
      exact hdec (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) (g ⟨2, by omega⟩)
    refine ⟨Quot.mk _ ⟨⟨f2, rfl⟩, hf2⟩, fun h => ?_⟩
    rcases cohomology_exact h with ⟨b, hb⟩
    have htt := congrFun (congrFun (congrFun (congrFun hb 2) 0) rfl) (fun _ => true)
    have hff := congrFun (congrFun (congrFun (congrFun hb 2) 0) rfl) (fun _ => false)
    let g1 : (Fin 1 → Bool) → Bool := b 1 0 rfl
    have heval : ∀ (a : Bool),
        barDiffFun z2Grp (trivialMod z2Grp z2Ab) 1 g1 (fun _ => a) =
          xor (g1 (fun _ => a)) (xor (g1 (fun _ => false)) (xor (g1 (fun _ => a)) false)) := by
      intro a
      dsimp only [barDiffFun, trivialMod, altSum, z2Ab, z2Grp]
      have harg : (fun j : Fin 1 =>
          if _ : j.val + 1 < 1 then a
          else if _ : j.val + 1 = 1 then xor a a
          else a) = (fun _ => false) := by
        funext j
        have hj : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        rw [dif_neg (by omega), dif_pos (by omega)]
        cases a <;> rfl
      change xor (g1 (fun _ => a))
        (xor (g1 (fun j : Fin 1 =>
          if _ : j.val + 1 < 1 then a
          else if _ : j.val + 1 = 1 then xor a a
          else a))
          (xor (g1 (fun _ => a)) false)) = _
      rw [harg]
    have htt' : xor (barDiffFun z2Grp (trivialMod z2Grp z2Ab) 1 g1 (fun _ => true)) false = true := htt
    have hff' : xor (barDiffFun z2Grp (trivialMod z2Grp z2Ab) 1 g1 (fun _ => false)) false = false := hff
    rw [heval true] at htt'
    rw [heval false] at hff'
    cases ht : g1 (fun _ => true) <;> cases hf : g1 (fun _ => false) <;>
      (rw [ht, hf] at htt'; rw [hf] at hff'; revert htt' hff'; decide)

end OMA.P_mo_261550

theorem OMA.solution : type_of% @OMA.S_mo_261550.main :=
  ⟨OMA.P_mo_261550.barComplex,
   OMA.P_mo_261550.cechComplex,
   OMA.P_mo_261550.vertKerComplex,
   OMA.P_mo_261550.totComplex,
   OMA.P_mo_261550.edgeMap,
   OMA.P_mo_261550.cartanLeray,
   OMA.P_mo_261550.inflationBicomplex,
   OMA.P_mo_261550.res1,
   OMA.P_mo_261550.transgressionRel,
   fun G M => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨OMA.P_mo_261550.barCechIso G M⟩⟩,
   fun _ _ => ⟨rfl, rfl⟩,
   fun phi I =>
     ⟨fun _ _ _ _ => rfl,
      OMA.P_mo_261550.bcVertKerMap (OMA.P_mo_261550.inflationBicomplex phi I),
      OMA.P_mo_261550.bcTotMap (OMA.P_mo_261550.inflationBicomplex phi I),
      OMA.P_mo_261550.bcTotMap_edgeMap_comm (OMA.P_mo_261550.inflationBicomplex phi I)⟩,
   OMA.P_mo_261550.part3_five_term,
   OMA.P_mo_261550.part4_witness1,
   OMA.P_mo_261550.part4_witness2⟩
