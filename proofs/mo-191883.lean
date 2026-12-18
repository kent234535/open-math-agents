import OMAStatements.S_mo_191883

/-!
# Proof of MathOverflow 191883 (Hard Lefschetz Property of Fixed Submanifolds)

First-principles proof (pure `Mathlib.Init`) of all
four pillars of `OMA.S_mo_191883.main`.
-/

namespace OMA.S_mo_191883

/-! ### Part 1: Low-Dimensional Automaticity (`n = 0` and Symplectic Surfaces `n = 1`) -/

private theorem lefschetz_dim0 (G : GradedLefschetz 0) : SatisfiesHardLefschetz G := by
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩

private theorem lefschetz_surface (H1 : Type) : SatisfiesHardLefschetz (surfaceLefschetz H1) := by
  intro k hk
  match k with
  | 0 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | 1 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | _ + 2 => omega

/-! ### Part 2: $L$-Equivariant Direct-Summand / Retraction Theorem -/

private def castDeg {n : Nat} (G : GradedLefschetz n) {a b : Nat} (h : a = b) (x : G.deg a) :
    G.deg b :=
  h ▸ x

private theorem castDeg_trans {n : Nat} (G : GradedLefschetz n) {a b c : Nat}
    (h1 : a = b) (h2 : b = c) (x : G.deg a) :
    castDeg G h2 (castDeg G h1 x) = castDeg G (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

private theorem castDeg_rfl {n : Nat} (G : GradedLefschetz n) {a : Nat}
    (h : a = a) (x : G.deg a) :
    castDeg G h x = x :=
  rfl

private theorem castDeg_L {n : Nat} (G : GradedLefschetz n) {a b : Nat}
    (h : a = b) (x : G.deg a) :
    G.L b (castDeg G h x) = castDeg G (congrArg (· + 2) h) (G.L a x) := by
  subst h
  rfl

private theorem castDeg_iterL {n : Nat} (G : GradedLefschetz n) (k : Nat) {a b : Nat}
    (h : a = b) (x : G.deg a) :
    iterL G k b (castDeg G h x) = castDeg G (congrArg (· + 2 * k) h) (iterL G k a x) := by
  subst h
  rfl

private theorem incl_iterL {n m s : Nat} {G : GradedLefschetz n} {F : GradedLefschetz m}
    (R : LefschetzRetract G F s) (k j : Nat) (x : F.deg j) :
    R.incl (j + 2 * k) (iterL F k j x) =
      castDeg G (by omega : j + s + 2 * k = j + 2 * k + s) (iterL G k (j + s) (R.incl j x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.incl (j + 2 * k + 2) (F.L (j + 2 * k) (iterL F k j x)) =
      castDeg G (by omega : j + s + 2 * (k + 1) = j + 2 * (k + 1) + s)
        (G.L (j + s + 2 * k) (iterL G k (j + s) (R.incl j x)))
    rw [R.incl_L (j + 2 * k) (iterL F k j x), ih]
    change castDeg G (by omega : j + 2 * k + s + 2 = j + 2 * k + 2 + s)
        (G.L (j + 2 * k + s)
          (castDeg G (by omega : j + s + 2 * k = j + 2 * k + s)
            (iterL G k (j + s) (R.incl j x)))) = _
    rw [castDeg_L G (by omega : j + s + 2 * k = j + 2 * k + s), castDeg_trans]

private theorem retr_iterL {n m s : Nat} {G : GradedLefschetz n} {F : GradedLefschetz m}
    (R : LefschetzRetract G F s) (k j : Nat) (y : G.deg (j + s)) :
    R.retr (j + 2 * k)
      (castDeg G (by omega : j + s + 2 * k = j + 2 * k + s) (iterL G k (j + s) y)) =
      iterL F k j (R.retr j y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change R.retr (j + 2 * k + 2)
      (castDeg G (by omega : j + s + 2 * k + 2 = j + 2 * k + 2 + s)
        (G.L (j + s + 2 * k) (iterL G k (j + s) y))) =
      F.L (j + 2 * k) (iterL F k j (R.retr j y))
    have h1 :
        castDeg G (by omega : j + s + 2 * k + 2 = j + 2 * k + 2 + s)
          (G.L (j + s + 2 * k) (iterL G k (j + s) y)) =
        castDeg G (by omega : j + 2 * k + s + 2 = j + 2 * k + 2 + s)
          (G.L (j + 2 * k + s)
            (castDeg G (by omega : j + s + 2 * k = j + 2 * k + s) (iterL G k (j + s) y))) := by
      rw [castDeg_L G (by omega : j + s + 2 * k = j + 2 * k + s), castDeg_trans]
    rw [h1]
    have hstep := R.retr_L (j + 2 * k)
      (castDeg G (by omega : j + s + 2 * k = j + 2 * k + s) (iterL G k (j + s) y))
    change R.retr (j + 2 * k + 2)
      ((by omega : j + 2 * k + s + 2 = j + 2 * k + 2 + s) ▸
        G.L (j + 2 * k + s)
          (castDeg G (by omega : j + s + 2 * k = j + 2 * k + s) (iterL G k (j + s) y))) = _
    rw [hstep, ih]

private theorem retract_preserves_lefschetz {n m s : Nat}
    (G : GradedLefschetz n) (F : GradedLefschetz m)
    (hG : SatisfiesHardLefschetz G) (R : LefschetzRetract G F s) :
    SatisfiesHardLefschetz F := by
  intro k hk
  have hms := R.dim_eq
  have hkn : k ≤ n := by omega
  rcases hG k hkn with ⟨invG, hleftG, hrightG⟩
  have h0 : m - k + s = n - k := by omega
  have h1 : m - k + 2 * k + s = n - k + 2 * k := by omega
  let invF : F.deg (m - k + 2 * k) → F.deg (m - k) :=
    fun y => R.retr (m - k) (castDeg G h0.symm (invG (castDeg G h1 (R.incl (m - k + 2 * k) y))))
  refine ⟨invF, ?_, ?_⟩
  · intro x
    dsimp only [invF]
    rw [incl_iterL R k (m - k) x, castDeg_trans]
    have hpull :
        castDeg G (by omega : m - k + s + 2 * k = n - k + 2 * k)
          (iterL G k (m - k + s) (R.incl (m - k) x)) =
        iterL G k (n - k) (castDeg G h0 (R.incl (m - k) x)) :=
      (castDeg_iterL G k h0 (R.incl (m - k) x)).symm
    rw [hpull, hleftG, castDeg_trans, castDeg_rfl, R.retr_incl]
  · intro y
    dsimp only [invF]
    have hret := retr_iterL R k (m - k)
      (castDeg G h0.symm (invG (castDeg G h1 (R.incl (m - k + 2 * k) y))))
    rw [← hret]
    rw [castDeg_iterL G k h0.symm, castDeg_trans, hrightG, castDeg_trans, castDeg_rfl, R.retr_incl]

/-! ### Part 3: Kirwan–Frankel Morse–Bott Betti & Euler Characteristic Additivity -/

private theorem totalBetti_append (cs₁ cs₂ : List (Nat × (Nat → Nat))) (k : Nat) :
    totalBetti (cs₁ ++ cs₂) k = totalBetti cs₁ k + totalBetti cs₂ k := by
  induction cs₁ with
  | nil =>
    simp only [List.nil_append, totalBetti, Nat.zero_add]
  | cons c cs ih =>
    simp only [List.cons_append, totalBetti, ih, Nat.add_assoc]

private theorem eulerUpTo_zero_fn (N : Nat) : eulerUpTo (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold eulerUpTo
    rw [ih]
    if h : (N + 1) % 2 = 0 then
      rw [if_pos h]
      rfl
    else
      rw [if_neg h]
      rfl

private theorem eulerUpTo_add (f g : Nat → Nat) (N : Nat) :
    eulerUpTo (fun k => f k + g k) N = eulerUpTo f N + eulerUpTo g N := by
  induction N with
  | zero =>
    unfold eulerUpTo
    omega
  | succ N ih =>
    unfold eulerUpTo
    rw [ih]
    if h : (N + 1) % 2 = 0 then
      rw [if_pos h, if_pos h, if_pos h]
      omega
    else
      rw [if_neg h, if_neg h, if_neg h]
      omega

private theorem eulerUpTo_compBetti_below (lam : Nat) (b : Nat → Nat) (j : Nat)
    (hj : j < 2 * lam) :
    eulerUpTo (compBetti (lam, b)) j = 0 := by
  induction j with
  | zero =>
    have hcb : compBetti (lam, b) 0 = 0 := by
      unfold compBetti; dsimp only; exact if_neg (by omega)
    change (compBetti (lam, b) 0 : Int) = 0
    rw [hcb]
    rfl
  | succ j ih =>
    have hcb : compBetti (lam, b) (j + 1) = 0 := by
      unfold compBetti; dsimp only; exact if_neg (by omega)
    change eulerUpTo (compBetti (lam, b)) j +
      (if (j + 1) % 2 = 0 then (compBetti (lam, b) (j + 1) : Int)
       else -(compBetti (lam, b) (j + 1) : Int)) = 0
    rw [ih (by omega), hcb]
    if h : (j + 1) % 2 = 0 then
      rw [if_pos h]; rfl
    else
      rw [if_neg h]; rfl

private theorem eulerUpTo_compBetti_shift (lam : Nat) (b : Nat → Nat) (r : Nat) :
    eulerUpTo (compBetti (lam, b)) (2 * lam + r) = eulerUpTo b r := by
  induction r with
  | zero =>
    cases lam with
    | zero =>
      change (compBetti (0, b) 0 : Int) = (b 0 : Int)
      unfold compBetti; dsimp only
      rw [if_pos (by omega)]
    | succ l =>
      have hsub : 2 * (l + 1) + 0 = (2 * l + 1) + 1 := by omega
      rw [hsub]
      change eulerUpTo (compBetti (l + 1, b)) (2 * l + 1) +
        (if (2 * l + 1 + 1) % 2 = 0 then (compBetti (l + 1, b) (2 * l + 1 + 1) : Int)
         else -(compBetti (l + 1, b) (2 * l + 1 + 1) : Int)) = (b 0 : Int)
      rw [eulerUpTo_compBetti_below (l + 1) b (2 * l + 1) (by omega)]
      have heven : (2 * l + 1 + 1) % 2 = 0 := by omega
      have hcb : compBetti (l + 1, b) (2 * l + 1 + 1) = b 0 := by
        unfold compBetti; dsimp only
        rw [if_pos (by omega)]
        have hz : 2 * l + 1 + 1 - 2 * (l + 1) = 0 := by omega
        rw [hz]
      rw [if_pos heven, hcb, Int.zero_add]
  | succ r ih =>
    have hstep : 2 * lam + (r + 1) = (2 * lam + r) + 1 := by omega
    rw [hstep]
    change eulerUpTo (compBetti (lam, b)) (2 * lam + r) +
      (if (2 * lam + r + 1) % 2 = 0 then (compBetti (lam, b) (2 * lam + r + 1) : Int)
       else -(compBetti (lam, b) (2 * lam + r + 1) : Int)) =
      eulerUpTo b r + (if (r + 1) % 2 = 0 then (b (r + 1) : Int) else -(b (r + 1) : Int))
    have hcb : compBetti (lam, b) (2 * lam + r + 1) = b (r + 1) := by
      unfold compBetti; dsimp only
      rw [if_pos (by omega)]
      have hdiff : 2 * lam + r + 1 - 2 * lam = r + 1 := by omega
      rw [hdiff]
    rw [ih, hcb]
    if h : (r + 1) % 2 = 0 then
      rw [if_pos (by omega), if_pos h]
    else
      rw [if_neg (by omega), if_neg h]

private theorem eulerUpTo_const_above (f : Nat → Nat) (K N : Nat)
    (hKN : K ≤ N) (hvan : ∀ k, K < k → f k = 0) :
    eulerUpTo f N = eulerUpTo f K := by
  induction N with
  | zero =>
    have hK0 : K = 0 := by omega
    subst hK0
    rfl
  | succ N ih =>
    if hlt : K ≤ N then
      change eulerUpTo f N + (if (N + 1) % 2 = 0 then (f (N + 1) : Int) else -(f (N + 1) : Int)) =
        eulerUpTo f K
      rw [ih hlt, hvan (N + 1) (by omega)]
      if h : (N + 1) % 2 = 0 then
        rw [if_pos h]
        exact Int.add_zero _
      else
        rw [if_neg h]
        exact Int.add_zero _
    else
      have heq : K = N + 1 := by omega
      subst heq
      rfl

private theorem kirwan_euler_additivity (cs : List (Nat × (Nat → Nat))) (M N : Nat)
    (hcs : ∀ c, c ∈ cs → 2 * c.1 + M ≤ N ∧ ∀ d, M < d → c.2 d = 0) :
    eulerUpTo (totalBetti cs) N = sumCompEuler M cs := by
  induction cs with
  | nil =>
    exact eulerUpTo_zero_fn N
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have htail : ∀ x, x ∈ cs → 2 * x.1 + M ≤ N ∧ ∀ d, M < d → x.2 d = 0 :=
      fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have hfun : totalBetti (c :: cs) = fun k => compBetti c k + totalBetti cs k := rfl
    change eulerUpTo (totalBetti (c :: cs)) N = eulerUpTo c.2 M + sumCompEuler M cs
    rw [hfun, eulerUpTo_add, ih htail]
    have hvan : ∀ k, 2 * c.1 + M < k → compBetti c k = 0 := by
      intro k hk
      unfold compBetti
      rw [if_pos (by omega)]
      exact hc.2 (k - 2 * c.1) (by omega)
    rw [eulerUpTo_const_above (compBetti c) (2 * c.1 + M) N hc.1 hvan,
        eulerUpTo_compBetti_shift c.1 c.2 M]

/-! ### Part 4: Concrete Lefschetz 6-Manifold vs. Kodaira–Thurston 4-Manifold Obstruction -/

private theorem symp6_is_lefschetz : SatisfiesHardLefschetz symp6Lefschetz := by
  intro k hk
  match k with
  | 0 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | 1 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | 2 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | 3 => exact ⟨fun y => y, fun _ => rfl, fun _ => rfl⟩
  | _ + 4 => omega

private theorem kt4_not_lefschetz : ¬ SatisfiesHardLefschetz kodairaThurston4 := by
  intro hHL
  rcases hHL 1 (by decide) with ⟨inv, hleft, _⟩
  have h1 := hleft ((0, 0, 1) : Int × Int × Int)
  have h0 := hleft ((0, 0, 0) : Int × Int × Int)
  have heq_img :
      iterL kodairaThurston4 1 1 ((0, 0, 1) : Int × Int × Int) =
      iterL kodairaThurston4 1 1 ((0, 0, 0) : Int × Int × Int) := rfl
  rw [heq_img, h0] at h1
  have h10 : (0 : Int) = 1 := (Prod.mk.inj (Prod.mk.inj h1).2).2
  exact absurd h10 (by decide)

private theorem no_retract_symp6_to_kt4 (s : Nat) :
    ¬ Nonempty (LefschetzRetract symp6Lefschetz kodairaThurston4 s) := by
  intro ⟨R⟩
  exact kt4_not_lefschetz (retract_preserves_lefschetz symp6Lefschetz kodairaThurston4 symp6_is_lefschetz R)

end OMA.S_mo_191883

theorem OMA.solution : type_of% @OMA.S_mo_191883.main :=
  ⟨⟨OMA.S_mo_191883.lefschetz_dim0, OMA.S_mo_191883.lefschetz_surface⟩,
   fun G F hG R => OMA.S_mo_191883.retract_preserves_lefschetz G F hG R,
   ⟨OMA.S_mo_191883.totalBetti_append, OMA.S_mo_191883.kirwan_euler_additivity⟩,
   ⟨OMA.S_mo_191883.symp6_is_lefschetz,
    OMA.S_mo_191883.kt4_not_lefschetz,
    OMA.S_mo_191883.no_retract_symp6_to_kt4⟩⟩
