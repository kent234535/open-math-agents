import OMAStatements.S_mo_108438

open OMA.S_mo_108438

namespace OMA.P_mo_108438

/-! ### Part 1: Bar cohomology of BG vs K-linear rank of R(ℤ/nℤ) ⊗ K -/

private lemma cons_mul_left {G : Type} [Group G] {k : ℕ}
    (h x : G) (σ : Fin (k + 1) → G) :
    Fin.cons (α := fun _ => G) (h * x) (fun i => h * σ i) =
      fun j => h * Fin.cons (α := fun _ => G) x σ j := by
  funext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro i; rfl

private lemma mul_sum_finset {α K : Type} [CommRing K] (s : Finset α) (c : K) (f : α → K) :
    c * ∑ x ∈ s, f x = ∑ x ∈ s, c * f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private lemma fin_sum_succ {K : Type} [CommRing K] {n : ℕ} (f : Fin (n + 1) → K) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := by
  have hmem : (0 : Fin (n + 1)) ∉ Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    simp
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and, true_iff]
    refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
  rw [huniv, Finset.sum_insert hmem, Finset.sum_map]
  rfl

private lemma fin_sum_two {K : Type} [CommRing K] (f : Fin 2 → K) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [fin_sum_succ, fin_sum_succ]
  simp

private lemma bar_cocycle_is_coboundary
    {G : Type} [Group G] [Fintype G] {K : Type} [CommRing K]
    (hG : IsUnit (Fintype.card G : K)) (k : ℕ) (f : BarCocycle G K (k + 1)) :
    ∃ g : BarCochain G K k, barCoboundary g = f.1 := by
  rcases hG with ⟨u, hu⟩
  let invCard : K := ↑u⁻¹
  have hmul : invCard * (Fintype.card G : K) = 1 := by
    rw [← hu]
    exact u.inv_mul
  let g : BarCochain G K k :=
    ⟨fun σ => invCard * ∑ x : G, f.1.1 (Fin.cons (α := fun _ => G) x σ),
     fun h σ => by
       have heq := Fintype.sum_equiv (Equiv.mulLeft h)
         (fun y : G => f.1.1 (Fin.cons (α := fun _ => G) y σ))
         (fun x : G => f.1.1 (Fin.cons (α := fun _ => G) x (fun i => h * σ i)))
         (fun y => by
           change f.1.1 (Fin.cons (α := fun _ => G) y σ) =
                  f.1.1 (Fin.cons (α := fun _ => G) (h * y) (fun i => h * σ i))
           rw [cons_mul_left h y σ, f.1.2 h (Fin.cons (α := fun _ => G) y σ)])
       exact congrArg (invCard * ·) heq.symm⟩
  refine ⟨g, Subtype.ext (funext fun σ => ?_)⟩
  have hcoc : ∀ x : G,
      f.1.1 σ = ∑ i : Fin (k + 2), ((-1 : K) ^ (i : ℕ)) * f.1.1 (Fin.cons x (σ ∘ i.succAbove)) := by
    intro x
    have h0 := congrFun f.2 (Fin.cons x σ)
    dsimp only [barCoboundary] at h0
    rw [fin_sum_succ] at h0
    have hzero : (Fin.cons (α := fun _ => G) x σ ∘ (0 : Fin (k + 3)).succAbove) = σ := by
      funext j
      simp [Fin.succAbove_zero]
    have hsucc : ∀ i : Fin (k + 2),
        (Fin.cons (α := fun _ => G) x σ ∘ i.succ.succAbove) =
          Fin.cons (α := fun _ => G) x (σ ∘ i.succAbove) := by
      intro i
      funext j
      refine Fin.cases ?_ ?_ j
      · change Fin.cons (α := fun _ => G) x σ (i.succ.succAbove 0) = x
        have h0 : i.succ.succAbove 0 = 0 := by
          simp [Fin.succAbove, Fin.lt_def]
        rw [h0]; rfl
      · intro r
        change Fin.cons (α := fun _ => G) x σ (i.succ.succAbove r.succ) = σ (i.succAbove r)
        have hr : i.succ.succAbove r.succ = (i.succAbove r).succ := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_succ, Fin.val_succ,
                     Nat.succ_lt_succ_iff]
          split_ifs <;> rfl
        rw [hr]; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, hzero, Fin.val_succ, pow_succ, hsucc] at h0
    have hneg : ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * (-1) * f.1.1 (Fin.cons x (σ ∘ i.succAbove)) =
        - ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * f.1.1 (Fin.cons x (σ ∘ i.succAbove)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_neg_one, neg_mul]
    rw [hneg] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  have hsum : ∑ x : G, f.1.1 σ =
      ∑ i : Fin (k + 2), ((-1 : K) ^ (i : ℕ)) * ∑ x : G, f.1.1 (Fin.cons x (σ ∘ i.succAbove)) := by
    calc ∑ x : G, f.1.1 σ
        = ∑ x : G, ∑ i : Fin (k + 2), ((-1 : K) ^ (i : ℕ)) * f.1.1 (Fin.cons x (σ ∘ i.succAbove)) :=
          Finset.sum_congr rfl fun x _ => hcoc x
      _ = ∑ i : Fin (k + 2), ∑ x : G, ((-1 : K) ^ (i : ℕ)) * f.1.1 (Fin.cons x (σ ∘ i.succAbove)) :=
          Finset.sum_comm
      _ = ∑ i : Fin (k + 2), ((-1 : K) ^ (i : ℕ)) * ∑ x : G, f.1.1 (Fin.cons x (σ ∘ i.succAbove)) :=
          Finset.sum_congr rfl fun i _ => (mul_sum_finset _ _ _).symm
  dsimp only [barCoboundary, g]
  calc ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * (invCard * ∑ x : G, f.1.1 (Fin.cons x (σ ∘ i.succAbove)))
      = invCard * ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * ∑ x : G, f.1.1 (Fin.cons x (σ ∘ i.succAbove)) := by
        rw [mul_sum_finset]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, mul_comm ((-1 : K) ^ (i : ℕ)) invCard, mul_assoc]
    _ = invCard * ∑ _x : G, f.1.1 σ := by rw [← hsum]
    _ = invCard * ((Fintype.card G : K) * f.1.1 σ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (invCard * (Fintype.card G : K)) * f.1.1 σ := (mul_assoc _ _ _).symm
    _ = f.1.1 σ := by rw [hmul, one_mul]

private lemma bar_cocycle_zero_const {G : Type} [Group G] {K : Type} [CommRing K]
    (f : BarCocycle G K 0) (σ : Fin 1 → G) :
    f.1.1 σ = f.1.1 (fun _ => 1) := by
  have hσ : σ = fun i => σ 0 * (fun _ : Fin 1 => (1 : G)) i := by
    funext i
    rw [Fin.eq_zero i, mul_one]
  conv_lhs => rw [hσ]
  exact f.1.2 (σ 0) (fun _ => 1)

private def barCocycleZeroEquiv (G : Type) [Group G] (K : Type) [CommRing K] :
    BarCocycle G K 0 ≃+ K where
  toFun f := f.1.1 (fun _ => 1)
  invFun c :=
    ⟨⟨fun _ => c, fun _ _ => rfl⟩, by
      funext σ
      dsimp only [barCoboundary]
      rw [fin_sum_two]
      simp⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun σ => (bar_cocycle_zero_const f σ).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma no_linear_bij_bar_rep (n : ℕ) [NeZero n] (K : Type) [CommRing K] [Nontrivial K]
    (hn : 2 ≤ n) :
    ¬ ∃ (φ : BarCocycle (Multiplicative (ZMod n)) K 0 → (ZMod n → K)),
      Function.Bijective φ ∧
      (∀ (c : K) (x : BarCocycle (Multiplicative (ZMod n)) K 0)
         (cx : BarCocycle (Multiplicative (ZMod n)) K 0),
        (∀ σ, cx.1.1 σ = c * x.1.1 σ) → ∀ j, φ cx j = c * φ x j) := by
  rintro ⟨φ, hbij, hlin⟩
  let u : BarCocycle (Multiplicative (ZMod n)) K 0 := (barCocycleZeroEquiv _ K).symm 1
  have hu : ∀ (x : BarCocycle (Multiplicative (ZMod n)) K 0) (j : ZMod n),
      φ x j = x.1.1 (fun _ => 1) * φ u j := by
    intro x j
    exact hlin (x.1.1 (fun _ => 1)) u x (fun σ => by
      rw [bar_cocycle_zero_const x σ]
      change x.1.1 (fun _ => 1) = x.1.1 (fun _ => 1) * 1
      rw [mul_one]) j
  have h01 : (0 : ZMod n) ≠ (1 : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    have h1 : (1 : ZMod n).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h1] at hval
    exact Nat.zero_ne_one hval
  rcases hbij.2 (fun j : ZMod n => if j = 0 then (1 : K) else 0) with ⟨x₀, hx₀⟩
  rcases hbij.2 (fun j : ZMod n => if j = 1 then (1 : K) else 0) with ⟨x₁, hx₁⟩
  let c₀ : K := x₀.1.1 (fun _ => 1)
  let c₁ : K := x₁.1.1 (fun _ => 1)
  have e00 : c₀ * φ u 0 = 1 := by
    have := congrFun hx₀ 0
    simpa [hu x₀ 0, c₀] using this
  have e01 : c₀ * φ u 1 = 0 := by
    have := congrFun hx₀ 1
    simpa [hu x₀ 1, c₀, h01.symm] using this
  have e10 : c₁ * φ u 0 = 0 := by
    have := congrFun hx₁ 0
    simpa [hu x₁ 0, c₁, h01] using this
  have e11 : c₁ * φ u 1 = 1 := by
    have := congrFun hx₁ 1
    simpa [hu x₁ 1, c₁] using this
  have hcontra : (1 : K) = 0 := by
    calc (1 : K) = (c₀ * φ u 0) * (c₁ * φ u 1) := by rw [e00, e11, mul_one]
      _ = (c₀ * φ u 1) * (c₁ * φ u 0) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = 0 * 0 := by rw [e01, e10]
      _ = 0 := mul_zero 0
  exact zero_ne_one hcontra.symm

/-! ### Part 2: Atiyah-Segal I-adic completion R(ℤ/2ℤ)^_I ≃+ ℤ × ℤ_2 -/

private def repModToProd (k : ℕ) : RepRingZ2Mod k → (ℤ × ZMod (2 ^ k)) :=
  Quot.lift (fun x => (x.a + x.b, (x.b : ZMod (2 ^ k)))) (fun x y ⟨hsum, hdvd⟩ => by
    refine Prod.ext hsum ?_
    have hcast : ((x.b - y.b : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hdvd
    rw [Int.cast_sub] at hcast
    exact sub_eq_zero.mp hcast)

private lemma repModToProd_add (k : ℕ) (x y : RepRingZ2Mod k) :
    repModToProd k (x + y) = repModToProd k x + repModToProd k y :=
  Quot.inductionOn x fun u => Quot.inductionOn y fun v => by
    refine Prod.ext ?_ ?_
    · change (u.a + v.a) + (u.b + v.b) = (u.a + u.b) + (v.a + v.b)
      omega
    · change ((u.b + v.b : ℤ) : ZMod (2 ^ k)) = (u.b : ZMod (2 ^ k)) + (v.b : ZMod (2 ^ k))
      exact Int.cast_add u.b v.b

private lemma repModToProd_proj (k : ℕ) (x : RepRingZ2Mod (k + 1)) :
    (repModToProd k (repModProj k x)).1 = (repModToProd (k + 1) x).1 ∧
    (repModToProd k (repModProj k x)).2 =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (repModToProd (k + 1) x).2 :=
  Quot.inductionOn x fun u => ⟨rfl, by
    change (u.b : ZMod (2 ^ k)) =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (u.b : ZMod (2 ^ (k + 1)))
    rw [map_intCast]⟩

private def prodToRepMod (k : ℕ) (p : ℤ × ZMod (2 ^ k)) : RepRingZ2Mod k :=
  Quot.mk _ ⟨p.1 - (p.2.val : ℤ), (p.2.val : ℤ)⟩

private lemma prodToRepMod_left_inv (k : ℕ) (x : RepRingZ2Mod k) :
    prodToRepMod k (repModToProd k x) = x :=
  Quot.inductionOn x fun u => Quot.sound ⟨by
    change (u.a + u.b - ((u.b : ZMod (2 ^ k)).val : ℤ)) + ((u.b : ZMod (2 ^ k)).val : ℤ) = u.a + u.b
    omega, by
    change ((2 : ℤ) ^ k) ∣ (((u.b : ZMod (2 ^ k)).val : ℤ) - u.b)
    have hd : ((2 ^ k : ℕ) : ℤ) ∣ (((u.b : ZMod (2 ^ k)).val : ℤ) - u.b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
    simpa using hd⟩

private lemma prodToRepMod_right_inv (k : ℕ) (p : ℤ × ZMod (2 ^ k)) :
    repModToProd k (prodToRepMod k p) = p := by
  refine Prod.ext ?_ ?_
  · change (p.1 - (p.2.val : ℤ)) + (p.2.val : ℤ) = p.1
    omega
  · change (((p.2.val : ℤ) : ZMod (2 ^ k))) = p.2
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private def repHatEquiv : RepRingZ2Hat ≃+ (ℤ × Padic2Int) where
  toFun f :=
    ((repModToProd 0 (f.1 0)).1,
     ⟨fun k => (repModToProd k (f.1 k)).2, fun k => by
       have h := (repModToProd_proj k (f.1 (k + 1))).2
       rw [f.2 k] at h
       exact h.symm⟩)
  invFun p :=
    ⟨fun k => prodToRepMod k (p.1, p.2.1 k), fun k => by
      have hcompat := p.2.2 k
      have hcast : ((p.2.1 (k + 1)).val : ZMod (2 ^ k)) = p.2.1 k := by
        rw [← hcompat]
        have hnat : ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
            ((p.2.1 (k + 1)).val : ZMod (2 ^ (k + 1))) = ((p.2.1 (k + 1)).val : ZMod (2 ^ k)) :=
          map_natCast _ _
        rw [ZMod.natCast_zmod_val] at hnat
        exact hnat.symm
      refine Quot.sound ⟨by
        change (p.1 - ((p.2.1 (k + 1)).val : ℤ)) + ((p.2.1 (k + 1)).val : ℤ) =
               (p.1 - ((p.2.1 k).val : ℤ)) + ((p.2.1 k).val : ℤ)
        omega, by
        change ((2 : ℤ) ^ k) ∣ (((p.2.1 (k + 1)).val : ℤ) - ((p.2.1 k).val : ℤ))
        have hd : ((2 ^ k : ℕ) : ℤ) ∣ (((p.2.1 (k + 1)).val : ℤ) - ((p.2.1 k).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
              hcast, ZMod.natCast_zmod_val, sub_self]
        simpa using hd⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext k
    have hconst : ∀ m : ℕ, (repModToProd m (f.1 m)).1 = (repModToProd 0 (f.1 0)).1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          have h := (repModToProd_proj m (f.1 (m + 1))).1
          rw [f.2 m] at h
          rw [← h, ih]
    change prodToRepMod k ((repModToProd 0 (f.1 0)).1, (repModToProd k (f.1 k)).2) = f.1 k
    rw [← hconst k]
    exact prodToRepMod_left_inv k (f.1 k)
  right_inv p := by
    cases p with
    | mk m z =>
      have h1 : (repModToProd 0 (prodToRepMod 0 (m, z.1 0))).1 = m :=
        congrArg (fun q : ℤ × ZMod (2 ^ 0) => q.1) (prodToRepMod_right_inv 0 (m, z.1 0))
      have h2 : (fun k => (repModToProd k (prodToRepMod k (m, z.1 k))).2) = z.1 :=
        funext fun k => congrArg (fun q : ℤ × ZMod (2 ^ k) => q.2) (prodToRepMod_right_inv k (m, z.1 k))
      exact Prod.ext h1 (Subtype.ext h2)
  map_add' f g := by
    have h1 : (repModToProd 0 (f.1 0 + g.1 0)).1 =
        (repModToProd 0 (f.1 0)).1 + (repModToProd 0 (g.1 0)).1 :=
      congrArg (fun q : ℤ × ZMod (2 ^ 0) => q.1) (repModToProd_add 0 (f.1 0) (g.1 0))
    have h2 : (fun k => (repModToProd k (f.1 k + g.1 k)).2) =
        (fun k => (repModToProd k (f.1 k)).2 + (repModToProd k (g.1 k)).2) :=
      funext fun k => congrArg (fun q : ℤ × ZMod (2 ^ k) => q.2) (repModToProd_add k (f.1 k) (g.1 k))
    exact Prod.ext h1 (Subtype.ext h2)

/-! ### Part 3: Injectivity, non-surjectivity, and non-bijectivity -/

private lemma int_eq_zero_of_pow_two_dvd (m : ℤ) (h : ∀ k : ℕ, ((2 : ℤ) ^ k) ∣ m) : m = 0 := by
  by_contra hm
  have hpos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hlt : m.natAbs < 2 ^ m.natAbs := Nat.lt_two_pow_self
  rcases h m.natAbs with ⟨q, hq⟩
  have hnat : 2 ^ m.natAbs ∣ m.natAbs := by
    refine ⟨q.natAbs, ?_⟩
    have := congrArg Int.natAbs hq
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hle : 2 ^ m.natAbs ≤ m.natAbs := Nat.le_of_dvd hpos hnat
  omega

private lemma repCompletionMap_injective : Function.Injective repCompletionMap := by
  intro x y hxy
  have hprod : repHatEquiv (repCompletionMap x) = repHatEquiv (repCompletionMap y) :=
    congrArg repHatEquiv hxy
  have hsum : x.a + x.b = y.a + y.b := congrArg Prod.fst hprod
  have hdvd : ∀ k : ℕ, ((2 : ℤ) ^ k) ∣ (x.b - y.b) := by
    intro k
    have hk : (x.b : ZMod (2 ^ k)) = (y.b : ZMod (2 ^ k)) :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd hprod)) k
    have h0 : ((x.b - y.b : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [Int.cast_sub, hk, sub_self]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.b - y.b) (2 ^ k)).mp h0
    simpa using hd
  have hb : x.b = y.b := sub_eq_zero.mp (int_eq_zero_of_pow_two_dvd (x.b - y.b) hdvd)
  have ha : x.a = y.a := by omega
  cases x; cases y
  simp only at ha hb
  rw [ha, hb]

private def hensel3 : ℕ → ℤ
  | 0 => 1
  | k + 1 => hensel3 k * (2 - 3 * hensel3 k)

private lemma hensel3_mod (k : ℕ) : ((2 : ℤ) ^ (2 ^ k)) ∣ (1 - 3 * hensel3 k) := by
  induction k with
  | zero =>
      refine ⟨-1, ?_⟩
      decide
  | succ k ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨q * q, ?_⟩
      have hstep : 1 - 3 * hensel3 (k + 1) = (1 - 3 * hensel3 k) * (1 - 3 * hensel3 k) := by
        dsimp only [hensel3]
        have h1 : 1 - 3 * (hensel3 k * (2 - 3 * hensel3 k)) =
            1 - 6 * hensel3 k + 9 * (hensel3 k * hensel3 k) := by
          rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc]
          have : (3 : ℤ) * hensel3 k * 2 = 6 * hensel3 k := by
            rw [mul_comm _ (2 : ℤ), ← mul_assoc]; rfl
          have : (3 : ℤ) * hensel3 k * (3 * hensel3 k) = 9 * (hensel3 k * hensel3 k) := by
            rw [mul_assoc, mul_left_comm (hensel3 k) 3, ← mul_assoc (3 : ℤ) 3]; rfl
          omega
        have h2 : (1 - 3 * hensel3 k) * (1 - 3 * hensel3 k) =
            1 - 6 * hensel3 k + 9 * (hensel3 k * hensel3 k) := by
          rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one]
          have : (3 : ℤ) * hensel3 k * (3 * hensel3 k) = 9 * (hensel3 k * hensel3 k) := by
            rw [mul_assoc, mul_left_comm (hensel3 k) 3, ← mul_assoc (3 : ℤ) 3]; rfl
          omega
        rw [h1, h2]
      rw [hstep, hq, pow_succ, mul_two, pow_add]
      rw [mul_assoc, mul_left_comm q ((2 : ℤ) ^ (2 ^ k)), ← mul_assoc]

private lemma hensel3_pow_dvd (k : ℕ) : ((2 : ℤ) ^ k) ∣ (1 - 3 * hensel3 k) :=
  dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_of_lt Nat.lt_two_pow_self)) (hensel3_mod k)

private def padicInv3 : Padic2Int :=
  ⟨fun k => (hensel3 k : ZMod (2 ^ k)), fun k => by
    rw [map_intCast]
    have hd : ((2 : ℤ) ^ k) ∣ (hensel3 (k + 1) - hensel3 k) := by
      have hdiff : hensel3 (k + 1) - hensel3 k = hensel3 k * (1 - 3 * hensel3 k) := by
        dsimp only [hensel3]
        rw [mul_sub, mul_sub, mul_one]
        have : hensel3 k * 2 - hensel3 k = hensel3 k := by omega
        omega
      rw [hdiff]
      exact dvd_mul_of_dvd_right (hensel3_pow_dvd k) (hensel3 k)
    have h0 : ((hensel3 (k + 1) - hensel3 k : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hd
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0⟩

private lemma repCompletionMap_not_surjective : ¬ Function.Surjective repCompletionMap := by
  intro hsurj
  rcases hsurj (repHatEquiv.symm (0, padicInv3)) with ⟨x, hx⟩
  have heq := congrArg repHatEquiv hx
  rw [repHatEquiv.apply_symm_apply] at heq
  have hdvd : ∀ k : ℕ, ((2 : ℤ) ^ k) ∣ (1 - 3 * x.b) := by
    intro k
    have hk : (x.b : ZMod (2 ^ k)) = (hensel3 k : ZMod (2 ^ k)) :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd heq)) k
    have h1 : ((1 - 3 * x.b : ℤ) : ZMod (2 ^ k)) = ((1 - 3 * hensel3 k : ℤ) : ZMod (2 ^ k)) := by
      simp [hk]
    have h2 : ((1 - 3 * hensel3 k : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hensel3_pow_dvd k
    rw [h2] at h1
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - 3 * x.b) (2 ^ k)).mp h1
    simpa using hd
  have hzero : 1 - 3 * x.b = 0 := int_eq_zero_of_pow_two_dvd (1 - 3 * x.b) hdvd
  omega

private def natToInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)

private lemma natToInt_surjective : Function.Surjective natToInt := by
  intro z
  cases z with
  | ofNat m =>
      refine ⟨2 * m, ?_⟩
      simp [natToInt]
  | negSucc m =>
      refine ⟨2 * m + 1, ?_⟩
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [natToInt, h1, h2]
      rfl

private def unpair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
      let p := unpair n
      if p.1 = 0 then (p.2 + 1, 0) else (p.1 - 1, p.2 + 1)

private lemma unpair_surjective : Function.Surjective unpair := by
  intro ⟨a, b⟩
  have hgen : ∀ s a b : ℕ, a + b = s → ∃ n : ℕ, unpair n = (a, b) := by
    intro s
    induction s with
    | zero =>
        intro a b hab
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb
        exact ⟨0, rfl⟩
    | succ s ih =>
        intro a b hab
        induction b generalizing a with
        | zero =>
            rcases ih 0 s (by omega) with ⟨n, hn⟩
            refine ⟨n + 1, ?_⟩
            have ha : a = s + 1 := by omega
            subst ha
            simp [unpair, hn]
        | succ b ihb =>
            rcases ihb (a + 1) (by omega) with ⟨n, hn⟩
            refine ⟨n + 1, ?_⟩
            simp [unpair, hn]
  exact hgen (a + b) a b rfl

private def natToRep (n : ℕ) : RepRingZ2 :=
  let p := unpair n
  ⟨natToInt p.1, natToInt p.2⟩

private lemma natToRep_surjective : Function.Surjective natToRep := by
  intro ⟨a, b⟩
  rcases natToInt_surjective a with ⟨m₁, hm₁⟩
  rcases natToInt_surjective b with ⟨m₂, hm₂⟩
  rcases unpair_surjective (m₁, m₂) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simp only [natToRep, hn, hm₁, hm₂]

private def bitsPrefix (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitsPrefix b k + if b k then 2 ^ k else 0

private lemma bitsPrefix_lt (b : ℕ → Bool) (k : ℕ) : bitsPrefix b k < 2 ^ k := by
  induction k with
  | zero => simp [bitsPrefix]
  | succ k ih =>
      dsimp only [bitsPrefix]
      rw [pow_succ, mul_two]
      cases b k <;> simp <;> omega

private def bitsToPadic (b : ℕ → Bool) : Padic2Int :=
  ⟨fun k => (bitsPrefix b k : ZMod (2 ^ k)), fun k => by
    rw [map_natCast]
    dsimp only [bitsPrefix]
    rw [Nat.cast_add]
    cases b k with
    | false => simp
    | true =>
        simp only [ite_true]
        have h0 : ((2 ^ k : ℕ) : ZMod (2 ^ k)) = 0 := ZMod.natCast_self (2 ^ k)
        rw [h0, add_zero]⟩

private lemma no_bijection_rep_hat :
    ¬ ∃ f : RepRingZ2 → RepRingZ2Hat, Function.Bijective f := by
  rintro ⟨f, _, hsurj⟩
  let b : ℕ → Bool := fun n =>
    !(((repHatEquiv (f (natToRep n))).2.1 (n + 1)).val / 2 ^ n % 2 == 1)
  rcases hsurj (repHatEquiv.symm (0, bitsToPadic b)) with ⟨x, hx⟩
  rcases natToRep_surjective x with ⟨n, hn⟩
  subst hn
  have heq := congrArg repHatEquiv hx
  rw [repHatEquiv.apply_symm_apply] at heq
  have hval : ((repHatEquiv (f (natToRep n))).2.1 (n + 1)).val = bitsPrefix b (n + 1) := by
    have hk := congrFun (congrArg Subtype.val (congrArg Prod.snd heq)) (n + 1)
    rw [hk]
    change ((bitsPrefix b (n + 1) : ZMod (2 ^ (n + 1))).val) = bitsPrefix b (n + 1)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsPrefix_lt b (n + 1))]
  have hbit : bitsPrefix b (n + 1) / 2 ^ n % 2 = if b n then 1 else 0 := by
    dsimp only [bitsPrefix]
    have hlt := bitsPrefix_lt b n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    cases hbn : b n with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlt]
    | true =>
        simp only [↓reduceIte]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  have hdiag : b n = !(((repHatEquiv (f (natToRep n))).2.1 (n + 1)).val / 2 ^ n % 2 == 1) := rfl
  rw [hval, hbit] at hdiag
  cases hbn : b n <;> simp [hbn] at hdiag

private theorem main_proof :
    (∀ (G : Type) [Group G] [Fintype G] (K : Type) [CommRing K],
      IsUnit (Fintype.card G : K) →
      (∀ (k : ℕ) (f : BarCocycle G K (k + 1)),
        ∃ g : BarCochain G K k, barCoboundary g = f.1) ∧
      (∃ e : BarCocycle G K 0 ≃+ K,
        ∀ f : BarCocycle G K 0, e f = f.1.1 (fun _ => 1))) ∧
    (∀ (n : ℕ) [NeZero n] (K : Type) [CommRing K] [Nontrivial K],
      2 ≤ n →
      ¬ ∃ (φ : BarCocycle (Multiplicative (ZMod n)) K 0 → (ZMod n → K)),
        Function.Bijective φ ∧
        (∀ (c : K) (x : BarCocycle (Multiplicative (ZMod n)) K 0)
           (cx : BarCocycle (Multiplicative (ZMod n)) K 0),
          (∀ σ, cx.1.1 σ = c * x.1.1 σ) → ∀ j, φ cx j = c * φ x j)) ∧
    Nonempty (RepRingZ2Hat ≃+ (ℤ × Padic2Int)) ∧
    Function.Injective repCompletionMap ∧
    ¬ Function.Surjective repCompletionMap ∧
    ¬ ∃ f : RepRingZ2 → RepRingZ2Hat, Function.Bijective f :=
  ⟨fun G _ _ K _ hG =>
      ⟨bar_cocycle_is_coboundary hG, ⟨barCocycleZeroEquiv G K, fun _ => rfl⟩⟩,
   fun n _ K _ _ hn => no_linear_bij_bar_rep n K hn,
   ⟨repHatEquiv⟩,
   repCompletionMap_injective,
   repCompletionMap_not_surjective,
   no_bijection_rep_hat⟩

end OMA.P_mo_108438

theorem OMA.solution : type_of% @OMA.S_mo_108438.main :=
  OMA.P_mo_108438.main_proof
