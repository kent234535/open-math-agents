import OMAStatements.S_mo_294202

open OMA.S_mo_294202

private local instance {K : Type*} [AddCommMonoid K] : Std.Associative (α := K) (· + ·) := ⟨add_assoc⟩
private local instance {K : Type*} [AddCommMonoid K] : Std.Commutative (α := K) (· + ·) := ⟨add_comm⟩
private local instance {K : Type*} [CommRing K] : Std.Associative (α := K) (· * ·) := ⟨mul_assoc⟩
private local instance {K : Type*} [CommRing K] : Std.Commutative (α := K) (· * ·) := ⟨mul_comm⟩


private local instance : DecidablePred IsGL2F3 := fun A =>
  inferInstanceAs (Decidable (f3MatDet A ≠ 0))
private local instance : DecidablePred IsSL2F3 := fun A =>
  inferInstanceAs (Decidable (f3MatDet A = 1))

private lemma fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  funext i
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ a : Fin 3, P a := by
  intro a; rcases a with ⟨_ | _ | _ | n, ha⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma k_nat_cast_add {K : Type*} [Field K] (m : ℕ) :
    ∀ n : ℕ, ((m + n : ℕ) : K) = (m : K) + (n : K)
  | 0 => by simp
  | n + 1 => by rw [← Nat.add_assoc, Nat.cast_succ, Nat.cast_succ, k_nat_cast_add m n, add_assoc]

private lemma k_nat_cast_mul {K : Type*} [Field K] (m : ℕ) :
    ∀ n : ℕ, ((m * n : ℕ) : K) = (m : K) * (n : K)
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, k_nat_cast_add, k_nat_cast_mul m n, Nat.cast_succ, mul_add, mul_one]

private lemma k_ofNat_eq {K : Type*} [Field K] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K) = ((n : ℕ) : K) :=
  (Nat.cast_ofNat (R := K)).symm

/-! ### Part 0: Elementary vector-space and field lemmas -/

private lemma g_add_left_cancel {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a + b = a + c) : b = c := by
  have := congrArg (-a + ·) h
  simpa only [← add_assoc, neg_add_cancel, zero_add] using this

private lemma g_neg_add {G : Type*} [AddCommGroup G] (a b : G) : -(a + b) = -a + -b := by
  have h : (-a + -b) + (a + b) = 0 := by
    have : (-a + -b) + (a + b) = (-a + a) + (-b + b) := by ac_rfl
    rw [this, neg_add_cancel, neg_add_cancel, add_zero]
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma k_inv_mul_cancel {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private lemma k_mul_eq_zero {K : Type*} [Field K] {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have := congrArg (a⁻¹ * ·) h
    simpa only [← mul_assoc, k_inv_mul_cancel ha, one_mul, mul_zero] using this

private lemma vs_smul_zero_right {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) : smul a 0 = 0 := by
  have h : smul a 0 + smul a 0 = smul a 0 + 0 := by rw [← hvs.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma vs_smul_zero_left {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) : smul 0 x = 0 := by
  have h : smul 0 x + smul 0 x = smul 0 x + 0 := by rw [← hvs.2.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma vs_smul_neg_left {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) (x : V) :
    smul (-a) x = -smul a x := by
  have h : smul (-a) x + smul a x = 0 := by
    rw [← hvs.2.1, neg_add_cancel, vs_smul_zero_left hvs]
  exact eq_neg_of_add_eq_zero_left h

private lemma vs_smul_neg_right {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (a : K) (x : V) :
    smul a (-x) = -smul a x := by
  have h : smul a (-x) + smul a x = 0 := by
    rw [← hvs.1, neg_add_cancel, vs_smul_zero_right hvs]
  exact eq_neg_of_add_eq_zero_left h

private lemma vs_smul_neg_one {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) : smul (-1) x = -x := by
  rw [vs_smul_neg_left hvs, hvs.2.2.2]

private lemma lin_zero {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    {smulV : K → V → V} {smulW : K → W → W} {T : V → W} (hT : IsLinear smulV smulW T) :
    T 0 = 0 := by
  have h : T 0 + T 0 = T 0 + 0 := by rw [← hT.1, add_zero, add_zero]
  exact g_add_left_cancel h

private lemma lin_neg {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    {smulV : K → V → V} {smulW : K → W → W} {T : V → W} (hT : IsLinear smulV smulW T) (x : V) :
    T (-x) = -T x := by
  have h : T (-x) + T x = 0 := by rw [← hT.1, neg_add_cancel, lin_zero hT]
  exact eq_neg_of_add_eq_zero_left h

private lemma vs_smul_two {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (x : V) :
    smul 2 x = x + x := by
  have h2 : (2 : K) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, hvs.2.1, hvs.2.2.2]

private lemma vs_eq_zero_of_eq_neg {K V : Type*} [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul) (h2 : (2 : K) ≠ 0) {x : V}
    (hx : x = -x) : x = 0 := by
  have hsum : smul 2 x = 0 := by
    rw [vs_smul_two hvs]
    calc x + x = x + -x := congrArg (x + ·) hx
      _ = 0 := add_neg_cancel x
  have := congrArg (smul (2 : K)⁻¹) hsum
  rw [← hvs.2.2.1, k_inv_mul_cancel h2, hvs.2.2.2, vs_smul_zero_right hvs] at this
  exact this

/-! ### Part 1: Clifford / Gelbart–Knapp self-twist criterion -/

private lemma g_neg_zero {A : Type*} [AddCommGroup A] : -(0 : A) = 0 := by
  have := add_neg_cancel (0 : A)
  rwa [zero_add] at this

private lemma part1a {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} (_hN : IsNormalSubgroup N)
    {χ : G → K} (_hχ : IsChar χ)
    (h2 : (2 : K) ≠ 0)
    (_hquad : ∀ g, χ g * χ g = 1)
    (htriv : ∀ n, N n → χ n = 1)
    {g₀ : G} (hg₀ : χ g₀ = -1)
    {T : V → V} (hTlin : IsLinear smul smul T)
    (hTinv : ∀ v, T (T v) = v)
    (hTint : ∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v)))
    (hne : ∃ v : V, v ≠ 0) :
    let Vp : V → Prop := fun v => T v = v
    let Vm : V → Prop := fun v => T v = -v
    IsSubrep smul ρ N Vp ∧
    IsSubrep smul ρ N Vm ∧
    (∃ v, Vp v ∧ v ≠ 0) ∧
    (∃ v, Vm v ∧ v ≠ 0) ∧
    (∀ v, Vp v → Vm (ρ g₀ v)) ∧
    (∀ v, Vm v → Vp (ρ g₀ v)) ∧
    (∀ v, ∃ vp vm, Vp vp ∧ Vm vm ∧ v = vp + vm ∧
      ∀ wp wm, Vp wp → Vm wm → v = wp + wm → wp = vp ∧ wm = vm) := by
  intro Vp Vm
  have hVp_sub : IsSubrep smul ρ N Vp := by
    refine ⟨⟨lin_zero hTlin, fun x y hx hy => by simp only [Vp, hTlin.1, hx, hy],
             fun a x hx => by simp only [Vp, hTlin.2, hx]⟩,
            fun n v hn hv => ?_⟩
    simp only [Vp] at hv ⊢
    rw [hTint n v, htriv n hn, hvs.2.2.2, hv]
  have hVm_sub : IsSubrep smul ρ N Vm := by
    refine ⟨⟨by simp only [Vm, lin_zero hTlin, g_neg_zero],
             fun x y hx hy => by simp only [Vm, hTlin.1, hx, hy, g_neg_add],
             fun a x hx => by simp only [Vm, hTlin.2, hx, vs_smul_neg_right hvs]⟩,
            fun n v hn hv => ?_⟩
    simp only [Vm] at hv ⊢
    rw [hTint n v, htriv n hn, hvs.2.2.2, hv, lin_neg (hrep.1 n)]
  have hswap_pm : ∀ v, Vp v → Vm (ρ g₀ v) := by
    intro v hv
    simp only [Vp, Vm] at hv ⊢
    rw [hTint g₀ v, hg₀, vs_smul_neg_one hvs, hv]
  have hswap_mp : ∀ v, Vm v → Vp (ρ g₀ v) := by
    intro v hv
    simp only [Vp, Vm] at hv ⊢
    rw [hTint g₀ v, hg₀, vs_smul_neg_one hvs, hv, lin_neg (hrep.1 g₀), neg_neg]
  have hdecomp : ∀ v, ∃ vp vm, Vp vp ∧ Vm vm ∧ v = vp + vm ∧
      ∀ wp wm, Vp wp → Vm wm → v = wp + wm → wp = vp ∧ wm = vm := by
    intro v
    let vp := smul (2 : K)⁻¹ (v + T v)
    let vm := smul (2 : K)⁻¹ (v - T v)
    have hvp : Vp vp := by
      simp only [Vp, vp, hTlin.2, hTlin.1, hTinv v, add_comm]
    have hvm : Vm vm := by
      simp only [Vm, vm, hTlin.2, sub_eq_add_neg, hTlin.1, lin_neg hTlin, hTinv v,
        ← vs_smul_neg_right hvs, g_neg_add, neg_neg, add_comm]
    have hsum : v = vp + vm := by
      simp only [vp, vm, ← hvs.1, sub_eq_add_neg]
      have hre : v + T v + (v + -T v) = (v + v) + (T v + -T v) := by ac_rfl
      rw [hre, add_neg_cancel, add_zero, ← vs_smul_two hvs, ← hvs.2.2.1,
          k_inv_mul_cancel h2, hvs.2.2.2]
    refine ⟨vp, vm, hvp, hvm, hsum, fun wp wm hwp hwm hw => ?_⟩
    have hdiff : wp + -vp = -(wm + -vm) := by
      have h1 : wp + wm = vp + vm := hw.symm.trans hsum
      have h2' : (wp + -vp) + (wm + -vm) = (wp + wm) + -(vp + vm) := by
        rw [g_neg_add]; ac_rfl
      have h3 : (wp + -vp) + (wm + -vm) = 0 := by rw [h2', h1, add_neg_cancel]
      exact eq_neg_of_add_eq_zero_left h3
    have hTdiff : T (wp + -vp) = -(wp + -vp) := by
      have hT1 : T (wp + -vp) = wp + -vp := by
        rw [hTlin.1, lin_neg hTlin, hwp, hvp]
      have hT2 : T (-(wm + -vm)) = wm + -vm := by
        rw [lin_neg hTlin, hTlin.1, lin_neg hTlin, hwm, hvm, neg_neg, g_neg_add, neg_neg]
      rw [hdiff] at hT1
      rw [hdiff, hT2, neg_neg]
    have hTdiff1 : T (wp + -vp) = wp + -vp := by
      rw [hTlin.1, lin_neg hTlin, hwp, hvp]
    have h0 : wp + -vp = 0 := vs_eq_zero_of_eq_neg hvs h2 (hTdiff1.symm.trans hTdiff)
    have hwp_eq : wp = vp := by
      have := congrArg (· + vp) h0
      simpa only [add_assoc, neg_add_cancel, add_zero, zero_add] using this
    refine ⟨hwp_eq, ?_⟩
    rw [hwp_eq] at hw
    exact g_add_left_cancel (hw.symm.trans hsum)
  have hρg₀_inj : ∀ x, ρ g₀ x = 0 → x = 0 := by
    intro x hx
    have h1 := congrArg (ρ g₀⁻¹) hx
    rw [← hrep.2.2, inv_mul_cancel, hrep.2.1, lin_zero (hrep.1 g₀⁻¹)] at h1
    exact h1
  rcases hne with ⟨v₀, hv₀⟩
  rcases hdecomp v₀ with ⟨vp₀, vm₀, hvp₀, hvm₀, hv₀sum, _⟩
  have hne_both : (∃ v, Vp v ∧ v ≠ 0) ∧ (∃ v, Vm v ∧ v ≠ 0) := by
    by_cases hp : vp₀ = 0
    · have hm : vm₀ ≠ 0 := by
        intro h; rw [hp, h, add_zero] at hv₀sum; exact hv₀ hv₀sum
      exact ⟨⟨ρ g₀ vm₀, hswap_mp vm₀ hvm₀, fun h => hm (hρg₀_inj vm₀ h)⟩, ⟨vm₀, hvm₀, hm⟩⟩
    · exact ⟨⟨vp₀, hvp₀, hp⟩, ⟨ρ g₀ vp₀, hswap_pm vp₀ hvp₀, fun h => hp (hρg₀_inj vp₀ h)⟩⟩
  exact ⟨hVp_sub, hVm_sub, hne_both.1, hne_both.2, hswap_pm, hswap_mp, hdecomp⟩

private lemma part1b {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} (_hN : IsNormalSubgroup N)
    {χ : G → K} (_hχ : IsChar χ)
    (hquad : ∀ g, χ g = 1 ∨ χ g = -1)
    (_htriv : ∀ n, N n → χ n = 1)
    {V₁ V₂ : V → Prop}
    (hV₁ : IsSubrep smul ρ N V₁)
    (hV₂ : IsSubrep smul ρ N V₂)
    (hswap : ∀ g, (χ g = 1 → (∀ v, V₁ v → V₁ (ρ g v)) ∧ (∀ v, V₂ v → V₂ (ρ g v))) ∧
      (χ g = -1 → (∀ v, V₁ v → V₂ (ρ g v)) ∧ (∀ v, V₂ v → V₁ (ρ g v))))
    (hdecomp : ∀ v, ∃ v₁ v₂, V₁ v₁ ∧ V₂ v₂ ∧ v = v₁ + v₂ ∧
      ∀ w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → w₁ = v₁ ∧ w₂ = v₂) :
    ∃ T : V → V, IsLinear smul smul T ∧
      (∀ v, T (T v) = v) ∧
      (∀ v, V₁ v → T v = v) ∧
      (∀ v, V₂ v → T v = -v) ∧
      (∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v))) := by
  let p₁ : V → V := fun v => Classical.choose (hdecomp v)
  let p₂ : V → V := fun v => Classical.choose (Classical.choose_spec (hdecomp v))
  have hp : ∀ v, V₁ (p₁ v) ∧ V₂ (p₂ v) ∧ v = p₁ v + p₂ v ∧
      ∀ w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → w₁ = p₁ v ∧ w₂ = p₂ v :=
    fun v => Classical.choose_spec (Classical.choose_spec (hdecomp v))
  let T : V → V := fun v => p₁ v - p₂ v
  have hT_uniq : ∀ v w₁ w₂, V₁ w₁ → V₂ w₂ → v = w₁ + w₂ → T v = w₁ - w₂ := by
    intro v w₁ w₂ hw₁ hw₂ hvw
    rcases (hp v).2.2.2 w₁ w₂ hw₁ hw₂ hvw with ⟨h1, h2⟩
    simp only [T, h1, h2]
  have hTlin : IsLinear smul smul T := by
    refine ⟨fun x y => ?_, fun a x => ?_⟩
    · have h1 := hp x; have h2 := hp y
      have hsum : x + y = (p₁ x + p₁ y) + (p₂ x + p₂ y) := by
        calc x + y = (p₁ x + p₂ x) + (p₁ y + p₂ y) := congrArg₂ (· + ·) h1.2.2.1 h2.2.2.1
          _ = (p₁ x + p₁ y) + (p₂ x + p₂ y) := by ac_rfl
      rw [hT_uniq (x + y) (p₁ x + p₁ y) (p₂ x + p₂ y)
          (hV₁.1.2.1 _ _ h1.1 h2.1) (hV₂.1.2.1 _ _ h1.2.1 h2.2.1) hsum]
      simp only [T, sub_eq_add_neg, g_neg_add]; ac_rfl
    · have h1 := hp x
      have hsc : smul a x = smul a (p₁ x) + smul a (p₂ x) := by
        calc smul a x = smul a (p₁ x + p₂ x) := congrArg (smul a) h1.2.2.1
          _ = smul a (p₁ x) + smul a (p₂ x) := hvs.1 a (p₁ x) (p₂ x)
      rw [hT_uniq (smul a x) (smul a (p₁ x)) (smul a (p₂ x))
          (hV₁.1.2.2 a _ h1.1) (hV₂.1.2.2 a _ h1.2.1) hsc]
      simp only [T, sub_eq_add_neg, hvs.1, vs_smul_neg_right hvs]
  have hTinv : ∀ v, T (T v) = v := by
    intro v
    have h1 := hp v
    have hV₂neg : V₂ (-p₂ v) := by
      rw [← vs_smul_neg_one hvs]; exact hV₂.1.2.2 (-1) _ h1.2.1
    rw [hT_uniq (T v) (p₁ v) (-p₂ v) h1.1 hV₂neg (sub_eq_add_neg _ _)]
    rw [sub_eq_add_neg, neg_neg, ← h1.2.2.1]
  have hTV₁ : ∀ v, V₁ v → T v = v := by
    intro v hv
    rw [hT_uniq v v 0 hv hV₂.1.1 (add_zero v).symm, sub_eq_add_neg, g_neg_zero, add_zero]
  have hTV₂ : ∀ v, V₂ v → T v = -v := by
    intro v hv
    rw [hT_uniq v 0 v hV₁.1.1 hv (zero_add v).symm, sub_eq_add_neg, zero_add]
  have hTint : ∀ g v, T (ρ g v) = smul (χ g) (ρ g (T v)) := by
    intro g v
    have h1 := hp v
    rcases hquad g with hg | hg
    · have hρv : ρ g v = ρ g (p₁ v) + ρ g (p₂ v) := by
        calc ρ g v = ρ g (p₁ v + p₂ v) := congrArg (ρ g) h1.2.2.1
          _ = ρ g (p₁ v) + ρ g (p₂ v) := (hrep.1 g).1 _ _
      rw [hT_uniq (ρ g v) (ρ g (p₁ v)) (ρ g (p₂ v))
          ((hswap g).1 hg |>.1 _ h1.1) ((hswap g).1 hg |>.2 _ h1.2.1) hρv]
      rw [hg, hvs.2.2.2]
      simp only [T, sub_eq_add_neg, (hrep.1 g).1, lin_neg (hrep.1 g)]
    · have hρv : ρ g v = ρ g (p₂ v) + ρ g (p₁ v) := by
        calc ρ g v = ρ g (p₁ v + p₂ v) := congrArg (ρ g) h1.2.2.1
          _ = ρ g (p₁ v) + ρ g (p₂ v) := (hrep.1 g).1 _ _
          _ = ρ g (p₂ v) + ρ g (p₁ v) := add_comm _ _
      rw [hT_uniq (ρ g v) (ρ g (p₂ v)) (ρ g (p₁ v))
          ((hswap g).2 hg |>.2 _ h1.2.1) ((hswap g).2 hg |>.1 _ h1.1) hρv]
      rw [hg, vs_smul_neg_one hvs]
      simp only [T, sub_eq_add_neg, (hrep.1 g).1, lin_neg (hrep.1 g), g_neg_add, neg_neg, add_comm]
  exact ⟨T, hTlin, hTinv, hTV₁, hTV₂, hTint⟩

private lemma part1c {G K V : Type*} [Group G] [Field K] [AddCommGroup V]
    {smul : K → V → V} (hvs : IsVectorSpace smul)
    {ρ : G → V → V} (hrep : IsGroupRep smul ρ)
    {N : G → Prop} {μ : G → K} (hμ : IsChar μ) (htriv : ∀ n, N n → μ n = 1) :
    IsGroupRep smul (twistRep smul μ ρ) ∧
    (∀ n v, N n → twistRep smul μ ρ n v = ρ n v) ∧
    (∀ U, IsIrredOn smul ρ (fun _ => True) U ↔
      IsIrredOn smul (twistRep smul μ ρ) (fun _ => True) U) := by
  have htwist_rep : IsGroupRep smul (twistRep smul μ ρ) := by
    refine ⟨fun g => ⟨fun x y => by simp only [twistRep, (hrep.1 g).1, hvs.1],
                     fun a x => by simp only [twistRep, (hrep.1 g).2, ← hvs.2.2.1, mul_comm]⟩,
            fun v => by simp only [twistRep, hμ.2.1, hrep.2.1, hvs.2.2.2],
            fun g h v => by
              simp only [twistRep, hμ.2.2, hrep.2.2, (hrep.1 g).2, ← hvs.2.2.1]⟩
  have hsame : ∀ n v, N n → twistRep smul μ ρ n v = ρ n v := by
    intro n v hn
    simp only [twistRep, htriv n hn, hvs.2.2.2]
  have hsub_iff : ∀ W, IsSubrep smul ρ (fun _ => True) W ↔
      IsSubrep smul (twistRep smul μ ρ) (fun _ => True) W := by
    intro W
    constructor
    · intro hW
      refine ⟨hW.1, fun g v _ hv => ?_⟩
      exact hW.1.2.2 (μ g) _ (hW.2 g v trivial hv)
    · intro hW
      refine ⟨hW.1, fun g v _ hv => ?_⟩
      have h1 := hW.1.2.2 (μ g)⁻¹ _ (hW.2 g v trivial hv)
      simpa only [twistRep, ← hvs.2.2.1, k_inv_mul_cancel (hμ.1 g), hvs.2.2.2] using h1
  refine ⟨htwist_rep, hsame, fun U => ?_⟩
  constructor
  · intro ⟨hU, hne, hirr⟩
    exact ⟨(hsub_iff U).mp hU, hne, fun W hW hWU => hirr W ((hsub_iff W).mpr hW) hWU⟩
  · intro ⟨hU, hne, hirr⟩
    exact ⟨(hsub_iff U).mpr hU, hne, fun W hW hWU => hirr W ((hsub_iff W).mp hW) hWU⟩

/-! ### Part 2: Parabolic induction twisting identity & subquotients -/

private lemma part2a {G K : Type*} [Group G] [Field K]
    (B : G → Prop) (θ χ : G → K) (hχ : IsChar χ) :
    let M : (G → K) → (G → K) := fun f x => χ x * f x
    let Minv : (G → K) → (G → K) := fun f x => (χ x)⁻¹ * f x
    (∀ f, IsParabolicInd B θ f → IsParabolicInd B (fun b => χ b * θ b) (M f)) ∧
    (∀ f, IsParabolicInd B (fun b => χ b * θ b) f → IsParabolicInd B θ (Minv f)) ∧
    (∀ f, Minv (M f) = f) ∧
    (∀ f, M (Minv f) = f) ∧
    (∀ g f, M (twistRep (fun (c : K) h x => c * h x) χ rightReg g f) = rightReg g (M f)) := by
  intro M Minv
  refine ⟨fun f hf b g hb => ?_, fun f hf b g hb => ?_, fun f => ?_, fun f => ?_, fun g f => ?_⟩
  · simp only [M, hχ.2.2 b g, hf b g hb]; ac_rfl
  · simp only [Minv, hf b g hb, hχ.2.2 b g]
    have hinv : (χ b * χ g)⁻¹ = (χ b)⁻¹ * (χ g)⁻¹ := by
      have hne : χ b * χ g ≠ 0 := fun h => by
        rcases k_mul_eq_zero h with h1 | h2
        · exact hχ.1 b h1
        · exact hχ.1 g h2
      have hmul : ((χ b)⁻¹ * (χ g)⁻¹) * (χ b * χ g) = 1 := by
        calc ((χ b)⁻¹ * (χ g)⁻¹) * (χ b * χ g)
            = ((χ b)⁻¹ * χ b) * ((χ g)⁻¹ * χ g) := by ac_rfl
          _ = 1 * 1 := by rw [k_inv_mul_cancel (hχ.1 b), k_inv_mul_cancel (hχ.1 g)]
          _ = 1 := mul_one 1
      have := congrArg (· * (χ b * χ g)⁻¹) hmul
      simpa only [mul_assoc, Field.mul_inv_cancel _ hne, mul_one, one_mul] using this.symm
    rw [hinv]
    calc (χ b)⁻¹ * (χ g)⁻¹ * (χ b * θ b * f g)
        = ((χ b)⁻¹ * χ b) * (θ b * ((χ g)⁻¹ * f g)) := by ac_rfl
      _ = θ b * ((χ g)⁻¹ * f g) := by rw [k_inv_mul_cancel (hχ.1 b), one_mul]
  · funext x
    simp only [Minv, M, ← mul_assoc, k_inv_mul_cancel (hχ.1 x), one_mul]
  · funext x
    simp only [M, Minv, ← mul_assoc, Field.mul_inv_cancel (χ x) (hχ.1 x), one_mul]
  · funext x
    simp only [M, twistRep, rightReg, hχ.2.2 x g]
    ac_rfl

private lemma mat2Det_mul {F : Type*} [Field F] (A B : F × F × F × F) :
    mat2Det (mat2Mul A B) = mat2Det A * mat2Det B := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  simp only [mat2Det, mat2Mul, mul_add, add_mul, sub_eq_add_neg, mul_neg, neg_mul, g_neg_add]
  have h1 : a1 * b1 * (a3 * b2) + a2 * b3 * (a3 * b2) + (a1 * b1 * (a4 * b4) + a2 * b3 * (a4 * b4)) +
      (-(a1 * b2 * (a3 * b1)) + -(a2 * b4 * (a3 * b1)) + (-(a1 * b2 * (a4 * b3)) + -(a2 * b4 * (a4 * b3)))) =
      (a1 * b1 * (a3 * b2) + -(a1 * b2 * (a3 * b1))) +
      (a2 * b3 * (a4 * b4) + -(a2 * b4 * (a4 * b3))) +
      (a1 * b1 * (a4 * b4) + -(a1 * b2 * (a4 * b3)) + (-(a2 * b4 * (a3 * b1)) + a2 * b3 * (a3 * b2))) := by
    ac_rfl
  have h2 : a1 * b1 * (a3 * b2) = a1 * b2 * (a3 * b1) := by ac_rfl
  have h3 : a2 * b3 * (a4 * b4) = a2 * b4 * (a4 * b3) := by ac_rfl
  rw [h1, h2, add_neg_cancel, h3, add_neg_cancel, zero_add, zero_add]
  have h4 : a1 * a4 * (b1 * b4) + -(a1 * a4 * (b2 * b3)) +
      (-(a2 * a3 * (b1 * b4)) + a2 * a3 * (b2 * b3)) =
      a1 * b1 * (a4 * b4) + -(a1 * b2 * (a4 * b3)) +
      (-(a2 * b4 * (a3 * b1)) + a2 * b3 * (a3 * b2)) := by
    have e1 : a1 * a4 * (b1 * b4) = a1 * b1 * (a4 * b4) := by ac_rfl
    have e2 : a1 * a4 * (b2 * b3) = a1 * b2 * (a4 * b3) := by ac_rfl
    have e3 : a2 * a3 * (b1 * b4) = a2 * b4 * (a3 * b1) := by ac_rfl
    have e4 : a2 * a3 * (b2 * b3) = a2 * b3 * (a3 * b2) := by ac_rfl
    rw [e1, e2, e3, e4]
  rw [neg_neg, ← h4, add_assoc, ← add_assoc (-(a1 * a4 * (b2 * b3))), add_comm (-(a1 * a4 * (b2 * b3))), add_assoc, ← add_assoc]

private lemma part2b {F K : Type*} [Field F] [Field K]
    (χ₁ χ₂ η : F → K)
    (hηmul : ∀ a b, a ≠ 0 → b ≠ 0 → η (a * b) = η a * η b)
    (hηsq : ∀ a, a ≠ 0 → η a * η a = 1) :
    let M : ((F × F × F × F) → K) → ((F × F × F × F) → K) := fun f x => η (mat2Det x) * f x
    (∀ f, IsGL2Ind χ₁ χ₂ f →
      IsGL2Ind (fun a => η a * χ₁ a) (fun d => η d * χ₂ d) (M f)) ∧
    (∀ g f x, IsGL2 x → IsGL2 g →
      M (fun y => η (mat2Det g) * gl2RightReg g f y) x = gl2RightReg g (M f) x) ∧
    ((∀ a, a ≠ 0 → η a * χ₁ a = χ₂ a ∧ η a * χ₂ a = χ₁ a) ↔
      (∀ a, a ≠ 0 → χ₂ a = η a * χ₁ a)) := by
  intro M
  refine ⟨fun f hf a b d ha hd g hg => ?_, fun g f x hx hg => ?_, ?_⟩
  · have hdetB : mat2Det (a, b, 0, d) = a * d := by
      simp only [mat2Det, mul_zero, sub_eq_add_neg, neg_zero, add_zero]
    have had : a * d ≠ 0 := fun h => by
      rcases k_mul_eq_zero h with h1 | h2
      · exact ha h1
      · exact hd h2
    simp only [M, mat2Det_mul, hdetB, hηmul (a * d) (mat2Det g) had hg, hηmul a d ha hd,
      hf a b d ha hd g hg]
    ac_rfl
  · simp only [M, gl2RightReg, mat2Det_mul, hηmul (mat2Det x) (mat2Det g) hx hg]
    ac_rfl
  · constructor
    · intro h a ha; exact (h a ha).1.symm
    · intro h a ha
      refine ⟨(h a ha).symm, ?_⟩
      rw [h a ha, ← mul_assoc, hηsq a ha, one_mul]

private lemma part2c {G K : Type*} [Group G] [Field K]
    (B N : G → Prop) (θ χ : G → K) (hχ : IsChar χ) (htriv : ∀ n, N n → χ n = 1)
    (U W : (G → K) → Prop)
    (hU : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U)
    (hW : IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W)
    (hWU : ∀ f, W f → U f)
    (hUind : ∀ f, U f → IsParabolicInd B θ f) :
    let M : (G → K) → (G → K) := fun f x => χ x * f x
    let U' : (G → K) → Prop := fun h => ∃ f, U f ∧ M f = h
    let W' : (G → K) → Prop := fun h => ∃ f, W f ∧ M f = h
    IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) U' ∧
    IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) W' ∧
    (∀ h, W' h → U' h) ∧
    (∀ h, U' h → IsParabolicInd B (fun b => χ b * θ b) h) ∧
    (∀ n f, N n → M (rightReg n f) = rightReg n (M f)) := by
  intro M U' W'
  have hsub : ∀ S : (G → K) → Prop,
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) S →
      IsSubrep (fun (c : K) f x => c * f x) rightReg (fun _ => True) (fun h => ∃ f, S f ∧ M f = h) := by
    intro S hS
    refine ⟨⟨⟨0, hS.1.1, by funext x; simp [M]⟩,
             fun h₁ h₂ ⟨f₁, hf₁, he₁⟩ ⟨f₂, hf₂, he₂⟩ =>
               ⟨f₁ + f₂, hS.1.2.1 f₁ f₂ hf₁ hf₂, by
                 funext x; rw [← he₁, ← he₂]; simp only [M, Pi.add_apply, mul_add]⟩,
             fun a h ⟨f, hf, he⟩ =>
               ⟨fun x => a * f x, hS.1.2.2 a f hf, by
                 funext x; rw [← he]; simp only [M]; ac_rfl⟩⟩,
            fun g h _ ⟨f, hf, he⟩ => ?_⟩
    refine ⟨fun x => χ g * rightReg g f x, hS.1.2.2 (χ g) _ (hS.2 g f trivial hf), ?_⟩
    rw [← he]
    funext x
    simp only [M, rightReg, hχ.2.2 x g]
    ac_rfl
  refine ⟨hsub U hU, hsub W hW,
          fun h ⟨f, hf, he⟩ => ⟨f, hWU f hf, he⟩,
          fun h ⟨f, hf, he⟩ => by
            rw [← he]
            exact (part2a B θ χ hχ).1 f (hUind f hf),
          fun n f hn => by
            funext x
            simp only [M, rightReg, hχ.2.2 x n, htriv n hn, mul_one]⟩

/-! ### Part 3a: `[GL₂(𝔽₃), GL₂(𝔽₃)] = SL₂(𝔽₃)` -/

private abbrev M3 := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def sl2CommWitness : M3 → M3 × M3
  | (0, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 1, 1))
  | (0, 1, 2, 1) => ((0, 1, 1, 0), (0, 1, 1, 1))
  | (0, 1, 2, 2) => ((0, 1, 1, 0), (0, 1, 2, 2))
  | (0, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 1, 2))
  | (0, 2, 1, 1) => ((0, 1, 1, 0), (0, 1, 1, 2))
  | (0, 2, 1, 2) => ((0, 1, 1, 0), (0, 1, 2, 1))
  | (1, 0, 0, 1) => ((0, 1, 1, 0), (0, 1, 1, 0))
  | (1, 0, 1, 1) => ((1, 0, 0, 2), (1, 0, 1, 1))
  | (1, 0, 2, 1) => ((1, 0, 0, 2), (1, 0, 2, 1))
  | (1, 1, 0, 1) => ((1, 0, 0, 2), (1, 1, 0, 1))
  | (1, 1, 1, 2) => ((0, 1, 2, 0), (0, 1, 1, 1))
  | (1, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 0, 1))
  | (1, 2, 0, 1) => ((1, 0, 0, 2), (1, 1, 0, 2))
  | (1, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 0, 1))
  | (1, 2, 2, 2) => ((0, 1, 2, 0), (0, 1, 1, 2))
  | (2, 0, 0, 2) => ((0, 1, 1, 0), (0, 1, 2, 0))
  | (2, 0, 1, 2) => ((0, 1, 1, 1), (0, 1, 2, 2))
  | (2, 0, 2, 2) => ((0, 1, 1, 2), (0, 1, 2, 1))
  | (2, 1, 0, 2) => ((0, 1, 1, 1), (0, 1, 1, 2))
  | (2, 1, 1, 1) => ((0, 1, 1, 2), (0, 1, 2, 0))
  | (2, 1, 2, 0) => ((0, 1, 1, 0), (1, 2, 0, 2))
  | (2, 2, 0, 2) => ((0, 1, 1, 2), (0, 1, 1, 1))
  | (2, 2, 1, 0) => ((0, 1, 1, 0), (1, 1, 0, 2))
  | (2, 2, 2, 1) => ((0, 1, 1, 1), (0, 1, 2, 0))
  | _ => ((1, 0, 0, 1), (1, 0, 0, 1))

private lemma f3MatDet_mul (A B : M3) :
    f3MatDet (f3MatMul A B) = f3Mul (f3MatDet A) (f3MatDet B) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  revert a1 a2 a3 a4 b1 b2 b3 b4
  decide

private lemma f3MatDet_inv (A : M3) :
    f3MatDet A ≠ 0 → f3MatDet (f3MatInv A) = f3MatDet A := by
  rcases A with ⟨a1, a2, a3, a4⟩
  revert a1 a2 a3 a4
  decide

private lemma f3Comm_isSL2 (x y : M3) (hx : IsGL2F3 x) (hy : IsGL2F3 y) :
    IsSL2F3 (f3Comm x y) := by
  simp only [IsSL2F3, f3Comm, f3MatDet_mul, f3MatDet_inv x hx, f3MatDet_inv y hy]
  have h1 : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
      f3Mul (f3Mul (f3Mul a b) a) b = 1 := by decide
  exact h1 (f3MatDet x) (f3MatDet y) hx hy

private lemma sl2CommWitness_ok (g : M3) :
    IsSL2F3 g →
      IsGL2F3 (sl2CommWitness g).1 ∧
      IsGL2F3 (sl2CommWitness g).2 ∧
      f3MatMul (f3Comm (sl2CommWitness g).1 (sl2CommWitness g).2) (1, 0, 0, 1) = g := by
  rcases g with ⟨a, b, c, d⟩
  revert a b c d
  decide

private lemma part3a :
    (∀ x y, IsGL2F3 x → IsGL2F3 y → IsSL2F3 (f3Comm x y)) ∧
    (∀ g, IsSL2F3 g → ∃ cs : List (M3 × M3),
      (∀ p ∈ cs, IsGL2F3 p.1 ∧ IsGL2F3 p.2) ∧
      f3MatProd (cs.map (fun p => f3Comm p.1 p.2)) = g) := by
  refine ⟨f3Comm_isSL2, fun g hg => ?_⟩
  rcases sl2CommWitness_ok g hg with ⟨h1, h2, h3⟩
  refine ⟨[sl2CommWitness g], fun p hp => ?_, ?_⟩
  · simp only [List.mem_singleton] at hp
    rw [hp]
    exact ⟨h1, h2⟩
  · simpa only [List.map, f3MatProd] using h3

/-! ### Part 3b: Non-unitary irreducible parabolic induction on `GL₂(𝔽₃) × ℤ` -/

private lemma f3MatMul_assoc_all :
    ∀ (a1 a2 a3 a4 b1 b2 b3 b4 : Fin 3) (C : M3),
      f3MatMul (f3MatMul (a1, a2, a3, a4) (b1, b2, b3, b4)) C =
      f3MatMul (a1, a2, a3, a4) (f3MatMul (b1, b2, b3, b4) C) := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 C
  rcases C with ⟨c1, c2, c3, c4⟩
  have hadd : ∀ x y z : Fin 3, f3Add (f3Add x y) z = f3Add x (f3Add y z) := by decide
  have haddc : ∀ x y : Fin 3, f3Add x y = f3Add y x := by decide
  have hmul : ∀ x y z : Fin 3, f3Mul (f3Mul x y) z = f3Mul x (f3Mul y z) := by decide
  have hdl : ∀ x y z : Fin 3, f3Mul x (f3Add y z) = f3Add (f3Mul x y) (f3Mul x z) := by decide
  have hdr : ∀ x y z : Fin 3, f3Mul (f3Add x y) z = f3Add (f3Mul x z) (f3Mul y z) := by decide
  have h4 : ∀ p q r t : Fin 3,
      f3Add (f3Add p q) (f3Add r t) = f3Add (f3Add p r) (f3Add q t) := by decide
  simp only [f3MatMul, hdl, hdr, hmul]
  refine Prod.ext (h4 _ _ _ _) (Prod.ext (h4 _ _ _ _) (Prod.ext (h4 _ _ _ _) (h4 _ _ _ _)))

private lemma f3MatMul_assoc (A B C : M3) :
    f3MatMul (f3MatMul A B) C = f3MatMul A (f3MatMul B C) := by
  rcases A with ⟨a1, a2, a3, a4⟩
  rcases B with ⟨b1, b2, b3, b4⟩
  exact f3MatMul_assoc_all a1 a2 a3 a4 b1 b2 b3 b4 C

private lemma f3MatMul_one_right (A : M3) : f3MatMul A (1, 0, 0, 1) = A := by
  rcases A with ⟨a1, a2, a3, a4⟩; revert a1 a2 a3 a4; decide

private lemma f3MatMul_isGL2 (A B : M3) (hA : IsGL2F3 A) (hB : IsGL2F3 B) :
    IsGL2F3 (f3MatMul A B) := by
  simp only [IsGL2F3, f3MatDet_mul]
  have h : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → f3Mul a b ≠ 0 := by decide
  exact h (f3MatDet A) (f3MatDet B) hA hB

private def cosetIdx (g : M3) : Fin 4 :=
  if g.2.2.1 = 0 then 0
  else if g.2.2.2 = 0 then 1
  else if g.2.2.1 = g.2.2.2 then 2
  else 3

private def cosetRep : Fin 4 → M3
  | ⟨0, _⟩ => (1, 0, 0, 1)
  | ⟨1, _⟩ => (0, 2, 1, 0)
  | ⟨2, _⟩ => (0, 2, 1, 1)
  | ⟨3, _⟩ => (0, 2, 1, 2)

private def cosetBorel (g : M3) : M3 :=
  f3MatMul g (f3MatInv (cosetRep (cosetIdx g)))

private lemma cosetRep_isGL2 (i : Fin 4) : IsGL2F3 (cosetRep i) := by
  revert i; decide

private lemma coset_decomp (g : M3) :
    IsGL2F3 g →
      (cosetBorel g).2.2.1 = 0 ∧
      (cosetBorel g).1 ≠ 0 ∧
      (cosetBorel g).2.2.2 ≠ 0 ∧
      f3MatMul (cosetBorel g) (cosetRep (cosetIdx g)) = g := by
  rcases g with ⟨a, b, c, d⟩; revert a b c d; decide

private lemma cosetIdx_borel_mul (a b d : Fin 3) (_ha : a ≠ 0) (hd : d ≠ 0) (g : M3) :
    cosetIdx (f3MatMul (a, b, 0, d) g) = cosetIdx g := by
  rcases g with ⟨g1, g2, g3, g4⟩
  have h0 : ∀ x y : Fin 3, f3Add (f3Mul 0 x) y = y := by decide
  simp only [cosetIdx, f3MatMul, h0]
  have hkey : ∀ (d g3 g4 : Fin 3), d ≠ 0 →
      (if f3Mul d g3 = 0 then (0 : Fin 4)
       else if f3Mul d g4 = 0 then 1
       else if f3Mul d g3 = f3Mul d g4 then 2
       else 3) =
      (if g3 = 0 then 0 else if g4 = 0 then 1 else if g3 = g4 then 2 else 3) := by decide
  exact hkey d g3 g4 hd

private lemma cosetBorel_borel_mul (a b d : Fin 3) (ha : a ≠ 0) (hd : d ≠ 0) (g : M3) :
    (cosetBorel (f3MatMul (a, b, 0, d) g)).2.2.2 = f3Mul d (cosetBorel g).2.2.2 := by
  simp only [cosetBorel, cosetIdx_borel_mul a b d ha hd g, f3MatMul_assoc]
  generalize f3MatMul g (f3MatInv (cosetRep (cosetIdx g))) = X
  rcases X with ⟨x1, x2, x3, x4⟩
  have h : ∀ d x2 x4 : Fin 3, f3Add (f3Mul 0 x2) (f3Mul d x4) = f3Mul d x4 := by decide
  exact h d x2 x4

private lemma cosetIdx_rep (i : Fin 4) : cosetIdx (cosetRep i) = i := by
  revert i; decide

private lemma cosetBorel_rep (i : Fin 4) : (cosetBorel (cosetRep i)).2.2.2 = 1 := by
  revert i; decide

private lemma f3Eta_mul {K : Type*} [Field K] (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) :
    f3Eta (K := K) (f3Mul a b) = f3Eta a * f3Eta b := by
  revert b; apply fin3_forall <;> (revert a; apply fin3_forall)
  all_goals intro ha hb
  all_goals first | exact (ha rfl).elim | exact (hb rfl).elim | simp [f3Eta, f3Mul]

private lemma f3Eta_one {K : Type*} [Field K] : f3Eta (K := K) 1 = 1 := by
  simp [f3Eta]

private lemma nat_cast_pow2 {K : Type*} [Field K] :
    ∀ n : ℕ, (2 : K) ^ n = ((2 ^ n : ℕ) : K)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.pow_succ, nat_cast_pow2 n, k_nat_cast_mul, k_ofNat_eq 2]

private lemma two_ne_zero {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) : (2 : K) ≠ 0 := by
  simpa using hchar0 1

private lemma pow2_ne_zero {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) : ∀ n : ℕ, (2 : K) ^ n ≠ 0
  | 0 => by rw [pow_zero]; exact fun h => hchar0 0 (by simpa using h)
  | n + 1 => fun h => by
    rw [pow_succ] at h
    rcases k_mul_eq_zero h with h1 | h2
    · exact pow2_ne_zero hchar0 n h1
    · exact two_ne_zero hchar0 h2

private lemma zpow2_nonunitary {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) :
    zpow2 (K := K) 1 = 2 ∧
    ∀ n : ℕ, n ≠ 0 → zpow2 (K := K) n ≠ 1 ∧ zpow2 (K := K) n ≠ -1 := by
  refine ⟨by simp [zpow2], fun n hn => ?_⟩
  have hge : 2 ≤ 2 ^ n := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ]; omega
  constructor
  · intro heq
    have h1 : ((2 ^ n : ℕ) : K) = 1 := by
      simpa only [zpow2, nat_cast_pow2] using heq
    have hsplit : 2 ^ n = (2 ^ n - 2 + 1) + 1 := by omega
    rw [hsplit, k_nat_cast_add, Nat.cast_one] at h1
    have h0 : ((2 ^ n - 2 + 1 : ℕ) : K) = 0 := by
      have := congrArg (· + (-1 : K)) h1
      simpa only [add_assoc, add_neg_cancel, add_zero] using this
    exact hchar0 (2 ^ n - 2) h0
  · intro heq
    have h1 : ((2 ^ n : ℕ) : K) = -1 := by
      simpa only [zpow2, nat_cast_pow2] using heq
    have h0 : ((2 ^ n + 1 : ℕ) : K) = 0 := by
      rw [k_nat_cast_add, Nat.cast_one, h1, neg_add_cancel]
    exact hchar0 (2 ^ n) h0

private lemma zpow2_zero {K : Type*} [Field K] : zpow2 (K := K) 0 = 1 := by
  simp [zpow2]

private lemma zpow2_add_nat_neg {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) (m n : ℕ) :
    zpow2 (K := K) (Int.ofNat m + Int.negSucc n) = (2 : K) ^ m * ((2 : K) ^ (n + 1))⁻¹ := by
  by_cases h : n + 1 ≤ m
  · have hEq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
      change (m : ℤ) + (-(n + 1 : ℤ)) = ((m - (n + 1) : ℕ) : ℤ); omega
    rw [hEq]
    simp only [zpow2]
    have hm : m = (m - (n + 1)) + (n + 1) := by omega
    calc (2 : K) ^ (m - (n + 1)) = (2 : K) ^ (m - (n + 1)) * ((2 : K) ^ (n + 1) * ((2 : K) ^ (n + 1))⁻¹) := by
          rw [Field.mul_inv_cancel _ (pow2_ne_zero hchar0 (n + 1)), mul_one]
      _ = ((2 : K) ^ (m - (n + 1)) * (2 : K) ^ (n + 1)) * ((2 : K) ^ (n + 1))⁻¹ := by rw [mul_assoc]
      _ = (2 : K) ^ m * ((2 : K) ^ (n + 1))⁻¹ := by rw [← pow_add, ← hm]
  · have hEq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
      change (m : ℤ) + (-(n + 1 : ℤ)) = -((n - m : ℕ) + 1 : ℤ); omega
    rw [hEq]
    simp only [zpow2]
    have hn : n + 1 = m + (n - m + 1) := by omega
    have hmul : ((2 : K) ^ (n - m + 1))⁻¹ * (2 : K) ^ (n + 1) = (2 : K) ^ m := by
      rw [hn, pow_add (2 : K) m (n - m + 1), mul_comm ((2 : K) ^ m), ← mul_assoc,
          k_inv_mul_cancel (pow2_ne_zero hchar0 (n - m + 1)), one_mul]
    have := congrArg (· * ((2 : K) ^ (n + 1))⁻¹) hmul
    simpa only [mul_assoc, Field.mul_inv_cancel _ (pow2_ne_zero hchar0 (n + 1)), mul_one] using this

private lemma zpow2_add {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) (a b : ℤ) :
    zpow2 (K := K) (a + b) = zpow2 a * zpow2 b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change zpow2 (Int.ofNat (m + n)) = (2 : K) ^ m * (2 : K) ^ n
      simp only [zpow2, pow_add]
    | negSucc n =>
      exact zpow2_add_nat_neg hchar0 m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, zpow2_add_nat_neg hchar0 n m, mul_comm]; rfl
    | negSucc n =>
      have hEq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [hEq]
      simp only [zpow2]
      have hpow : (2 : K) ^ (m + n + 1 + 1) = (2 : K) ^ (m + 1) * (2 : K) ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      have hmul : (((2 : K) ^ (m + 1))⁻¹ * ((2 : K) ^ (n + 1))⁻¹) * (2 : K) ^ (m + n + 1 + 1) = 1 := by
        rw [hpow]
        calc (((2 : K) ^ (m + 1))⁻¹ * ((2 : K) ^ (n + 1))⁻¹) * ((2 : K) ^ (m + 1) * (2 : K) ^ (n + 1))
            = (((2 : K) ^ (m + 1))⁻¹ * (2 : K) ^ (m + 1)) *
              (((2 : K) ^ (n + 1))⁻¹ * (2 : K) ^ (n + 1)) := by ac_rfl
          _ = 1 * 1 := by
              rw [k_inv_mul_cancel (pow2_ne_zero hchar0 (m + 1)),
                  k_inv_mul_cancel (pow2_ne_zero hchar0 (n + 1))]
          _ = 1 := mul_one 1
      have := congrArg (· * ((2 : K) ^ (m + n + 1 + 1))⁻¹) hmul
      simpa only [mul_assoc, Field.mul_inv_cancel _ (pow2_ne_zero hchar0 _), mul_one, one_mul] using this.symm

private def eval4 {K : Type*} (f : M3 × ℤ → K) : Fin 4 → K :=
  fun i => f (cosetRep i, 0)

private def liftVec {K : Type*} [Field K] (v : Fin 4 → K) : M3 × ℤ → K :=
  fun g => if f3MatDet g.1 = 0 then 0
           else f3Eta (cosetBorel g.1).2.2.2 * zpow2 g.2 * v (cosetIdx g.1)

private lemma witness_eval_eq {K : Type*} [Field K] {f : M3 × ℤ → K}
    (hf : IsWitnessInd K f) (g : M3 × ℤ) :
    f g = liftVec (eval4 f) g := by
  by_cases hg : IsGL2F3 g.1
  · have hd := coset_decomp g.1 hg
    have hdet : f3MatDet g.1 ≠ 0 := hg
    simp only [liftVec, hdet, ite_false, eval4]
    have hg_eq : g = (f3MatMul ((cosetBorel g.1).1, (cosetBorel g.1).2.1, 0, (cosetBorel g.1).2.2.2)
        (cosetRep (cosetIdx g.1)), g.2 + 0) := by
      refine Prod.ext ?_ (Int.add_zero g.2).symm
      have hcb : ((cosetBorel g.1).1, (cosetBorel g.1).2.1, 0, (cosetBorel g.1).2.2.2) = cosetBorel g.1 := by
        rcases h : cosetBorel g.1 with ⟨x1, x2, x3, x4⟩
        rw [h] at hd
        dsimp only at hd ⊢
        rw [hd.1]
      rw [hcb, hd.2.2.2]
    have hstep := hf.2 (cosetBorel g.1).1 (cosetBorel g.1).2.1 (cosetBorel g.1).2.2.2 g.2
      hd.2.1 hd.2.2.1 (cosetRep (cosetIdx g.1), 0) (cosetRep_isGL2 _)
    rwa [← hg_eq] at hstep
  · have hdet : f3MatDet g.1 = 0 := Classical.byContradiction (fun h => hg h)
    simp only [liftVec, hdet, ite_true]
    exact hf.1 g hg

private lemma witness_ext {K : Type*} [Field K] {f₁ f₂ : M3 × ℤ → K}
    (hf₁ : IsWitnessInd K f₁) (hf₂ : IsWitnessInd K f₂) (heq : eval4 f₁ = eval4 f₂) :
    f₁ = f₂ := by
  funext g
  rw [witness_eval_eq hf₁ g, witness_eval_eq hf₂ g, heq]

private lemma liftVec_isWitness {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) (v : Fin 4 → K) :
    IsWitnessInd K (liftVec v) := by
  refine ⟨fun g hg => ?_, fun a b d k ha hd g hg => ?_⟩
  · have hdet : f3MatDet g.1 = 0 := Classical.byContradiction (fun h => hg h)
    simp only [liftVec, hdet, ite_true]
  · have hBgl : IsGL2F3 (a, b, 0, d) := by
      simp only [IsGL2F3, f3MatDet]
      have h : ∀ a b d : Fin 3, a ≠ 0 → d ≠ 0 → f3Sub (f3Mul a d) (f3Mul b 0) ≠ 0 := by decide
      exact h a b d ha hd
    have hprod : IsGL2F3 (f3MatMul (a, b, 0, d) g.1) := f3MatMul_isGL2 _ _ hBgl hg
    have hdet1 : f3MatDet (f3MatMul (a, b, 0, d) g.1) ≠ 0 := hprod
    have hdet2 : f3MatDet g.1 ≠ 0 := hg
    have hcb := (coset_decomp g.1 hg).2.2.1
    simp only [liftVec, hdet1, hdet2, ite_false,
      cosetIdx_borel_mul a b d ha hd g.1,
      cosetBorel_borel_mul a b d ha hd g.1,
      f3Eta_mul d (cosetBorel g.1).2.2.2 hd hcb,
      zpow2_add hchar0 k g.2]
    ac_rfl

private lemma eval4_liftVec {K : Type*} [Field K] (v : Fin 4 → K) :
    eval4 (liftVec v) = v := by
  funext i
  have hgl : f3MatDet (cosetRep i) ≠ 0 := cosetRep_isGL2 i
  simp only [eval4, liftVec, hgl, ite_false, cosetIdx_rep i, cosetBorel_rep i,
    f3Eta_one, zpow2_zero, one_mul]

private def mat4Act {K : Type*} [Field K] (g : M3) (v : Fin 4 → K) : Fin 4 → K :=
  fun i => f3Eta (cosetBorel (f3MatMul (cosetRep i) g)).2.2.2 *
           v (cosetIdx (f3MatMul (cosetRep i) g))

private lemma witnessAct_isWitness {K : Type*} [Field K]
    (g : M3 × ℤ) (hg : IsGL2F3 g.1) {f : M3 × ℤ → K} (hf : IsWitnessInd K f) :
    IsWitnessInd K (witnessAct g f) := by
  refine ⟨fun x hx => ?_, fun a b d k ha hd x hx => ?_⟩
  · have hnot : ¬ IsGL2F3 (f3MatMul x.1 g.1) := by
      intro hprod
      have hdetx : f3MatDet x.1 = 0 := Classical.byContradiction (fun h => hx h)
      have : f3MatDet (f3MatMul x.1 g.1) = 0 := by
        rw [f3MatDet_mul, hdetx]; generalize f3MatDet g.1 = y; revert y; decide
      exact hprod this
    exact hf.1 (f3MatMul x.1 g.1, x.2 + g.2) hnot
  · simp only [witnessAct]
    rw [f3MatMul_assoc, Int.add_assoc]
    exact hf.2 a b d k ha hd (f3MatMul x.1 g.1, x.2 + g.2) (f3MatMul_isGL2 x.1 g.1 hx hg)

private lemma eval4_witnessAct {K : Type*} [Field K]
    (g : M3 × ℤ) (hg : IsGL2F3 g.1) {f : M3 × ℤ → K} (hf : IsWitnessInd K f) :
    eval4 (witnessAct g f) = fun i => zpow2 g.2 * mat4Act g.1 (eval4 f) i := by
  funext i
  simp only [eval4, witnessAct, mat4Act]
  rw [witness_eval_eq hf (f3MatMul (cosetRep i) g.1, 0 + g.2)]
  have hgl : f3MatDet (f3MatMul (cosetRep i) g.1) ≠ 0 :=
    f3MatMul_isGL2 (cosetRep i) g.1 (cosetRep_isGL2 i) hg
  simp only [liftVec, hgl, ite_false, Int.zero_add, eval4]
  ac_rfl

private lemma mat4Act_mul {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    (g₁ g₂ : M3) (h₁ : IsGL2F3 g₁) (h₂ : IsGL2F3 g₂) (v : Fin 4 → K) :
    mat4Act (f3MatMul g₁ g₂) v = mat4Act g₁ (mat4Act g₂ v) := by
  have hf := liftVec_isWitness hchar0 v
  have hact : witnessAct (f3MatMul g₁ g₂, 0) (liftVec v) =
      witnessAct (g₁, 0) (witnessAct (g₂, 0) (liftVec v)) := by
    funext x
    simp only [witnessAct, f3MatMul_assoc, Int.add_zero]
  have he := congrArg eval4 hact
  rw [eval4_witnessAct (f3MatMul g₁ g₂, 0) (f3MatMul_isGL2 g₁ g₂ h₁ h₂) hf,
      eval4_witnessAct (g₁, 0) h₁ (witnessAct_isWitness (g₂, 0) h₂ hf),
      eval4_witnessAct (g₂, 0) h₂ hf, eval4_liftVec] at he
  funext i
  have hi := congrFun he i
  simp only [zpow2_zero, one_mul] at hi
  exact hi

private lemma mat4Act_one {K : Type*} [Field K] (v : Fin 4 → K) :
    mat4Act (1, 0, 0, 1) v = v := by
  funext i
  simp only [mat4Act, f3MatMul_one_right, cosetIdx_rep, cosetBorel_rep, f3Eta_one, one_mul]

private def tOp {K : Type*} [Field K] (v : Fin 4 → K) : Fin 4 → K
  | ⟨0, _⟩ => v 1 + v 2 + v 3
  | ⟨1, _⟩ => -v 0 - v 2 + v 3
  | ⟨2, _⟩ => -v 0 + v 1 - v 3
  | ⟨3, _⟩ => -v 0 - v 1 + v 2

private lemma g_add_left_comm {A : Type*} [AddCommGroup A] (a b c : A) :
    a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

private lemma tOp_add {K : Type*} [Field K] (v w : Fin 4 → K) :
    tOp (v + w) = tOp v + tOp w := by
  apply fin4_ext <;>
    simp only [tOp, Pi.add_apply, sub_eq_add_neg, g_neg_add, add_assoc, g_add_left_comm]

private lemma tOp_smul {K : Type*} [Field K] (c : K) (v : Fin 4 → K) :
    tOp (fun i => c * v i) = fun i => c * tOp v i := by
  apply fin4_ext <;>
    simp only [tOp, sub_eq_add_neg, mul_add, mul_neg]

private lemma tOp_sq {K : Type*} [Field K] (v : Fin 4 → K) :
    tOp (tOp v) = fun i => (-3 : K) * v i := by
  have hm3 : ∀ x : K, (-3 : K) * x = -x + -x + -x := by
    intro x
    have h3 : (3 : K) = 1 + 1 + 1 := by
      rw [k_ofNat_eq 3, show (3 : ℕ) = 1 + 1 + 1 from rfl, k_nat_cast_add, k_nat_cast_add, Nat.cast_one]
    rw [neg_mul, h3, add_mul, add_mul, one_mul, g_neg_add, g_neg_add]
  apply fin4_ext
  · simp only [tOp, sub_eq_add_neg, hm3]
    have h : (-v 0 + -v 2 + v 3) + (-v 0 + v 1 + -v 3) + (-v 0 + -v 1 + v 2) =
        (-v 0 + -v 0 + -v 0) + (v 1 + -v 1) + (v 2 + -v 2) + (v 3 + -v 3) := by ac_rfl
    rw [h, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
  · simp only [tOp, sub_eq_add_neg, g_neg_add, neg_neg, hm3]
    have h : (-(v 1) + -(v 2) + -(v 3)) + (v 0 + -(v 1) + v 3) + (-(v 0) + -(v 1) + v 2) =
        (-(v 1) + -(v 1) + -(v 1)) + (v 0 + -(v 0)) + (v 2 + -(v 2)) + (v 3 + -(v 3)) := by ac_rfl
    rw [h, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
  · simp only [tOp, sub_eq_add_neg, g_neg_add, neg_neg, hm3]
    have h : (-(v 1) + -(v 2) + -(v 3)) + (-(v 0) + -(v 2) + v 3) + (v 0 + v 1 + -(v 2)) =
        (-(v 2) + -(v 2) + -(v 2)) + (v 0 + -(v 0)) + (v 1 + -(v 1)) + (v 3 + -(v 3)) := by ac_rfl
    rw [h, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]
  · simp only [tOp, sub_eq_add_neg, g_neg_add, neg_neg, hm3]
    have h : (-(v 1) + -(v 2) + -(v 3)) + (v 0 + v 2 + -(v 3)) + (-(v 0) + v 1 + -(v 3)) =
        (-(v 3) + -(v 3) + -(v 3)) + (v 0 + -(v 0)) + (v 1 + -(v 1)) + (v 2 + -(v 2)) := by ac_rfl
    rw [h, add_neg_cancel, add_neg_cancel, add_neg_cancel, add_zero, add_zero, add_zero]

private def genU : M3 := (1, 1, 0, 1)
private def genW : M3 := (0, 2, 1, 0)
private def genD : M3 := (1, 0, 0, 2)

private lemma mat4Act_genU {K : Type*} [Field K] (v : Fin 4 → K) :
    mat4Act genU v 0 = v 0 ∧ mat4Act genU v 1 = v 2 ∧
    mat4Act genU v 2 = v 3 ∧ mat4Act genU v 3 = v 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mat4Act, genU, cosetRep, cosetBorel, cosetIdx,
    f3MatMul, f3MatInv, f3MatDet, f3Add, f3Sub, f3Mul, f3Eta]

private lemma mat4Act_genW {K : Type*} [Field K] (v : Fin 4 → K) :
    mat4Act genW v 0 = v 1 ∧ mat4Act genW v 1 = -v 0 ∧
    mat4Act genW v 2 = v 3 ∧ mat4Act genW v 3 = -v 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mat4Act, genW, cosetRep, cosetBorel, cosetIdx,
    f3MatMul, f3MatInv, f3MatDet, f3Add, f3Sub, f3Mul, f3Eta]

private lemma mat4Act_genD {K : Type*} [Field K] (v : Fin 4 → K) :
    mat4Act genD v 0 = -v 0 ∧ mat4Act genD v 1 = v 1 ∧
    mat4Act genD v 2 = v 3 ∧ mat4Act genD v 3 = v 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mat4Act, genD, cosetRep, cosetBorel, cosetIdx,
    f3MatMul, f3MatInv, f3MatDet, f3Add, f3Sub, f3Mul, f3Eta]

private lemma tOp_comm_genU {K : Type*} [Field K] (v : Fin 4 → K) :
    tOp (mat4Act genU v) = fun i => f3Eta (f3MatDet genU) * mat4Act genU (tOp v) i := by
  have hU := mat4Act_genU v
  have hUt := mat4Act_genU (tOp v)
  have hdet : f3Eta (K := K) (f3MatDet genU) = 1 := by simp [genU, f3MatDet, f3Sub, f3Mul, f3Eta]
  apply fin4_ext
  · simp only [hdet, one_mul, tOp, hU.2.1, hU.2.2.1, hU.2.2.2, hUt.1]; ac_rfl
  · simp only [hdet, one_mul, tOp, hU.1, hU.2.2.1, hU.2.2.2, hUt.2.1, sub_eq_add_neg]; ac_rfl
  · simp only [hdet, one_mul, tOp, hU.1, hU.2.1, hU.2.2.2, hUt.2.2.1, sub_eq_add_neg]; ac_rfl
  · simp only [hdet, one_mul, tOp, hU.1, hU.2.1, hU.2.2.1, hUt.2.2.2, sub_eq_add_neg]

private lemma tOp_comm_genW {K : Type*} [Field K] (v : Fin 4 → K) :
    tOp (mat4Act genW v) = fun i => f3Eta (f3MatDet genW) * mat4Act genW (tOp v) i := by
  have hW := mat4Act_genW v
  have hWt := mat4Act_genW (tOp v)
  have hdet : f3Eta (K := K) (f3MatDet genW) = 1 := by simp [genW, f3MatDet, f3Sub, f3Mul, f3Eta]
  apply fin4_ext
  · simp only [hdet, one_mul, tOp, hW.2.1, hW.2.2.1, hW.2.2.2, hWt.1, sub_eq_add_neg]; ac_rfl
  · simp only [hdet, one_mul, tOp, hW.1, hW.2.2.1, hW.2.2.2, hWt.2.1, sub_eq_add_neg, g_neg_add]
    ac_rfl
  · simp only [hdet, one_mul, tOp, hW.1, hW.2.1, hW.2.2.2, hWt.2.2.1, sub_eq_add_neg, neg_neg]
    ac_rfl
  · simp only [hdet, one_mul, tOp, hW.1, hW.2.1, hW.2.2.1, hWt.2.2.2, sub_eq_add_neg, g_neg_add, neg_neg]
    ac_rfl

private lemma tOp_comm_genD {K : Type*} [Field K] (v : Fin 4 → K) :
    tOp (mat4Act genD v) = fun i => f3Eta (f3MatDet genD) * mat4Act genD (tOp v) i := by
  have hD := mat4Act_genD v
  have hDt := mat4Act_genD (tOp v)
  have hdet : f3Eta (K := K) (f3MatDet genD) = -1 := by simp [genD, f3MatDet, f3Sub, f3Mul, f3Eta]
  apply fin4_ext
  · simp only [hdet, neg_one_mul, tOp, hD.2.1, hD.2.2.1, hD.2.2.2, hDt.1, neg_neg]; ac_rfl
  · simp only [hdet, neg_one_mul, tOp, hD.1, hD.2.2.1, hD.2.2.2, hDt.2.1, sub_eq_add_neg, g_neg_add, neg_neg]
    ac_rfl
  · simp only [hdet, neg_one_mul, tOp, hD.1, hD.2.1, hD.2.2.2, hDt.2.2.1, sub_eq_add_neg, g_neg_add, neg_neg]
  · simp only [hdet, neg_one_mul, tOp, hD.1, hD.2.1, hD.2.2.1, hDt.2.2.2, sub_eq_add_neg, g_neg_add, neg_neg]

private def genMat : Fin 3 → M3
  | ⟨0, _⟩ => genU
  | ⟨1, _⟩ => genW
  | ⟨2, _⟩ => genD

private def wordProd : List (Fin 3) → M3
  | [] => (1, 0, 0, 1)
  | a :: L => f3MatMul (genMat a) (wordProd L)

private def gl2Word : M3 → List (Fin 3)
  | (0, 1, 1, 0) => [1, 2]
  | (0, 1, 1, 1) => [1, 2, 0]
  | (0, 1, 1, 2) => [1, 0, 2]
  | (0, 1, 2, 0) => [1, 1, 1]
  | (0, 1, 2, 1) => [2, 1, 0, 2]
  | (0, 1, 2, 2) => [1, 0, 1, 1]
  | (0, 2, 1, 0) => [1]
  | (0, 2, 1, 1) => [1, 0]
  | (0, 2, 1, 2) => [1, 0, 0]
  | (0, 2, 2, 0) => [2, 1]
  | (0, 2, 2, 1) => [2, 1, 0, 0]
  | (0, 2, 2, 2) => [2, 1, 0]
  | (1, 0, 0, 1) => []
  | (1, 0, 0, 2) => [2]
  | (1, 0, 1, 1) => [0, 1, 0]
  | (1, 0, 1, 2) => [0, 1, 0, 2]
  | (1, 0, 2, 1) => [1, 0, 1, 1, 1]
  | (1, 0, 2, 2) => [1, 0, 2, 1]
  | (1, 1, 0, 1) => [0]
  | (1, 1, 0, 2) => [2, 0]
  | (1, 1, 1, 0) => [0, 1, 2]
  | (1, 1, 1, 2) => [0, 1, 0, 0]
  | (1, 1, 2, 0) => [2, 0, 1, 2]
  | (1, 1, 2, 1) => [0, 2, 1, 0, 1]
  | (1, 2, 0, 1) => [0, 0]
  | (1, 2, 0, 2) => [0, 2]
  | (1, 2, 1, 0) => [0, 1]
  | (1, 2, 1, 1) => [0, 1, 2, 0]
  | (1, 2, 2, 0) => [2, 0, 1]
  | (1, 2, 2, 2) => [0, 1, 0, 0, 1]
  | (2, 0, 0, 1) => [1, 1, 2]
  | (2, 0, 0, 2) => [1, 1]
  | (2, 0, 1, 1) => [1, 0, 1, 2]
  | (2, 0, 1, 2) => [1, 0, 1]
  | (2, 0, 2, 1) => [2, 1, 0, 1]
  | (2, 0, 2, 2) => [1, 0, 0, 1]
  | (2, 1, 0, 1) => [0, 1, 1, 2]
  | (2, 1, 0, 2) => [0, 0, 1, 1]
  | (2, 1, 1, 0) => [0, 0, 1, 2]
  | (2, 1, 1, 1) => [0, 0, 1, 0]
  | (2, 1, 2, 0) => [0, 1, 1, 1]
  | (2, 1, 2, 2) => [0, 2, 1, 0]
  | (2, 2, 0, 1) => [1, 1, 2, 0]
  | (2, 2, 0, 2) => [0, 1, 1]
  | (2, 2, 1, 0) => [0, 0, 1]
  | (2, 2, 1, 2) => [0, 0, 1, 0, 2]
  | (2, 2, 2, 0) => [0, 2, 1]
  | (2, 2, 2, 1) => [0, 2, 1, 0, 2]
  | _ => []

private lemma gl2Word_ok (g : M3) : IsGL2F3 g → wordProd (gl2Word g) = g := by
  rcases g with ⟨a, b, c, d⟩; revert a b c d; decide

private lemma genMat_isGL2 (a : Fin 3) : IsGL2F3 (genMat a) := by
  revert a; decide

private lemma wordProd_isGL2 : ∀ L : List (Fin 3), IsGL2F3 (wordProd L)
  | [] => by decide
  | a :: L => f3MatMul_isGL2 (genMat a) (wordProd L) (genMat_isGL2 a) (wordProd_isGL2 L)

private lemma mat4Act_smul {K : Type*} [Field K] (g : M3) (c : K) (v : Fin 4 → K) :
    mat4Act g (fun i => c * v i) = fun i => c * mat4Act g v i := by
  funext i; simp only [mat4Act]; ac_rfl

private lemma tOp_comm_wordProd {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) :
    ∀ (L : List (Fin 3)) (v : Fin 4 → K),
      tOp (mat4Act (wordProd L) v) =
        fun i => f3Eta (f3MatDet (wordProd L)) * mat4Act (wordProd L) (tOp v) i
  | [], v => by
    funext i
    simp only [wordProd, mat4Act_one]
    have h1 : f3Eta (K := K) (f3MatDet (1, 0, 0, 1)) = 1 := by
      simp [f3MatDet, f3Sub, f3Mul, f3Eta]
    rw [h1, one_mul]
  | a :: L, v => by
    have hL := wordProd_isGL2 L
    have ha := genMat_isGL2 a
    have hgen : ∀ w : Fin 4 → K,
        tOp (mat4Act (genMat a) w) =
          fun i => f3Eta (f3MatDet (genMat a)) * mat4Act (genMat a) (tOp w) i := by
      clear ha
      revert a
      exact fin3_forall tOp_comm_genU tOp_comm_genW tOp_comm_genD
    simp only [wordProd]
    rw [mat4Act_mul hchar0 (genMat a) (wordProd L) ha hL v,
        hgen (mat4Act (wordProd L) v),
        tOp_comm_wordProd hchar0 L v,
        mat4Act_smul,
        mat4Act_mul hchar0 (genMat a) (wordProd L) ha hL (tOp v)]
    funext i
    rw [f3MatDet_mul, f3Eta_mul _ _ ha hL, mul_assoc]

private lemma tOp_comm_all {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    (g : M3) (hg : IsGL2F3 g) (v : Fin 4 → K) :
    tOp (mat4Act g v) = fun i => f3Eta (f3MatDet g) * mat4Act g (tOp v) i := by
  rw [← gl2Word_ok g hg]
  exact tOp_comm_wordProd hchar0 (gl2Word g) v

private lemma s_ne_zero {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0) {s : K} (hs : s * s = -3) : s ≠ 0 := by
  intro h
  rw [h, zero_mul] at hs
  have h3 : ((3 : ℕ) : K) = 0 := by
    rw [← k_ofNat_eq 3]
    have := congrArg (- ·) hs
    simpa only [neg_zero, neg_neg] using this.symm
  exact hchar0 2 h3

private lemma part3b {K : Type*} [Field K]
    (hchar0 : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0)
    {s : K} (hs : s * s = -3) :
    (zpow2 (K := K) 1 = 2 ∧ ∀ n : ℕ, n ≠ 0 → zpow2 (K := K) n ≠ 1 ∧ zpow2 (K := K) n ≠ -1) ∧
    IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) ∧
    ∃ Vp Vm : (M3 × ℤ → K) → Prop,
      IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp ∧
      IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm ∧
      (∀ f, Vp f → IsWitnessInd K f) ∧
      (∀ f, Vm f → IsWitnessInd K f) ∧
      (∀ f, IsWitnessInd K f → ∃ fp fm, Vp fp ∧ Vm fm ∧ f = fp + fm ∧
        ∀ gp gm, Vp gp → Vm gm → f = gp + gm → gp = fp ∧ gm = fm) ∧
      (¬ ∃ Φ : (M3 × ℤ → K) → (M3 × ℤ → K),
        (∀ f₁ f₂, Vp f₁ → Vp f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
        (∀ c f, Vp f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
        (∀ f, Vp f → Vm (Φ f)) ∧
        (∀ f, Vp f → Φ f = 0 → f = 0) ∧
        (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vp f →
          Φ (witnessAct g f) = witnessAct g (Φ f))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero hchar0
  have hs0 : s ≠ 0 := s_ne_zero hchar0 hs
  have h3 : (3 : K) ≠ 0 := by simpa using hchar0 2
  have h2s : 2 * s ≠ 0 := fun h => by
    rcases k_mul_eq_zero h with h' | h'
    · exact h2 h'
    · exact hs0 h'
  let ω : K := (-1 + s) * (2 : K)⁻¹
  let ω' : K := (-1 - s) * (2 : K)⁻¹
  have hω_sum : ω + ω' = -1 := by
    simp only [ω, ω', sub_eq_add_neg, ← add_mul]
    have hre : (-1 + s) + (-1 + -s) = (-2 : K) := by
      have h2' : (-2 : K) = -1 + -1 := by
        rw [← one_add_one_eq_two, g_neg_add]
      rw [h2']
      calc (-1 + s) + (-1 + -s) = (-1 + -1) + (s + -s) := by ac_rfl
        _ = -1 + -1 := by rw [add_neg_cancel, add_zero]
    rw [hre, neg_mul, Field.mul_inv_cancel 2 h2]
  have hω_sub : ω - ω' = s := by
    simp only [ω, ω', sub_eq_add_neg, ← neg_mul, ← add_mul, g_neg_add, neg_neg]
    have hre : (-1 + s) + (1 + s) = 2 * s := by
      rw [two_mul]
      calc (-1 + s) + (1 + s) = (-1 + 1) + (s + s) := by ac_rfl
        _ = s + s := by rw [neg_add_cancel, zero_add]
    rw [hre, mul_comm 2 s, mul_assoc, Field.mul_inv_cancel 2 h2, mul_one]
  have hω_mul : ω * ω' = 1 := by
    simp only [ω, ω', sub_eq_add_neg]
    have hnum : (-1 + s) * (-1 + -s) = (4 : K) := by
      rw [mul_add, add_mul, add_mul]
      simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, hs]
      have h4 : (4 : K) = 1 + 3 := by
        rw [k_ofNat_eq 4, k_ofNat_eq 3, show (4 : ℕ) = 1 + 3 from rfl, k_nat_cast_add, Nat.cast_one]
      rw [h4]
      calc 1 + -s + (s + 3) = (1 + 3) + (-s + s) := by ac_rfl
        _ = 1 + 3 := by rw [neg_add_cancel, add_zero]
    have h4 : (4 : K) = 2 * 2 := by
      rw [k_ofNat_eq 4, k_ofNat_eq 2, show (4 : ℕ) = 2 * 2 from rfl, k_nat_cast_mul]
    calc (-1 + s) * (2 : K)⁻¹ * ((-1 + -s) * (2 : K)⁻¹)
        = ((-1 + s) * (-1 + -s)) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ac_rfl
      _ = (2 * (2 : K)⁻¹) * (2 * (2 : K)⁻¹) := by rw [hnum, h4]; ac_rfl
      _ = 1 := by rw [Field.mul_inv_cancel 2 h2, mul_one]
  have hω_sq : ω * ω = ω' := by
    have h : ω * (ω + ω') = ω * (-1) := congrArg (ω * ·) hω_sum
    rw [mul_add, hω_mul, mul_neg_one] at h
    have h2' := congrArg (· + (-1 : K)) h
    simpa only [add_assoc, add_neg_cancel, add_zero] using
      (by
        have h3' : ω * ω = -ω + -1 := by
          have := congrArg (· + (-1 : K)) h
          simpa only [add_assoc, add_neg_cancel, add_zero] using this
        have h4' : ω' = -ω + -1 := by
          have := congrArg (-ω + ·) hω_sum
          simpa only [← add_assoc, neg_add_cancel, zero_add] using this
        rw [h3', h4'] : ω * ω = ω')
  have hω'_sq : ω' * ω' = ω := by
    have h : ω' * (ω + ω') = ω' * (-1) := congrArg (ω' * ·) hω_sum
    rw [mul_add, mul_comm ω' ω, hω_mul, mul_neg_one] at h
    have h3' : ω' * ω' = -ω' + -1 := by
      rw [add_comm 1 (ω' * ω')] at h
      have := congrArg (· + (-1 : K)) h
      simpa only [add_assoc, add_neg_cancel, add_zero] using this
    have h4' : ω = -ω' + -1 := by
      have := congrArg (· + -ω') hω_sum
      rw [add_assoc, add_neg_cancel, add_zero] at this
      rw [this, add_comm]
    rw [h3', h4']
  have hω_ne_one : ω ≠ 1 := by
    intro h
    have h1 : (-1 + s) = 2 := by
      have := congrArg (· * 2) h
      simpa only [ω, mul_assoc, k_inv_mul_cancel h2, mul_one, one_mul] using this
    have hs3 : s = 3 := by
      have := congrArg (1 + ·) h1
      have h3' : (1 : K) + 2 = 3 := by
        rw [k_ofNat_eq 2, k_ofNat_eq 3, show (3 : ℕ) = 1 + 2 from rfl, k_nat_cast_add, Nat.cast_one]
      simpa only [← add_assoc, add_neg_cancel, zero_add, h3'] using this
    rw [hs3] at hs
    have h12 : ((12 : ℕ) : K) = 0 := by
      have h9 : (3 : K) * 3 = ((9 : ℕ) : K) := by
        rw [k_ofNat_eq 3, show (9 : ℕ) = 3 * 3 from rfl, k_nat_cast_mul]
      have h12' : ((12 : ℕ) : K) = ((9 : ℕ) : K) + 3 := by
        rw [k_ofNat_eq 3, show (12 : ℕ) = 9 + 3 from rfl, k_nat_cast_add]
      rw [h12', ← h9, hs, neg_add_cancel]
    exact hchar0 11 h12
  have hω'_ne_one : ω' ≠ 1 := by
    intro h
    have : ω = 1 := by rw [← hω'_sq, h, mul_one]
    exact hω_ne_one this
  have hω_ne_ω' : ω ≠ ω' := by
    intro h
    have : s = 0 := by rw [← hω_sub, h, sub_eq_add_neg, add_neg_cancel]
    exact hs0 this
  have hsω' : s * ω' = 1 - ω := by
    have h3' : (3 : K) = 2 + 1 := by
      rw [k_ofNat_eq 3, k_ofNat_eq 2, show (3 : ℕ) = 2 + 1 from rfl, k_nat_cast_add, Nat.cast_one]
    have h1 : (1 : K) = 2 * (2 : K)⁻¹ := (Field.mul_inv_cancel 2 h2).symm
    calc s * ω' = (s * (-1) + -(s * s)) * (2 : K)⁻¹ := by
            simp only [ω', sub_eq_add_neg]; rw [← mul_assoc, mul_add, mul_neg, mul_neg]
      _ = (-s + 3) * (2 : K)⁻¹ := by rw [mul_neg_one, hs, neg_neg]
      _ = (2 + (1 + -s)) * (2 : K)⁻¹ := by rw [h3']; congr 1; ac_rfl
      _ = 2 * (2 : K)⁻¹ + (1 + -s) * (2 : K)⁻¹ := by rw [add_mul]
      _ = 1 + -((-1 + s) * (2 : K)⁻¹) := by rw [← h1, ← neg_mul, g_neg_add, neg_neg]
      _ = 1 - ω := by rw [sub_eq_add_neg]
  have hsω : s * ω = -1 + ω' := by
    have h : s * (ω + ω') = s * (-1) := congrArg (s * ·) hω_sum
    rw [mul_add, hsω', mul_neg_one, sub_eq_add_neg] at h
    have h1 := congrArg (· + (-1 + ω)) h
    have h2' : s * ω + (1 + -ω) + (-1 + ω) = s * ω := by
      calc s * ω + (1 + -ω) + (-1 + ω) = s * ω + (1 + -1) + (-ω + ω) := by ac_rfl
        _ = s * ω := by rw [add_neg_cancel, neg_add_cancel, add_zero, add_zero]
    rw [h2'] at h1
    rw [h1]
    have hω_eq : -s + ω = ω' := by
      have := congrArg (· + ω') hω_sub
      have hsub : ω - ω' + ω' = ω := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rw [hsub] at this
      have := congrArg (-s + ·) this
      simpa only [← add_assoc, neg_add_cancel, zero_add] using this
    calc -s + (-1 + ω) = -1 + (-s + ω) := by ac_rfl
      _ = -1 + ω' := by rw [hω_eq]
  -- Define Vp and Vm
  let Vp : (M3 × ℤ → K) → Prop := fun f => IsWitnessInd K f ∧ tOp (eval4 f) = fun i => s * eval4 f i
  let Vm : (M3 × ℤ → K) → Prop := fun f => IsWitnessInd K f ∧ tOp (eval4 f) = fun i => (-s) * eval4 f i
  -- Basis vectors in Fin 4 → K
  let b1p : Fin 4 → K := fun i => match i with | ⟨0, _⟩ => s | ⟨1, _⟩ => -1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1
  let b2p : Fin 4 → K := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => ω' | ⟨3, _⟩ => ω
  let b1m : Fin 4 → K := fun i => match i with | ⟨0, _⟩ => s | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1
  let b2m : Fin 4 → K := fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => ω | ⟨3, _⟩ => ω'
  have hb1p_t : tOp b1p = fun i => s * b1p i := by
    apply fin4_ext
    · simp only [tOp, b1p, hs]
      have h3' : (-3 : K) = -1 + -1 + -1 := by
        have : (3 : K) = 1 + 1 + 1 := by
          rw [k_ofNat_eq 3, show (3 : ℕ) = 1 + 1 + 1 from rfl, k_nat_cast_add, k_nat_cast_add, Nat.cast_one]
        rw [this, g_neg_add, g_neg_add]
      exact h3'.symm
    · simp only [tOp, b1p, sub_eq_add_neg, neg_neg, mul_neg_one]; rw [add_assoc, add_neg_cancel, add_zero]
    · simp only [tOp, b1p, sub_eq_add_neg, neg_neg, mul_neg_one, add_assoc, neg_add_cancel, add_zero]
    · simp only [tOp, b1p, sub_eq_add_neg, neg_neg, mul_neg_one]
      calc -s + 1 + -1 = -s + (1 + -1) := by ac_rfl
        _ = -s := by rw [add_neg_cancel, add_zero]
  have hb2p_t : tOp b2p = fun i => s * b2p i := by
    apply fin4_ext
    · simp only [tOp, b2p, mul_zero, add_assoc, add_comm ω' ω, hω_sum, add_neg_cancel]
    · simp only [tOp, b2p, neg_zero, sub_eq_add_neg, zero_add, mul_one]
      rw [add_comm, ← sub_eq_add_neg, hω_sub]
    · simp only [tOp, b2p, neg_zero, zero_add, hsω']
    · simp only [tOp, b2p, neg_zero, sub_eq_add_neg, zero_add, hsω]
  have hb1m_t : tOp b1m = fun i => (-s) * b1m i := by
    apply fin4_ext
    · simp only [tOp, b1m, neg_mul, hs, neg_neg]
      have h3' : (3 : K) = 1 + 1 + 1 := by
        rw [k_ofNat_eq 3, show (3 : ℕ) = 1 + 1 + 1 from rfl, k_nat_cast_add, k_nat_cast_add, Nat.cast_one]
      exact h3'.symm
    · simp only [tOp, b1m, sub_eq_add_neg, mul_one]
      calc -s + -1 + 1 = -s + (-1 + 1) := by ac_rfl
        _ = -s := by rw [neg_add_cancel, add_zero]
    · simp only [tOp, b1m, sub_eq_add_neg, mul_one]
      calc -s + 1 + -1 = -s + (1 + -1) := by ac_rfl
        _ = -s := by rw [add_neg_cancel, add_zero]
    · simp only [tOp, b1m, sub_eq_add_neg, mul_one]
      calc -s + -1 + 1 = -s + (-1 + 1) := by ac_rfl
        _ = -s := by rw [neg_add_cancel, add_zero]
  have hb2m_t : tOp b2m = fun i => (-s) * b2m i := by
    apply fin4_ext
    · simp only [tOp, b2m, mul_zero, add_assoc, hω_sum, add_neg_cancel]
    · simp only [tOp, b2m, neg_zero, sub_eq_add_neg, zero_add, mul_one]
      rw [← hω_sub, sub_eq_add_neg, g_neg_add, neg_neg, add_comm]
    · simp only [tOp, b2m, neg_zero, zero_add, neg_mul, hsω, sub_eq_add_neg, g_neg_add, neg_neg]
    · simp only [tOp, b2m, neg_zero, sub_eq_add_neg, zero_add, neg_mul, hsω', g_neg_add, neg_neg]
  -- Every v with tOp v = s • v is a • b1p + b • b2p
  have hVp_span : ∀ v : Fin 4 → K, (tOp v = fun i => s * v i) →
      ∃ a b : K, v = fun i => a * b1p i + b * b2p i := by
    intro v hv
    let a := v 0 * s⁻¹
    let b := v 1 + a
    refine ⟨a, b, ?_⟩
    have h0 : v 0 = a * s := by simp only [a, mul_assoc, k_inv_mul_cancel hs0, mul_one]
    have h1 : v 1 = -a + b := by
      simp only [b]
      calc v 1 = v 1 + (-a + a) := by rw [neg_add_cancel, add_zero]
        _ = -a + (v 1 + a) := by ac_rfl
    have heq0 : v 1 + v 2 + v 3 = s * v 0 := congrFun hv 0
    have heq1 : -v 0 - v 2 + v 3 = s * v 1 := congrFun hv 1
    have hrsum : (v 2 + a) + (v 3 + a) = -b := by
      have hsv0 : s * v 0 = -3 * a := by rw [h0, ← mul_assoc, mul_comm s a, mul_assoc, hs]; ac_rfl
      have h3a : (-3 : K) * a = -a + -a + -a := by
        have : (3 : K) = 1 + 1 + 1 := by
          rw [k_ofNat_eq 3, show (3 : ℕ) = 1 + 1 + 1 from rfl, k_nat_cast_add, k_nat_cast_add, Nat.cast_one]
        rw [neg_mul, this, add_mul, add_mul, one_mul, g_neg_add, g_neg_add]
      rw [hsv0, h3a] at heq0
      have htot : (v 2 + a) + (v 3 + a) + b = 0 := by
        simp only [b]
        calc (v 2 + a) + (v 3 + a) + (v 1 + a) = (v 1 + v 2 + v 3) + (a + a + a) := by ac_rfl
          _ = (-a + -a + -a) + (a + a + a) := by rw [heq0]
          _ = (-a + a) + (-a + a) + (-a + a) := by ac_rfl
          _ = 0 := by rw [neg_add_cancel, add_zero, add_zero]
      exact eq_neg_of_add_eq_zero_left htot
    have hrdiff : -(v 2 + a) + (v 3 + a) = s * b := by
      rw [h0, h1, mul_add, mul_neg] at heq1
      simp only [sub_eq_add_neg, g_neg_add] at heq1 ⊢
      have h1' : -(a * s) + -v 2 + v 3 = -(s * a) + s * b := heq1
      have h2' : -(s * a) = -(a * s) := by rw [mul_comm]
      rw [h2'] at h1'
      have h3' := g_add_left_cancel (by
        calc -(a * s) + (-v 2 + v 3) = -(a * s) + -v 2 + v 3 := by ac_rfl
          _ = -(a * s) + s * b := h1')
      calc -v 2 + -a + (v 3 + a) = (-v 2 + v 3) + (-a + a) := by ac_rfl
        _ = s * b := by rw [h3', neg_add_cancel, add_zero]
    have hv3 : v 3 + a = b * ω := by
      have hadd : (2 : K) * (v 3 + a) = (-1 + s) * b := by
        rw [two_mul, add_mul, neg_one_mul]
        calc (v 3 + a) + (v 3 + a) = ((v 2 + a) + (v 3 + a)) + (-(v 2 + a) + (v 3 + a)) := by
              calc (v 3 + a) + (v 3 + a) = ((v 2 + a) + -(v 2 + a)) + ((v 3 + a) + (v 3 + a)) := by
                    rw [add_neg_cancel, zero_add]
                _ = ((v 2 + a) + (v 3 + a)) + (-(v 2 + a) + (v 3 + a)) := by ac_rfl
          _ = -b + s * b := by rw [hrsum, hrdiff]
      have := congrArg ((2 : K)⁻¹ * ·) hadd
      rw [← mul_assoc, k_inv_mul_cancel h2, one_mul] at this
      rw [this]; simp only [ω]; ac_rfl
    have hv2 : v 2 + a = b * ω' := by
      have hsub : (2 : K) * (v 2 + a) = (-1 - s) * b := by
        rw [two_mul, sub_eq_add_neg, add_mul, neg_one_mul, neg_mul]
        calc (v 2 + a) + (v 2 + a) = ((v 2 + a) + (v 3 + a)) + -(-(v 2 + a) + (v 3 + a)) := by
              rw [g_neg_add, neg_neg]
              calc (v 2 + a) + (v 2 + a) = ((v 2 + a) + (v 2 + a)) + ((v 3 + a) + -(v 3 + a)) := by
                    rw [add_neg_cancel, add_zero]
                _ = ((v 2 + a) + (v 3 + a)) + ((v 2 + a) + -(v 3 + a)) := by ac_rfl
          _ = -b + -(s * b) := by rw [hrsum, hrdiff]
      have := congrArg ((2 : K)⁻¹ * ·) hsub
      rw [← mul_assoc, k_inv_mul_cancel h2, one_mul] at this
      rw [this]; simp only [ω']; ac_rfl
    apply fin4_ext
    · simp only [b1p, b2p, mul_zero, add_zero, h0]
    · simp only [b1p, b2p, mul_neg_one, mul_one, h1]
    · simp only [b1p, b2p, mul_neg_one]
      have h := congrArg (· + -a) hv2
      rw [add_assoc, add_neg_cancel, add_zero] at h
      rw [h, add_comm]
    · simp only [b1p, b2p, mul_neg_one]
      have h := congrArg (· + -a) hv3
      rw [add_assoc, add_neg_cancel, add_zero] at h
      rw [h, add_comm]
  -- Every v with tOp v = -s • v is a • b1m + b • b2m (via mat4Act genD)
  have hD_vp_vm : ∀ v : Fin 4 → K, (tOp v = fun i => s * v i) →
      tOp (mat4Act genD v) = fun i => (-s) * mat4Act genD v i := by
    intro v hv
    rw [tOp_comm_genD v, hv, mat4Act_smul]
    have hdet : f3Eta (K := K) (f3MatDet genD) = -1 := by simp [genD, f3MatDet, f3Sub, f3Mul, f3Eta]
    funext i; simp only [hdet, neg_mul, one_mul]
  have hD_vm_vp : ∀ v : Fin 4 → K, (tOp v = fun i => (-s) * v i) →
      tOp (mat4Act genD v) = fun i => s * mat4Act genD v i := by
    intro v hv
    rw [tOp_comm_genD v, hv, mat4Act_smul]
    have hdet : f3Eta (K := K) (f3MatDet genD) = -1 := by simp [genD, f3MatDet, f3Sub, f3Mul, f3Eta]
    funext i; simp only [hdet, neg_mul, one_mul, neg_neg]
  have hD_inv : ∀ v : Fin 4 → K, mat4Act genD (mat4Act genD v) = v := by
    intro v
    have hD1 := mat4Act_genD v
    have hD2 := mat4Act_genD (mat4Act genD v)
    apply fin4_ext
    · rw [hD2.1, hD1.1, neg_neg]
    · rw [hD2.2.1, hD1.2.1]
    · rw [hD2.2.2.1, hD1.2.2.2]
    · rw [hD2.2.2.2, hD1.2.2.1]
  have hVm_span : ∀ v : Fin 4 → K, (tOp v = fun i => (-s) * v i) →
      ∃ a b : K, v = fun i => a * b1m i + b * b2m i := by
    intro v hv
    rcases hVp_span (mat4Act genD v) (hD_vm_vp v hv) with ⟨a, b, hab⟩
    refine ⟨-a, b, ?_⟩
    have hD1 := mat4Act_genD v
    apply fin4_ext
    · have := congrFun hab 0
      rw [hD1.1] at this
      have h0 : -v 0 = a * s := by simpa [b1p, b2p] using this
      have h0' := congrArg (- ·) h0
      simp only [neg_neg, ← neg_mul] at h0'
      simpa [b1m, b2m] using h0'
    · have := congrFun hab 1
      rw [hD1.2.1] at this
      simpa [b1p, b2p, b1m, b2m] using this
    · have := congrFun hab 3
      rw [hD1.2.2.2] at this
      simpa [b1p, b2p, b1m, b2m] using this
    · have := congrFun hab 2
      rw [hD1.2.2.1] at this
      simpa [b1p, b2p, b1m, b2m] using this
  -- Action of genU on b1p, b2p, b1m, b2m
  have hUb1p : mat4Act genU b1p = b1p := by
    have hU := mat4Act_genU b1p
    apply fin4_ext <;> simp [hU, b1p]
  have hUb2p : mat4Act genU b2p = fun i => ω' * b2p i := by
    have hU := mat4Act_genU b2p
    apply fin4_ext
    · simp [hU.1, b2p]
    · simp [hU.2.1, b2p]
    · simp [hU.2.2.1, b2p, hω'_sq]
    · simp [hU.2.2.2, b2p, mul_comm ω' ω, hω_mul]
  have hUb1m : mat4Act genU b1m = b1m := by
    have hU := mat4Act_genU b1m
    apply fin4_ext <;> simp [hU, b1m]
  have hUb2m : mat4Act genU b2m = fun i => ω * b2m i := by
    have hU := mat4Act_genU b2m
    apply fin4_ext
    · simp [hU.1, b2m]
    · simp [hU.2.1, b2m]
    · simp [hU.2.2.1, b2m, hω_sq]
    · simp [hU.2.2.2, b2m, hω_mul]
  -- IsSubrep for IsWitnessInd, Vp, Vm
  have hWind_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) := by
    refine ⟨⟨⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩,
             fun f₁ f₂ hf₁ hf₂ => ⟨fun g hg => by simp [hf₁.1 g hg, hf₂.1 g hg],
               fun a b d k ha hd g hg => by simp [hf₁.2 a b d k ha hd g hg, hf₂.2 a b d k ha hd g hg, mul_add]⟩,
             fun c f hf => ⟨fun g hg => by simp [hf.1 g hg],
               fun a b d k ha hd g hg => by simp [hf.2 a b d k ha hd g hg]; ac_rfl⟩⟩,
            fun g f hg hf => witnessAct_isWitness g hg hf⟩
  have hVp_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp := by
    refine ⟨⟨⟨hWind_sub.1.1, by apply fin4_ext <;> simp [tOp, eval4]⟩,
             fun f₁ f₂ hf₁ hf₂ => ⟨hWind_sub.1.2.1 f₁ f₂ hf₁.1 hf₂.1, by
               have he : eval4 (f₁ + f₂) = eval4 f₁ + eval4 f₂ := rfl
               rw [he, tOp_add, hf₁.2, hf₂.2]
               funext i; simp only [Pi.add_apply, mul_add]⟩,
             fun c f hf => ⟨hWind_sub.1.2.2 c f hf.1, by
               have he : eval4 (fun x => c * f x) = fun i => c * eval4 f i := rfl
               rw [he, tOp_smul, hf.2]
               funext i; dsimp only; ac_rfl⟩⟩,
            fun g f ⟨hsl, hk⟩ hf => by
              have hgl : IsGL2F3 g.1 := by rw [IsGL2F3, hsl]; decide
              refine ⟨witnessAct_isWitness g hgl hf.1, ?_⟩
              rw [eval4_witnessAct g hgl hf.1, hk, zpow2_zero]
              have h1 : (fun i => (1 : K) * mat4Act g.1 (eval4 f) i) = mat4Act g.1 (eval4 f) := by
                funext i; exact one_mul _
              rw [h1, tOp_comm_all hchar0 g.1 hgl (eval4 f), hsl, f3Eta_one, hf.2, mat4Act_smul]
              funext i; simp only [one_mul]⟩
  have hVm_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm := by
    refine ⟨⟨⟨hWind_sub.1.1, by apply fin4_ext <;> simp [tOp, eval4]⟩,
             fun f₁ f₂ hf₁ hf₂ => ⟨hWind_sub.1.2.1 f₁ f₂ hf₁.1 hf₂.1, by
               have he : eval4 (f₁ + f₂) = eval4 f₁ + eval4 f₂ := rfl
               rw [he, tOp_add, hf₁.2, hf₂.2]
               funext i; simp only [Pi.add_apply, mul_add]⟩,
             fun c f hf => ⟨hWind_sub.1.2.2 c f hf.1, by
               have he : eval4 (fun x => c * f x) = fun i => c * eval4 f i := rfl
               rw [he, tOp_smul, hf.2]
               funext i; dsimp only; ac_rfl⟩⟩,
            fun g f ⟨hsl, hk⟩ hf => by
              have hgl : IsGL2F3 g.1 := by rw [IsGL2F3, hsl]; decide
              refine ⟨witnessAct_isWitness g hgl hf.1, ?_⟩
              rw [eval4_witnessAct g hgl hf.1, hk, zpow2_zero]
              have h1 : (fun i => (1 : K) * mat4Act g.1 (eval4 f) i) = mat4Act g.1 (eval4 f) := by
                funext i; exact one_mul _
              rw [h1, tOp_comm_all hchar0 g.1 hgl (eval4 f), hsl, f3Eta_one, hf.2, mat4Act_smul]
              funext i; simp only [one_mul]⟩
  -- Direct sum decomposition of IsWitnessInd K = Vp ⊕ Vm
  have hdecomp : ∀ f, IsWitnessInd K f → ∃ fp fm, Vp fp ∧ Vm fm ∧ f = fp + fm ∧
      ∀ gp gm, Vp gp → Vm gm → f = gp + gm → gp = fp ∧ gm = fm := by
    intro f hf
    let v := eval4 f
    let vp : Fin 4 → K := fun i => (2 * s)⁻¹ * (s * v i + tOp v i)
    let vm : Fin 4 → K := fun i => (2 * s)⁻¹ * (s * v i - tOp v i)
    let fp := liftVec vp
    let fm := liftVec vm
    have hfp : Vp fp := by
      refine ⟨liftVec_isWitness hchar0 vp, ?_⟩
      rw [eval4_liftVec, tOp_smul]
      have hadd : tOp (fun i => s * v i + tOp v i) = fun i => s * (s * v i + tOp v i) := by
        have h1 : (fun i => s * v i + tOp v i) = (fun i => s * v i) + tOp v := rfl
        rw [h1, tOp_add, tOp_smul, tOp_sq]
        funext i; simp only [Pi.add_apply, mul_add, ← mul_assoc, hs]; ac_rfl
      rw [hadd]
      funext i; simp only [vp]; ac_rfl
    have hfm : Vm fm := by
      refine ⟨liftVec_isWitness hchar0 vm, ?_⟩
      rw [eval4_liftVec, tOp_smul]
      have hsub : tOp (fun i => s * v i - tOp v i) = fun i => (-s) * (s * v i - tOp v i) := by
        have h1 : (fun i => s * v i - tOp v i) = (fun i => s * v i) + (fun i => (-1 : K) * tOp v i) := by
          funext i; simp [sub_eq_add_neg]
        rw [h1, tOp_add, tOp_smul, tOp_smul, tOp_sq]
        funext i
        simp only [Pi.add_apply, sub_eq_add_neg, mul_add, mul_neg, neg_mul, ← mul_assoc, hs, neg_neg, one_mul]
        rw [add_comm]
      rw [hsub]
      funext i; simp only [vm]; ac_rfl
    have hsum : f = fp + fm := by
      apply witness_ext hf (hWind_sub.1.2.1 fp fm hfp.1 hfm.1)
      have he : eval4 (fp + fm) = eval4 fp + eval4 fm := rfl
      rw [he, eval4_liftVec, eval4_liftVec]
      funext i
      simp only [Pi.add_apply, vp, vm, ← mul_add, sub_eq_add_neg]
      have hre : s * v i + tOp v i + (s * v i + -tOp v i) = (2 * s) * v i := by
        rw [two_mul, add_mul]
        calc s * v i + tOp v i + (s * v i + -tOp v i)
            = (s * v i + s * v i) + (tOp v i + -tOp v i) := by ac_rfl
          _ = s * v i + s * v i := by rw [add_neg_cancel, add_zero]
      rw [hre, ← mul_assoc, k_inv_mul_cancel h2s, one_mul]
    refine ⟨fp, fm, hfp, hfm, hsum, fun gp gm hgp hgm hfg => ?_⟩
    have hge : eval4 f = eval4 gp + eval4 gm := congrArg eval4 hfg
    have hte : tOp (eval4 f) = fun i => s * eval4 gp i - s * eval4 gm i := by
      rw [hge, tOp_add, hgp.2, hgm.2]
      funext i; simp only [Pi.add_apply, neg_mul, sub_eq_add_neg]
    have hgp_eq : gp = fp := by
      apply witness_ext hgp.1 hfp.1
      rw [eval4_liftVec]
      funext i
      have h1 := congrFun hge i
      have h2' := congrFun hte i
      simp only [vp, v, h1, h2', Pi.add_apply, sub_eq_add_neg]; rw [mul_add s]
      have hre : s * eval4 gp i + s * eval4 gm i + (s * eval4 gp i + -(s * eval4 gm i)) =
          (2 * s) * eval4 gp i := by
        rw [two_mul, add_mul]
        calc s * eval4 gp i + s * eval4 gm i + (s * eval4 gp i + -(s * eval4 gm i))
            = (s * eval4 gp i + s * eval4 gp i) + (s * eval4 gm i + -(s * eval4 gm i)) := by ac_rfl
          _ = s * eval4 gp i + s * eval4 gp i := by rw [add_neg_cancel, add_zero]
      rw [hre, ← mul_assoc, k_inv_mul_cancel h2s, one_mul]
    refine ⟨hgp_eq, ?_⟩
    rw [hgp_eq] at hfg
    exact g_add_left_cancel (hfg.symm.trans hsum)
  -- Helper: SL₂(𝔽₃) irreducibility of Vp
  have hgenU_sl : IsSL2F3 genU := by decide
  have hgenW_sl : IsSL2F3 genW := by decide
  have hgenD_gl : IsGL2F3 genD := by decide
  have hVp_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vp := by
    refine ⟨hVp_sub, ⟨liftVec b1p, ⟨liftVec_isWitness hchar0 b1p, by rw [eval4_liftVec]; exact hb1p_t⟩,
      fun h0 => by
        have := congrFun (congrArg eval4 h0) 1
        rw [eval4_liftVec] at this; simp only [b1p, eval4, Pi.zero_apply] at this
        have h1 : (1 : K) = 0 := by have := congrArg (- ·) this; simpa using this
        exact hchar0 0 (by simpa using h1)⟩,
      fun W hW hWVp => ?_⟩
    by_cases hall : ∀ f, W f → f = 0
    · exact Or.inl hall
    · right
      have hex : ∃ f, W f ∧ f ≠ 0 := Classical.byContradiction (fun h => hall (fun f hf =>
        Classical.byContradiction (fun hne => h ⟨f, hf, hne⟩)))
      rcases hex with ⟨f₀, hf₀W, hf₀ne⟩
      have hf₀p := hWVp f₀ hf₀W
      rcases hVp_span (eval4 f₀) hf₀p.2 with ⟨a, b, hab⟩
      have hhas_b1_or_b2 : W (liftVec b1p) ∨ W (liftVec b2p) := by
        have hUf₀W : W (witnessAct (genU, 0) f₀) := hW.2 (genU, 0) f₀ ⟨hgenU_sl, rfl⟩ hf₀W
        have hUf₀_eval : eval4 (witnessAct (genU, 0) f₀) = fun i => a * b1p i + (b * ω') * b2p i := by
          rw [eval4_witnessAct (genU, 0) (by decide) hf₀p.1, zpow2_zero, hab]
          have hlin : mat4Act genU (fun i => a * b1p i + b * b2p i) =
              fun i => a * mat4Act genU b1p i + b * mat4Act genU b2p i := by
            funext i; simp only [mat4Act, mul_add]; ac_rfl
          funext i
          rw [one_mul, hlin, hUb1p, hUb2p]; dsimp only; ac_rfl
        have hne_ab : a ≠ 0 ∨ b ≠ 0 := by
          by_cases ha : a = 0
          · right; intro hb
            apply hf₀ne
            apply witness_ext hf₀p.1 hWind_sub.1.1
            rw [hab]; funext i; simp [ha, hb, eval4]
          · exact Or.inl ha
        rcases hne_ab with ha | hb
        · left
          let g := witnessAct (genU, 0) f₀ + (fun x => (-ω') * f₀ x)
          have hgW : W g := hW.1.2.1 _ _ hUf₀W (hW.1.2.2 (-ω') f₀ hf₀W)
          have hg_eval : eval4 g = fun i => (a * (1 - ω')) * b1p i := by
            have he : eval4 g = eval4 (witnessAct (genU, 0) f₀) + fun i => (-ω') * eval4 f₀ i := rfl
            rw [he, hUf₀_eval, hab]
            funext i
            simp only [Pi.add_apply, mul_add, sub_eq_add_neg, neg_mul]
            have hcancel : b * ω' * b2p i + -(ω' * (b * b2p i)) = 0 := by
              have : b * ω' * b2p i = ω' * (b * b2p i) := by ac_rfl
              rw [this, add_neg_cancel]
            calc a * b1p i + b * ω' * b2p i + (-(ω' * (a * b1p i)) + -(ω' * (b * b2p i)))
                = (a * b1p i + -(ω' * (a * b1p i))) + (b * ω' * b2p i + -(ω' * (b * b2p i))) := by ac_rfl
              _ = (a * 1 + a * -ω') * b1p i := by
                  rw [hcancel, add_zero, add_mul, mul_one, mul_neg, neg_mul]
                  congr 1; ac_rfl
          have hcoeff : a * (1 - ω') ≠ 0 := fun h => by
            rcases k_mul_eq_zero h with h1 | h2'
            · exact ha h1
            · apply hω'_ne_one
              have := congrArg (· + ω') h2'
              simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] using this.symm
          have hsc := hW.1.2.2 (a * (1 - ω'))⁻¹ g hgW
          have heq : (fun x => (a * (1 - ω'))⁻¹ * g x) = liftVec b1p := by
            apply witness_ext (hWVp _ hsc).1 (liftVec_isWitness hchar0 b1p)
            rw [eval4_liftVec]
            funext i
            change (a * (1 - ω'))⁻¹ * eval4 g i = b1p i
            rw [hg_eval, ← mul_assoc, k_inv_mul_cancel hcoeff, one_mul]
          rw [← heq]; exact hsc
        · right
          let g := witnessAct (genU, 0) f₀ + (fun x => (-1 : K) * f₀ x)
          have hgW : W g := hW.1.2.1 _ _ hUf₀W (hW.1.2.2 (-1) f₀ hf₀W)
          have hg_eval : eval4 g = fun i => (b * (ω' - 1)) * b2p i := by
            have he : eval4 g = eval4 (witnessAct (genU, 0) f₀) + fun i => (-1 : K) * eval4 f₀ i := rfl
            rw [he, hUf₀_eval, hab]
            funext i
            simp only [Pi.add_apply, mul_add, sub_eq_add_neg, neg_one_mul]
            calc a * b1p i + b * ω' * b2p i + (-(a * b1p i) + -(b * b2p i))
                = (a * b1p i + -(a * b1p i)) + (b * ω' * b2p i + -(b * b2p i)) := by ac_rfl
              _ = (b * ω' + b * -1) * b2p i := by
                  rw [add_neg_cancel, zero_add, add_mul, mul_neg_one, neg_mul]
          have hcoeff : b * (ω' - 1) ≠ 0 := fun h => by
            rcases k_mul_eq_zero h with h1 | h2'
            · exact hb h1
            · apply hω'_ne_one
              have := congrArg (· + 1) h2'
              simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] using this
          have hsc := hW.1.2.2 (b * (ω' - 1))⁻¹ g hgW
          have heq : (fun x => (b * (ω' - 1))⁻¹ * g x) = liftVec b2p := by
            apply witness_ext (hWVp _ hsc).1 (liftVec_isWitness hchar0 b2p)
            rw [eval4_liftVec]
            funext i
            change (b * (ω' - 1))⁻¹ * eval4 g i = b2p i
            rw [hg_eval, ← mul_assoc, k_inv_mul_cancel hcoeff, one_mul]
          rw [← heq]; exact hsc
      -- From one basis vector, apply genW to get the other!
      have hboth : W (liftVec b1p) ∧ W (liftVec b2p) := by
        rcases hhas_b1_or_b2 with h1 | h2'
        · refine ⟨h1, ?_⟩
          have hW1 : W (witnessAct (genW, 0) (liftVec b1p)) :=
            hW.2 (genW, 0) _ ⟨hgenW_sl, rfl⟩ h1
          have hW1p := hWVp _ hW1
          rcases hVp_span (eval4 (witnessAct (genW, 0) (liftVec b1p))) hW1p.2 with ⟨c₁, c₂, hc⟩
          have hc₂_ne : c₂ ≠ 0 := by
            intro hc₂
            have hW_eval := eval4_witnessAct (genW, 0) (by decide)
              (liftVec_isWitness hchar0 b1p)
            have h23 : mat4Act genW b1p 2 = mat4Act genW b1p 3 := by
              have e2 := congrFun hc 2
              have e3 := congrFun hc 3
              rw [hW_eval, zpow2_zero, eval4_liftVec] at e2 e3
              simp only [one_mul, hc₂, zero_mul, add_zero, b1p] at e2 e3
              exact e2.trans e3.symm
            have hWm := mat4Act_genW b1p
            rw [hWm.2.2.1, hWm.2.2.2] at h23
            simp only [b1p, neg_neg] at h23
            have h2zero : (2 : K) = 0 := by
              rw [← one_add_one_eq_two]
              have := congrArg (1 + ·) h23
              simpa only [add_neg_cancel] using this.symm
            exact h2 h2zero
          let r := witnessAct (genW, 0) (liftVec b1p) + fun x => (-c₁) * liftVec b1p x
          have hrW : W r := hW.1.2.1 _ _ hW1 (hW.1.2.2 (-c₁) _ h1)
          have hrsc := hW.1.2.2 c₂⁻¹ r hrW
          have heq : (fun x => c₂⁻¹ * r x) = liftVec b2p := by
            apply witness_ext (hWVp _ hrsc).1 (liftVec_isWitness hchar0 b2p)
            rw [eval4_liftVec]
            funext i
            change c₂⁻¹ * (eval4 (witnessAct (genW, 0) (liftVec b1p)) i + (-c₁) * eval4 (liftVec b1p) i) = b2p i
            rw [hc, eval4_liftVec, neg_mul]
            have hre : c₁ * b1p i + c₂ * b2p i + -(c₁ * b1p i) = c₂ * b2p i := by
              calc c₁ * b1p i + c₂ * b2p i + -(c₁ * b1p i)
                  = (c₁ * b1p i + -(c₁ * b1p i)) + c₂ * b2p i := by ac_rfl
                _ = c₂ * b2p i := by rw [add_neg_cancel, zero_add]
            rw [hre, ← mul_assoc, k_inv_mul_cancel hc₂_ne, one_mul]
          rw [← heq]; exact hrsc
        · refine ⟨?_, h2'⟩
          have hW2 : W (witnessAct (genW, 0) (liftVec b2p)) :=
            hW.2 (genW, 0) _ ⟨hgenW_sl, rfl⟩ h2'
          have hW2p := hWVp _ hW2
          rcases hVp_span (eval4 (witnessAct (genW, 0) (liftVec b2p))) hW2p.2 with ⟨c₁, c₂, hc⟩
          have hc₁_ne : c₁ ≠ 0 := by
            intro hc₁
            have hW_eval := eval4_witnessAct (genW, 0) (by decide)
              (liftVec_isWitness hchar0 b2p)
            have e0 := congrFun hc 0
            rw [hW_eval, zpow2_zero, eval4_liftVec] at e0
            have hWm := mat4Act_genW b2p
            simp only [one_mul, hWm.1, hc₁, zero_mul, b2p, add_zero, mul_zero] at e0
            exact hchar0 0 (by simpa using e0)
          let r := witnessAct (genW, 0) (liftVec b2p) + fun x => (-c₂) * liftVec b2p x
          have hrW : W r := hW.1.2.1 _ _ hW2 (hW.1.2.2 (-c₂) _ h2')
          have hrsc := hW.1.2.2 c₁⁻¹ r hrW
          have heq : (fun x => c₁⁻¹ * r x) = liftVec b1p := by
            apply witness_ext (hWVp _ hrsc).1 (liftVec_isWitness hchar0 b1p)
            rw [eval4_liftVec]
            funext i
            change c₁⁻¹ * (eval4 (witnessAct (genW, 0) (liftVec b2p)) i + (-c₂) * eval4 (liftVec b2p) i) = b1p i
            rw [hc, eval4_liftVec, neg_mul]
            have hre : c₁ * b1p i + c₂ * b2p i + -(c₂ * b2p i) = c₁ * b1p i := by
              rw [add_assoc, add_neg_cancel, add_zero]
            rw [hre, ← mul_assoc, k_inv_mul_cancel hc₁_ne, one_mul]
          rw [← heq]; exact hrsc
      intro f hf
      rcases hVp_span (eval4 f) hf.2 with ⟨c₁, c₂, hc⟩
      have heq : f = (fun x => c₁ * liftVec b1p x) + (fun x => c₂ * liftVec b2p x) := by
        apply witness_ext hf.1
          (hWind_sub.1.2.1 _ _ (hWind_sub.1.2.2 c₁ _ (liftVec_isWitness hchar0 b1p))
            (hWind_sub.1.2.2 c₂ _ (liftVec_isWitness hchar0 b2p)))
        funext i
        change eval4 f i = c₁ * eval4 (liftVec b1p) i + c₂ * eval4 (liftVec b2p) i
        rw [hc, eval4_liftVec, eval4_liftVec]
      rw [heq]
      exact hW.1.2.1 _ _ (hW.1.2.2 c₁ _ hboth.1) (hW.1.2.2 c₂ _ hboth.2)
  -- D-conjugation swaps Vp and Vm and maps SL₂(𝔽₃) to SL₂(𝔽₃)
  have hD_act_Vp : ∀ f, Vp f → Vm (witnessAct (genD, 0) f) := by
    intro f hf
    refine ⟨witnessAct_isWitness (genD, 0) hgenD_gl hf.1, ?_⟩
    rw [eval4_witnessAct (genD, 0) hgenD_gl hf.1, zpow2_zero]
    have h1 : (fun i => (1 : K) * mat4Act genD (eval4 f) i) = mat4Act genD (eval4 f) := by
      funext i; exact one_mul _
    rw [h1]
    exact hD_vp_vm (eval4 f) hf.2
  have hD_act_Vm : ∀ f, Vm f → Vp (witnessAct (genD, 0) f) := by
    intro f hf
    refine ⟨witnessAct_isWitness (genD, 0) hgenD_gl hf.1, ?_⟩
    rw [eval4_witnessAct (genD, 0) hgenD_gl hf.1, zpow2_zero]
    have h1 : (fun i => (1 : K) * mat4Act genD (eval4 f) i) = mat4Act genD (eval4 f) := by
      funext i; exact one_mul _
    rw [h1]
    exact hD_vm_vp (eval4 f) hf.2
  have hD_inv_act : ∀ (f : M3 × ℤ → K), witnessAct (genD, 0) (witnessAct (genD, 0) f) = f := by
    intro f; funext x; rcases x with ⟨x1, x2⟩
    have hDD : f3MatMul genD genD = (1, 0, 0, 1) := by decide
    change f (f3MatMul (f3MatMul x1 genD) genD, x2 + 0 + 0) = f (x1, x2)
    rw [f3MatMul_assoc, hDD, f3MatMul_one_right, Int.add_zero, Int.add_zero]
  -- SL₂(𝔽₃) irreducibility of Vm (by conjugating with genD)
  have hVm_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Vm := by
    refine ⟨hVm_sub, ⟨liftVec b1m, ⟨liftVec_isWitness hchar0 b1m, by rw [eval4_liftVec]; exact hb1m_t⟩,
      fun h0 => by
        have := congrFun (congrArg eval4 h0) 1
        rw [eval4_liftVec] at this
        simp only [b1m, eval4, Pi.zero_apply] at this
        exact hchar0 0 (by simpa using this)⟩,
      fun W hW hWVm => ?_⟩
    let W' : (M3 × ℤ → K) → Prop := fun f => W (witnessAct (genD, 0) f)
    have hW'_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) W' := by
      refine ⟨⟨by simp only [W']; have : witnessAct (genD, 0) (0 : M3 × ℤ → K) = 0 := rfl; rw [this]; exact hW.1.1,
               fun f₁ f₂ hf₁ hf₂ => by
                 simp only [W'] at hf₁ hf₂ ⊢
                 have : witnessAct (genD, 0) (f₁ + f₂) = witnessAct (genD, 0) f₁ + witnessAct (genD, 0) f₂ := rfl
                 rw [this]; exact hW.1.2.1 _ _ hf₁ hf₂,
               fun c f hf => by
                 simp only [W'] at hf ⊢
                 have : witnessAct (genD, 0) (fun x => c * f x) = fun x => c * witnessAct (genD, 0) f x := rfl
                 rw [this]; exact hW.1.2.2 c _ hf⟩,
              fun g f ⟨hsl, hk⟩ hf => ?_⟩
      simp only [W'] at hf ⊢
      let g' : M3 := f3MatMul (f3MatMul genD g.1) genD
      have hg'_sl : IsSL2F3 g' := by
        simp only [IsSL2F3, g', f3MatDet_mul]; rw [show f3MatDet g.1 = 1 from hsl]
        have : f3MatDet genD = 2 := by decide
        rw [this]; decide
      have heq : witnessAct (genD, 0) (witnessAct g f) =
          witnessAct (g', 0) (witnessAct (genD, 0) f) := by
        funext x; rcases x with ⟨x1, x2⟩
        have hDD : f3MatMul genD genD = (1, 0, 0, 1) := by decide
        change f (f3MatMul (f3MatMul x1 genD) g.1, x2 + 0 + g.2) =
          f (f3MatMul (f3MatMul x1 (f3MatMul (f3MatMul genD g.1) genD)) genD, x2 + 0 + 0)
        rw [hk, Int.add_zero, Int.add_zero, f3MatMul_assoc, f3MatMul_assoc,
            f3MatMul_assoc, f3MatMul_assoc, hDD, f3MatMul_one_right]
      rw [heq]
      exact hW.2 (g', 0) _ ⟨hg'_sl, rfl⟩ hf
    have hW'_Vp : ∀ f, W' f → Vp f := fun f hf => by
      have := hD_act_Vm _ (hWVm _ hf)
      rwa [hD_inv_act] at this
    rcases hVp_irred.2.2 W' hW'_sub hW'_Vp with hzero | hfull
    · left
      intro f hf
      have h0 : witnessAct (genD, 0) f = 0 := hzero _ (by simp only [W', hD_inv_act]; exact hf)
      have := congrArg (witnessAct (genD, 0)) h0
      rw [hD_inv_act] at this
      exact this
    · right
      intro f hf
      have := hfull (witnessAct (genD, 0) f) (hD_act_Vm f hf)
      simpa only [W', hD_inv_act] using this
  -- Non-isomorphism Vp ≇ Vm as SL₂(𝔽₃)-representations (via ω'-eigenvector of genU!)
  have hnoniso : ¬ ∃ Φ : (M3 × ℤ → K) → (M3 × ℤ → K),
      (∀ f₁ f₂, Vp f₁ → Vp f₂ → Φ (f₁ + f₂) = Φ f₁ + Φ f₂) ∧
      (∀ c f, Vp f → Φ (fun x => c * f x) = fun x => c * Φ f x) ∧
      (∀ f, Vp f → Vm (Φ f)) ∧
      (∀ f, Vp f → Φ f = 0 → f = 0) ∧
      (∀ g f, IsSL2F3 g.1 → g.2 = 0 → Vp f →
        Φ (witnessAct g f) = witnessAct g (Φ f)) := by
    rintro ⟨Φ, _hadd, hsmul, hVm, hinj, hequiv⟩
    let f₂ := liftVec b2p
    have hf₂ : Vp f₂ := ⟨liftVec_isWitness hchar0 b2p, by rw [eval4_liftVec]; exact hb2p_t⟩
    have hf₂_ne : f₂ ≠ 0 := fun h0 => by
      have := congrFun (congrArg eval4 h0) 1
      dsimp only [f₂] at this
      rw [eval4_liftVec] at this
      simp only [b2p, eval4, Pi.zero_apply] at this
      exact hchar0 0 (by simpa using this)
    have hΦne : Φ f₂ ≠ 0 := fun h0 => hf₂_ne (hinj f₂ hf₂ h0)
    have hUf₂ : witnessAct (genU, 0) f₂ = fun x => ω' * f₂ x := by
      apply witness_ext (witnessAct_isWitness (genU, 0) (by decide) hf₂.1)
        (hWind_sub.1.2.2 ω' f₂ hf₂.1)
      rw [eval4_witnessAct (genU, 0) (by decide) hf₂.1, zpow2_zero]
      have hsc : eval4 (fun x => ω' * f₂ x) = fun i => ω' * eval4 f₂ i := rfl
      rw [hsc]
      dsimp only [f₂]
      rw [eval4_liftVec, hUb2p]
      funext i
      exact one_mul _
    have hUΦ : witnessAct (genU, 0) (Φ f₂) = fun x => ω' * Φ f₂ x := by
      rw [← hequiv (genU, 0) f₂ hgenU_sl rfl hf₂, hUf₂, hsmul ω' f₂ hf₂]
    have hΦm := hVm f₂ hf₂
    rcases hVm_span (eval4 (Φ f₂)) hΦm.2 with ⟨a, b, hab⟩
    have hUΦ_eval : eval4 (witnessAct (genU, 0) (Φ f₂)) = fun i => a * b1m i + (b * ω) * b2m i := by
      rw [eval4_witnessAct (genU, 0) (by decide) hΦm.1, zpow2_zero, hab]
      have hlin : mat4Act genU (fun i => a * b1m i + b * b2m i) =
          fun i => a * mat4Act genU b1m i + b * mat4Act genU b2m i := by
        funext i; simp only [mat4Act, mul_add]; ac_rfl
      funext i; rw [one_mul, hlin, hUb1m, hUb2m]; dsimp only; ac_rfl
    have hUΦ_eq : (fun i => a * b1m i + (b * ω) * b2m i) = fun i => ω' * (a * b1m i + b * b2m i) := by
      rw [← hUΦ_eval, hUΦ]
      funext i
      have hi := congrFun hab i
      simp only [eval4] at hi ⊢
      rw [hi]
    have ha0 : a = 0 := by
      have e0 := congrFun hUΦ_eq 0
      simp only [b1m, b2m, mul_zero, add_zero] at e0
      have h0 : a * s * (1 - ω') = 0 := by
        rw [mul_sub, mul_one, mul_comm (a * s) ω', ← e0, sub_eq_add_neg, add_neg_cancel]
      rcases k_mul_eq_zero h0 with h1 | h2'
      · rcases k_mul_eq_zero h1 with ha | hs'
        · exact ha
        · exact (hs0 hs').elim
      · exfalso; apply hω'_ne_one
        have := congrArg (· + ω') h2'
        simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] using this.symm
    have hb0 : b = 0 := by
      have e1 := congrFun hUΦ_eq 1
      simp only [ha0, zero_mul, zero_add, b2m, mul_one] at e1
      have h0 : b * (ω - ω') = 0 := by
        rw [mul_sub, e1, mul_comm ω' b, sub_eq_add_neg, add_neg_cancel]
      rcases k_mul_eq_zero h0 with hb | hdiff
      · exact hb
      · exfalso; apply hω_ne_ω'
        have := congrArg (· + ω') hdiff
        simpa only [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] using this
    apply hΦne
    apply witness_ext hΦm.1 hWind_sub.1.1
    rw [hab]; funext i; simp [ha0, hb0, eval4]
  -- GL₂(𝔽₃) × ℤ irreducibility of IsWitnessInd K
  have hWind_irred : IsIrredOn (fun (c : K) f x => c * f x) witnessAct (fun g => IsGL2F3 g.1) (IsWitnessInd K) := by
    refine ⟨hWind_sub, ⟨liftVec b1p, liftVec_isWitness hchar0 b1p, fun h0 => by
      have := congrFun (congrArg eval4 h0) 1
      rw [eval4_liftVec] at this; simp only [b1p, eval4, Pi.zero_apply] at this
      have h1 : (1 : K) = 0 := by have := congrArg (- ·) this; simpa using this
      exact hchar0 0 (by simpa using h1)⟩,
      fun W hW hWWind => ?_⟩
    by_cases hall : ∀ f, W f → f = 0
    · exact Or.inl hall
    · right
      have hex : ∃ f, W f ∧ f ≠ 0 := Classical.byContradiction (fun h => hall (fun f hf =>
        Classical.byContradiction (fun hne => h ⟨f, hf, hne⟩)))
      have hW_sl : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) W :=
        ⟨hW.1, fun g f ⟨hsl, _⟩ hf => hW.2 g f (by simp only [IsGL2F3, IsSL2F3] at hsl ⊢; rw [hsl]; decide) hf⟩
      -- Either W ∩ Vp ≠ 0 or W ∩ Vm ≠ 0; otherwise W is the graph of an SL₂-isomorphism Vp ≅ Vm!
      have hhas_Vp_or_Vm : (∀ f, Vp f → W f) ∨ (∀ f, Vm f → W f) := by
        let Wp : (M3 × ℤ → K) → Prop := fun f => W f ∧ Vp f
        let Wm : (M3 × ℤ → K) → Prop := fun f => W f ∧ Vm f
        have hWp_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Wp :=
          ⟨⟨⟨hW_sl.1.1, hVp_sub.1.1⟩,
            fun f₁ f₂ h₁ h₂ => ⟨hW_sl.1.2.1 _ _ h₁.1 h₂.1, hVp_sub.1.2.1 _ _ h₁.2 h₂.2⟩,
            fun c f hf => ⟨hW_sl.1.2.2 c _ hf.1, hVp_sub.1.2.2 c _ hf.2⟩⟩,
           fun g f hg hf => ⟨hW_sl.2 g f hg hf.1, hVp_sub.2 g f hg hf.2⟩⟩
        have hWm_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) Wm :=
          ⟨⟨⟨hW_sl.1.1, hVm_sub.1.1⟩,
            fun f₁ f₂ h₁ h₂ => ⟨hW_sl.1.2.1 _ _ h₁.1 h₂.1, hVm_sub.1.2.1 _ _ h₁.2 h₂.2⟩,
            fun c f hf => ⟨hW_sl.1.2.2 c _ hf.1, hVm_sub.1.2.2 c _ hf.2⟩⟩,
           fun g f hg hf => ⟨hW_sl.2 g f hg hf.1, hVm_sub.2 g f hg hf.2⟩⟩
        rcases hVp_irred.2.2 Wp hWp_sub (fun _ h => h.2) with hWp0 | hWpfull
        · rcases hVm_irred.2.2 Wm hWm_sub (fun _ h => h.2) with hWm0 | hWmfull
          · -- Contradiction: build SL₂-isomorphism Φ : Vp → Vm from W!
            exfalso
            let P1 : (M3 × ℤ → K) → Prop := fun fp => Vp fp ∧ ∃ fm, Vm fm ∧ W (fp + fm)
            have hP1_sub : IsSubrep (fun (c : K) f x => c * f x) witnessAct (fun g => IsSL2F3 g.1 ∧ g.2 = 0) P1 := by
              refine ⟨⟨⟨hVp_sub.1.1, 0, hVm_sub.1.1, by rw [add_zero]; exact hW_sl.1.1⟩,
                       fun x y ⟨hx, mx, hmx, hwx⟩ ⟨hy, my, hmy, hwy⟩ =>
                         ⟨hVp_sub.1.2.1 _ _ hx hy, mx + my, hVm_sub.1.2.1 _ _ hmx hmy, by
                           have : (x + y) + (mx + my) = (x + mx) + (y + my) := by ac_rfl
                           rw [this]; exact hW_sl.1.2.1 _ _ hwx hwy⟩,
                       fun c x ⟨hx, mx, hmx, hwx⟩ =>
                         ⟨hVp_sub.1.2.2 c _ hx, fun z => c * mx z, hVm_sub.1.2.2 c _ hmx, by
                           have : (fun z => c * x z) + (fun z => c * mx z) = fun z => c * (x + mx) z := by
                             funext z; simp [Pi.add_apply, mul_add]
                           rw [this]; exact hW_sl.1.2.2 c _ hwx⟩⟩,
                      fun g x hg ⟨hx, mx, hmx, hwx⟩ =>
                        ⟨hVp_sub.2 g x hg hx, witnessAct g mx, hVm_sub.2 g mx hg hmx, by
                          have : witnessAct g x + witnessAct g mx = witnessAct g (x + mx) := rfl
                          rw [this]; exact hW_sl.2 g _ hg hwx⟩⟩
            have hP1_full : ∀ fp, Vp fp → P1 fp := by
              rcases hVp_irred.2.2 P1 hP1_sub (fun _ h => h.1) with hP10 | hP1f
              · exfalso
                rcases hex with ⟨f₀, hf₀W, hf₀ne⟩
                rcases hdecomp f₀ (hWWind f₀ hf₀W) with ⟨fp, fm, hfp, hfm, heq, _⟩
                have hfp0 : fp = 0 := hP10 fp ⟨hfp, fm, hfm, heq ▸ hf₀W⟩
                rw [hfp0, zero_add] at heq
                exact hf₀ne (hWm0 f₀ ⟨hf₀W, heq ▸ hfm⟩)
              · exact hP1f
            classical
            let Φ : (M3 × ℤ → K) → (M3 × ℤ → K) := fun fp =>
              if h : Vp fp then Classical.choose (hP1_full fp h).2 else 0
            have hΦ_spec : ∀ fp (h : Vp fp), Vm (Φ fp) ∧ W (fp + Φ fp) := by
              intro fp h
              simp only [Φ, dif_pos h]
              exact Classical.choose_spec (hP1_full fp h).2
            have hΦ_uniq : ∀ fp fm, Vp fp → Vm fm → W (fp + fm) → fm = Φ fp := by
              intro fp fm hfp hfm hw
              have hs := hΦ_spec fp hfp
              have hdiffW : W ((fp + fm) + fun x => (-1 : K) * (fp + Φ fp) x) :=
                hW_sl.1.2.1 _ _ hw (hW_sl.1.2.2 (-1) _ hs.2)
              have hdiff_eq : (fp + fm) + (fun x => (-1 : K) * (fp + Φ fp) x) =
                  fm + (fun x => (-1 : K) * Φ fp x) := by
                funext x
                simp only [Pi.add_apply, neg_one_mul, g_neg_add]
                calc fp x + fm x + (-fp x + -Φ fp x) = (fp x + -fp x) + (fm x + -Φ fp x) := by ac_rfl
                  _ = fm x + -Φ fp x := by rw [add_neg_cancel, zero_add]
              rw [hdiff_eq] at hdiffW
              have hdiff_Vm : Vm (fm + fun x => (-1 : K) * Φ fp x) :=
                hVm_sub.1.2.1 _ _ hfm (hVm_sub.1.2.2 (-1) _ hs.1)
              have h0 := hWm0 _ ⟨hdiffW, hdiff_Vm⟩
              funext x
              have hx := congrFun h0 x
              simp only [Pi.add_apply, neg_one_mul, Pi.zero_apply] at hx
              have := congrArg (· + Φ fp x) hx
              simpa only [add_assoc, neg_add_cancel, add_zero, zero_add] using this
            apply hnoniso
            refine ⟨Φ, ?_, ?_, fun fp hfp => (hΦ_spec fp hfp).1, ?_, ?_⟩
            · intro f₁ f₂ h₁ h₂
              have s₁ := hΦ_spec f₁ h₁; have s₂ := hΦ_spec f₂ h₂
              refine (hΦ_uniq (f₁ + f₂) (Φ f₁ + Φ f₂) (hVp_sub.1.2.1 _ _ h₁ h₂)
                (hVm_sub.1.2.1 _ _ s₁.1 s₂.1) ?_).symm
              have : (f₁ + f₂) + (Φ f₁ + Φ f₂) = (f₁ + Φ f₁) + (f₂ + Φ f₂) := by ac_rfl
              rw [this]; exact hW_sl.1.2.1 _ _ s₁.2 s₂.2
            · intro c f hf
              have sf := hΦ_spec f hf
              refine (hΦ_uniq (fun x => c * f x) (fun x => c * Φ f x) (hVp_sub.1.2.2 c _ hf)
                (hVm_sub.1.2.2 c _ sf.1) ?_).symm
              have : (fun x => c * f x) + (fun x => c * Φ f x) = fun x => c * (f + Φ f) x := by
                funext x; simp [Pi.add_apply, mul_add]
              rw [this]; exact hW_sl.1.2.2 c _ sf.2
            · intro f hf hΦ0
              have sf := hΦ_spec f hf
              rw [hΦ0, add_zero] at sf
              exact hWp0 f ⟨sf.2, hf⟩
            · intro g f hsl hk hf
              have sf := hΦ_spec f hf
              refine (hΦ_uniq (witnessAct g f) (witnessAct g (Φ f))
                (hVp_sub.2 g f ⟨hsl, hk⟩ hf) (hVm_sub.2 g _ ⟨hsl, hk⟩ sf.1) ?_).symm
              exact hW_sl.2 g _ ⟨hsl, hk⟩ sf.2
          · exact Or.inr (fun f hf => (hWmfull f hf).1)
        · exact Or.inl (fun f hf => (hWpfull f hf).1)
      have hboth_sub : (∀ f, Vp f → W f) ∧ (∀ f, Vm f → W f) := by
        rcases hhas_Vp_or_Vm with hVpW | hVmW
        · refine ⟨hVpW, fun f hf => ?_⟩
          have h1 := hVpW (witnessAct (genD, 0) f) (hD_act_Vm f hf)
          have h2' := hW.2 (genD, 0) _ hgenD_gl h1
          rwa [hD_inv_act] at h2'
        · refine ⟨fun f hf => ?_, hVmW⟩
          have h1 := hVmW (witnessAct (genD, 0) f) (hD_act_Vp f hf)
          have h2' := hW.2 (genD, 0) _ hgenD_gl h1
          rwa [hD_inv_act] at h2'
      intro f hf
      rcases hdecomp f hf with ⟨fp, fm, hfp, hfm, heq, _⟩
      rw [heq]
      exact hW.1.2.1 fp fm (hboth_sub.1 fp hfp) (hboth_sub.2 fm hfm)
  exact ⟨zpow2_nonunitary hchar0, hWind_irred, Vp, Vm, hVp_irred, hVm_irred,
    fun _ h => h.1, fun _ h => h.1, hdecomp, hnoniso⟩

theorem OMA.solution : type_of% @OMA.S_mo_294202.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G K V _ _ _ smul hvs ρ hrep N hN χ hχ h2 hquad htriv g₀ hg₀ T hTlin hTinv hTint hne
    exact part1a hvs hrep hN hχ h2 hquad htriv hg₀ hTlin hTinv hTint hne
  · intro G K V _ _ _ smul hvs ρ hrep N hN χ hχ hquad htriv V₁ V₂ hV₁ hV₂ hswap hdecomp
    exact part1b hvs hrep hN hχ hquad htriv hV₁ hV₂ hswap hdecomp
  · intro G K V _ _ _ smul hvs ρ hrep N μ hμ htriv
    exact part1c hvs hrep hμ htriv
  · intro G K _ _ B θ χ hχ
    exact part2a B θ χ hχ
  · intro F K _ _ χ₁ χ₂ η hηmul hηsq
    exact part2b χ₁ χ₂ η hηmul hηsq
  · intro G K _ _ B N θ χ hχ htriv U W hU hW hWU hUind
    exact part2c B N θ χ hχ htriv U W hU hW hWU hUind
  · exact part3a
  · intro K _ hchar0 s hs
    exact part3b hchar0 hs
