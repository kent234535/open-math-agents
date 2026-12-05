import OMAStatements.S_mo_412641

/-!
A separating hyperplane for the open total-variation ball supplies one test
with a uniform power gap against the entire alternative. Recenter its
rejection probabilities and apply two independent rounds of triple-majority
amplification. The other implication is the usual convex-mixture Le Cam bound.
For the exact equality criterion, compactness of the randomized test cube
gives an optimal test. The mixture bound forces its null error to saturate
the bound whenever the minimax risk does.
-/

namespace OMA.S_mo_412641

open scoped BigOperators
open Set

private theorem iid_law {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {p : Ω → ℝ} (hp : IsLaw p) : IsLaw (iid (ι := ι) p) := by
  refine ⟨fun s => Finset.prod_nonneg fun _ _ => hp.1 _, ?_⟩
  simpa [iid, hp.2] using
    (Fintype.prod_sum (fun (_ : ι) (x : Ω) => p x)).symm

private theorem mean_mem {S : Type} [Fintype S] {p t : S → ℝ}
    (hp : IsLaw p) (ht : test t) : mean p t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ht i).1, ?_⟩
  calc
    mean p t ≤ ∑ i, p i * 1 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i).2 (hp.1 i)
    _ = 1 := by simpa using hp.2

private def meanLinear {S : Type} [Fintype S] (t : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun v := mean v t
  map_add' x y := by simp [mean, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mean, Finset.mul_sum, mul_assoc]

private theorem mean_sub {S : Type} [Fintype S] (p q t : S → ℝ) :
    mean (p - q) t = mean p t - mean q t :=
  (meanLinear t).map_sub p q

private theorem mean_le_tv {S : Type} [Fintype S] {v t : S → ℝ}
    (h : ∑ i, v i = 0) (ht : test t) : mean v t ≤ tv v 0 := by
  have hs : (∑ i, v i * (2 * t i - 1)) ≤ ∑ i, |v i| := by
    apply Finset.sum_le_sum
    intro i _
    calc
      v i * (2 * t i - 1) ≤ |v i * (2 * t i - 1)| := le_abs_self _
      _ = |v i| * |2 * t i - 1| := abs_mul _ _
      _ ≤ |v i| * 1 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact abs_le.mpr ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
      _ = |v i| := mul_one _
  have he : (∑ i, v i * (2 * t i - 1)) = 2 * mean v t := by
    simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, h, sub_zero,
      Finset.mul_sum]
    congr 1 with i
    ring
  rw [he] at hs
  simp only [tv, Pi.zero_apply, sub_zero]
  linarith

private theorem centered_sum {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε : ℝ} {n : ℕ} {v : (Fin n → Ω) → ℝ} (hv : v ∈ centeredMixtures p ε n) :
    ∑ s, v s = 0 := by
  let L := meanLinear (fun _ : Fin n → Ω => 1)
  have hc : Convex ℝ (L ⁻¹' ({0} : Set ℝ)) :=
    (convex_singleton (0 : ℝ)).linear_preimage L
  have hs : v ∈ L ⁻¹' ({0} : Set ℝ) := convexHull_min (fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hw
    change mean (iid q - iid p) (fun _ => 1) = 0
    rw [mean_sub]
    simp [mean, (iid_law hq.1 : IsLaw (iid (ι := Fin n) q)).2,
      (iid_law hp : IsLaw (iid (ι := Fin n) p)).2]) hc hv
  simpa [L, meanLinear, mean] using hs

private theorem gap_le_tv {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε g : ℝ} {n : ℕ} {t v : (Fin n → Ω) → ℝ} (ht : test t)
    (hg : ∀ q, alternative p ε q → g ≤ mean (iid q) t - mean (iid p) t)
    (hv : v ∈ centeredMixtures p ε n) : g ≤ tv v 0 := by
  let L := meanLinear t
  have hc : Convex ℝ (L ⁻¹' Ici g) := (convex_Ici _).linear_preimage L
  have hm : v ∈ L ⁻¹' Ici g := convexHull_min (fun w hw => by
    obtain ⟨q, hq, rfl⟩ := hw
    change g ≤ mean (iid q - iid p) t
    rw [mean_sub]
    exact hg q hq) hc hv
  exact (show g ≤ mean v t from hm).trans (mean_le_tv (centered_sum hp hv) ht)

private theorem lecam_lower {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε : ℝ} {n : ℕ} {v : (Fin n → Ω) → ℝ} (hv : v ∈ centeredMixtures p ε n) :
    (1 - tv v 0) / 2 ≤ minimaxRisk p ε n := by
  unfold minimaxRisk
  apply le_csInf
  · refine ⟨1, (fun _ => 0), fun _ => by simp, by simp [mean], ?_⟩
    intro q _
    simp [mean]
  · rintro r ⟨t, ht, h₀, h₁⟩
    have hm : 1 - 2 * r ≤ tv v 0 :=
      gap_le_tv hp ht (fun q hq => by linarith [h₁ q hq]) hv
    linarith

private theorem separation_test {S : Type} [Fintype S]
    {C : Set (S → ℝ)} (hc : Convex ℝ C)
    (hC : ∀ v ∈ C, (1 : ℝ) / 3 ≤ tv v 0)
    (hsum : ∀ v ∈ C, ∑ i, v i = 0) :
    ∃ t : S → ℝ, test t ∧ ∀ v ∈ C, (1 : ℝ) / 3 ≤ mean v t := by
  classical
  let B : Set (S → ℝ) := {v | (∑ i, |v i|) < (2 : ℝ) / 3}
  have ho : IsOpen B := isOpen_lt (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).abs) continuous_const
  have hb : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change (∑ i, |x i|) < (2 : ℝ) / 3 at hx
    change (∑ i, |y i|) < (2 : ℝ) / 3 at hy
    change (∑ i, |a * x i + b * y i|) < (2 : ℝ) / 3
    calc
      (∑ i, |a * x i + b * y i|) ≤ ∑ i, (a * |x i| + b * |y i|) :=
        Finset.sum_le_sum fun i _ => by
          simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * x i) (b * y i)
      _ = a * (∑ i, |x i|) + b * (∑ i, |y i|) := by
        simp [Finset.mul_sum, Finset.sum_add_distrib]
      _ < 2 / 3 := by
        rcases ha.eq_or_lt with h | h
        · have ha' : a = 0 := h.symm
          have hb' : b = 1 := by linarith
          simpa only [ha', hb', zero_mul, one_mul, zero_add] using hy
        · nlinarith [mul_pos h (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy.le)]
  have hd : Disjoint B C := Set.disjoint_left.mpr fun v hv hw => by
    change (∑ i, |v i|) < (2 : ℝ) / 3 at hv
    have hh := hC v hw
    simp only [tv, Pi.zero_apply, sub_zero] at hh
    linarith
  obtain ⟨f, c, hf, hg⟩ := geometric_hahn_banach_open hb ho hc hd
  have hzero : (0 : S → ℝ) ∈ B := by
    change (∑ i : S, |(0 : ℝ)|) < (2 : ℝ) / 3
    norm_num
  have hcpos : 0 < c := by simpa using hf 0 hzero
  let e (i : S) : S → ℝ := Pi.single i 1
  let k : ℝ := 3 * c / 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hcoef (i : S) : |f (e i)| ≤ k := by
    by_contra! hi
    have hn : f (e i) ≠ 0 := by
      intro he
      rw [he, abs_zero] at hi
      linarith
    let a : ℝ := c / f (e i)
    have habs : |a| < 2 / 3 := by
      dsimp [a]
      rw [abs_div, abs_of_pos hcpos, div_lt_iff₀ (abs_pos.mpr hn)]
      dsimp [k] at hi
      linarith
    have hv : a • e i ∈ B := by
      change (∑ j : S, |a * e i j|) < (2 : ℝ) / 3
      simpa [e, Pi.single_apply, mul_ite, apply_ite abs] using habs
    have he : f (a • e i) = c := by
      rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ c hn
    linarith [hf _ hv]
  let t (i : S) : ℝ := (f (e i) / k + 1) / 2
  refine ⟨t, fun i => ?_, fun v hv => ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (hcoef i)
    have h₃ : -1 ≤ f (e i) / k := (le_div_iff₀ hk).2 (by linarith)
    have h₄ : f (e i) / k ≤ 1 := (div_le_iff₀ hk).2 (by linarith)
    exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  · have hexp : (∑ i, v i • e i) = v := by
      ext j
      simp [e, Pi.single_apply, Finset.sum_apply]
    have hlin : (∑ i, v i * f (e i)) = f v := by
      calc
        _ = f (∑ i, v i • e i) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = f v := congrArg f hexp
    have hmean : (2 * k) * mean v t = f v := by
      simp only [mean, Finset.mul_sum]
      calc
        (∑ i, 2 * k * (v i * t i)) =
            ∑ i, (v i * f (e i) + k * v i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [t]
          field_simp
          <;> ring
        _ = f v := by rw [Finset.sum_add_distrib, hlin, ← Finset.mul_sum, hsum v hv,
          mul_zero, add_zero]
    apply (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * k))
    rw [hmean]
    have := hg v hv
    dsimp [k]
    linarith

private theorem mean_one {S : Type} [Fintype S] {p : S → ℝ} (hp : IsLaw p) :
    mean p 1 = 1 := by simpa [mean] using hp.2

private theorem mean_add_test {S : Type} [Fintype S] (p t u : S → ℝ) :
    mean p (t + u) = mean p t + mean p u := by
  simp [mean, mul_add, Finset.sum_add_distrib]

private theorem mean_sub_test {S : Type} [Fintype S] (p t u : S → ℝ) :
    mean p (t - u) = mean p t - mean p u := by
  simp [mean, mul_sub, Finset.sum_sub_distrib]

private theorem mean_smul_test {S : Type} [Fintype S] (p t : S → ℝ) (a : ℝ) :
    mean p (a • t) = a * mean p t := by
  simp only [mean, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1 with i
  ring

private def blocks (Ω ι κ : Type) :
    (ι ⊕ κ → Ω) ≃ (ι → Ω) × (κ → Ω) where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun x := Sum.elim x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv x := by cases x; rfl

private def joinTests {Ω ι κ : Type} (a : (ι → Ω) → ℝ) (b : (κ → Ω) → ℝ) :
    (ι ⊕ κ → Ω) → ℝ := fun x => a (x ∘ Sum.inl) * b (x ∘ Sum.inr)

private theorem mean_join {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : Ω → ℝ)
    (a : (ι → Ω) → ℝ) (b : (κ → Ω) → ℝ) :
    mean (iid p) (joinTests a b) = mean (iid p) a * mean (iid p) b := by
  unfold mean
  calc
    _ = ∑ x : (ι → Ω) × (κ → Ω), (iid p x.1 * a x.1) * (iid p x.2 * b x.2) := by
      apply Fintype.sum_equiv (blocks Ω ι κ)
      intro x
      change iid p x * (a (x ∘ Sum.inl) * b (x ∘ Sum.inr)) =
        (iid p (x ∘ Sum.inl) * a (x ∘ Sum.inl)) * (iid p (x ∘ Sum.inr) * b (x ∘ Sum.inr))
      simp only [iid, Fintype.prod_sum_type, Function.comp_apply]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

private def triple {Ω ι : Type} (a b c : (ι → Ω) → ℝ) :
    (ι ⊕ (ι ⊕ ι) → Ω) → ℝ := joinTests a (joinTests b c)

private def amplify {Ω ι : Type} (t : (ι → Ω) → ℝ) :
    (ι ⊕ (ι ⊕ ι) → Ω) → ℝ :=
  triple t t 1 + triple t 1 t + triple 1 t t - (2 : ℝ) • triple t t t

private def majority (a b c : ℝ) : ℝ := a * b + a * c + b * c - 2 * (a * (b * c))

private theorem majority_mono {a b c a' b' c' : ℝ}
    (_ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1)
    (h₁ : a ≤ a') (h₂ : b ≤ b') (h₃ : c ≤ c') :
    majority a b c ≤ majority a' b' c' := by
  have aux {u v s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
      (hst : s ≤ t) : majority s u v ≤ majority t u v := by
    have hpos : 0 ≤ (t - s) * (u * (1 - v) + v * (1 - u)) :=
      mul_nonneg (sub_nonneg.mpr hst) (add_nonneg
        (mul_nonneg hu.1 (sub_nonneg.mpr hv.2)) (mul_nonneg hv.1 (sub_nonneg.mpr hu.2)))
    dsimp [majority]
    linarith only [show t*u + t*v + u*v - 2*(t*(u*v)) -
      (s*u + s*v + u*v - 2*(s*(u*v))) =
      (t-s)*(u*(1-v)+v*(1-u)) by ring, hpos]
  calc
    _ ≤ majority a' b c := aux hb hc h₁
    _ ≤ majority a' b' c := by
      convert aux ha' hc h₂ using 1 <;> unfold majority <;> ring
    _ ≤ majority a' b' c' := by
      convert aux ha' hb' h₃ using 1 <;> unfold majority <;> ring

private theorem amplify_test {Ω ι : Type} {t : (ι → Ω) → ℝ} (ht : test t) :
    test (amplify t) := by
  intro x
  let a_ := x ∘ Sum.inl
  let b_ := (x ∘ Sum.inr) ∘ Sum.inl
  let c_ := (x ∘ Sum.inr) ∘ Sum.inr
  let a := t a_
  let b := t b_
  let c := t c_
  have he : amplify t x = majority a b c := by
    simp [amplify, triple, joinTests, majority, a, b, c, a_, b_, c_]
    <;> ring
  rw [he]
  constructor
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    simpa [majority] using
      (majority_mono h0 h0 h0 (ht a_) (ht b_) (ht a_).1 (ht b_).1 (ht c_).1 :
        majority 0 0 0 ≤ majority a b c)
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    calc
      majority a b c ≤ majority 1 1 1 :=
        majority_mono (ht a_) (ht b_) (ht c_) h1 h1 (ht a_).2 (ht b_).2 (ht c_).2
      _ = 1 := by norm_num [majority]

private theorem mean_amplify {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {p : Ω → ℝ} (hp : IsLaw p) (t : (ι → Ω) → ℝ) :
    mean (iid p) (amplify t) = majority (mean (iid p) t) (mean (iid p) t) (mean (iid p) t) := by
  simp [amplify, triple, mean_add_test, mean_sub_test, mean_smul_test, mean_join,
    mean_one (iid_law hp), majority]

private theorem amplify_errors {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {p : Ω → ℝ} (hp : IsLaw p) {ε r : ℝ} {t : (ι → Ω) → ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : test t) (h₀ : mean (iid p) t ≤ r)
    (h₁ : ∀ q, alternative p ε q → 1 - r ≤ mean (iid q) t) :
    mean (iid p) (amplify t) ≤ majority r r r ∧
      ∀ q, alternative p ε q → 1 - majority r r r ≤ mean (iid q) (amplify t) := by
  constructor
  · rw [mean_amplify hp]
    have h := mean_mem (iid_law hp) ht
    exact majority_mono h h h hr hr h₀ h₀ h₀
  · intro q hq
    rw [mean_amplify hq.1]
    have h := mean_mem (iid_law hq.1) ht
    have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have he : majority (1 - r) (1 - r) (1 - r) = 1 - majority r r r := by
      unfold majority
      ring
    rw [← he]
    exact majority_mono hr' hr' hr' h h (h₁ q hq) (h₁ q hq) (h₁ q hq)

private theorem reindex_mean {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (p : Ω → ℝ) (t : (ι → Ω) → ℝ) :
    mean (iid p) (fun s : κ → Ω => t (s ∘ e)) = mean (iid p) t := by
  unfold mean
  let E : (κ → Ω) ≃ (ι → Ω) :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  apply Fintype.sum_equiv E
  intro x
  congr 1
  unfold iid
  exact Fintype.prod_equiv e.symm _ _ (fun i => by simp [E])

private theorem minimax_le_of_test {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε r : ℝ} {n : ℕ} {t : (Fin n → Ω) → ℝ} (ht : test t)
    (h₀ : mean (iid p) t ≤ r)
    (h₁ : ∀ q, alternative p ε q → 1 - r ≤ mean (iid q) t) :
    minimaxRisk p ε n ≤ r := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨u, hu, hau, _⟩
    exact (mean_mem (iid_law hp) hu).1.trans hau
  · exact ⟨t, ht, h₀, h₁⟩

private theorem continuous_mean {S : Type} [Fintype S] (p : S → ℝ) :
    Continuous (mean p) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

private theorem minimax_attained {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    (ε : ℝ) (n : ℕ) :
    ∃ t : (Fin n → Ω) → ℝ, test t ∧ mean (iid p) t ≤ minimaxRisk p ε n ∧
      ∀ q, alternative p ε q → 1 - minimaxRisk p ε n ≤ mean (iid q) t := by
  let X := ((Fin n → Ω) → ℝ) × ℝ
  let box : Set X := {t | test t}.prod (Icc 0 1)
  let nullConstraint : Set X := {x | mean (iid p) x.1 ≤ x.2}
  let altConstraint (q : Ω → ℝ) : Set X := {x | 1 - x.2 ≤ mean (iid q) x.1}
  let K := box ∩ (nullConstraint ∩ ⋂ q, ⋂ _ : alternative p ε q, altConstraint q)
  have hbox : IsCompact box := by
    exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).prod isCompact_Icc
  have hcompact : IsCompact K := hbox.inter_right
    ((isClosed_le ((continuous_mean _).comp continuous_fst) continuous_snd).inter
      (isClosed_iInter fun q => isClosed_iInter fun _ =>
        isClosed_le (continuous_const.sub continuous_snd)
          ((continuous_mean (iid q)).comp continuous_fst)))
  have hK (t : (Fin n → Ω) → ℝ) (r : ℝ) :
      (t, r) ∈ K ↔ (test t ∧ r ∈ Icc 0 1) ∧
        (mean (iid p) t ≤ r ∧ ∀ q, alternative p ε q → 1 - r ≤ mean (iid q) t) := by
    simp only [K, mem_inter_iff, mem_iInter]
    rfl
  have hzero : test (fun _ : Fin n → Ω => (0 : ℝ)) := fun _ => by simp
  have hKzero : ((fun _ => 0), 1) ∈ K := (hK _ _).2
    ⟨⟨hzero, by simp⟩, by simp [mean], by simp [mean]⟩
  obtain ⟨⟨t, r⟩, htr, hmin⟩ :=
    hcompact.exists_isMinOn ⟨_, hKzero⟩ continuous_snd.continuousOn
  obtain ⟨⟨ht, hr⟩, h₀, h₁⟩ := (hK t r).1 htr
  have hle : r ≤ minimaxRisk p ε n := by
    apply le_csInf
    · exact ⟨1, _, hzero, by simp [mean], by simp [mean]⟩
    · rintro a ⟨u, hu, h₂, h₃⟩
      by_cases ha : a ≤ 1
      · have ha₀ := (mean_mem (iid_law hp) hu).1.trans h₂
        exact hmin ((hK u a).2 ⟨⟨hu, ha₀, ha⟩, h₂, h₃⟩)
      · exact hr.2.trans (le_of_not_ge ha)
  have he := le_antisymm hle (minimax_le_of_test hp ht h₀ h₁)
  exact ⟨t, ht, he ▸ h₀, he ▸ h₁⟩

private theorem exact_bound {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε : ℝ} {n : ℕ} (hne : ∃ q, alternative p ε q) :
    leCamBound p ε n ≤ minimaxRisk p ε n ∧
      (minimaxRisk p ε n = leCamBound p ε n ↔
        ∃ t : (Fin n → Ω) → ℝ, test t ∧
          mean (iid p) t = (1 - mixtureDistance p ε n) / 2 ∧
          ∀ q, alternative p ε q →
            (1 + mixtureDistance p ε n) / 2 ≤ mean (iid q) t) := by
  obtain ⟨t, ht, h₀, h₁⟩ := minimax_attained hp ε n
  have hgap : 1 - minimaxRisk p ε n - mean (iid p) t ≤ mixtureDistance p ε n := by
    unfold mixtureDistance
    apply le_csInf
    · obtain ⟨q, hq⟩ := hne
      exact ⟨_, mem_image_of_mem _ (subset_convexHull ℝ _ ⟨q, hq, rfl⟩)⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact gap_le_tv hp ht (fun q hq => sub_le_sub_right (h₁ q hq) _) hv
  have hlower : leCamBound p ε n ≤ minimaxRisk p ε n := by
    unfold leCamBound
    linarith
  refine ⟨hlower, ?_⟩
  constructor
  · intro he
    unfold leCamBound at he
    refine ⟨t, ht, by linarith, fun q hq => ?_⟩
    linarith [h₁ q hq]
  · rintro ⟨u, hu, h₂, h₃⟩
    apply le_antisymm _ hlower
    apply minimax_le_of_test hp hu h₂.le
    intro q hq
    linarith [h₃ q hq]

private theorem upper {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : IsLaw p)
    {ε : ℝ} {n : ℕ} (h : leCamThreshold p ε n) :
    minimaxRisk p ε (9 * n) ≤ 1 / 3 := by
  classical
  by_cases hq : ∃ q, alternative p ε q
  · obtain ⟨t, ht, hgap⟩ := separation_test (convex_convexHull ℝ _) h
      (fun _ hv => centered_sum hp hv)
    have hsep q (hq : alternative p ε q) :
        (1 : ℝ) / 3 ≤ mean (iid q) t - mean (iid p) t := by
      rw [← mean_sub]
      exact hgap _ (subset_convexHull ℝ _ ⟨q, hq, rfl⟩)
    let a := mean (iid p) t
    have ha₀ : 0 ≤ a := (mean_mem (iid_law hp) ht).1
    have ha₁ : a ≤ 2 / 3 := by
      obtain ⟨q, hq⟩ := hq
      linarith [hsep q hq, (mean_mem (iid_law hq.1) ht).2]
    let u : (Fin n → Ω) → ℝ := (1 / 2 : ℝ) • (t + ((5 / 6 : ℝ) - a) • 1)
    have hu : test u := by
      intro x
      change 0 ≤ (1 / 2 : ℝ) * (t x + (5 / 6 - a) * 1) ∧
        (1 / 2 : ℝ) * (t x + (5 / 6 - a) * 1) ≤ 1
      exact ⟨by linarith [(ht x).1], by linarith [(ht x).2]⟩
    have hm q (hq : IsLaw q) : mean (iid q) u = (mean (iid q) t + (5 / 6 - a)) / 2 := by
      simp [u, mean_smul_test, mean_add_test, mean_one (iid_law hq)]
      ring
    have h₀ : mean (iid p) u ≤ 5 / 12 := by rw [hm p hp]; change (a + _) / 2 ≤ _; linarith
    have h₁ q (hq : alternative p ε q) : 1 - 5 / 12 ≤ mean (iid q) u := by
      rw [hm q hq.1]
      linarith [hsep q hq]
    let r : ℝ := majority (5 / 12) (5 / 12) (5 / 12)
    have h₃ : (5 / 12 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨h₄, h₅⟩ := amplify_errors hp h₃ hu h₀ h₁
    have hr : r ∈ Icc (0 : ℝ) 1 := by norm_num [r, majority]
    obtain ⟨h₆, h₇⟩ := amplify_errors hp hr (amplify_test hu) h₄ h₅
    have h₈ : majority r r r ≤ 1 / 3 := by norm_num [r, majority]
    let I := Fin n ⊕ (Fin n ⊕ Fin n)
    let e : (I ⊕ (I ⊕ I)) ≃ Fin (9 * n) := Fintype.equivFinOfCardEq (by
      simp [I, Fintype.card_sum]; omega)
    refine minimax_le_of_test hp (t := fun x => amplify (amplify u) (x ∘ e))
      (fun x => amplify_test (amplify_test hu) _) ?_ ?_
    · rw [reindex_mean]
      exact h₆.trans h₈
    · intro q hq
      rw [reindex_mean]
      linarith [h₇ q hq]
  · exact minimax_le_of_test hp (t := fun _ => 0) (fun _ => by simp)
      (by simp [mean]) (fun q h => (hq ⟨q, h⟩).elim)

end OMA.S_mo_412641

open OMA.S_mo_412641

theorem OMA.solution : type_of% @OMA.S_mo_412641.main := by
  intro Ω _ p hp ε _ _ n
  refine ⟨?_, upper hp, exact_bound hp⟩
  · intro h v hv
    linarith [lecam_lower hp hv]
