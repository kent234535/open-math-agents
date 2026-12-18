import OMAStatements.S_mo_428734
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open OMA.S_mo_428734

namespace OMA.P_mo_428734

/-! ## Section 1: Equivalence Relations and Uniqueness of Germs -/

private theorem sameRightGerm_refl (S : Type) (x : ℝ) (f : ℝ → S) :
    SameRightGerm f f x :=
  ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩

private theorem sameRightGerm_symm (S : Type) (x : ℝ) (f g : ℝ → S)
    (h : SameRightGerm f g x) : SameRightGerm g f x := by
  rcases h with ⟨a, hxa, hfg⟩
  exact ⟨a, hxa, fun t h1 h2 => (hfg t h1 h2).symm⟩

private theorem sameRightGerm_trans (S : Type) (x : ℝ) (f g h : ℝ → S)
    (h1 : SameRightGerm f g x) (h2 : SameRightGerm g h x) : SameRightGerm f h x := by
  rcases h1 with ⟨a₁, hx1, hfg⟩
  rcases h2 with ⟨a₂, hx2, hgh⟩
  exact ⟨min a₁ a₂, lt_min hx1 hx2, fun t hle hlt =>
    (hfg t hle (lt_of_lt_of_le hlt (min_le_left _ _))).trans
      (hgh t hle (lt_of_lt_of_le hlt (min_le_right _ _)))⟩

private theorem sameStrictLeftGerm_refl (S : Type) (x : ℝ) (f : ℝ → S) :
    SameStrictLeftGerm f f x :=
  ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩

private theorem sameStrictLeftGerm_symm (S : Type) (x : ℝ) (f g : ℝ → S)
    (h : SameStrictLeftGerm f g x) : SameStrictLeftGerm g f x := by
  rcases h with ⟨a, hax, hfg⟩
  exact ⟨a, hax, fun t h1 h2 => (hfg t h1 h2).symm⟩

private theorem sameStrictLeftGerm_trans (S : Type) (x : ℝ) (f g h : ℝ → S)
    (h1 : SameStrictLeftGerm f g x) (h2 : SameStrictLeftGerm g h x) :
    SameStrictLeftGerm f h x := by
  rcases h1 with ⟨a₁, hx1, hfg⟩
  rcases h2 with ⟨a₂, hx2, hgh⟩
  exact ⟨max a₁ a₂, max_lt hx1 hx2, fun t hgt hlt =>
    (hfg t (lt_of_le_of_lt (le_max_left _ _) hgt) hlt).trans
      (hgh t (lt_of_le_of_lt (le_max_right _ _) hgt) hlt)⟩

private theorem hasLeftGerm_unique (S : Type) (x : ℝ) (f : ℝ → S) (s₁ s₂ : S)
    (h1 : HasLeftGerm f x s₁) (h2 : HasLeftGerm f x s₂) : s₁ = s₂ := by
  rcases h1 with ⟨a₁, hx1, hf1⟩
  rcases h2 with ⟨a₂, hx2, hf2⟩
  rcases exists_between (max_lt hx1 hx2) with ⟨t, ht1, ht2⟩
  exact (hf1 t (lt_of_le_of_lt (le_max_left _ _) ht1) ht2).symm.trans
    (hf2 t (lt_of_le_of_lt (le_max_right _ _) ht1) ht2)

private theorem hasRightGerm_unique (S : Type) (x : ℝ) (f : ℝ → S) (s₁ s₂ : S)
    (h1 : HasRightGerm f x s₁) (h2 : HasRightGerm f x s₂) : s₁ = s₂ := by
  rcases h1 with ⟨a₁, hx1, hf1⟩
  rcases h2 with ⟨a₂, hx2, hf2⟩
  rcases exists_between (lt_min hx1 hx2) with ⟨t, ht1, ht2⟩
  exact (hf1 t ht1 (lt_of_lt_of_le ht2 (min_le_left _ _))).symm.trans
    (hf2 t ht1 (lt_of_lt_of_le ht2 (min_le_right _ _)))

/-! ## Section 2: Order-Automorphism Invariance and Boolean Closure -/

private theorem strictMono_lt_iff (φ : ℝ → ℝ) (hmono : ∀ x y : ℝ, x < y → φ x < φ y)
    (x y : ℝ) : φ x < φ y ↔ x < y := by
  constructor
  · intro h
    by_contra hnot
    rcases lt_or_eq_of_le (not_lt.mp hnot) with hyx | rfl
    · exact lt_asymm h (hmono y x hyx)
    · exact lt_irrefl _ h
  · exact hmono x y

private theorem hasLeftGerm_comp {S : Type} (f : ℝ → S) (φ : ℝ → ℝ)
    (hmono : ∀ x y : ℝ, x < y → φ x < φ y) (hsurj : Function.Surjective φ)
    (x : ℝ) (s : S) :
    HasLeftGerm f (φ x) s ↔ HasLeftGerm (f ∘ φ) x s := by
  constructor
  · rintro ⟨a, hax, hf⟩
    rcases hsurj a with ⟨b, rfl⟩
    refine ⟨b, (strictMono_lt_iff φ hmono b x).mp hax, fun t hbt htx => ?_⟩
    exact hf (φ t) (hmono b t hbt) (hmono t x htx)
  · rintro ⟨b, hbx, hf⟩
    refine ⟨φ b, hmono b x hbx, fun u hbu hux => ?_⟩
    rcases hsurj u with ⟨t, rfl⟩
    exact hf t ((strictMono_lt_iff φ hmono b t).mp hbu) ((strictMono_lt_iff φ hmono t x).mp hux)

private theorem hasRightGerm_comp {S : Type} (f : ℝ → S) (φ : ℝ → ℝ)
    (hmono : ∀ x y : ℝ, x < y → φ x < φ y) (hsurj : Function.Surjective φ)
    (x : ℝ) (s : S) :
    HasRightGerm f (φ x) s ↔ HasRightGerm (f ∘ φ) x s := by
  constructor
  · rintro ⟨a, hxa, hf⟩
    rcases hsurj a with ⟨b, rfl⟩
    refine ⟨b, (strictMono_lt_iff φ hmono x b).mp hxa, fun t hxt htb => ?_⟩
    exact hf (φ t) (hmono x t hxt) (hmono t b htb)
  · rintro ⟨b, hxb, hf⟩
    refine ⟨φ b, hmono x b hxb, fun u hxu hub => ?_⟩
    rcases hsurj u with ⟨t, rfl⟩
    exact hf t ((strictMono_lt_iff φ hmono x t).mp hxu) ((strictMono_lt_iff φ hmono t b).mp hub)

private theorem isGermRun_reparam (A Q : Type) (delta : Q → A → A → A → Q → Q → Prop)
    (i : ℝ → A) (r : ℝ → Q) (φ : ℝ → ℝ)
    (hmono : ∀ x y : ℝ, x < y → φ x < φ y) (hbij : Function.Bijective φ) :
    IsGermRun delta i r ↔ IsGermRun delta (i ∘ φ) (r ∘ φ) := by
  have hsurj := hbij.2
  constructor
  · intro h x
    rcases h (φ x) with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
    exact ⟨qL, qR, aL, aR,
      (hasLeftGerm_comp r φ hmono hsurj x qL).mp hrL,
      (hasRightGerm_comp r φ hmono hsurj x qR).mp hrR,
      (hasLeftGerm_comp i φ hmono hsurj x aL).mp hiL,
      (hasRightGerm_comp i φ hmono hsurj x aR).mp hiR,
      hdel⟩
  · intro h y
    rcases hsurj y with ⟨x, rfl⟩
    rcases h x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
    exact ⟨qL, qR, aL, aR,
      (hasLeftGerm_comp r φ hmono hsurj x qL).mpr hrL,
      (hasRightGerm_comp r φ hmono hsurj x qR).mpr hrR,
      (hasLeftGerm_comp i φ hmono hsurj x aL).mpr hiL,
      (hasRightGerm_comp i φ hmono hsurj x aR).mpr hiR,
      hdel⟩

private theorem isGermRun_prod (A Q₁ Q₂ : Type)
    (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
    (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop)
    (i : ℝ → A) (r₁ : ℝ → Q₁) (r₂ : ℝ → Q₂) :
    IsGermRun (prodGermDelta d₁ d₂) i (fun t => (r₁ t, r₂ t)) ↔
      IsGermRun d₁ i r₁ ∧ IsGermRun d₂ i r₂ := by
  constructor
  · intro h
    constructor
    · intro x
      rcases h x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
      rcases hrL with ⟨a, hax, hfa⟩
      rcases hrR with ⟨b, hxb, hfb⟩
      exact ⟨qL.1, qR.1, aL, aR,
        ⟨a, hax, fun t h1 h2 => congrArg Prod.fst (hfa t h1 h2)⟩,
        ⟨b, hxb, fun t h1 h2 => congrArg Prod.fst (hfb t h1 h2)⟩,
        hiL, hiR, hdel.1⟩
    · intro x
      rcases h x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
      rcases hrL with ⟨a, hax, hfa⟩
      rcases hrR with ⟨b, hxb, hfb⟩
      exact ⟨qL.2, qR.2, aL, aR,
        ⟨a, hax, fun t h1 h2 => congrArg Prod.snd (hfa t h1 h2)⟩,
        ⟨b, hxb, fun t h1 h2 => congrArg Prod.snd (hfb t h1 h2)⟩,
        hiL, hiR, hdel.2⟩
  · rintro ⟨h1, h2⟩ x
    rcases h1 x with ⟨qL₁, qR₁, aL₁, aR₁, hrL₁, hrR₁, hiL₁, hiR₁, hdel₁⟩
    rcases h2 x with ⟨qL₂, qR₂, aL₂, aR₂, hrL₂, hrR₂, hiL₂, hiR₂, hdel₂⟩
    have haL : aL₁ = aL₂ := hasLeftGerm_unique A x i aL₁ aL₂ hiL₁ hiL₂
    have haR : aR₁ = aR₂ := hasRightGerm_unique A x i aR₁ aR₂ hiR₁ hiR₂
    subst haL; subst haR
    rcases hrL₁ with ⟨u₁, hu₁, hf₁⟩
    rcases hrL₂ with ⟨u₂, hu₂, hf₂⟩
    rcases hrR₁ with ⟨v₁, hv₁, hg₁⟩
    rcases hrR₂ with ⟨v₂, hv₂, hg₂⟩
    refine ⟨(qL₁, qL₂), (qR₁, qR₂), aL₁, aR₁, ?_, ?_, hiL₁, hiR₁, ⟨hdel₁, hdel₂⟩⟩
    · exact ⟨max u₁ u₂, max_lt hu₁ hu₂, fun t hgt hlt =>
        Prod.ext (hf₁ t (lt_of_le_of_lt (le_max_left _ _) hgt) hlt)
          (hf₂ t (lt_of_le_of_lt (le_max_right _ _) hgt) hlt)⟩
    · exact ⟨min v₁ v₂, lt_min hv₁ hv₂, fun t hgt hlt =>
        Prod.ext (hg₁ t hgt (lt_of_lt_of_le hlt (min_le_left _ _)))
          (hg₂ t hgt (lt_of_lt_of_le hlt (min_le_right _ _)))⟩

private theorem isGermRun_sum_inl (A Q₁ Q₂ : Type)
    (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
    (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop)
    (i : ℝ → A) (r₁ : ℝ → Q₁) (h : IsGermRun d₁ i r₁) :
    IsGermRun (sumGermDelta d₁ d₂) i (Sum.inl ∘ r₁) := by
  intro x
  rcases h x with ⟨qL, qR, aL, aR, ⟨a, hax, hfa⟩, ⟨b, hxb, hfb⟩, hiL, hiR, hdel⟩
  exact ⟨Sum.inl qL, Sum.inl qR, aL, aR,
    ⟨a, hax, fun t h1 h2 => congrArg Sum.inl (hfa t h1 h2)⟩,
    ⟨b, hxb, fun t h1 h2 => congrArg Sum.inl (hfb t h1 h2)⟩,
    hiL, hiR, hdel⟩

private theorem isGermRun_sum_inr (A Q₁ Q₂ : Type)
    (d₁ : Q₁ → A → A → A → Q₁ → Q₁ → Prop)
    (d₂ : Q₂ → A → A → A → Q₂ → Q₂ → Prop)
    (i : ℝ → A) (r₂ : ℝ → Q₂) (h : IsGermRun d₂ i r₂) :
    IsGermRun (sumGermDelta d₁ d₂) i (Sum.inr ∘ r₂) := by
  intro x
  rcases h x with ⟨qL, qR, aL, aR, ⟨a, hax, hfa⟩, ⟨b, hxb, hfb⟩, hiL, hiR, hdel⟩
  exact ⟨Sum.inr qL, Sum.inr qR, aL, aR,
    ⟨a, hax, fun t h1 h2 => congrArg Sum.inr (hfa t h1 h2)⟩,
    ⟨b, hxb, fun t h1 h2 => congrArg Sum.inr (hfb t h1 h2)⟩,
    hiL, hiR, hdel⟩

/-! ## Section 3: Dedekind Completeness and Interval Constancy on `ℝ` -/

private theorem interval_const_of_germ_const (Q : Type) (r : ℝ → Q) (a b : ℝ)
    (hab : a ≤ b)
    (hloc : ∀ x : ℝ, a ≤ x → x ≤ b → HasLeftGerm r x (r x) ∧ HasRightGerm r x (r x)) :
    ∀ x : ℝ, a ≤ x → x ≤ b → r x = r a := by
  let S : Set ℝ := {y : ℝ | a ≤ y ∧ y ≤ b ∧ ∀ t : ℝ, a ≤ t → t ≤ y → r t = r a}
  have haS : a ∈ S := ⟨le_refl a, hab, fun t h1 h2 => by rw [le_antisymm h2 h1]⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  have hbdd : BddAbove S := ⟨b, fun y hy => hy.2.1⟩
  rcases Real.exists_isLUB hne hbdd with ⟨c, hc⟩
  have hac : a ≤ c := hc.1 haS
  have hcb : c ≤ b := hc.2 (fun y hy => hy.2.1)
  have hcS : c ∈ S := by
    rcases eq_or_lt_of_le hac with rfl | hlt
    · exact haS
    · rcases (hloc c hac hcb).1 with ⟨u, huc, hru⟩
      have hmax : max a u < c := max_lt hlt huc
      have hnotub : ¬ (max a u ∈ upperBounds S) := fun hub =>
        not_le_of_gt hmax (hc.2 hub)
      have hex : ∃ y ∈ S, max a u < y := by
        by_contra hall
        apply hnotub
        intro y hy
        by_contra hlt'
        exact hall ⟨y, hy, not_le.mp hlt'⟩
      rcases hex with ⟨y, hyS, hmy⟩
      have hrc : r c = r a := by
        rcases eq_or_lt_of_le (hc.1 hyS) with rfl | hyc
        · exact hyS.2.2 y hyS.1 (le_refl y)
        · have hrya : r y = r a := hyS.2.2 y hyS.1 (le_refl y)
          have hryc : r y = r c := hru y (lt_of_le_of_lt (le_max_right a u) hmy) hyc
          exact hryc.symm.trans hrya
      refine ⟨hac, hcb, fun t hat htc => ?_⟩
      rcases eq_or_lt_of_le htc with rfl | htc_lt
      · exact hrc
      · have hnotub' : ¬ (t ∈ upperBounds S) := fun hub =>
          not_le_of_gt htc_lt (hc.2 hub)
        have hex' : ∃ y' ∈ S, t < y' := by
          by_contra hall
          apply hnotub'
          intro y' hy'
          by_contra hlt'
          exact hall ⟨y', hy', not_le.mp hlt'⟩
        rcases hex' with ⟨y', hy'S, hty'⟩
        exact hy'S.2.2 t hat (le_of_lt hty')
  have hceq : c = b := by
    by_contra hne_cb
    have hlt_cb : c < b := lt_of_le_of_ne hcb hne_cb
    rcases (hloc c hac hcb).2 with ⟨v, hcv, hrv⟩
    rcases exists_between (lt_min hlt_cb hcv) with ⟨d, hcd, hdm⟩
    have hdb : d ≤ b := le_of_lt (lt_of_lt_of_le hdm (min_le_left _ _))
    have hdv : d < v := lt_of_lt_of_le hdm (min_le_right _ _)
    have hdS : d ∈ S := by
      refine ⟨le_trans hac (le_of_lt hcd), hdb, fun t hat htd => ?_⟩
      by_cases htc : t ≤ c
      · exact hcS.2.2 t hat htc
      · have hct : c < t := not_le.mp htc
        have htv : t < v := lt_of_le_of_lt htd hdv
        exact (hrv t hct htv).trans (hcS.2.2 c hac (le_refl c))
    exact not_le_of_gt hcd (hc.1 hdS)
  subst hceq
  exact hcS.2.2

private theorem const_of_germ_const_lt {Q : Type} (r : ℝ → Q) (b : ℝ) (q₀ : Q)
    (hloc : ∀ x : ℝ, x < b → HasLeftGerm r x (r x) ∧ HasRightGerm r x (r x))
    (hinit : ∃ M : ℝ, ∀ t : ℝ, t < M → r t = q₀) :
    ∀ t : ℝ, t < b → r t = q₀ := by
  rcases hinit with ⟨M, hM⟩
  intro t htb
  let a := min (M - 1) t
  have haM : a < M := lt_of_le_of_lt (min_le_left _ _) (sub_one_lt M)
  have hat : a ≤ t := min_le_right _ _
  have hconst := interval_const_of_germ_const Q r a t hat
    (fun x _ hxt => hloc x (lt_of_le_of_lt hxt htb)) t hat (le_refl t)
  exact hconst.trans (hM a haM)

private theorem const_of_germ_const_all {Q : Type} (r : ℝ → Q) (q₀ : Q)
    (hloc : ∀ x : ℝ, HasLeftGerm r x (r x) ∧ HasRightGerm r x (r x))
    (hinit : ∃ M : ℝ, ∀ t : ℝ, t < M → r t = q₀) :
    ∀ t : ℝ, r t = q₀ := by
  intro t
  exact const_of_germ_const_lt r (t + 1) q₀ (fun x _ => hloc x) hinit t (lt_add_one t)

/-! ## Section 4: Exact Equivalence with Classical DFAs on Real-Time Step Signals -/

private theorem strictlyInc_head_lt {t₀ : ℝ} {ts : List ℝ} (h : StrictlyInc (t₀ :: ts)) :
    ∀ t' ∈ ts, t₀ < t' := by
  induction ts generalizing t₀ with
  | nil => intro _ hm; simp at hm
  | cons t₁ ts' ih =>
    intro t' hm
    rcases h with ⟨h01, hinc⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h01
    · exact lt_trans h01 (ih hinc t' hm')

private theorem strictlyInc_tail {t₀ : ℝ} {ts : List ℝ} (h : StrictlyInc (t₀ :: ts)) :
    StrictlyInc ts := by
  cases ts with
  | nil => trivial
  | cons _ _ => exact h.2

private theorem piecewiseStep_lt_all {α : Type} (init : α) (w : List α) (ts : List ℝ)
    (t : ℝ) (hlt : ∀ t₀ ∈ ts, t < t₀) :
    piecewiseStep init w ts t = init := by
  cases w with
  | nil => rfl
  | cons a ws =>
    cases ts with
    | nil => rfl
    | cons t₀ ts' =>
      have ht0 : t < t₀ := hlt t₀ (by simp)
      simp [piecewiseStep, ht0]

private theorem dfaStepRun_ge_all {A Q : Type} (step : Q → A → Q) (q₀ : Q)
    (w : List A) (ts : List ℝ) (hlen : ts.length = w.length)
    (t : ℝ) (hge : ∀ t₀ ∈ ts, t₀ ≤ t) :
    dfaStepRun step q₀ w ts t = dfaRun step q₀ w := by
  induction w generalizing q₀ ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a ws ih =>
    cases ts with
    | nil => simp at hlen
    | cons t₀ ts' =>
      have hlen' : ts'.length = ws.length := by simp at hlen; omega
      have ht0 : ¬ (t < t₀) := not_lt.mpr (hge t₀ (by simp))
      unfold dfaStepRun
      simp only [dfaTrace, piecewiseStep, ht0, ↓reduceIte, dfaRun]
      exact ih (step q₀ a) ts' hlen' (fun t' hm => hge t' (by simp [hm]))

private theorem hasLeftGerm_of_eq_on_Ioo {S : Type} {f g : ℝ → S} {u x : ℝ} {s : S}
    (hux : u < x) (heq : ∀ t : ℝ, u < t → t < x → f t = g t)
    (hg : HasLeftGerm g x s) : HasLeftGerm f x s := by
  rcases hg with ⟨a, hax, hga⟩
  refine ⟨max u a, max_lt hux hax, fun t hgt hlt => ?_⟩
  rw [heq t (lt_of_le_of_lt (le_max_left _ _) hgt) hlt]
  exact hga t (lt_of_le_of_lt (le_max_right _ _) hgt) hlt

private theorem hasRightGerm_of_eq_on_Ioi {S : Type} {f g : ℝ → S} {u x : ℝ} {s : S}
    (hux : u ≤ x) (heq : ∀ t : ℝ, u < t → f t = g t)
    (hg : HasRightGerm g x s) : HasRightGerm f x s := by
  rcases hg with ⟨b, hxb, hgb⟩
  refine ⟨b, hxb, fun t hgt hlt => ?_⟩
  rw [heq t (lt_of_le_of_lt hux hgt)]
  exact hgb t hgt hlt

private theorem dfaStepRun_valid {A Q : Type} (step : Q → A → Q) (q₀ : Q) (base : A)
    (w : List A) (ts : List ℝ) (hlen : ts.length = w.length)
    (hinc : StrictlyInc ts) (hsf : StutterFree base w) :
    IsGermRun (dfaGermDelta step) (piecewiseStep base w ts) (dfaStepRun step q₀ w ts) := by
  induction w generalizing q₀ base ts with
  | nil =>
    cases ts with
    | nil =>
      intro x
      refine ⟨q₀, q₀, base, base, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩
      · exact ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩
      · exact ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩
      · exact ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons a ws ih =>
    cases ts with
    | nil => simp at hlen
    | cons t₀ ts' =>
      have hlen' : ts'.length = ws.length := by simp at hlen; omega
      have hinc' : StrictlyInc ts' := strictlyInc_tail hinc
      have hgt0 : ∀ t' ∈ ts', t₀ < t' := strictlyInc_head_lt hinc
      rcases hsf with ⟨hne_ba, hsf'⟩
      have hih := ih (step q₀ a) a ts' hlen' hinc' hsf'
      have hi_lt : ∀ t : ℝ, t < t₀ → piecewiseStep base (a :: ws) (t₀ :: ts') t = base := by
        intro t ht; simp [piecewiseStep, ht]
      have hr_lt : ∀ t : ℝ, t < t₀ → dfaStepRun step q₀ (a :: ws) (t₀ :: ts') t = q₀ := by
        intro t ht; simp [dfaStepRun, dfaTrace, piecewiseStep, ht]
      have hi_ge : ∀ t : ℝ, t₀ ≤ t →
          piecewiseStep base (a :: ws) (t₀ :: ts') t = piecewiseStep a ws ts' t := by
        intro t ht; simp [piecewiseStep, not_lt.mpr ht]
      have hr_ge : ∀ t : ℝ, t₀ ≤ t →
          dfaStepRun step q₀ (a :: ws) (t₀ :: ts') t =
            dfaStepRun step (step q₀ a) ws ts' t := by
        intro t ht; simp [dfaStepRun, dfaTrace, piecewiseStep, not_lt.mpr ht]
      intro x
      rcases lt_trichotomy x t₀ with hlt | rfl | hgt
      · refine ⟨q₀, q₀, base, base, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨x - 1, sub_one_lt x, fun t _ htx => hr_lt t (lt_trans htx hlt)⟩
        · exact ⟨t₀, hlt, fun t _ htt0 => hr_lt t htt0⟩
        · exact ⟨x - 1, sub_one_lt x, fun t _ htx => hi_lt t (lt_trans htx hlt)⟩
        · exact ⟨t₀, hlt, fun t _ htt0 => hi_lt t htt0⟩
        · rw [hi_lt x hlt, hr_lt x hlt]
          exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · have hhi_b : ∃ b : ℝ, x < b ∧ ∀ t' ∈ ts', b ≤ t' := by
          cases ts' with
          | nil => exact ⟨x + 1, lt_add_one x, fun _ hm => by simp at hm⟩
          | cons t₁ ts'' =>
            refine ⟨t₁, hgt0 t₁ (by simp), fun t' hm => ?_⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact le_refl t'
            · exact le_of_lt (strictlyInc_head_lt hinc' t' hm')
        rcases hhi_b with ⟨b, ht0b, hb_le⟩
        have hi_t0 : piecewiseStep base (a :: ws) (x :: ts') x = a := by
          rw [hi_ge x (le_refl x)]
          exact piecewiseStep_lt_all a ws ts' x hgt0
        have hr_t0 : dfaStepRun step q₀ (a :: ws) (x :: ts') x = step q₀ a := by
          rw [hr_ge x (le_refl x)]
          exact piecewiseStep_lt_all (step q₀ a) (dfaTrace step (step q₀ a) ws) ts' x hgt0
        refine ⟨q₀, step q₀ a, base, a, ?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨x - 1, sub_one_lt x, fun t _ htt0 => hr_lt t htt0⟩
        · refine ⟨b, ht0b, fun t ht0t htb => ?_⟩
          rw [hr_ge t (le_of_lt ht0t)]
          exact piecewiseStep_lt_all (step q₀ a) (dfaTrace step (step q₀ a) ws) ts' t
            (fun t' hm => lt_of_lt_of_le htb (hb_le t' hm))
        · exact ⟨x - 1, sub_one_lt x, fun t _ htt0 => hi_lt t htt0⟩
        · refine ⟨b, ht0b, fun t ht0t htb => ?_⟩
          rw [hi_ge t (le_of_lt ht0t)]
          exact piecewiseStep_lt_all a ws ts' t
            (fun t' hm => lt_of_lt_of_le htb (hb_le t' hm))
        · rw [hi_t0, hr_t0]
          exact Or.inr ⟨rfl, hne_ba, rfl, rfl⟩
      · rcases hih x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
        refine ⟨qL, qR, aL, aR,
          hasLeftGerm_of_eq_on_Ioo hgt (fun t ht0t _ => hr_ge t (le_of_lt ht0t)) hrL,
          hasRightGerm_of_eq_on_Ioi (le_of_lt hgt) (fun t ht0t => hr_ge t (le_of_lt ht0t)) hrR,
          hasLeftGerm_of_eq_on_Ioo hgt (fun t ht0t _ => hi_ge t (le_of_lt ht0t)) hiL,
          hasRightGerm_of_eq_on_Ioi (le_of_lt hgt) (fun t ht0t => hi_ge t (le_of_lt ht0t)) hiR,
          ?_⟩
        rw [hi_ge x (le_of_lt hgt), hr_ge x (le_of_lt hgt)]
        exact hdel

private theorem dfaStepRun_unique {A Q : Type} (step : Q → A → Q) (q₀ : Q) (base : A)
    (w : List A) (ts : List ℝ) (hlen : ts.length = w.length)
    (hinc : StrictlyInc ts) (hsf : StutterFree base w)
    (r' : ℝ → Q) (hrun : IsGermRun (dfaGermDelta step) (piecewiseStep base w ts) r')
    (hinit : ∃ M : ℝ, ∀ t : ℝ, t < M → r' t = q₀) :
    ∀ t : ℝ, r' t = dfaStepRun step q₀ w ts t := by
  induction w generalizing q₀ base ts r' with
  | nil =>
    cases ts with
    | nil =>
      have hloc : ∀ x : ℝ, HasLeftGerm r' x (r' x) ∧ HasRightGerm r' x (r' x) := by
        intro x
        rcases hrun x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
        have haL : aL = base := hasLeftGerm_unique A x (fun _ => base) aL base hiL
          ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩
        have haR : aR = base := hasRightGerm_unique A x (fun _ => base) aR base hiR
          ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩
        subst haL; subst haR
        rcases hdel with ⟨_, _, hqL, hqR⟩ | ⟨_, hne, _, _⟩
        · exact ⟨hqL ▸ hrL, hqR.symm ▸ hrR⟩
        · exact False.elim (hne rfl)
      exact const_of_germ_const_all r' q₀ hloc hinit
    | cons _ _ => simp at hlen
  | cons a ws ih =>
    cases ts with
    | nil => simp at hlen
    | cons t₀ ts' =>
      have hlen' : ts'.length = ws.length := by simp at hlen; omega
      have hinc' : StrictlyInc ts' := strictlyInc_tail hinc
      have hgt0 : ∀ t' ∈ ts', t₀ < t' := strictlyInc_head_lt hinc
      rcases hsf with ⟨hne_ba, hsf'⟩
      have hi_lt : ∀ t : ℝ, t < t₀ → piecewiseStep base (a :: ws) (t₀ :: ts') t = base := by
        intro t ht; simp [piecewiseStep, ht]
      have hi_ge : ∀ t : ℝ, t₀ ≤ t →
          piecewiseStep base (a :: ws) (t₀ :: ts') t = piecewiseStep a ws ts' t := by
        intro t ht; simp [piecewiseStep, not_lt.mpr ht]
      have hr_lt_const : ∀ t : ℝ, t < t₀ → r' t = q₀ := by
        apply const_of_germ_const_lt r' t₀ q₀ _ hinit
        intro x hx
        rcases hrun x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
        have haL : aL = base := hasLeftGerm_unique A x _ aL base hiL
          ⟨x - 1, sub_one_lt x, fun t _ htx => hi_lt t (lt_trans htx hx)⟩
        have haR : aR = base := hasRightGerm_unique A x _ aR base hiR
          ⟨t₀, hx, fun t _ htt0 => hi_lt t htt0⟩
        subst haL; subst haR
        rcases hdel with ⟨_, _, hqL, hqR⟩ | ⟨_, hne, _, _⟩
        · exact ⟨hqL ▸ hrL, hqR.symm ▸ hrR⟩
        · exact False.elim (hne rfl)
      have hhi_b : ∃ b : ℝ, t₀ < b ∧ ∀ t' ∈ ts', b ≤ t' := by
        cases ts' with
        | nil => exact ⟨t₀ + 1, lt_add_one t₀, fun _ hm => by simp at hm⟩
        | cons t₁ ts'' =>
          refine ⟨t₁, hgt0 t₁ (by simp), fun t' hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact le_refl t'
          · exact le_of_lt (strictlyInc_head_lt hinc' t' hm')
      rcases hhi_b with ⟨b, ht0b, hb_le⟩
      have hi_t0 : piecewiseStep base (a :: ws) (t₀ :: ts') t₀ = a := by
        rw [hi_ge t₀ (le_refl t₀)]
        exact piecewiseStep_lt_all a ws ts' t₀ hgt0
      have hi_on_t0b : ∀ t : ℝ, t₀ < t → t < b →
          piecewiseStep base (a :: ws) (t₀ :: ts') t = a := by
        intro t ht0t htb
        rw [hi_ge t (le_of_lt ht0t)]
        exact piecewiseStep_lt_all a ws ts' t
          (fun t' hm => lt_of_lt_of_le htb (hb_le t' hm))
      have ht0_jump : r' t₀ = step q₀ a ∧ HasRightGerm r' t₀ (step q₀ a) := by
        rcases hrun t₀ with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
        have hqL : qL = q₀ := hasLeftGerm_unique Q t₀ r' qL q₀ hrL
          ⟨t₀ - 1, sub_one_lt t₀, fun t _ htt0 => hr_lt_const t htt0⟩
        have haL : aL = base := hasLeftGerm_unique A t₀ _ aL base hiL
          ⟨t₀ - 1, sub_one_lt t₀, fun t _ htt0 => hi_lt t htt0⟩
        have haR : aR = a := hasRightGerm_unique A t₀ _ aR a hiR
          ⟨b, ht0b, fun t ht0t htb => hi_on_t0b t ht0t htb⟩
        subst hqL; subst haL; subst haR
        rw [hi_t0] at hdel
        rcases hdel with ⟨hba, _, _, _⟩ | ⟨_, _, hq, hqR⟩
        · exact False.elim (hne_ba hba)
        · rw [hq] at hqR
          rw [hqR] at hrR
          exact ⟨hq, hrR⟩
      rcases ht0_jump with ⟨hrt0, ⟨c, ht0c, hrc⟩⟩
      let r'' : ℝ → Q := fun t => open Classical in if t < t₀ then step q₀ a else r' t
      have hr''_lt : ∀ t : ℝ, t < t₀ → r'' t = step q₀ a := by
        intro t ht; simp [r'', ht]
      have hr''_ge : ∀ t : ℝ, t₀ ≤ t → r'' t = r' t := by
        intro t ht; simp [r'', not_lt.mpr ht]
      have hr''_init : ∃ M : ℝ, ∀ t : ℝ, t < M → r'' t = step q₀ a := by
        refine ⟨c, fun t htc => ?_⟩
        rcases lt_trichotomy t t₀ with hlt | rfl | hgt
        · exact hr''_lt t hlt
        · rw [hr''_ge t (le_refl t)]; exact hrt0
        · rw [hr''_ge t (le_of_lt hgt)]; exact hrc t hgt htc
      have hr''_run : IsGermRun (dfaGermDelta step) (piecewiseStep a ws ts') r'' := by
        intro x
        rcases lt_trichotomy x t₀ with hlt | rfl | hgt
        · have hia : ∀ t : ℝ, t < b → piecewiseStep a ws ts' t = a := fun t htb =>
            piecewiseStep_lt_all a ws ts' t (fun t' hm => lt_of_lt_of_le htb (hb_le t' hm))
          refine ⟨step q₀ a, step q₀ a, a, a, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨x - 1, sub_one_lt x, fun t _ htx => hr''_lt t (lt_trans htx hlt)⟩
          · exact ⟨t₀, hlt, fun t _ htt0 => hr''_lt t htt0⟩
          · exact ⟨x - 1, sub_one_lt x, fun t _ htx => hia t (lt_trans (lt_trans htx hlt) ht0b)⟩
          · exact ⟨b, lt_trans hlt ht0b, fun t _ htb => hia t htb⟩
          · rw [hia x (lt_trans hlt ht0b), hr''_lt x hlt]
            exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · have hia : ∀ t : ℝ, t < b → piecewiseStep a ws ts' t = a := fun t htb =>
            piecewiseStep_lt_all a ws ts' t (fun t' hm => lt_of_lt_of_le htb (hb_le t' hm))
          refine ⟨step q₀ a, step q₀ a, a, a, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨x - 1, sub_one_lt x, fun t _ htt0 => hr''_lt t htt0⟩
          · exact ⟨c, ht0c, fun t ht0t htc => by rw [hr''_ge t (le_of_lt ht0t)]; exact hrc t ht0t htc⟩
          · exact ⟨x - 1, sub_one_lt x, fun t _ htt0 => hia t (lt_trans htt0 ht0b)⟩
          · exact ⟨b, ht0b, fun t _ htb => hia t htb⟩
          · rw [hia x ht0b, hr''_ge x (le_refl x), hrt0]
            exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · rcases hrun x with ⟨qL, qR, aL, aR, hrL, hrR, hiL, hiR, hdel⟩
          refine ⟨qL, qR, aL, aR,
            hasLeftGerm_of_eq_on_Ioo hgt (fun t ht0t _ => hr''_ge t (le_of_lt ht0t)) hrL,
            hasRightGerm_of_eq_on_Ioi (le_of_lt hgt) (fun t ht0t => hr''_ge t (le_of_lt ht0t)) hrR,
            hasLeftGerm_of_eq_on_Ioo hgt (fun t ht0t _ => (hi_ge t (le_of_lt ht0t)).symm) hiL,
            hasRightGerm_of_eq_on_Ioi (le_of_lt hgt) (fun t ht0t => (hi_ge t (le_of_lt ht0t)).symm) hiR,
            ?_⟩
          rw [← hi_ge x (le_of_lt hgt), hr''_ge x (le_of_lt hgt)]
          exact hdel
      have heq'' := ih (step q₀ a) a ts' hlen' hinc' hsf' r'' hr''_run hr''_init
      intro t
      by_cases ht : t < t₀
      · rw [hr_lt_const t ht]
        simp [dfaStepRun, dfaTrace, piecewiseStep, ht]
      · have hge : t₀ ≤ t := not_lt.mp ht
        rw [← hr''_ge t hge, heq'' t]
        simp [dfaStepRun, dfaTrace, piecewiseStep, ht]

/-! ## Section 5: Failure of Germ Determinism over `ℚ` (Splitting at `√2 ∉ ℚ`) -/

private theorem rat_sq_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hsq : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
    rw [hnum]
    calc q * (q.den : ℚ) * (q * (q.den : ℚ))
        = (q * q) * ((q.den : ℚ) * (q.den : ℚ)) := by ring
      _ = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by rw [h]
  have hint : q.num * q.num = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by
    exact_mod_cast hsq
  have hnat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = ((2 * (q.den * q.den) : ℕ) : ℤ) := by
      rw [Int.natAbs_mul_self, hint, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact_mod_cast h1
  have h2num : 2 ∣ q.num.natAbs := by
    by_contra hodd
    have hmod : q.num.natAbs % 2 = 1 := by omega
    have hprod : (q.num.natAbs * q.num.natAbs) % 2 = 1 := by
      rw [Nat.mul_mod, hmod]
    have hprod0 : (2 * (q.den * q.den)) % 2 = 0 := by omega
    rw [hnat] at hprod
    omega
  rcases h2num with ⟨k, hk⟩
  have hden2 : q.den * q.den = 2 * (k * k) := by
    rw [hk] at hnat
    linarith
  have h2den : 2 ∣ q.den := by
    by_contra hodd
    have hmod : q.den % 2 = 1 := by omega
    have hprod : (q.den * q.den) % 2 = 1 := by
      rw [Nat.mul_mod, hmod]
    have hprod0 : (2 * (k * k)) % 2 = 0 := by omega
    rw [hden2] at hprod
    omega
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2dvd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd (by rw [hk]; exact Nat.dvd_mul_right 2 k) h2den
  rw [hcop.gcd_eq_one] at h2dvd
  omega

private theorem rat_split_counterexample :
    ∃ r₁ r₂ : ℚ → Bool,
      IsGermRun (stationaryDelta (A := Unit) (Q := Bool)) (fun _ => ()) r₁ ∧
      IsGermRun (stationaryDelta (A := Unit) (Q := Bool)) (fun _ => ()) r₂ ∧
      (∀ q : ℚ, q ≤ 0 → r₁ q = false ∧ r₂ q = false) ∧
      r₁ 2 ≠ r₂ 2 := by
  let r₁ : ℚ → Bool := fun _ => false
  let r₂ : ℚ → Bool := fun q => decide (0 < q ∧ 2 < q * q)
  refine ⟨r₁, r₂, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨false, false, (), (),
      ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩,
      ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩,
      ⟨x - 1, sub_one_lt x, fun _ _ _ => rfl⟩,
      ⟨x + 1, lt_add_one x, fun _ _ _ => rfl⟩,
      ⟨rfl, rfl⟩⟩
  · intro q
    have hloc : ∃ a b : ℚ, a < q ∧ q < b ∧ ∀ t : ℚ, a < t → t < b → r₂ t = r₂ q := by
      rcases lt_trichotomy q 0 with hneg | rfl | hpos
      · refine ⟨q - 1, 0, sub_one_lt q, hneg, fun t _ ht0 => ?_⟩
        have hq : r₂ q = false := by
          simp [r₂, not_lt.mpr (le_of_lt hneg)]
        have ht : r₂ t = false := by
          simp [r₂, not_lt.mpr (le_of_lt ht0)]
        rw [hq, ht]
      · refine ⟨-1, 1, by norm_num, by norm_num, fun t _ ht1 => ?_⟩
        have h0 : r₂ 0 = false := by simp [r₂]
        have ht : r₂ t = false := by
          simp only [r₂, decide_eq_false_iff_not, not_and]
          intro htpos
          have hsq : t * t < 1 := by
            have h1 : t * t < 1 * 1 := mul_lt_mul'' ht1 ht1 (le_of_lt htpos) (le_of_lt htpos)
            simpa using h1
          exact not_lt.mpr (le_trans (le_of_lt hsq) (by norm_num))
        rw [h0, ht]
      · rcases lt_or_gt_of_ne (rat_sq_ne_two q) with hlt2 | hgt2
        · let δ : ℚ := min 1 ((2 - q * q) / (2 * q + 1))
          have hden_pos : (0 : ℚ) < 2 * q + 1 := by linarith
          have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt2) hden_pos)
          have hδ_le1 : δ ≤ 1 := min_le_left _ _
          have hδ_le2 : δ ≤ (2 - q * q) / (2 * q + 1) := min_le_right _ _
          refine ⟨q - δ, q + δ, sub_lt_self q hδ_pos, lt_add_of_pos_right q hδ_pos, fun t _ htb => ?_⟩
          have hq : r₂ q = false := by
            simp only [r₂, decide_eq_false_iff_not, not_and]
            intro _; exact not_lt.mpr (le_of_lt hlt2)
          have ht : r₂ t = false := by
            simp only [r₂, decide_eq_false_iff_not, not_and]
            intro htpos
            have hmul : (2 * q + 1) * δ ≤ 2 - q * q := by
              have h := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt hden_pos)
              rwa [mul_div_cancel₀ _ (ne_of_gt hden_pos)] at h
            have hsq_le : (q + δ) * (q + δ) ≤ 2 := by
              have hdd : δ * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hδ_le1 (le_of_lt hδ_pos)
              linarith
            have htt : t * t < (q + δ) * (q + δ) :=
              mul_lt_mul'' htb htb (le_of_lt htpos) (le_of_lt htpos)
            exact not_lt.mpr (le_trans (le_of_lt htt) hsq_le)
          rw [hq, ht]
        · let δ : ℚ := min (q / 2) ((q * q - 2) / (2 * q))
          have h2q_pos : (0 : ℚ) < 2 * q := by linarith
          have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (sub_pos.mpr hgt2) h2q_pos)
          have hδ_le1 : δ ≤ q / 2 := min_le_left _ _
          have hδ_le2 : δ ≤ (q * q - 2) / (2 * q) := min_le_right _ _
          refine ⟨q - δ, q + δ, sub_lt_self q hδ_pos, lt_add_of_pos_right q hδ_pos, fun t hta _ => ?_⟩
          have hq : r₂ q = true := by simp [r₂, hpos, hgt2]
          have ht : r₂ t = true := by
            simp only [r₂, decide_eq_true_eq]
            have hqd_pos : 0 < q - δ := by linarith
            have ht_pos : 0 < t := lt_trans hqd_pos hta
            have hmul : (2 * q) * δ ≤ q * q - 2 := by
              have h := mul_le_mul_of_nonneg_left hδ_le2 (le_of_lt h2q_pos)
              rwa [mul_div_cancel₀ _ (ne_of_gt h2q_pos)] at h
            have hsq_ge : 2 ≤ (q - δ) * (q - δ) := by
              have hdd : 0 ≤ δ * δ := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hδ_pos)
              linarith
            have htt : (q - δ) * (q - δ) < t * t :=
              mul_lt_mul'' hta hta (le_of_lt hqd_pos) (le_of_lt hqd_pos)
            exact ⟨ht_pos, lt_of_le_of_lt hsq_ge htt⟩
          rw [hq, ht]
    rcases hloc with ⟨a, b, haq, hqb, heq⟩
    exact ⟨r₂ q, r₂ q, (), (),
      ⟨a, haq, fun t h1 h2 => heq t h1 (lt_trans h2 hqb)⟩,
      ⟨b, hqb, fun t h1 h2 => heq t (lt_trans haq h1) h2⟩,
      ⟨q - 1, sub_one_lt q, fun _ _ _ => rfl⟩,
      ⟨q + 1, lt_add_one q, fun _ _ _ => rfl⟩,
      ⟨rfl, rfl⟩⟩
  · intro q hq
    refine ⟨rfl, ?_⟩
    simp [r₂, not_lt.mpr hq]
  · simp [r₁, r₂]

end OMA.P_mo_428734

theorem OMA.solution : type_of% @OMA.S_mo_428734.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S x
    exact ⟨OMA.P_mo_428734.sameRightGerm_refl S x,
      OMA.P_mo_428734.sameRightGerm_symm S x,
      OMA.P_mo_428734.sameRightGerm_trans S x,
      OMA.P_mo_428734.sameStrictLeftGerm_refl S x,
      OMA.P_mo_428734.sameStrictLeftGerm_symm S x,
      OMA.P_mo_428734.sameStrictLeftGerm_trans S x,
      OMA.P_mo_428734.hasLeftGerm_unique S x,
      OMA.P_mo_428734.hasRightGerm_unique S x⟩
  · intro A Q delta i r φ hmono hbij
    exact OMA.P_mo_428734.isGermRun_reparam A Q delta i r φ hmono hbij
  · intro A Q₁ Q₂ d₁ d₂ i r₁ r₂
    exact ⟨OMA.P_mo_428734.isGermRun_prod A Q₁ Q₂ d₁ d₂ i r₁ r₂,
      OMA.P_mo_428734.isGermRun_sum_inl A Q₁ Q₂ d₁ d₂ i r₁,
      OMA.P_mo_428734.isGermRun_sum_inr A Q₁ Q₂ d₁ d₂ i r₂⟩
  · intro Q r a b hab hloc
    exact OMA.P_mo_428734.interval_const_of_germ_const Q r a b hab hloc
  · intro A Q step q₀ base w ts hlen hinc hsf
    exact ⟨OMA.P_mo_428734.dfaStepRun_valid step q₀ base w ts hlen hinc hsf,
      fun t hlt => OMA.P_mo_428734.piecewiseStep_lt_all q₀ (dfaTrace step q₀ w) ts t hlt,
      fun t hge => OMA.P_mo_428734.dfaStepRun_ge_all step q₀ w ts hlen t hge,
      fun r' hrun hinit =>
        OMA.P_mo_428734.dfaStepRun_unique step q₀ base w ts hlen hinc hsf r' hrun hinit⟩
  · exact OMA.P_mo_428734.rat_split_counterexample
