import OMAStatements.S_mo_423339

open OMA.S_mo_423339

namespace OMA.P_mo_423339

universe u v

/-! ### Exact arithmetic on `QNN` -/

private theorem qEq_symm {a b : QNN} (h : qEq a b) : qEq b a := h.symm

private theorem qEq_trans {a b c : QNN} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by grind
  exact Nat.eq_of_mul_eq_mul_right b.den_pos h1

private theorem qEq_div_rem {u₁ u₂ : QNN} (h : qEq u₁ u₂) :
    u₁.num / u₁.den = u₂.num / u₂.den ∧
    (u₁.num % u₁.den) * u₂.den = (u₂.num % u₂.den) * u₁.den := by
  unfold qEq at h
  have hd1 : 0 < u₁.den := u₁.den_pos
  have hd2 : 0 < u₂.den := u₂.den_pos
  have hdm1 : u₁.num / u₁.den * u₁.den + u₁.num % u₁.den = u₁.num := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u₁.num u₁.den
  have hdm2 : u₂.num / u₂.den * u₂.den + u₂.num % u₂.den = u₂.num := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u₂.num u₂.den
  have hr1 : u₁.num % u₁.den < u₁.den := Nat.mod_lt u₁.num hd1
  have hr2 : u₂.num % u₂.den < u₂.den := Nat.mod_lt u₂.num hd2
  have hrm1 : (u₁.num % u₁.den) * u₂.den < u₁.den * u₂.den := Nat.mul_lt_mul_of_pos_right hr1 hd2
  have hrm2 : (u₂.num % u₂.den) * u₁.den < u₁.den * u₂.den := by
    rw [Nat.mul_comm u₁.den u₂.den]
    exact Nat.mul_lt_mul_of_pos_right hr2 hd1
  have hbig :
      (u₁.num / u₁.den) * (u₁.den * u₂.den) + (u₁.num % u₁.den) * u₂.den =
      (u₂.num / u₂.den) * (u₁.den * u₂.den) + (u₂.num % u₂.den) * u₁.den := by
    calc
      (u₁.num / u₁.den) * (u₁.den * u₂.den) + (u₁.num % u₁.den) * u₂.den
          = (u₁.num / u₁.den * u₁.den + u₁.num % u₁.den) * u₂.den := by grind
      _ = u₁.num * u₂.den := by rw [hdm1]
      _ = u₂.num * u₁.den := h
      _ = (u₂.num / u₂.den * u₂.den + u₂.num % u₂.den) * u₁.den := by rw [hdm2]
      _ = (u₂.num / u₂.den) * (u₁.den * u₂.den) + (u₂.num % u₂.den) * u₁.den := by grind
  have hq : u₁.num / u₁.den = u₂.num / u₂.den := by
    rcases Nat.lt_trichotomy (u₁.num / u₁.den) (u₂.num / u₂.den) with hlt | heq | hgt
    · have hstep : (u₁.num / u₁.den + 1) * (u₁.den * u₂.den) ≤ (u₂.num / u₂.den) * (u₁.den * u₂.den) :=
        Nat.mul_le_mul_right _ hlt
      grind
    · exact heq
    · have hstep : (u₂.num / u₂.den + 1) * (u₁.den * u₂.den) ≤ (u₁.num / u₁.den) * (u₁.den * u₂.den) :=
        Nat.mul_le_mul_right _ hgt
      grind
  refine ⟨hq, ?_⟩
  rw [hq] at hbig
  exact Nat.add_left_cancel hbig

private theorem qCeil_eq_of_qEq {u₁ u₂ : QNN} (h : qEq u₁ u₂) : qCeil u₁ = qCeil u₂ := by
  have ⟨hq, hr⟩ := qEq_div_rem h
  have haux : ∀ u : QNN, qCeil u = if u.num % u.den = 0 then u.num / u.den else u.num / u.den + 1 := by
    intro u
    unfold qCeil
    have hd : 0 < u.den := u.den_pos
    have hdm : u.den * (u.num / u.den) + u.num % u.den = u.num := Nat.div_add_mod u.num u.den
    have hrm : u.num % u.den < u.den := Nat.mod_lt u.num hd
    by_cases hz : u.num % u.den = 0
    · simp only [hz, ↓reduceIte]
      have h1 : u.num + u.den - 1 = u.den * (u.num / u.den) + (u.den - 1) := by omega
      rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : u.den - 1 < u.den), Nat.add_zero]
    · simp only [hz, ↓reduceIte]
      have h1 : u.num + u.den - 1 = u.den * (u.num / u.den + 1) + (u.num % u.den - 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega : u.num % u.den - 1 < u.den), Nat.add_zero]
  rw [haux u₁, haux u₂, hq]
  have hzero : u₁.num % u₁.den = 0 ↔ u₂.num % u₂.den = 0 := by
    constructor
    · intro h1
      rw [h1, Nat.zero_mul] at hr
      rcases Nat.mul_eq_zero.mp hr.symm with h2 | h2
      · exact h2
      · exact False.elim (Nat.ne_of_gt u₁.den_pos h2)
    · intro h2
      rw [h2, Nat.zero_mul] at hr
      rcases Nat.mul_eq_zero.mp hr with h1 | h1
      · exact h1
      · exact False.elim (Nat.ne_of_gt u₂.den_pos h1)
  by_cases hz : u₁.num % u₁.den = 0
  · simp [hz, hzero.mp hz]
  · have hz2 : u₂.num % u₂.den ≠ 0 := fun h2 => hz (hzero.mpr h2)
    simp [hz, hz2]

private theorem qLt_irrefl (a : QNN) : ¬ qLt a a := Nat.lt_irrefl _

private theorem qLt_of_qLt_of_qEq {a b c : QNN} (hab : qLt a b) (hbc : qEq b c) : qLt a c := by
  unfold qLt qEq at *
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    have ha : (a.num * b.den) * c.den < (b.num * a.den) * c.den := Nat.mul_lt_mul_of_pos_right hab c.den_pos
    calc
      a.num * c.den * b.den = (a.num * b.den) * c.den := by grind
      _ < (b.num * a.den) * c.den := ha
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by grind
  exact Nat.lt_of_mul_lt_mul_right h1

private theorem qLe_of_qLeBool {a b : QNN} (h : qLeBool a b = true) :
    a.num * b.den ≤ b.num * a.den :=
  of_decide_eq_true h

private theorem qLt_of_qLeBool_false {a b : QNN} (h : qLeBool a b = false) :
    qLt b a := by
  unfold qLeBool at h
  have hnot : ¬ (a.num * b.den ≤ b.num * a.den) := of_decide_eq_false h
  exact Nat.lt_of_not_ge hnot

/-! ### Piecewise-linear Herbrand function engine on `QNN` -/

private def plSum (sz : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => plSum sz n + sz (n + 1)

private def plPhi (sz : Nat → Nat) (h0 : 0 < sz 0) (u : QNN) : QNN :=
  let n := u.num / u.den
  let rem := u.num % u.den
  ⟨plSum sz n * u.den + rem * sz (n + 1), sz 0 * u.den, Nat.mul_pos h0 u.den_pos⟩

private theorem plSum_mono (sz : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    plSum sz a ≤ plSum sz b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl _
  | succ k ih =>
    by_cases hle : a ≤ k
    · exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)
    · have ha : a = k + 1 := by omega
      subst ha
      exact Nat.le_refl _

private theorem plSum_ge_id {sz : Nat → Nat} (hpos : ∀ n, 0 < sz n) :
    ∀ n : Nat, n ≤ plSum sz n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := plSum_ge_id hpos n
    have h1 := hpos (n + 1)
    show n + 1 ≤ plSum sz n + sz (n + 1)
    omega

private theorem plPhi_congr {sz : Nat → Nat} (h0 : 0 < sz 0) {u₁ u₂ : QNN} (h : qEq u₁ u₂) :
    qEq (plPhi sz h0 u₁) (plPhi sz h0 u₂) := by
  have ⟨hq, hr⟩ := qEq_div_rem h
  unfold qEq plPhi
  dsimp only
  rw [hq]
  calc
    (plSum sz (u₂.num / u₂.den) * u₁.den + u₁.num % u₁.den * sz (u₂.num / u₂.den + 1)) * (sz 0 * u₂.den)
        = plSum sz (u₂.num / u₂.den) * u₁.den * u₂.den * sz 0 +
          ((u₁.num % u₁.den) * u₂.den) * sz (u₂.num / u₂.den + 1) * sz 0 := by grind
    _ = plSum sz (u₂.num / u₂.den) * u₁.den * u₂.den * sz 0 +
          ((u₂.num % u₂.den) * u₁.den) * sz (u₂.num / u₂.den + 1) * sz 0 := by rw [hr]
    _ = (plSum sz (u₂.num / u₂.den) * u₂.den + u₂.num % u₂.den * sz (u₂.num / u₂.den + 1)) * (sz 0 * u₁.den) := by grind

private theorem plPhi_strictMono {sz : Nat → Nat} (hpos : ∀ n, 0 < sz n)
    {u₁ u₂ : QNN} (hlt : qLt u₁ u₂) :
    qLt (plPhi sz (hpos 0) u₁) (plPhi sz (hpos 0) u₂) := by
  unfold qLt at hlt ⊢
  unfold plPhi
  dsimp only
  have hd1 : 0 < u₁.den := u₁.den_pos
  have hd2 : 0 < u₂.den := u₂.den_pos
  have hdm1 : u₁.num / u₁.den * u₁.den + u₁.num % u₁.den = u₁.num := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u₁.num u₁.den
  have hdm2 : u₂.num / u₂.den * u₂.den + u₂.num % u₂.den = u₂.num := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod u₂.num u₂.den
  have hr1 : u₁.num % u₁.den < u₁.den := Nat.mod_lt u₁.num hd1
  have hr2 : u₂.num % u₂.den < u₂.den := Nat.mod_lt u₂.num hd2
  have hbig :
      (u₁.num / u₁.den) * (u₁.den * u₂.den) + (u₁.num % u₁.den) * u₂.den <
      (u₂.num / u₂.den) * (u₁.den * u₂.den) + (u₂.num % u₂.den) * u₁.den := by
    calc
      (u₁.num / u₁.den) * (u₁.den * u₂.den) + (u₁.num % u₁.den) * u₂.den
          = (u₁.num / u₁.den * u₁.den + u₁.num % u₁.den) * u₂.den := by grind
      _ = u₁.num * u₂.den := by rw [hdm1]
      _ < u₂.num * u₁.den := hlt
      _ = (u₂.num / u₂.den * u₂.den + u₂.num % u₂.den) * u₁.den := by rw [hdm2]
      _ = (u₂.num / u₂.den) * (u₁.den * u₂.den) + (u₂.num % u₂.den) * u₁.den := by grind
  have hqle : u₁.num / u₁.den ≤ u₂.num / u₂.den := by
    rcases Nat.lt_or_ge (u₂.num / u₂.den) (u₁.num / u₁.den) with hgt | hle
    · have hstep : (u₂.num / u₂.den + 1) * (u₁.den * u₂.den) ≤ (u₁.num / u₁.den) * (u₁.den * u₂.den) :=
        Nat.mul_le_mul_right _ hgt
      have hrm2 : (u₂.num % u₂.den) * u₁.den < u₁.den * u₂.den := by
        rw [Nat.mul_comm u₁.den u₂.den]; exact Nat.mul_lt_mul_of_pos_right hr2 hd1
      grind
    · exact hle
  suffices hnum :
      (plSum sz (u₁.num / u₁.den) * u₁.den + u₁.num % u₁.den * sz (u₁.num / u₁.den + 1)) * u₂.den <
      (plSum sz (u₂.num / u₂.den) * u₂.den + u₂.num % u₂.den * sz (u₂.num / u₂.den + 1)) * u₁.den by
    have hmul := Nat.mul_lt_mul_of_pos_right hnum (hpos 0)
    calc
      (plSum sz (u₁.num / u₁.den) * u₁.den + u₁.num % u₁.den * sz (u₁.num / u₁.den + 1)) * (sz 0 * u₂.den)
          = ((plSum sz (u₁.num / u₁.den) * u₁.den + u₁.num % u₁.den * sz (u₁.num / u₁.den + 1)) * u₂.den) * sz 0 := by grind
      _ < ((plSum sz (u₂.num / u₂.den) * u₂.den + u₂.num % u₂.den * sz (u₂.num / u₂.den + 1)) * u₁.den) * sz 0 := hmul
      _ = (plSum sz (u₂.num / u₂.den) * u₂.den + u₂.num % u₂.den * sz (u₂.num / u₂.den + 1)) * (sz 0 * u₁.den) := by grind
  by_cases hqeq : u₁.num / u₁.den = u₂.num / u₂.den
  · rw [hqeq] at hbig ⊢
    have hrem_lt : (u₁.num % u₁.den) * u₂.den < (u₂.num % u₂.den) * u₁.den :=
      Nat.lt_of_add_lt_add_left hbig
    have hmul := Nat.mul_lt_mul_of_pos_right hrem_lt (hpos (u₂.num / u₂.den + 1))
    grind
  · have hqlt : u₁.num / u₁.den + 1 ≤ u₂.num / u₂.den := by omega
    have hsum_le : plSum sz (u₁.num / u₁.den + 1) ≤ plSum sz (u₂.num / u₂.den) :=
      plSum_mono sz hqlt
    have hrm1 : (u₁.num % u₁.den) * u₂.den < u₁.den * u₂.den := Nat.mul_lt_mul_of_pos_right hr1 hd2
    have hmul1 : (u₁.num % u₁.den) * u₂.den * sz (u₁.num / u₁.den + 1) <
        (u₁.den * u₂.den) * sz (u₁.num / u₁.den + 1) :=
      Nat.mul_lt_mul_of_pos_right hrm1 (hpos (u₁.num / u₁.den + 1))
    have hstep2 : plSum sz (u₁.num / u₁.den + 1) * (u₁.den * u₂.den) ≤
        plSum sz (u₂.num / u₂.den) * (u₁.den * u₂.den) :=
      Nat.mul_le_mul_right _ hsum_le
    have hdef : plSum sz (u₁.num / u₁.den + 1) = plSum sz (u₁.num / u₁.den) + sz (u₁.num / u₁.den + 1) := rfl
    rw [hdef] at hstep2
    grind

private theorem findIntervalAux_spec (f : Nat → QNN) (w : QNN) :
    ∀ M : Nat, qLeBool (f 0) w = true → qLt w (f (M + 1)) →
      qLeBool (f (findIntervalAux f w M)) w = true ∧
      qLt w (f (findIntervalAux f w M + 1))
  | 0, h0, h1 => ⟨h0, h1⟩
  | k + 1, h0, h1 => by
    unfold findIntervalAux
    cases hk : qLeBool (f (k + 1)) w with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hk, h1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact findIntervalAux_spec f w k h0 (qLt_of_qLeBool_false hk)

private theorem plPhi_surj {sz : Nat → Nat} (hpos : ∀ n, 0 < sz n) (v : QNN) :
    ∃ u : QNN, qEq (plPhi sz (hpos 0) u) v ∧
      ∀ u' : QNN, qEq (plPhi sz (hpos 0) u') v → qEq u' u := by
  let f : Nat → QNN := fun k => plPhi sz (hpos 0) (qNat k)
  let M : Nat := (v.num * sz 0) / v.den + 1
  have hf0 : qLeBool (f 0) v = true := by
    unfold qLeBool f plPhi qNat plSum
    simp
  have hfM : qLt v (f (M + 1)) := by
    unfold qLt f plPhi qNat
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    have hdiv : v.num * sz 0 < ((v.num * sz 0) / v.den + 1) * v.den := by
      have h1 : v.den * ((v.num * sz 0) / v.den) + (v.num * sz 0) % v.den = v.num * sz 0 :=
        Nat.div_add_mod (v.num * sz 0) v.den
      have h2 : (v.num * sz 0) % v.den < v.den := Nat.mod_lt _ v.den_pos
      grind
    have hge : M + 1 ≤ plSum sz (M + 1) := plSum_ge_id hpos (M + 1)
    have h1 : v.num * sz 0 < (M + 1) * v.den := by
      have : M * v.den < (M + 1) * v.den := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) v.den_pos
      exact Nat.lt_trans hdiv this
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right v.den hge)
  let n := findIntervalAux f v M
  have ⟨hn_lo_b, hn_hi⟩ := findIntervalAux_spec f v M hf0 hfM
  have hfNat : ∀ k : Nat, f k = { num := plSum sz k, den := sz 0, den_pos := hpos 0 } := by
    intro k
    unfold f plPhi qNat
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  have hn_lo : plSum sz n * v.den ≤ v.num * sz 0 := by
    have h := qLe_of_qLeBool hn_lo_b
    rw [hfNat n] at h
    exact h
  have hn_hi' : v.num * sz 0 < (plSum sz n + sz (n + 1)) * v.den := by
    have h := hn_hi
    unfold qLt at h
    rw [hfNat (n + 1)] at h
    exact h
  let diff := v.num * sz 0 - plSum sz n * v.den
  have hdiff_lt : diff < sz (n + 1) * v.den := by
    have : (plSum sz n + sz (n + 1)) * v.den = plSum sz n * v.den + sz (n + 1) * v.den := Nat.add_mul _ _ _
    omega
  have hden_pos : 0 < sz (n + 1) * v.den := Nat.mul_pos (hpos (n + 1)) v.den_pos
  let u : QNN := ⟨n * (sz (n + 1) * v.den) + diff, sz (n + 1) * v.den, hden_pos⟩
  have hu_div : u.num / u.den = n := by
    show (n * (sz (n + 1) * v.den) + diff) / (sz (n + 1) * v.den) = n
    rw [Nat.mul_comm n _, Nat.mul_add_div hden_pos, Nat.div_eq_of_lt hdiff_lt, Nat.add_zero]
  have hu_mod : u.num % u.den = diff := by
    show (n * (sz (n + 1) * v.den) + diff) % (sz (n + 1) * v.den) = diff
    rw [Nat.mul_comm n _, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff_lt]
  have hu_eq : qEq (plPhi sz (hpos 0) u) v := by
    unfold qEq plPhi
    dsimp only
    rw [hu_div, hu_mod]
    have hadd : plSum sz n * v.den + diff = v.num * sz 0 := by omega
    calc
      (plSum sz n * (sz (n + 1) * v.den) + diff * sz (n + 1)) * v.den
          = (plSum sz n * v.den + diff) * (sz (n + 1) * v.den) := by grind
      _ = (v.num * sz 0) * (sz (n + 1) * v.den) := by rw [hadd]
      _ = v.num * (sz 0 * (sz (n + 1) * v.den)) := by grind
  refine ⟨u, hu_eq, ?_⟩
  intro u' hu'
  rcases Nat.lt_trichotomy (u'.num * u.den) (u.num * u'.den) with hlt | heq | hgt
  · have h1 := plPhi_strictMono hpos (show qLt u' u from hlt)
    have h2 := qLt_of_qLt_of_qEq h1 hu_eq
    have h3 := qLt_of_qLt_of_qEq h2 (qEq_symm hu')
    exact False.elim (qLt_irrefl _ h3)
  · exact heq
  · have h1 := plPhi_strictMono hpos (show qLt u u' from hgt)
    have h2 := qLt_of_qLt_of_qEq h1 hu'
    have h3 := qLt_of_qLt_of_qEq h2 (qEq_symm hu_eq)
    exact False.elim (qLt_irrefl _ h3)

/-! ### Linking `herbrandPhi` and `kerPhi` to `plPhi` -/

private theorem list_filter_pos {α : Type u} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = true) :
    0 < (l.filter p).length := by
  have hmem : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hp⟩
  cases h : l.filter p with
  | nil => rw [h] at hmem; cases hmem
  | cons _ _ => exact Nat.succ_pos _

private theorem lowerSize_pos {G : Type u} [Group G] (R : RamificationData G) (n : Nat) :
    0 < lowerSize R n :=
  list_filter_pos (R.complete 1) (R.inLower_one n)

private theorem qmap_one {G : Type u} {Q : Type v} [Group G] [Group Q]
    (π : QuotientMap G Q) : π.toFun 1 = 1 := by
  have h := π.map_mul 1 1
  rw [one_mul] at h
  have h2 := congrArg (fun z => (π.toFun 1)⁻¹ * z) h
  rw [inv_mul_cancel, ← mul_assoc, inv_mul_cancel, one_mul] at h2
  exact h2.symm

private theorem qmap_inv {G : Type u} {Q : Type v} [Group G] [Group Q]
    (π : QuotientMap G Q) (g : G) : π.toFun g⁻¹ = (π.toFun g)⁻¹ := by
  have h : π.toFun g⁻¹ * π.toFun g = 1 := by
    rw [← π.map_mul, inv_mul_cancel, qmap_one π]
  have h2 := congrArg (fun z => z * (π.toFun g)⁻¹) h
  rw [mul_assoc, mul_inv_cancel, mul_one, one_mul] at h2
  exact h2

private theorem kerSize_pos {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (n : Nat) :
    0 < kerSize R π n := by
  apply list_filter_pos (R.complete 1)
  simp [R.inLower_one n, qmap_one π]

private theorem lowerSum_eq_plSum {G : Type u} [Group G] (R : RamificationData G) :
    ∀ n : Nat, lowerSum R n = plSum (lowerSize R) n
  | 0 => rfl
  | n + 1 => by
    show lowerSum R n + lowerSize R (n + 1) = plSum (lowerSize R) n + lowerSize R (n + 1)
    rw [lowerSum_eq_plSum R n]

private theorem herbrandPhi_eq_plPhi {G : Type u} [Group G] (R : RamificationData G) (u : QNN) :
    herbrandPhi R u = plPhi (lowerSize R) (lowerSize_pos R 0) u := by
  unfold herbrandPhi plPhi
  dsimp only
  congr 1
  rw [lowerSum_eq_plSum]

private theorem kerSum_eq_plSum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) :
    ∀ n : Nat, kerSum R π n = plSum (kerSize R π) n
  | 0 => rfl
  | n + 1 => by
    show kerSum R π n + kerSize R π (n + 1) = plSum (kerSize R π) n + kerSize R π (n + 1)
    rw [kerSum_eq_plSum R π n]

private theorem kerPhi_eq_plPhi {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (u : QNN) :
    kerPhi R π u = plPhi (kerSize R π) (kerSize_pos R π 0) u := by
  unfold kerPhi plPhi
  dsimp only
  congr 1
  rw [kerSum_eq_plSum]

/-! ### Part 1: Bijectivity of the Herbrand Function on `QNN` -/

private theorem herbrand_bijection {G : Type u} [Group G] (R : RamificationData G) :
    qEq (herbrandPhi R (qNat 0)) (qNat 0) ∧
    (∀ u₁ u₂ : QNN, qEq u₁ u₂ → qEq (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
    (∀ u₁ u₂ : QNN, qLt u₁ u₂ → qLt (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
    (∀ v : QNN, ∃ u : QNN, qEq (herbrandPhi R u) v ∧
      ∀ u' : QNN, qEq (herbrandPhi R u') v → qEq u' u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold qEq herbrandPhi qNat lowerSum
    simp
  · intro u₁ u₂ h
    rw [herbrandPhi_eq_plPhi, herbrandPhi_eq_plPhi]
    exact plPhi_congr (lowerSize_pos R 0) h
  · intro u₁ u₂ h
    rw [herbrandPhi_eq_plPhi, herbrandPhi_eq_plPhi]
    exact plPhi_strictMono (lowerSize_pos R) h
  · intro v
    have ⟨u, hu, huniq⟩ := plPhi_surj (lowerSize_pos R) v
    refine ⟨u, ?_, ?_⟩
    · rw [herbrandPhi_eq_plPhi]; exact hu
    · intro u' hu'
      rw [herbrandPhi_eq_plPhi] at hu'
      exact huniq u' hu'

/-! ### Part 2: Serre's Ultrametric Coset-Sum Identity -/

private theorem inLower_anti_le {G : Type u} [Group G] (R : RamificationData G)
    {j m : Nat} (hjm : j ≤ m) {g : G} (hg : R.inLower m g = true) :
    R.inLower j g = true := by
  induction m with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    exact hg
  | succ k ih =>
    by_cases hjk : j ≤ k
    · exact ih hjk (R.inLower_anti k g hg)
    · have hj : j = k + 1 := by omega
      subst hj
      exact hg

private theorem inLower_anti_gt {G : Type u} [Group G] (R : RamificationData G)
    {m j : Nat} (hmj : m < j) {g : G} (hg : R.inLower (m + 1) g = false) :
    R.inLower j g = false := by
  cases h : R.inLower j g with
  | false => rfl
  | true =>
    have h1 : R.inLower (m + 1) g = true := inLower_anti_le R (by omega) h
    rw [hg] at h1
    cases h1

private theorem list_sum_countP_swap {α : Type u} {β : Type v} (L : List α) (M : List β) (p : β → α → Bool) :
    (L.map (fun a => M.countP (fun b => p b a))).sum =
    (M.map (fun b => (L.filter (fun a => p b a)).length)).sum := by
  induction L with
  | nil =>
    induction M with
    | nil => rfl
    | cons b ms ihm =>
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.filter_nil, List.length_nil,
        List.sum_cons, Nat.zero_add] at ihm ⊢
      exact ihm
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction M with
    | nil => rfl
    | cons b ms ihm =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      rw [List.filter_cons]
      cases p b a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem list_range_sum_ker {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) :
    ∀ m : Nat,
      ((List.range (m + 1)).map (fun j => kerSize R π j)).sum =
      kerSize R π 0 + kerSum R π m
  | 0 => by simp [kerSum]
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum_ker R π m]
    simp [kerSum]
    omega

private theorem serre_coset_sum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (m : Nat) (s : G)
    (hs : R.inLower m s = true)
    (hmax : ∀ h : G, π.toFun h = 1 → R.inLower (m + 1) (s * h) = false) :
    (∀ h : G, π.toFun h = 1 → ∀ j : Nat, j ≤ m → R.inLower j (s * h) = R.inLower j h) ∧
    (∀ h : G, π.toFun h = 1 → ∀ j : Nat, m < j → R.inLower j (s * h) = false) ∧
    qEq (cosetDepthAvg R π m s) (qAdd (qNat 1) (kerPhi R π (qNat m))) := by
  have hle : ∀ h : G, π.toFun h = 1 → ∀ j : Nat, j ≤ m → R.inLower j (s * h) = R.inLower j h := by
    intro h _ j hjm
    have hsj : R.inLower j s = true := inLower_anti_le R hjm hs
    cases h_in : R.inLower j h with
    | true => exact R.inLower_mul j s h hsj h_in
    | false =>
      cases h_sh : R.inLower j (s * h) with
      | false => rfl
      | true =>
        have hsinv : R.inLower j s⁻¹ = true := R.inLower_inv j s hsj
        have hback : R.inLower j (s⁻¹ * (s * h)) = true := R.inLower_mul j s⁻¹ (s * h) hsinv h_sh
        rw [← mul_assoc, inv_mul_cancel, one_mul] at hback
        rw [h_in] at hback
        cases hback
  have hgt : ∀ h : G, π.toFun h = 1 → ∀ j : Nat, m < j → R.inLower j (s * h) = false := by
    intro h hh j hmj
    exact inLower_anti_gt R hmj (hmax h hh)
  refine ⟨hle, hgt, ?_⟩
  have hsum_nat : cosetDepthSum R π m s = kerSize R π 0 + kerSum R π m := by
    unfold cosetDepthSum
    let Hlist := R.elems.filter (fun h => decide (π.toFun h = 1))
    have hmap_eq :
        Hlist.map (fun h => depthUpTo R m (s * h)) =
        Hlist.map (fun h => depthUpTo R m h) := by
      apply List.map_congr_left
      intro h hh
      have hker : π.toFun h = 1 := of_decide_eq_true (List.mem_filter.mp hh).2
      unfold depthUpTo
      have hcount : ∀ l : List Nat, (∀ j ∈ l, j ≤ m) →
          l.countP (fun j => R.inLower j (s * h)) = l.countP (fun j => R.inLower j h) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          have hx : x ≤ m := hl x (List.Mem.head xs)
          have hxs : ∀ j ∈ xs, j ≤ m := fun j hj => hl j (List.Mem.tail x hj)
          simp only [List.countP_cons, hle h hker x hx, ih hxs]
      exact hcount (List.range (m + 1)) (fun j hj => Nat.lt_succ_iff.mp (List.mem_range.mp hj))
    show (Hlist.map (fun h => depthUpTo R m (s * h))).sum = kerSize R π 0 + kerSum R π m
    rw [hmap_eq]
    have hswap := list_sum_countP_swap Hlist (List.range (m + 1)) (fun j h => R.inLower j h)
    show (Hlist.map (fun h => (List.range (m + 1)).countP (fun j => R.inLower j h))).sum =
      kerSize R π 0 + kerSum R π m
    rw [hswap]
    have hfilt : ∀ j : Nat, (Hlist.filter (fun h => R.inLower j h)).length = kerSize R π j := by
      intro j
      unfold kerSize
      show ((R.elems.filter (fun h => decide (π.toFun h = 1))).filter (fun h => R.inLower j h)).length =
        (R.elems.filter (fun g => R.inLower j g && decide (π.toFun g = 1))).length
      rw [List.filter_filter]
    have hmap2 :
        (List.range (m + 1)).map (fun j => (Hlist.filter (fun h => R.inLower j h)).length) =
        (List.range (m + 1)).map (fun j => kerSize R π j) :=
      List.map_congr_left (fun j _ => hfilt j)
    rw [hmap2]
    exact list_range_sum_ker R π m
  unfold qEq cosetDepthAvg qAdd qNat kerPhi
  dsimp only
  rw [hsum_nat]
  simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]

/-! ### Part 3: First Isomorphism Counting, Herbrand Transitivity, and Upper-Numbering Compatibility -/

private theorem nodup_length_le_of_subset {α : Type u} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    classical
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l₂ := hsub a (List.Mem.head as)
    let l₂' := l₂.erase a
    have hsub' : ∀ x ∈ as, x ∈ l₂' := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.Mem.tail a hx))
    have ih := nodup_length_le_of_subset has_nd hsub'
    have herase : l₂'.length + 1 = l₂.length := by
      have hlen : l₂'.length = l₂.length - 1 := List.length_erase_of_mem ha_in
      have hpos : 0 < l₂.length := by
        cases l₂ with
        | nil => cases ha_in
        | cons _ _ => exact Nat.succ_pos _
      omega
    show as.length + 1 ≤ l₂.length
    omega

private theorem nodup_length_eq_of_mem_iff {α : Type u} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx))

private theorem sum_fiber_lengths {α : Type u} {β : Type v} [DecidableEq β]
    (f : α → β) (Qlist : List β) (hQnd : Qlist.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, f a ∈ Qlist) →
      (Qlist.map (fun q => (L.filter (fun a => decide (f a = q))).length)).sum = L.length
  | [], _ => by
    clear hQnd
    induction Qlist with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons, List.filter_nil, List.length_nil, List.sum_cons, Nat.zero_add]
      exact ih (fun _ h => nomatch h)
  | a :: as, hmem => by
    have haQ : f a ∈ Qlist := hmem a (List.Mem.head as)
    have hasQ : ∀ x ∈ as, f x ∈ Qlist := fun x hx => hmem x (List.Mem.tail a hx)
    have ih := sum_fiber_lengths f Qlist hQnd as hasQ
    have hstep :
        (Qlist.map (fun q => ((a :: as).filter (fun x => decide (f x = q))).length)).sum =
        (Qlist.map (fun q => (as.filter (fun x => decide (f x = q))).length)).sum + 1 := by
      clear ih hasQ hmem
      induction Qlist with
      | nil => cases haQ
      | cons q qs ihq =>
        have ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hQnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hfa : f a = q
        · have hnot_qs : f a ∉ qs := hfa ▸ hq_not
          have htail :
              qs.map (fun q' => ((a :: as).filter (fun x => decide (f x = q'))).length) =
              qs.map (fun q' => (as.filter (fun x => decide (f x = q'))).length) := by
            apply List.map_congr_left
            intro q' hq'
            have hne : f a ≠ q' := fun h => hnot_qs (h ▸ hq')
            simp [hne]
          rw [htail, List.filter_cons]
          simp only [hfa, decide_true, ↓reduceIte, List.length_cons]
          omega
        · have hfa_qs : f a ∈ qs := by
            cases haQ with
            | head => exact False.elim (hfa rfl)
            | tail _ h => exact h
          rw [ihq hqs_nd hfa_qs, List.filter_cons]
          simp only [decide_eq_false hfa, Bool.false_eq_true, ↓reduceIte]
          omega
    rw [hstep, ih]
    rfl

private theorem list_sum_const {α : Type u} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem first_iso_counting {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (n : Nat) :
    quotImageSize R π qElems n * kerSize R π n = lowerSize R n := by
  let L_n := R.elems.filter (R.inLower n)
  let Q_n := qElems.filter (fun q => R.elems.any (fun g => R.inLower n g && decide (π.toFun g = q)))
  have hLnd : L_n.Nodup := R.nodup.filter _
  have hQnd : Q_n.Nodup := hqnd.filter _
  have hmemQ : ∀ g ∈ L_n, π.toFun g ∈ Q_n := by
    intro g hg
    have ⟨hg_e, hg_l⟩ := List.mem_filter.mp hg
    apply List.mem_filter.mpr
    refine ⟨hqcomp (π.toFun g), List.any_eq_true.mpr ⟨g, hg_e, ?_⟩⟩
    simp [hg_l]
  have hpart := sum_fiber_lengths π.toFun Q_n hQnd L_n hmemQ
  have hfiber : ∀ q ∈ Q_n, (L_n.filter (fun g => decide (π.toFun g = q))).length = kerSize R π n := by
    intro q hq
    have hq_any := (List.mem_filter.mp hq).2
    rcases List.any_eq_true.mp hq_any with ⟨g₀, _, hg₀_both⟩
    have hg₀_l : R.inLower n g₀ = true := (Bool.and_eq_true _ _ |>.mp hg₀_both).1
    have hg₀_p : π.toFun g₀ = q := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hg₀_both).2
    let K_n := R.elems.filter (fun h => R.inLower n h && decide (π.toFun h = 1))
    let F_q := L_n.filter (fun g => decide (π.toFun g = q))
    have hKnd : K_n.Nodup := R.nodup.filter _
    have hFnd : F_q.Nodup := hLnd.filter _
    have hmap_nd : (K_n.map (fun h => g₀ * h)).Nodup := by
      apply hKnd.map
      intro a b hab heq
      apply hab
      have h2 := congrArg (fun z => g₀⁻¹ * z) heq
      simp only [← mul_assoc, inv_mul_cancel, one_mul] at h2
      exact h2
    have hiff : ∀ g : G, g ∈ F_q ↔ g ∈ K_n.map (fun h => g₀ * h) := by
      intro g
      constructor
      · intro hg
        have ⟨hg_L, hg_q⟩ := List.mem_filter.mp hg
        have hg_l : R.inLower n g = true := (List.mem_filter.mp hg_L).2
        have hg_p : π.toFun g = q := of_decide_eq_true hg_q
        apply List.mem_map.mpr
        refine ⟨g₀⁻¹ * g, ?_, by rw [← mul_assoc, mul_inv_cancel, one_mul]⟩
        apply List.mem_filter.mpr
        refine ⟨R.complete _, ?_⟩
        have h1 : R.inLower n (g₀⁻¹ * g) = true := R.inLower_mul n g₀⁻¹ g (R.inLower_inv n g₀ hg₀_l) hg_l
        have h2 : π.toFun (g₀⁻¹ * g) = 1 := by
          rw [π.map_mul, qmap_inv π, hg₀_p, hg_p, inv_mul_cancel]
        simp [h1, h2]
      · intro hg
        rcases List.mem_map.mp hg with ⟨h, hh, rfl⟩
        have hh_both := (List.mem_filter.mp hh).2
        have hh_l : R.inLower n h = true := (Bool.and_eq_true _ _ |>.mp hh_both).1
        have hh_p : π.toFun h = 1 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hh_both).2
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨R.complete _, R.inLower_mul n g₀ h hg₀_l hh_l⟩, ?_⟩
        rw [π.map_mul, hg₀_p, hh_p, mul_one]
        exact decide_eq_true rfl
    have hlen_eq := nodup_length_eq_of_mem_iff hFnd hmap_nd hiff
    rw [hlen_eq, List.length_map]
    rfl
  have hmap_const :
      Q_n.map (fun q => (L_n.filter (fun g => decide (π.toFun g = q))).length) =
      Q_n.map (fun _ => kerSize R π n) :=
    List.map_congr_left hfiber
  rw [hmap_const, list_sum_const] at hpart
  exact hpart

private theorem quotPhiNodeNum_eq_lowerSum {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) :
    ∀ n : Nat, quotPhiNodeNum R π qElems n = lowerSum R n
  | 0 => rfl
  | n + 1 => by
    show quotPhiNodeNum R π qElems n + quotImageSize R π qElems (n + 1) * kerSize R π (n + 1) =
      lowerSum R n + lowerSize R (n + 1)
    rw [quotPhiNodeNum_eq_lowerSum R π qElems hqnd hqcomp n,
      first_iso_counting R π qElems hqnd hqcomp (n + 1)]

private theorem kerPhi_interval_unique {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) {w : QNN} {n₁ n₂ : Nat}
    (h1_lo : qLeBool (kerPhi R π (qNat n₁)) w = true)
    (h1_hi : qLt w (kerPhi R π (qNat (n₁ + 1))))
    (h2_lo : qLeBool (kerPhi R π (qNat n₂)) w = true)
    (h2_hi : qLt w (kerPhi R π (qNat (n₂ + 1)))) :
    n₁ = n₂ := by
  have hk_strict : ∀ a b : Nat, a < b → qLt (kerPhi R π (qNat a)) (kerPhi R π (qNat b)) := by
    intro a b hab
    rw [kerPhi_eq_plPhi, kerPhi_eq_plPhi]
    exact plPhi_strictMono (kerSize_pos R π) (show a * 1 < b * 1 by omega)
  rcases Nat.lt_trichotomy n₁ n₂ with hlt | heq | hgt
  · have hstep : (kerPhi R π (qNat (n₁ + 1))).num * (kerPhi R π (qNat n₂)).den ≤
        (kerPhi R π (qNat n₂)).num * (kerPhi R π (qNat (n₁ + 1))).den := by
      by_cases heq : n₁ + 1 = n₂
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hk_strict (n₁ + 1) n₂ (by omega))
    have hlo2 := qLe_of_qLeBool h2_lo
    have hcontra : (kerPhi R π (qNat (n₁ + 1))).num * w.den ≤ w.num * (kerPhi R π (qNat (n₁ + 1))).den := by
      have h1 : (kerPhi R π (qNat (n₁ + 1))).num * w.den * (kerPhi R π (qNat n₂)).den ≤
          w.num * (kerPhi R π (qNat (n₁ + 1))).den * (kerPhi R π (qNat n₂)).den := by
        calc
          (kerPhi R π (qNat (n₁ + 1))).num * w.den * (kerPhi R π (qNat n₂)).den
              = ((kerPhi R π (qNat (n₁ + 1))).num * (kerPhi R π (qNat n₂)).den) * w.den := by grind
          _ ≤ ((kerPhi R π (qNat n₂)).num * (kerPhi R π (qNat (n₁ + 1))).den) * w.den := Nat.mul_le_mul_right _ hstep
          _ = ((kerPhi R π (qNat n₂)).num * w.den) * (kerPhi R π (qNat (n₁ + 1))).den := by grind
          _ ≤ (w.num * (kerPhi R π (qNat n₂)).den) * (kerPhi R π (qNat (n₁ + 1))).den := Nat.mul_le_mul_right _ hlo2
          _ = w.num * (kerPhi R π (qNat (n₁ + 1))).den * (kerPhi R π (qNat n₂)).den := by grind
      exact Nat.le_of_mul_le_mul_right h1 (kerPhi R π (qNat n₂)).den_pos
    exact False.elim (Nat.not_lt_of_ge hcontra h1_hi)
  · exact heq
  · have hstep : (kerPhi R π (qNat (n₂ + 1))).num * (kerPhi R π (qNat n₁)).den ≤
        (kerPhi R π (qNat n₁)).num * (kerPhi R π (qNat (n₂ + 1))).den := by
      by_cases heq : n₂ + 1 = n₁
      · rw [heq]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hk_strict (n₂ + 1) n₁ (by omega))
    have hlo1 := qLe_of_qLeBool h1_lo
    have hcontra : (kerPhi R π (qNat (n₂ + 1))).num * w.den ≤ w.num * (kerPhi R π (qNat (n₂ + 1))).den := by
      have h1 : (kerPhi R π (qNat (n₂ + 1))).num * w.den * (kerPhi R π (qNat n₁)).den ≤
          w.num * (kerPhi R π (qNat (n₂ + 1))).den * (kerPhi R π (qNat n₁)).den := by
        calc
          (kerPhi R π (qNat (n₂ + 1))).num * w.den * (kerPhi R π (qNat n₁)).den
              = ((kerPhi R π (qNat (n₂ + 1))).num * (kerPhi R π (qNat n₁)).den) * w.den := by grind
          _ ≤ ((kerPhi R π (qNat n₁)).num * (kerPhi R π (qNat (n₂ + 1))).den) * w.den := Nat.mul_le_mul_right _ hstep
          _ = ((kerPhi R π (qNat n₁)).num * w.den) * (kerPhi R π (qNat (n₂ + 1))).den := by grind
          _ ≤ (w.num * (kerPhi R π (qNat n₁)).den) * (kerPhi R π (qNat (n₂ + 1))).den := Nat.mul_le_mul_right _ hlo1
          _ = w.num * (kerPhi R π (qNat (n₂ + 1))).den * (kerPhi R π (qNat n₁)).den := by grind
      exact Nat.le_of_mul_le_mul_right h1 (kerPhi R π (qNat n₁)).den_pos
    exact False.elim (Nat.not_lt_of_ge hcontra h2_hi)

private theorem quotPhi_interval_spec {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (w : QNN) :
    let bound := (w.num * kerSize R π 0) / w.den + 1
    let n := findIntervalAux (fun k => kerPhi R π (qNat k)) w bound
    qLeBool (kerPhi R π (qNat n)) w = true ∧ qLt w (kerPhi R π (qNat (n + 1))) := by
  let bound := (w.num * kerSize R π 0) / w.den + 1
  have hf0 : qLeBool (kerPhi R π (qNat 0)) w = true := by
    unfold qLeBool kerPhi qNat kerSum
    simp
  have hfM : qLt w (kerPhi R π (qNat (bound + 1))) := by
    unfold qLt kerPhi qNat
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    have hdiv : w.num * kerSize R π 0 < ((w.num * kerSize R π 0) / w.den + 1) * w.den := by
      have h1 : w.den * ((w.num * kerSize R π 0) / w.den) + (w.num * kerSize R π 0) % w.den = w.num * kerSize R π 0 :=
        Nat.div_add_mod _ w.den
      have h2 : (w.num * kerSize R π 0) % w.den < w.den := Nat.mod_lt _ w.den_pos
      grind
    have hge : bound + 1 ≤ kerSum R π (bound + 1) := by
      rw [kerSum_eq_plSum]
      exact plSum_ge_id (kerSize_pos R π) (bound + 1)
    have h1 : w.num * kerSize R π 0 < (bound + 1) * w.den := by
      have : bound * w.den < (bound + 1) * w.den := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self bound) w.den_pos
      exact Nat.lt_trans hdiv this
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right w.den hge)
  exact findIntervalAux_spec (fun k => kerPhi R π (qNat k)) w bound hf0 hfM

private theorem quotPhi_congr {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqcomp : ∀ q : Q, q ∈ qElems) {w₁ w₂ : QNN} (hw : qEq w₁ w₂) :
    qEq (quotPhi R π qElems hqcomp w₁) (quotPhi R π qElems hqcomp w₂) := by
  have ⟨h1_lo, h1_hi⟩ := quotPhi_interval_spec R π w₁
  have ⟨h2_lo, h2_hi⟩ := quotPhi_interval_spec R π w₂
  let n₁ := findIntervalAux (fun k => kerPhi R π (qNat k)) w₁ ((w₁.num * kerSize R π 0) / w₁.den + 1)
  let n₂ := findIntervalAux (fun k => kerPhi R π (qNat k)) w₂ ((w₂.num * kerSize R π 0) / w₂.den + 1)
  have h1_lo_w2 : qLeBool (kerPhi R π (qNat n₁)) w₂ = true := by
    have h1 := qLe_of_qLeBool h1_lo
    unfold qLeBool
    apply decide_eq_true
    have hmul : (kerPhi R π (qNat n₁)).num * w₂.den * w₁.den ≤ w₂.num * (kerPhi R π (qNat n₁)).den * w₁.den := by
      calc
        (kerPhi R π (qNat n₁)).num * w₂.den * w₁.den
            = ((kerPhi R π (qNat n₁)).num * w₁.den) * w₂.den := by grind
        _ ≤ (w₁.num * (kerPhi R π (qNat n₁)).den) * w₂.den := Nat.mul_le_mul_right _ h1
        _ = (w₁.num * w₂.den) * (kerPhi R π (qNat n₁)).den := by grind
        _ = (w₂.num * w₁.den) * (kerPhi R π (qNat n₁)).den := by rw [hw]
        _ = w₂.num * (kerPhi R π (qNat n₁)).den * w₁.den := by grind
    exact Nat.le_of_mul_le_mul_right hmul w₁.den_pos
  have h1_hi_w2 : qLt w₂ (kerPhi R π (qNat (n₁ + 1))) :=
    qLt_of_qLt_of_qEq (qLt_of_qLt_of_qEq h1_hi (qEq_symm (show qEq (kerPhi R π (qNat (n₁ + 1))) (kerPhi R π (qNat (n₁ + 1))) from rfl)))
      (show qEq (kerPhi R π (qNat (n₁ + 1))) (kerPhi R π (qNat (n₁ + 1))) from rfl) |> fun _ => by
        unfold qLt at h1_hi ⊢
        have hmul : w₂.num * (kerPhi R π (qNat (n₁ + 1))).den * w₁.den <
            (kerPhi R π (qNat (n₁ + 1))).num * w₂.den * w₁.den := by
          calc
            w₂.num * (kerPhi R π (qNat (n₁ + 1))).den * w₁.den
                = (w₂.num * w₁.den) * (kerPhi R π (qNat (n₁ + 1))).den := by grind
            _ = (w₁.num * w₂.den) * (kerPhi R π (qNat (n₁ + 1))).den := by rw [← hw]
            _ = (w₁.num * (kerPhi R π (qNat (n₁ + 1))).den) * w₂.den := by grind
            _ < ((kerPhi R π (qNat (n₁ + 1))).num * w₁.den) * w₂.den := Nat.mul_lt_mul_of_pos_right h1_hi w₂.den_pos
            _ = (kerPhi R π (qNat (n₁ + 1))).num * w₂.den * w₁.den := by grind
        exact Nat.lt_of_mul_lt_mul_right hmul
  have hn_eq : n₁ = n₂ := kerPhi_interval_unique R π h1_lo_w2 h1_hi_w2 h2_lo h2_hi
  have hkerNat : ∀ k : Nat, kerPhi R π (qNat k) =
      { num := kerSum R π k, den := kerSize R π 0, den_pos := kerSize_pos R π 0 } := by
    intro k
    unfold kerPhi qNat
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
  have hle1 : kerSum R π n₁ * w₁.den ≤ w₁.num * kerSize R π 0 := by
    have h := qLe_of_qLeBool h1_lo
    rw [hkerNat n₁] at h
    exact h
  have hle2 : kerSum R π n₂ * w₂.den ≤ w₂.num * kerSize R π 0 := by
    have h := qLe_of_qLeBool h2_lo
    rw [hkerNat n₂] at h
    exact h
  unfold qEq quotPhi
  dsimp only
  change (quotPhiNodeNum R π qElems n₁ * w₁.den +
      quotImageSize R π qElems (n₁ + 1) * (w₁.num * kerSize R π 0 - kerSum R π n₁ * w₁.den)) *
      (quotImageSize R π qElems 0 * kerSize R π 0 * w₂.den) =
    (quotPhiNodeNum R π qElems n₂ * w₂.den +
      quotImageSize R π qElems (n₂ + 1) * (w₂.num * kerSize R π 0 - kerSum R π n₂ * w₂.den)) *
      (quotImageSize R π qElems 0 * kerSize R π 0 * w₁.den)
  rw [hn_eq] at hle1 ⊢
  have hdiff :
      (w₁.num * kerSize R π 0 - kerSum R π n₂ * w₁.den) * w₂.den =
      (w₂.num * kerSize R π 0 - kerSum R π n₂ * w₂.den) * w₁.den := by
    rw [Nat.sub_mul, Nat.sub_mul]
    have h1 : w₁.num * kerSize R π 0 * w₂.den = w₂.num * kerSize R π 0 * w₁.den := by
      calc
        w₁.num * kerSize R π 0 * w₂.den = (w₁.num * w₂.den) * kerSize R π 0 := by grind
        _ = (w₂.num * w₁.den) * kerSize R π 0 := by rw [hw]
        _ = w₂.num * kerSize R π 0 * w₁.den := by grind
    rw [h1]
    grind
  calc
    (quotPhiNodeNum R π qElems n₂ * w₁.den +
      quotImageSize R π qElems (n₂ + 1) * (w₁.num * kerSize R π 0 - kerSum R π n₂ * w₁.den)) *
      (quotImageSize R π qElems 0 * kerSize R π 0 * w₂.den)
        = quotPhiNodeNum R π qElems n₂ * w₁.den * w₂.den * (quotImageSize R π qElems 0 * kerSize R π 0) +
          ((w₁.num * kerSize R π 0 - kerSum R π n₂ * w₁.den) * w₂.den) *
            (quotImageSize R π qElems (n₂ + 1) * (quotImageSize R π qElems 0 * kerSize R π 0)) := by grind
    _ = quotPhiNodeNum R π qElems n₂ * w₁.den * w₂.den * (quotImageSize R π qElems 0 * kerSize R π 0) +
          ((w₂.num * kerSize R π 0 - kerSum R π n₂ * w₂.den) * w₁.den) *
            (quotImageSize R π qElems (n₂ + 1) * (quotImageSize R π qElems 0 * kerSize R π 0)) := by rw [hdiff]
    _ = (quotPhiNodeNum R π qElems n₂ * w₂.den +
          quotImageSize R π qElems (n₂ + 1) * (w₂.num * kerSize R π 0 - kerSum R π n₂ * w₂.den)) *
          (quotImageSize R π qElems 0 * kerSize R π 0 * w₁.den) := by grind

private theorem herbrand_transitivity {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (u : QNN) :
    qEq (quotPhi R π qElems hqcomp (kerPhi R π u)) (herbrandPhi R u) := by
  let w := kerPhi R π u
  let n := u.num / u.den
  let rem := u.num % u.den
  have hrem_lt : rem < u.den := Nat.mod_lt u.num u.den_pos
  have h_lo_n : qLeBool (kerPhi R π (qNat n)) w = true := by
    unfold qLeBool w kerPhi qNat
    apply decide_eq_true
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    have : kerSum R π n * (kerSize R π 0 * u.den) = (kerSum R π n * u.den) * kerSize R π 0 := by grind
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h_hi_n : qLt w (kerPhi R π (qNat (n + 1))) := by
    unfold qLt w kerPhi qNat
    dsimp only
    simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.zero_mul, Nat.add_zero, kerSum]
    have hmul : rem * kerSize R π (n + 1) < u.den * kerSize R π (n + 1) :=
      Nat.mul_lt_mul_of_pos_right hrem_lt (kerSize_pos R π (n + 1))
    have hadd : kerSum R π n * u.den + rem * kerSize R π (n + 1) <
        kerSum R π n * u.den + u.den * kerSize R π (n + 1) := Nat.add_lt_add_left hmul _
    have hmul2 := Nat.mul_lt_mul_of_pos_right hadd (kerSize_pos R π 0)
    calc
      (kerSum R π n * u.den + rem * kerSize R π (n + 1)) * kerSize R π 0
          < (kerSum R π n * u.den + u.den * kerSize R π (n + 1)) * kerSize R π 0 := hmul2
      _ = (kerSum R π n + kerSize R π (n + 1)) * (kerSize R π 0 * u.den) := by grind
  have ⟨hf_lo, hf_hi⟩ := quotPhi_interval_spec R π w
  let n_found := findIntervalAux (fun k => kerPhi R π (qNat k)) w ((w.num * kerSize R π 0) / w.den + 1)
  have hn_eq : n_found = n := kerPhi_interval_unique R π hf_lo hf_hi h_lo_n h_hi_n
  have hiso0 := first_iso_counting R π qElems hqnd hqcomp 0
  have hison := first_iso_counting R π qElems hqnd hqcomp (n + 1)
  have hnode := quotPhiNodeNum_eq_lowerSum R π qElems hqnd hqcomp n
  unfold qEq quotPhi
  dsimp only
  change (quotPhiNodeNum R π qElems n_found * w.den +
      quotImageSize R π qElems (n_found + 1) * (w.num * kerSize R π 0 - kerSum R π n_found * w.den)) *
      (herbrandPhi R u).den =
    (herbrandPhi R u).num * (quotImageSize R π qElems 0 * kerSize R π 0 * w.den)
  rw [hn_eq, hnode, hiso0]
  have hw_num : w.num = kerSum R π n * u.den + rem * kerSize R π (n + 1) := rfl
  have hw_den : w.den = kerSize R π 0 * u.den := rfl
  have hdiff : w.num * kerSize R π 0 - kerSum R π n * w.den =
      rem * kerSize R π (n + 1) * kerSize R π 0 := by
    rw [hw_num, hw_den]
    have h1 : (kerSum R π n * u.den + rem * kerSize R π (n + 1)) * kerSize R π 0 =
        kerSum R π n * (kerSize R π 0 * u.den) + rem * kerSize R π (n + 1) * kerSize R π 0 := by grind
    rw [h1, Nat.add_sub_cancel_left]
  rw [hdiff, hw_den]
  unfold herbrandPhi
  dsimp only
  calc
    (lowerSum R n * (kerSize R π 0 * u.den) +
      quotImageSize R π qElems (n + 1) * (rem * kerSize R π (n + 1) * kerSize R π 0)) *
      (lowerSize R 0 * u.den)
        = (lowerSum R n * u.den +
            rem * (quotImageSize R π qElems (n + 1) * kerSize R π (n + 1))) *
          (lowerSize R 0 * (kerSize R π 0 * u.den)) := by grind
    _ = (lowerSum R n * u.den + rem * lowerSize R (n + 1)) *
          (lowerSize R 0 * (kerSize R π 0 * u.den)) := by rw [hison]

private theorem herbrand_quotient_theorem {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]
    (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) :
    (∀ n : Nat, quotImageSize R π qElems n * kerSize R π n = lowerSize R n) ∧
    (∀ u : QNN, qEq (quotPhi R π qElems hqcomp (kerPhi R π u)) (herbrandPhi R u)) ∧
    (∀ v : QNN, ∀ q : Q,
      inQuotUpper R π qElems hqcomp v q ↔ ∃ g : G, π.toFun g = q ∧ inUpper R v g) := by
  refine ⟨first_iso_counting R π qElems hqnd hqcomp,
    herbrand_transitivity R π qElems hqnd hqcomp, ?_⟩
  intro v q
  constructor
  · rintro ⟨w, hqw, u, hku, g, hpg, hlg⟩
    refine ⟨g, hpg, u, ?_, hlg⟩
    have h1 := herbrand_transitivity R π qElems hqnd hqcomp u
    have h2 := quotPhi_congr R π qElems hqcomp hku
    exact qEq_trans (qEq_symm h1) (qEq_trans h2 hqw)
  · rintro ⟨g, hpg, u, hpu, hlg⟩
    refine ⟨kerPhi R π u, ?_, u, rfl, g, hpg, hlg⟩
    exact qEq_trans (herbrand_transitivity R π qElems hqnd hqcomp u) hpu

/-! ### Part 4: Concrete `C₄ ↠ C₂` Witness -/

private theorem c4_witness :
    qEq (herbrandPhi c4Ram (qNat 1)) (qNat 1) ∧
    qEq (herbrandPhi c4Ram (qNat 3)) (qNat 2) ∧
    qEq (kerPhi c4Ram c4ToC2 (qNat 3)) (qNat 3) ∧
    qEq (quotPhi c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide) (kerPhi c4Ram c4ToC2 (qNat 3))) (qNat 2) ∧
    inUpper c4Ram ⟨3, 2, by decide⟩ C4.e2 ∧
    ¬ inUpper c4Ram ⟨3, 2, by decide⟩ C4.e1 ∧
    ¬ inQuotUpper c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide) ⟨3, 2, by decide⟩ C2.flip := by
  have hphi1 : qEq (herbrandPhi c4Ram (qNat 1)) (qNat 1) := by unfold qEq; decide
  have hphi2 : qEq (herbrandPhi c4Ram (qNat 2)) ⟨3, 2, by decide⟩ := by unfold qEq; decide
  have hphi3 : qEq (herbrandPhi c4Ram (qNat 3)) (qNat 2) := by unfold qEq; decide
  have hker3 : qEq (kerPhi c4Ram c4ToC2 (qNat 3)) (qNat 3) := by unfold qEq; decide
  have hqnd : c2Elems.Nodup := by decide
  have hqcomp : ∀ q : C2, q ∈ c2Elems := fun q => by cases q <;> decide
  have hquot3 : qEq (quotPhi c4Ram c4ToC2 c2Elems hqcomp (kerPhi c4Ram c4ToC2 (qNat 3))) (qNat 2) :=
    qEq_trans (herbrand_transitivity c4Ram c4ToC2 c2Elems hqnd hqcomp (qNat 3)) hphi3
  have hu2_e2 : inUpper c4Ram ⟨3, 2, by decide⟩ C4.e2 :=
    ⟨qNat 2, hphi2, by decide⟩
  have huniq2 : ∀ u : QNN, qEq (herbrandPhi c4Ram u) ⟨3, 2, by decide⟩ → qEq u (qNat 2) := by
    intro u hu
    have ⟨u0, _, huniq⟩ := (herbrand_bijection c4Ram).2.2.2 ⟨3, 2, by decide⟩
    exact qEq_trans (huniq u hu) (qEq_symm (huniq (qNat 2) hphi2))
  have hnot_e1 : ¬ inUpper c4Ram ⟨3, 2, by decide⟩ C4.e1 := by
    rintro ⟨u, hu, hmem⟩
    have hceil : qCeil u = qCeil (qNat 2) := qCeil_eq_of_qEq (huniq2 u hu)
    rw [hceil] at hmem
    exact absurd hmem (by decide)
  have hnot_flip : ¬ inQuotUpper c4Ram c4ToC2 c2Elems hqcomp ⟨3, 2, by decide⟩ C2.flip := by
    intro hq
    have hiff := (herbrand_quotient_theorem c4Ram c4ToC2 c2Elems hqnd hqcomp).2.2
      ⟨3, 2, by decide⟩ C2.flip
    rcases hiff.mp hq with ⟨g, hpg, u, hu, hmem⟩
    have hceil : qCeil u = qCeil (qNat 2) := qCeil_eq_of_qEq (huniq2 u hu)
    rw [hceil] at hmem
    cases g <;> simp [c4ToC2] at hpg
    · exact absurd hmem (by decide)
    · exact absurd hmem (by decide)
  exact ⟨hphi1, hphi3, hker3, hquot3, hu2_e2, hnot_e1, hnot_flip⟩

end OMA.P_mo_423339

theorem OMA.solution : type_of% @OMA.S_mo_423339.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun R => OMA.P_mo_423339.herbrand_bijection R
  · exact fun R π m s hs hmax => OMA.P_mo_423339.serre_coset_sum R π m s hs hmax
  · exact fun R π qElems hqnd hqcomp =>
      OMA.P_mo_423339.herbrand_quotient_theorem R π qElems hqnd hqcomp
  · exact OMA.P_mo_423339.c4_witness
