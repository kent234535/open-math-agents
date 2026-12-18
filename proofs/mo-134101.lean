import OMAStatements.S_mo_134101

/-!
# Proof of MathOverflow 134101: Regular Subposet Absorption, `r.o.(P)`, and Kripke-Levy Collapse

All helper definitions and lemmas are `private` and reachable from `OMA.solution`.
-/

namespace OMA.S_mo_134101

/-! ## 1. Part 1: Regular Open Algebra and Absorption Infrastructure -/

private theorem reg_isRegOpen (ℙ : ForcingPoset) (U : ℙ.P → Prop) :
    IsRegOpen ℙ (Reg ℙ U) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq hq r hrp
    exact hq r (ℙ.le_trans hrp hpq)
  · intro p hp q hqp
    rcases hp q hqp with ⟨r, hrq, hr⟩
    rcases hr r (ℙ.le_refl r) with ⟨s, hsr, hs⟩
    exact ⟨s, ℙ.le_trans hsr hrq, hs⟩

private theorem reg_mono {ℙ : ForcingPoset} {U V : ℙ.P → Prop}
    (hUV : ∀ p : ℙ.P, U p → V p) : ∀ p : ℙ.P, Reg ℙ U p → Reg ℙ V p := by
  intro p hp q hqp
  rcases hp q hqp with ⟨r, hrq, hru⟩
  exact ⟨r, hrq, hUV r hru⟩

private theorem reg_of_downClosed {ℙ : ForcingPoset} {U : ℙ.P → Prop}
    (hD : DownClosed ℙ U) {p : ℙ.P} (hp : U p) : Reg ℙ U p :=
  fun q hqp => ⟨q, ℙ.le_refl q, hD q p hqp hp⟩

private def principalRO (ℙ : ForcingPoset) (p : ℙ.P) : (ROPos ℙ).P :=
  ⟨Reg ℙ (fun r => ℙ.le r p),
    ⟨reg_isRegOpen ℙ (fun r => ℙ.le r p),
     ⟨p, fun q hqp => ⟨q, ℙ.le_refl q, hqp⟩⟩⟩⟩

private theorem principalRO_le_of_mem {ℙ : ForcingPoset} {U : (ROPos ℙ).P} {p : ℙ.P}
    (hp : U.val p) : (ROPos ℙ).le (principalRO ℙ p) U := by
  intro x hx
  apply U.property.1.2 x
  intro q hqx
  rcases hx q hqx with ⟨r, hrq, hrp⟩
  exact ⟨r, hrq, U.property.1.1 r p hrp hp⟩

private theorem roPos_compat_of_inter {ℙ : ForcingPoset} {U V : (ROPos ℙ).P} {p : ℙ.P}
    (hU : U.val p) (hV : V.val p) : Compat (ROPos ℙ) U V :=
  ⟨principalRO ℙ p, principalRO_le_of_mem hU, principalRO_le_of_mem hV⟩

private theorem self_absorbed (ℙ : ForcingPoset) : AbsorbedBy ℙ ℙ := by
  refine ⟨{
    toFun := principalRO ℙ
    mono := fun hpq => reg_mono (fun _ hr => ℙ.le_trans hr hpq)
    incompat := fun hInc ⟨W, hW1, hW2⟩ => by
      rcases W.property.2 with ⟨x, hx⟩
      rcases hW1 x hx x (ℙ.le_refl x) with ⟨r₁, hr₁x, hr₁p₁⟩
      have hr₁W : W.val r₁ := W.property.1.1 r₁ x hr₁x hx
      rcases hW2 r₁ hr₁W r₁ (ℙ.le_refl r₁) with ⟨r₂, hr₂r₁, hr₂p₂⟩
      exact hInc ⟨r₂, ℙ.le_trans hr₂r₁ hr₁p₁, hr₂p₂⟩
    maxAntichain := fun A hA U => by
      rcases U.property.2 with ⟨p, hp⟩
      rcases hA.2 p with ⟨a, ha, r, hrp, hra⟩
      exact ⟨a, ha, roPos_compat_of_inter (U.property.1.1 r p hrp hp)
        (fun q hqr => ⟨q, ℙ.le_refl q, ℙ.le_trans hqr hra⟩)⟩
  }⟩

private theorem projection_absorbed (ℙ ℚ : ForcingPoset)
    (hProj : Nonempty (ForcingProjection ℙ ℚ)) : AbsorbedBy ℚ ℙ := by
  rcases hProj with ⟨π⟩
  let emb : ℚ.P → (ROPos ℙ).P := fun q =>
    ⟨Reg ℙ (fun p => ℚ.le (π.toFun p) q),
      ⟨reg_isRegOpen ℙ _, by
        have htop : ℚ.le q (π.toFun ℙ.top) := by
          rw [π.map_top]
          exact ℚ.le_top q
        rcases π.lift ℙ.top q htop with ⟨p', _, hp'q⟩
        exact ⟨p', reg_of_downClosed (fun _ _ h1 h2 => ℚ.le_trans (π.mono h1) h2) hp'q⟩⟩⟩
  refine ⟨{
    toFun := emb
    mono := fun hq => reg_mono (fun _ hp => ℚ.le_trans hp hq)
    incompat := fun hInc ⟨W, hW1, hW2⟩ => by
      rcases W.property.2 with ⟨x, hx⟩
      rcases hW1 x hx x (ℙ.le_refl x) with ⟨r₁, hr₁x, hr₁q₁⟩
      have hr₁W : W.val r₁ := W.property.1.1 r₁ x hr₁x hx
      rcases hW2 r₁ hr₁W r₁ (ℙ.le_refl r₁) with ⟨r₂, hr₂r₁, hr₂q₂⟩
      exact hInc ⟨π.toFun r₂, ℚ.le_trans (π.mono hr₂r₁) hr₁q₁, hr₂q₂⟩
    maxAntichain := fun A hA U => by
      rcases U.property.2 with ⟨p, hp⟩
      rcases hA.2 (π.toFun p) with ⟨a, ha, q, hqπ, hqa⟩
      rcases π.lift p q hqπ with ⟨p', hp'p, hp'q⟩
      have hp'a : ℚ.le (π.toFun p') a := ℚ.le_trans hp'q hqa
      have hp'U : U.val p' := U.property.1.1 p' p hp'p hp
      have hp'e : (emb a).val p' :=
        reg_of_downClosed (fun _ _ h1 h2 => ℚ.le_trans (π.mono h1) h2) hp'a
      exact ⟨a, ha, roPos_compat_of_inter hp'U hp'e⟩
  }⟩

private def pushRO {𝔻 ℙ : ForcingPoset} (d : DenseEmbedding 𝔻 ℙ) (U : (ROPos 𝔻).P) : (ROPos ℙ).P :=
  ⟨Reg ℙ (fun p => ∃ a : 𝔻.P, U.val a ∧ ℙ.le p (d.toFun a)),
    ⟨reg_isRegOpen ℙ _, by
      rcases U.property.2 with ⟨a, ha⟩
      refine ⟨d.toFun a, reg_of_downClosed ?_ ⟨a, ha, ℙ.le_refl _⟩⟩
      rintro p q hpq ⟨b, hb, hqb⟩
      exact ⟨b, hb, ℙ.le_trans hpq hqb⟩⟩⟩

private theorem dense_transfer_absorbed (ℚ 𝔻 ℙ : ForcingPoset)
    (hAbs : AbsorbedBy ℚ 𝔻) (hDense : Nonempty (DenseEmbedding 𝔻 ℙ)) :
    AbsorbedBy ℚ ℙ := by
  rcases hAbs with ⟨e⟩
  rcases hDense with ⟨d⟩
  refine ⟨{
    toFun := fun q => pushRO d (e.toFun q)
    mono := fun hq => reg_mono (fun _ ⟨a, ha, hpa⟩ => ⟨a, e.mono hq a ha, hpa⟩)
    incompat := fun hInc ⟨W, hW1, hW2⟩ => by
      rcases W.property.2 with ⟨x, hx⟩
      rcases hW1 x hx x (ℙ.le_refl x) with ⟨p₁, hp₁x, a, ha, hp₁a⟩
      have hp₁W : W.val p₁ := W.property.1.1 p₁ x hp₁x hx
      rcases hW2 p₁ hp₁W p₁ (ℙ.le_refl p₁) with ⟨p₂, hp₂p₁, b, hb, hp₂b⟩
      have hCompatP : Compat ℙ (d.toFun a) (d.toFun b) :=
        ⟨p₂, ℙ.le_trans hp₂p₁ hp₁a, hp₂b⟩
      rcases d.compat_reflect hCompatP with ⟨c, hca, hcb⟩
      have hc1 : (e.toFun _).val c := (e.toFun _).property.1.1 c a hca ha
      have hc2 : (e.toFun _).val c := (e.toFun _).property.1.1 c b hcb hb
      exact e.incompat hInc (roPos_compat_of_inter hc1 hc2)
    maxAntichain := fun A hA W => by
      rcases W.property.2 with ⟨p, hp⟩
      rcases d.dense p with ⟨b, hbp⟩
      rcases e.maxAntichain A hA (principalRO 𝔻 b) with ⟨a, ha, V, hVb, hVa⟩
      rcases V.property.2 with ⟨c, hc⟩
      rcases hVb c hc c (𝔻.le_refl c) with ⟨c', hc'c, hc'b⟩
      have hc'ea : (e.toFun a).val c' := hVa c' (V.property.1.1 c' c hc'c hc)
      have hdc'W : W.val (d.toFun c') :=
        W.property.1.1 (d.toFun c') p (ℙ.le_trans (d.mono hc'b) hbp) hp
      have hdc'push : (pushRO d (e.toFun a)).val (d.toFun c') := by
        refine reg_of_downClosed ?_ ⟨c', hc'ea, ℙ.le_refl _⟩
        rintro x y hxy ⟨u, hu, hyu⟩
        exact ⟨u, hu, ℙ.le_trans hxy hyu⟩
      exact ⟨a, ha, roPos_compat_of_inter hdc'W hdc'push⟩
  }⟩

private theorem absorbed_preserves_cc (ℚ ℙ : ForcingPoset) (K : Type)
    (hAbs : AbsorbedBy ℚ ℙ) (hCC : HasCC ℙ K) : HasCC ℚ K := by
  rcases hAbs with ⟨e⟩
  rintro ⟨f, hf⟩
  apply hCC
  refine ⟨fun i => Classical.choose (e.toFun (f i)).property.2, fun i j hij ⟨r, hri, hrj⟩ => ?_⟩
  have h1 : (e.toFun (f i)).val r :=
    (e.toFun (f i)).property.1.1 r _ hri (Classical.choose_spec (e.toFun (f i)).property.2)
  have h2 : (e.toFun (f j)).val r :=
    (e.toFun (f j)).property.1.1 r _ hrj (Classical.choose_spec (e.toFun (f j)).property.2)
  exact e.incompat (hf i j hij) (roPos_compat_of_inter h1 h2)

/-! ## 2. Part 2: Kripke-Levy Absorption Theorem -/

private def SeqPoset (D : Type) : ForcingPoset where
  P := List D
  le := fun s t => ∃ u : List D, u ++ t = s
  le_refl := fun s => ⟨[], rfl⟩
  le_trans := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ =>
    ⟨u₁ ++ u₂, by rw [List.append_assoc, h₂, h₁]⟩
  top := []
  le_top := fun s => ⟨s, List.append_nil s⟩

private noncomputable def track {ℚ : ForcingPoset} {D : Type} (φ : D → ℚ.P) : List D → ℚ.P
  | [] => ℚ.top
  | d :: s =>
      let cur := track φ s
      @ite _ (ℚ.le (φ d) cur) (Classical.propDecidable _) (φ d) cur

private theorem track_cons_le {ℚ : ForcingPoset} {D : Type} (φ : D → ℚ.P)
    (d : D) (s : List D) : ℚ.le (track φ (d :: s)) (track φ s) := by
  dsimp only [track]
  by_cases h : ℚ.le (φ d) (track φ s)
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    exact ℚ.le_refl _

private theorem track_append_le {ℚ : ForcingPoset} {D : Type} (φ : D → ℚ.P) :
    ∀ (u t : List D), ℚ.le (track φ (u ++ t)) (track φ t)
  | [], _ => ℚ.le_refl _
  | d :: u, t => ℚ.le_trans (track_cons_le φ d (u ++ t)) (track_append_le φ u t)

private noncomputable def trackProjection {ℚ : ForcingPoset} {D : Type} (φ : D → ℚ.P)
    (hSurj : ∀ q : ℚ.P, ∃ d : D, φ d = q) : ForcingProjection (SeqPoset D) ℚ where
  toFun := track φ
  mono := fun ⟨u, hu⟩ => by
    rw [← hu]
    exact track_append_le φ u _
  map_top := rfl
  lift := fun s q hq => by
    rcases hSurj q with ⟨d, hd⟩
    refine ⟨d :: s, ⟨[d], rfl⟩, ?_⟩
    dsimp only [track]
    have hqd : ℚ.le (φ d) (track φ s) := by rw [hd]; exact hq
    rw [if_pos hqd, hd]
    exact ℚ.le_refl q

private def revGetOpt {D : Type} : List D → Nat → Option D
  | [], _ => none
  | d :: rest, n => if rest.length = n then some d else revGetOpt rest n

private theorem revGetOpt_none_of_ge {D : Type} :
    ∀ (s : List D) (n : Nat), s.length ≤ n → revGetOpt s n = none
  | [], _, _ => rfl
  | _ :: rest, n, hn => by
      dsimp only [revGetOpt, List.length] at hn ⊢
      have hne : rest.length ≠ n := by omega
      rw [if_neg hne]
      exact revGetOpt_none_of_ge rest n (by omega)

private theorem revGetOpt_append_right {D : Type} :
    ∀ (u t : List D) (n : Nat), n < t.length → revGetOpt (u ++ t) n = revGetOpt t n
  | [], _, _, _ => rfl
  | _ :: u, t, n, hn => by
      dsimp only [List.cons_append, revGetOpt]
      have hne : (u ++ t).length ≠ n := by
        rw [List.length_append]
        omega
      rw [if_neg hne]
      exact revGetOpt_append_right u t n hn

private theorem revGetOpt_some_lt {D : Type} :
    ∀ {s : List D} {n : Nat} {d : D}, revGetOpt s n = some d → n < s.length
  | [], _, _, h => nomatch h
  | _ :: rest, n, d, h => by
      dsimp only [revGetOpt] at h
      by_cases heq : rest.length = n
      · dsimp only [List.length]; omega
      · rw [if_neg heq] at h
        have hlt := revGetOpt_some_lt h
        dsimp only [List.length]; omega

private theorem revGetOpt_eq_suffix {D : Type} :
    ∀ (s₂ s₁ : List D), s₁.length ≤ s₂.length →
      (∀ n : Nat, n < s₁.length → revGetOpt s₁ n = revGetOpt s₂ n) →
      ∃ u : List D, u ++ s₁ = s₂
  | [], s₁, hle, _ => by
      cases s₁ with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ => dsimp only [List.length] at hle; omega
  | d :: rest, s₁, hle, hEq => by
      by_cases hlen : s₁.length = (d :: rest).length
      · cases s₁ with
        | nil => dsimp only [List.length] at hlen; omega
        | cons d₁ rest₁ =>
            have hrl : rest₁.length = rest.length := by
              dsimp only [List.length] at hlen; omega
            have hd : d₁ = d := by
              have h0 := hEq rest₁.length (by dsimp only [List.length]; omega)
              dsimp only [revGetOpt] at h0
              rw [if_pos rfl, if_pos hrl.symm] at h0
              exact Option.some.inj h0
            have hrest : ∀ n : Nat, n < rest₁.length → revGetOpt rest₁ n = revGetOpt rest n := by
              intro n hn
              have h0 := hEq n (by dsimp only [List.length]; omega)
              dsimp only [revGetOpt] at h0
              have hne1 : rest₁.length ≠ n := by omega
              have hne2 : rest.length ≠ n := by omega
              rw [if_neg hne1, if_neg hne2] at h0
              exact h0
            rcases revGetOpt_eq_suffix rest rest₁ (by omega) hrest with ⟨u, hu⟩
            have huNil : u = [] := by
              have hlu := congrArg List.length hu
              rw [List.length_append] at hlu
              cases u with
              | nil => rfl
              | cons _ _ => dsimp only [List.length] at hlu; omega
            subst huNil
            dsimp only [List.nil_append] at hu
            subst hu
            subst hd
            exact ⟨[], rfl⟩
      · have hle' : s₁.length ≤ rest.length := by
          dsimp only [List.length] at hle hlen; omega
        have hEq' : ∀ n : Nat, n < s₁.length → revGetOpt s₁ n = revGetOpt rest n := by
          intro n hn
          have h0 := hEq n hn
          dsimp only [revGetOpt] at h0
          have hne : rest.length ≠ n := by omega
          rw [if_neg hne] at h0
          exact h0
        rcases revGetOpt_eq_suffix rest s₁ hle' hEq' with ⟨u, hu⟩
        exact ⟨d :: u, by dsimp only [List.cons_append]; rw [hu]⟩

private def mkSeq {D : Type} (f : Nat → Option D) (d0 : D) : Nat → List D
  | 0 => []
  | k + 1 => (match f k with | some d => d | none => d0) :: mkSeq f d0 k

private theorem mkSeq_length {D : Type} (f : Nat → Option D) (d0 : D) :
    ∀ k : Nat, (mkSeq f d0 k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (mkSeq_length f d0 k)

private theorem revGetOpt_mkSeq {D : Type} (f : Nat → Option D) (d0 : D) :
    ∀ (k n : Nat), n < k →
      revGetOpt (mkSeq f d0 k) n = some (match f n with | some d => d | none => d0)
  | 0, _, hn => False.elim (Nat.not_lt_zero _ hn)
  | k + 1, n, hn => by
      dsimp only [mkSeq, revGetOpt]
      rw [mkSeq_length]
      by_cases hkn : k = n
      · subst hkn
        rw [if_pos rfl]
      · rw [if_neg hkn]
        exact revGetOpt_mkSeq f d0 k n (by omega)

private def seqToColDense {D : Type} (hD : Nonempty D) :
    DenseEmbedding (SeqPoset D) (ColOmega D) where
  toFun := fun s => ⟨revGetOpt s, ⟨s.length, revGetOpt_none_of_ge s⟩⟩
  mono := fun {s₁ s₂} ⟨u, hu⟩ n d h => by
    have hlt := revGetOpt_some_lt h
    dsimp only at h ⊢
    rw [← hu, revGetOpt_append_right u s₂ n hlt]
    exact h
  compat_reflect := fun {s₁ s₂} ⟨p, hp₁, hp₂⟩ => by
    have hAgree : ∀ n : Nat, n < s₁.length → n < s₂.length → revGetOpt s₁ n = revGetOpt s₂ n := by
      intro n hn₁ hn₂
      have h1 : ∃ d₁ : D, revGetOpt s₁ n = some d₁ := by
        cases h : revGetOpt s₁ n with
        | some d₁ => exact ⟨d₁, rfl⟩
        | none =>
            exfalso
            have : ∀ (s : List D) (k : Nat), k < s.length → revGetOpt s k ≠ none := by
              intro s
              induction s with
              | nil => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
              | cons a rest ih =>
                  intro k hk
                  dsimp only [revGetOpt]
                  by_cases hkr : rest.length = k
                  · rw [if_pos hkr]; exact fun h0 => nomatch h0
                  · rw [if_neg hkr]; exact ih k (by dsimp only [List.length] at hk; omega)
            exact this s₁ n hn₁ h
      have h2 : ∃ d₂ : D, revGetOpt s₂ n = some d₂ := by
        cases h : revGetOpt s₂ n with
        | some d₂ => exact ⟨d₂, rfl⟩
        | none =>
            exfalso
            have : ∀ (s : List D) (k : Nat), k < s.length → revGetOpt s k ≠ none := by
              intro s
              induction s with
              | nil => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
              | cons a rest ih =>
                  intro k hk
                  dsimp only [revGetOpt]
                  by_cases hkr : rest.length = k
                  · rw [if_pos hkr]; exact fun h0 => nomatch h0
                  · rw [if_neg hkr]; exact ih k (by dsimp only [List.length] at hk; omega)
            exact this s₂ n hn₂ h
      rcases h1 with ⟨d₁, hd₁⟩
      rcases h2 with ⟨d₂, hd₂⟩
      have hp1 : p.fn n = some d₁ := hp₁ n d₁ hd₁
      have hp2 : p.fn n = some d₂ := hp₂ n d₂ hd₂
      rw [hd₁, hd₂, ← hp1, hp2]
    by_cases hle : s₁.length ≤ s₂.length
    · rcases revGetOpt_eq_suffix s₂ s₁ hle (fun n hn => hAgree n hn (by omega)) with ⟨u, hu⟩
      exact ⟨s₂, ⟨u, hu⟩, ⟨[], rfl⟩⟩
    · rcases revGetOpt_eq_suffix s₁ s₂ (by omega)
        (fun n hn => (hAgree n (by omega) hn).symm) with ⟨u, hu⟩
      exact ⟨s₁, ⟨[], rfl⟩, ⟨u, hu⟩⟩
  dense := fun p => by
    rcases hD with ⟨d0⟩
    rcases p.finite with ⟨B, hB⟩
    refine ⟨mkSeq p.fn d0 B, fun n d hnd => ?_⟩
    have hnB : n < B := by
      by_cases hge : B ≤ n
      · rw [hB n hge] at hnd
        exact nomatch hnd
      · omega
    dsimp only
    rw [revGetOpt_mkSeq p.fn d0 B n hnB, hnd]

private theorem kripke_levy_absorbed (ℚ : ForcingPoset) (D : Type) (φ : D → ℚ.P)
    (hSurj : ∀ q : ℚ.P, ∃ d : D, φ d = q) : AbsorbedBy ℚ (ColOmega D) := by
  rcases hSurj ℚ.top with ⟨d0, _⟩
  have hSeq : AbsorbedBy ℚ (SeqPoset D) :=
    projection_absorbed (SeqPoset D) ℚ ⟨trackProjection φ hSurj⟩
  exact dense_transfer_absorbed ℚ (SeqPoset D) (ColOmega D) hSeq ⟨seqToColDense ⟨d0⟩⟩

private theorem colOmega_dense_range (D : Type) (d : D) :
    IsDense (ColOmega D) (fun (p : ColCond D) => ∃ n : Nat, p.fn n = some d) := by
  intro p
  rcases p.finite with ⟨B, hB⟩
  let q : ColCond D := {
    fn := fun n => if n = B then some d else p.fn n
    finite := ⟨B + 1, fun n hn => by
      have hne : n ≠ B := by omega
      rw [if_neg hne]
      exact hB n (by omega)⟩
  }
  refine ⟨q, fun n x hnx => ?_, ⟨B, by dsimp only [q]; rw [if_pos rfl]⟩⟩
  dsimp only [q]
  by_cases hnB : n = B
  · subst hnB
    rw [hB n (Nat.le_refl n)] at hnx
    exact nomatch hnx
  · rw [if_neg hnB]
    exact hnx

private theorem colOmega_dense_dom (D : Type) (hD : Nonempty D) (n : Nat) :
    IsDense (ColOmega D) (fun (p : ColCond D) => ∃ d : D, p.fn n = some d) := by
  rcases hD with ⟨d0⟩
  intro p
  cases h : p.fn n with
  | some d => exact ⟨p, (ColOmega D).le_refl p, ⟨d, h⟩⟩
  | none =>
      rcases p.finite with ⟨B, hB⟩
      let q : ColCond D := {
        fn := fun m => if m = n then some d0 else p.fn m
        finite := ⟨B + n + 1, fun m hm => by
          have hne : m ≠ n := by omega
          rw [if_neg hne]
          exact hB m (by omega)⟩
      }
      refine ⟨q, fun m x hmx => ?_, ⟨d0, by dsimp only [q]; rw [if_pos rfl]⟩⟩
      dsimp only [q]
      by_cases hmn : m = n
      · subst hmn
        rw [h] at hmx
        exact nomatch hmx
      · rw [if_neg hmn]
        exact hmx

private theorem colOmega_antichain (D : Type) :
    ∃ f : D → (ColOmega D).P, IsIndexedAntichain (ColOmega D) f := by
  let f : D → ColCond D := fun d => {
    fn := fun n => if n = 0 then some d else none
    finite := ⟨1, fun n hn => by
      have hne : n ≠ 0 := by omega
      rw [if_neg hne]⟩
  }
  refine ⟨f, fun d₁ d₂ hne ⟨r, hr₁, hr₂⟩ => ?_⟩
  have h1 : r.fn 0 = some d₁ := hr₁ 0 d₁ rfl
  have h2 : r.fn 0 = some d₂ := hr₂ 0 d₂ rfl
  rw [h1] at h2
  exact hne (Option.some.inj h2)

/-! ## 3. Part 3: Finite-Support Product Absorption -/

private noncomputable def factorProjection {I : Type} (Q : I → ForcingPoset) (i₀ : I) :
    ForcingProjection (FinSuppProd Q) (Q i₀) where
  toFun := fun p => p.coord i₀
  mono := fun h => h i₀
  map_top := rfl
  lift := fun p q hq => by
    classical
    rcases p.finite with ⟨supp, hsupp⟩
    let p' : ProdCond Q := {
      coord := fun i => if h : i = i₀ then h ▸ q else p.coord i
      finite := ⟨i₀ :: supp, fun i hi => by
        have hne : i ≠ i₀ := fun h => hi (h ▸ List.mem_cons_self)
        rw [dif_neg hne]
        exact hsupp i (fun hmem => hi (List.mem_cons_of_mem i₀ hmem))⟩
    }
    refine ⟨p', fun i => ?_, ?_⟩
    · dsimp only [p']
      by_cases hi : i = i₀
      · subst hi
        rw [dif_pos rfl]
        exact hq
      · rw [dif_neg hi]
        exact (Q i).le_refl _
    · dsimp only [p']
      rw [dif_pos rfl]
      exact (Q i₀).le_refl q

private theorem finSuppProd_factor_absorbed (I : Type) (Q : I → ForcingPoset) (i : I) :
    AbsorbedBy (Q i) (FinSuppProd Q) :=
  projection_absorbed (FinSuppProd Q) (Q i) ⟨factorProjection Q i⟩

/-! ## 4. Part 4: Concrete Separation via c.c.c. Obstruction and Cantor's Theorem -/

private def optBoolDigit : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

private def digitToOptBool : Nat → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

private theorem digit_roundtrip (o : Option Bool) :
    digitToOptBool (optBoolDigit o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

private def enc3 (f : Nat → Option Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => enc3 f k + optBoolDigit (f k) * 3 ^ k

private theorem enc3_lt_pow (f : Nat → Option Bool) :
    ∀ k : Nat, enc3 f k < 3 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
      have ih := enc3_lt_pow f k
      have hd : optBoolDigit (f k) ≤ 2 := by
        cases f k with
        | none => exact Nat.zero_le 2
        | some b => cases b <;> dsimp only [optBoolDigit] <;> omega
      dsimp only [enc3]
      have hmul : optBoolDigit (f k) * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right (3 ^ k) hd
      have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
      omega

private theorem enc3_div_mod (f : Nat → Option Bool) :
    ∀ (B k : Nat), k < B → (enc3 f B / 3 ^ k) % 3 = optBoolDigit (f k)
  | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | B + 1, k, hk => by
      dsimp only [enc3]
      by_cases hBk : B = k
      · subst hBk
        have hlt := enc3_lt_pow f B
        have hpos : 0 < 3 ^ B := Nat.pow_pos (by omega)
        have hdiv : (enc3 f B + optBoolDigit (f B) * 3 ^ B) / 3 ^ B =
            enc3 f B / 3 ^ B + optBoolDigit (f B) := by
          rw [Nat.add_mul_div_right _ _ hpos]
        rw [hdiv, Nat.div_eq_of_lt hlt, Nat.zero_add]
        have hd : optBoolDigit (f B) < 3 := by
          cases f B with
          | none => exact Nat.zero_lt_succ 2
          | some b => cases b <;> dsimp only [optBoolDigit] <;> omega
        exact Nat.mod_eq_of_lt hd
      · have hkB : k < B := by omega
        have hpos : 0 < 3 ^ k := Nat.pow_pos (by omega)
        have hpow : 3 ^ B = 3 ^ (B - k) * 3 ^ k := by
          rw [← Nat.pow_add]
          congr 1
          omega
        have hmul : optBoolDigit (f B) * 3 ^ B =
            (optBoolDigit (f B) * 3 ^ (B - k)) * 3 ^ k := by
          rw [hpow, Nat.mul_assoc]
        rw [hmul, Nat.add_mul_div_right _ _ hpos]
        have h3 : 3 ^ (B - k) = 3 ^ (B - k - 1) * 3 := by
          have hsub : B - k = (B - k - 1) + 1 := by omega
          exact (congrArg (3 ^ ·) hsub).trans (Nat.pow_succ 3 (B - k - 1))
        rw [h3, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
        exact enc3_div_mod f B k hkB

private theorem nat_lt_pow3 : ∀ n : Nat, n < 3 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
      have ih := nat_lt_pow3 n
      have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
      omega

private def dec3 (m : Nat) : ColCond Bool where
  fn := fun k => digitToOptBool ((m / 3 ^ k) % 3)
  finite := ⟨m, fun k hk => by
    have hlt : m < 3 ^ k := Nat.lt_of_lt_of_le (nat_lt_pow3 m) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.div_eq_of_lt hlt]
    rfl⟩

private theorem dec3_enc3 (p : ColCond Bool) (B : Nat) (hB : ∀ n : Nat, B ≤ n → p.fn n = none) :
    dec3 (enc3 p.fn B) = p := by
  cases p with
  | mk fn fin =>
    dsimp only [dec3] at hB ⊢
    congr 1
    funext k
    by_cases hkB : k < B
    · rw [enc3_div_mod fn B k hkB, digit_roundtrip]
    · have hge : B ≤ k := by omega
      have hlt : enc3 fn B < 3 ^ k :=
        Nat.lt_of_lt_of_le (enc3_lt_pow fn B) (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.div_eq_of_lt hlt, hB k hge]
      rfl

private noncomputable def colBoolEnc (p : ColCond Bool) : Nat :=
  enc3 p.fn (Classical.choose p.finite)

private theorem dec3_colBoolEnc (p : ColCond Bool) : dec3 (colBoolEnc p) = p :=
  dec3_enc3 p (Classical.choose p.finite) (Classical.choose_spec p.finite)

private theorem cantor_no_inj : ¬ ∃ g : (Nat → Bool) → Nat, ∀ x y, g x = g y → x = y := by
  rintro ⟨g, hg⟩
  classical
  let diag : Nat → Bool := fun n =>
    if h : ∃ x : Nat → Bool, g x = n then !(Classical.choose h n) else false
  let m : Nat := g diag
  have hex : ∃ x : Nat → Bool, g x = m := ⟨diag, rfl⟩
  have hxeq : Classical.choose hex = diag := hg _ _ (Classical.choose_spec hex)
  have hval : diag m = !(diag m) := by
    change (if h : ∃ x : Nat → Bool, g x = m then !(Classical.choose h m) else false) = !(diag m)
    rw [dif_pos hex, hxeq]
  cases h : diag m <;> rw [h] at hval <;> exact Bool.noConfusion hval

private theorem colBool_absorbed_by_colCantor :
    AbsorbedBy (ColOmega Bool) (ColOmega (Nat → Bool)) := by
  classical
  let ψ : (Nat → Bool) → Nat := fun f =>
    if h : ∃ n : Nat, f n = true then Classical.choose h else 0
  let φ : (Nat → Bool) → (ColOmega Bool).P := fun f => dec3 (ψ f)
  apply kripke_levy_absorbed (ColOmega Bool) (Nat → Bool) φ
  intro p
  let m : Nat := colBoolEnc p
  let ind : Nat → Bool := fun k => decide (k = m)
  refine ⟨ind, ?_⟩
  have hex : ∃ n : Nat, ind n = true := ⟨m, by dsimp only [ind]; simp only [decide_eq_true_eq]⟩
  have hch : Classical.choose hex = m := by
    have hsp := Classical.choose_spec hex
    dsimp only [ind] at hsp
    exact of_decide_eq_true hsp
  dsimp only [φ, ψ]
  rw [dif_pos hex, hch]
  exact dec3_colBoolEnc p

private theorem not_colCantor_absorbed_by_colBool :
    ¬ AbsorbedBy (ColOmega (Nat → Bool)) (ColOmega Bool) := by
  intro hAbs
  have hCCBool : HasCC (ColOmega Bool) (Nat → Bool) := by
    rintro ⟨f, hf⟩
    apply cantor_no_inj
    refine ⟨fun x => colBoolEnc (f x), fun x y hxy => ?_⟩
    by_cases heq : x = y
    · exact heq
    · exfalso
      have hfeq : f x = f y := by
        dsimp only at hxy
        rw [← dec3_colBoolEnc (f x), ← dec3_colBoolEnc (f y), hxy]
      exact hf x y heq ⟨f x, (ColOmega Bool).le_refl _, by rw [← hfeq]; exact (ColOmega Bool).le_refl _⟩
  have hCCCantor : HasCC (ColOmega (Nat → Bool)) (Nat → Bool) :=
    absorbed_preserves_cc (ColOmega (Nat → Bool)) (ColOmega Bool) (Nat → Bool) hAbs hCCBool
  exact hCCCantor (colOmega_antichain (Nat → Bool))

end OMA.S_mo_134101

theorem OMA.solution : type_of% @OMA.S_mo_134101.main :=
  ⟨⟨OMA.S_mo_134101.self_absorbed,
    OMA.S_mo_134101.projection_absorbed,
    OMA.S_mo_134101.dense_transfer_absorbed,
    OMA.S_mo_134101.absorbed_preserves_cc⟩,
   ⟨OMA.S_mo_134101.kripke_levy_absorbed,
    OMA.S_mo_134101.colOmega_dense_range,
    OMA.S_mo_134101.colOmega_dense_dom,
    OMA.S_mo_134101.colOmega_antichain⟩,
   ⟨OMA.S_mo_134101.finSuppProd_factor_absorbed,
    fun _ Q D φ hSurj => OMA.S_mo_134101.kripke_levy_absorbed (OMA.S_mo_134101.FinSuppProd Q) D φ hSurj⟩,
   ⟨OMA.S_mo_134101.colBool_absorbed_by_colCantor,
    OMA.S_mo_134101.not_colCantor_absorbed_by_colBool⟩⟩
