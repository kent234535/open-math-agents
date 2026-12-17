import OMAStatements.S_mo_476742
import Mathlib.SetTheory.Ordinal.Principal

namespace OMA.P_mo_476742

open OMA.S_mo_476742

private lemma signSeq_ext {s t : SignSeq} (hlen : s.len = t.len)
    (hval : ∀ ξ (h1 : ξ < s.len) (h2 : ξ < t.len), s.val ξ h1 = t.val ξ h2) :
    s = t := by
  cases s with
  | mk l1 v1 =>
    cases t with
    | mk l2 v2 =>
      dsimp only at hlen
      subst hlen
      congr 1
      funext ξ h1
      exact hval ξ h1 h1

private lemma trunc_eq_self {α : Ordinal.{0}} {s : SignSeq} (h : s.len ≤ α) :
    trunc α s = s := by
  apply signSeq_ext
  · exact min_eq_right h
  · intro ξ h1 _
    rfl

private lemma sub_lt_of_add_lt {a b ξ : Ordinal.{0}} (hle : a ≤ ξ) (hlt : ξ < a + b) :
    ξ - a < b := by
  have h1 : a + (ξ - a) < a + b := by
    rwa [Ordinal.add_sub_cancel_of_le hle]
  exact (add_lt_add_iff_left a).mp h1

private lemma append_val_left {s t : SignSeq} {ξ : Ordinal.{0}}
    (hξ : ξ < (append s t).len) (h : ξ < s.len) :
    (append s t).val ξ hξ = s.val ξ h := by
  change (if h' : ξ < s.len then s.val ξ h'
    else if h'' : ξ - s.len < t.len then t.val (ξ - s.len) h'' else false) = s.val ξ h
  rw [dif_pos h]

private lemma append_val_right {s t : SignSeq} {ξ : Ordinal.{0}}
    (hξ : ξ < (append s t).len) (hle : s.len ≤ ξ) :
    (append s t).val ξ hξ = t.val (ξ - s.len) (sub_lt_of_add_lt hle hξ) := by
  have hnot : ¬ ξ < s.len := not_lt_of_ge hle
  have hsub : ξ - s.len < t.len := sub_lt_of_add_lt hle hξ
  change (if h' : ξ < s.len then s.val ξ h'
    else if h'' : ξ - s.len < t.len then t.val (ξ - s.len) h'' else false) =
      t.val (ξ - s.len) hsub
  rw [dif_neg hnot, dif_pos hsub]

private lemma eps_add_principal {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    Ordinal.IsPrincipal (· + ·) α := by
  rw [← hα]
  exact Ordinal.isPrincipal_add_omega0_opow α

private lemma eps_mul_principal {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    Ordinal.IsPrincipal (· * ·) α := by
  have h2 : Ordinal.omega0 ^ (Ordinal.omega0 ^ α) = α := by rw [hα, hα]
  rw [← h2]
  exact Ordinal.isPrincipal_mul_omega0_opow_opow α

private lemma eps_gt_one {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    1 < α := by
  by_contra hle
  push Not at hle
  have h01 : α = 0 ∨ α = 1 := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (Order.lt_one_iff.mp hlt)
  rcases h01 with rfl | rfl
  · simp at hα
  · rw [Ordinal.opow_one] at hα
    exact ne_of_gt Ordinal.one_lt_omega0 hα

private lemma eps_gt_omega0 {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    Ordinal.omega0 < α := by
  have h1 : 1 < α := eps_gt_one hα
  calc
    Ordinal.omega0 = Ordinal.omega0 ^ (1 : Ordinal.{0}) := (Ordinal.opow_one _).symm
    _ < Ordinal.omega0 ^ α := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h1
    _ = α := hα

private lemma eps_isSuccLimit {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) :
    Order.IsSuccLimit α := by
  have h1 : 1 < α := eps_gt_one hα
  exact Ordinal.isSuccLimit_of_isPrincipal_add h1 (eps_add_principal hα)

private lemma eps_opow_lt {α β : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) (hβ : β < α) :
    Ordinal.omega0 ^ β < α := by
  rw [← hα]
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hβ

private lemma eps_add_eq_self {α β : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α) (hβ : β < α) :
    β + α = α := by
  exact (Ordinal.isPrincipal_add_iff_add_left_eq_self.mp (eps_add_principal hα)) β hβ

private lemma cumLen_zero (f : Ordinal.{0} → SignSeq) : cumLen f 0 = 0 := by
  unfold cumLen
  exact Ordinal.limitRecOn_zero _ _ _

private lemma cumLen_succ (f : Ordinal.{0} → SignSeq) (ι : Ordinal.{0}) :
    cumLen f (Order.succ ι) = cumLen f ι + (f ι).len := by
  unfold cumLen
  rw [Order.succ_eq_add_one]
  exact Ordinal.limitRecOn_add_one ι _ _ _

private lemma cumLen_limit (f : Ordinal.{0} → SignSeq) {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) :
    cumLen f μ = ⨆ ι : Set.Iio μ, cumLen f ι.1 := by
  unfold cumLen
  exact Ordinal.limitRecOn_limit μ _ _ _ hμ

private lemma cumLen_mono (f : Ordinal.{0} → SignSeq) : Monotone (cumLen f) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    have ha : a = 0 := le_antisymm hab zero_le
    rw [ha]
  | add_one b ih =>
    rw [← Order.succ_eq_add_one] at hab ⊢
    rcases Order.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · exact le_rfl
    · rw [cumLen_succ]
      exact le_trans (ih hle) le_self_add
  | limit μ hμ ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [cumLen_limit f hμ]
      exact le_ciSup Ordinal.bddAbove_of_small (⟨a, hlt⟩ : Set.Iio μ)

private lemma cumLen_le_mul (f : Ordinal.{0} → SignSeq) (M : Ordinal.{0}) :
    ∀ γ : Ordinal.{0}, (∀ ι < γ, (f ι).len ≤ M) → cumLen f γ ≤ M * γ := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [cumLen_zero, mul_zero]
  | add_one γ ih =>
    intro h
    rw [← Order.succ_eq_add_one, cumLen_succ, Order.succ_eq_add_one, mul_add, mul_one]
    have h1 : cumLen f γ ≤ M * γ := ih (fun ι hι => h ι (lt_trans hι (Order.lt_succ γ)))
    have h2 : (f γ).len ≤ M := h γ (Order.lt_succ γ)
    exact add_le_add h1 h2
  | limit μ hμ ih =>
    intro h
    rw [cumLen_limit f hμ]
    have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    refine ciSup_le ?_
    rintro ⟨ι, hι⟩
    have h1 : cumLen f ι ≤ M * ι := ih ι hι (fun j hj => h j (lt_trans hj hι))
    exact le_trans h1 (by gcongr; exact le_of_lt hι)

private lemma le_cumLen (f : Ordinal.{0} → SignSeq) :
    ∀ γ : Ordinal.{0}, (∀ ι < γ, 1 ≤ (f ι).len) → γ ≤ cumLen f γ := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _
    exact zero_le
  | add_one γ ih =>
    intro h
    rw [← Order.succ_eq_add_one, cumLen_succ, Order.succ_eq_add_one]
    have h1 : γ ≤ cumLen f γ := ih (fun ι hι => h ι (lt_trans hι (Order.lt_succ γ)))
    have h2 : 1 ≤ (f γ).len := h γ (Order.lt_succ γ)
    exact add_le_add h1 h2
  | limit μ hμ ih =>
    intro h
    rw [cumLen_limit f hμ]
    have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    have hsup : ⨆ ι : Set.Iio μ, ι.1 = μ := by
      apply le_antisymm
      · exact ciSup_le fun ι => le_of_lt ι.2
      · by_contra hlt
        push Not at hlt
        have hsucc : Order.succ (⨆ ι : Set.Iio μ, ι.1) < μ := hμ.succ_lt hlt
        have hle : Order.succ (⨆ ι : Set.Iio μ, ι.1) ≤ ⨆ ι : Set.Iio μ, ι.1 :=
          le_ciSup Ordinal.bddAbove_of_small (⟨Order.succ (⨆ ι : Set.Iio μ, ι.1), hsucc⟩ : Set.Iio μ)
        exact not_lt_of_ge hle (Order.lt_succ _)
    calc
      μ = ⨆ ι : Set.Iio μ, ι.1 := hsup.symm
      _ ≤ ⨆ ι : Set.Iio μ, cumLen f ι.1 := by
        refine ciSup_le ?_
        rintro ⟨ι, hι⟩
        have h1 : ι ≤ cumLen f ι := ih ι hι (fun j hj => h j (lt_trans hj hι))
        exact le_trans h1 (le_ciSup (f := fun j : Set.Iio μ => cumLen f j.1) Ordinal.bddAbove_of_small ⟨ι, hι⟩)

private lemma exists_lt_of_lt_cumLen (f : Ordinal.{0} → SignSeq) {ξ : Ordinal.{0}} :
    ∀ γ : Ordinal.{0}, ξ < cumLen f γ → ∃ ι < γ, ξ < cumLen f (Order.succ ι) := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [cumLen_zero]
    intro h
    exact (not_lt_of_ge zero_le h).elim
  | add_one γ ih =>
    intro h
    rw [← Order.succ_eq_add_one] at h ⊢
    by_cases h' : ξ < cumLen f γ
    · obtain ⟨ι, hι, hξ⟩ := ih h'
      exact ⟨ι, lt_trans hι (Order.lt_succ γ), hξ⟩
    · exact ⟨γ, Order.lt_succ γ, h⟩
  | limit μ hμ ih =>
    intro h
    rw [cumLen_limit f hμ] at h
    have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    obtain ⟨⟨ι, hι⟩, hξ⟩ := exists_lt_of_lt_ciSup h
    obtain ⟨j, hj, hξj⟩ := ih ι hι hξ
    exact ⟨j, lt_trans hj hι, hξj⟩

private lemma blockIdx_spec (f : Ordinal.{0} → SignSeq) {γ ξ : Ordinal.{0}}
    (hξ : ξ < cumLen f γ) :
    blockIdx f ξ < γ ∧
    cumLen f (blockIdx f ξ) ≤ ξ ∧
    ξ < cumLen f (Order.succ (blockIdx f ξ)) := by
  let S : Set Ordinal.{0} := {ι : Ordinal.{0} | ξ < cumLen f (Order.succ ι)}
  obtain ⟨ι₀, hι₀γ, hι₀S⟩ := exists_lt_of_lt_cumLen f γ hξ
  have hne : S.Nonempty := ⟨ι₀, hι₀S⟩
  have hmem : sInf S ∈ S := csInf_mem hne
  have hle0 : sInf S ≤ ι₀ := csInf_le' hι₀S
  have hltγ : blockIdx f ξ < γ := lt_of_le_of_lt hle0 hι₀γ
  have hlt_succ : ξ < cumLen f (Order.succ (blockIdx f ξ)) := hmem
  have hle_cum : cumLen f (blockIdx f ξ) ≤ ξ := by
    by_contra hgt
    push Not at hgt
    obtain ⟨j, hj, hjS⟩ := exists_lt_of_lt_cumLen f (blockIdx f ξ) hgt
    have hle : blockIdx f ξ ≤ j := csInf_le' hjS
    exact not_lt_of_ge hle hj
  exact ⟨hltγ, hle_cum, hlt_succ⟩

private lemma blockIdx_unique (f : Ordinal.{0} → SignSeq) {ξ β : Ordinal.{0}}
    (hle : cumLen f β ≤ ξ) (hlt : ξ < cumLen f (Order.succ β)) :
    blockIdx f ξ = β := by
  have hspec := blockIdx_spec f hlt
  rcases lt_trichotomy (blockIdx f ξ) β with h1 | h2 | h3
  · have hs : Order.succ (blockIdx f ξ) ≤ β := Order.succ_le_of_lt h1
    have hle' : cumLen f (Order.succ (blockIdx f ξ)) ≤ ξ :=
      le_trans (cumLen_mono f hs) hle
    exact (not_lt_of_ge hle' hspec.2.2).elim
  · exact h2
  · have hs : Order.succ β ≤ blockIdx f ξ := Order.succ_le_of_lt h3
    have hle' : cumLen f (Order.succ β) ≤ ξ :=
      le_trans (cumLen_mono f hs) hspec.2.1
    exact (not_lt_of_ge hle' hlt).elim

private lemma concatFamily_val (γ : Ordinal.{0}) (f : Ordinal.{0} → SignSeq) {ξ : Ordinal.{0}}
    (hξ : ξ < (concatFamily γ f).len) :
    (concatFamily γ f).val ξ hξ =
      (f (blockIdx f ξ)).val (ξ - cumLen f (blockIdx f ξ))
        (sub_lt_of_add_lt (blockIdx_spec f hξ).2.1
          (by rw [← cumLen_succ]; exact (blockIdx_spec f hξ).2.2)) := by
  have hspec := blockIdx_spec f hξ
  have hsub : ξ - cumLen f (blockIdx f ξ) < (f (blockIdx f ξ)).len :=
    sub_lt_of_add_lt hspec.2.1 (by rw [← cumLen_succ]; exact hspec.2.2)
  change (if h : ξ - cumLen f (blockIdx f ξ) < (f (blockIdx f ξ)).len
    then (f (blockIdx f ξ)).val (ξ - cumLen f (blockIdx f ξ)) h else false) = _
  rw [dif_pos hsub]

private lemma cumLen_congr {f g : Ordinal.{0} → SignSeq} :
    ∀ γ : Ordinal.{0}, (∀ ι < γ, f ι = g ι) → cumLen f γ = cumLen g γ := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [cumLen_zero, cumLen_zero]
  | add_one γ ih =>
    intro h
    rw [← Order.succ_eq_add_one, cumLen_succ, cumLen_succ]
    rw [ih (fun ι hι => h ι (lt_trans hι (Order.lt_succ γ))), h γ (Order.lt_succ γ)]
  | limit μ hμ ih =>
    intro h
    rw [cumLen_limit f hμ, cumLen_limit g hμ]
    congr 1
    funext ⟨ι, hι⟩
    exact ih ι hι (fun j hj => h j (lt_trans hj hι))

private lemma posCount_zero (s : SignSeq) : posCount s 0 = 0 := by
  unfold posCount
  exact Ordinal.limitRecOn_zero _ _ _

private lemma posCount_succ (s : SignSeq) (ζ : Ordinal.{0}) :
    posCount s (Order.succ ζ) =
      if h : ζ < s.len then (if s.val ζ h then posCount s ζ + 1 else posCount s ζ)
      else posCount s ζ := by
  unfold posCount
  rw [Order.succ_eq_add_one]
  exact Ordinal.limitRecOn_add_one ζ _ _ _

private lemma posCount_limit (s : SignSeq) {μ : Ordinal.{0}} (hμ : Order.IsSuccLimit μ) :
    posCount s μ = ⨆ ζ : Set.Iio μ, posCount s ζ.1 := by
  unfold posCount
  exact Ordinal.limitRecOn_limit μ _ _ _ hμ

private lemma posCount_le (s : SignSeq) : ∀ η : Ordinal.{0}, posCount s η ≤ η := by
  intro η
  induction η using Ordinal.limitRecOn with
  | zero =>
    rw [posCount_zero]
  | add_one η ih =>
    rw [← Order.succ_eq_add_one, posCount_succ, Order.succ_eq_add_one]
    split_ifs
    · exact by gcongr
    · exact le_trans ih le_self_add
    · exact le_trans ih le_self_add
  | limit μ hμ ih =>
    rw [posCount_limit s hμ]
    have : Nonempty (Set.Iio μ) := ⟨⟨0, hμ.bot_lt⟩⟩
    refine ciSup_le ?_
    rintro ⟨ζ, hζ⟩
    exact le_trans (ih ζ hζ) (le_of_lt hζ)

private lemma posCount_trunc {α : Ordinal.{0}} {s : SignSeq} (hαs : α ≤ s.len) :
    ∀ η : Ordinal.{0}, η ≤ α → posCount (trunc α s) η = posCount s η := by
  intro η
  induction η using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [posCount_zero, posCount_zero]
  | add_one η ih =>
    intro hle
    rw [← Order.succ_eq_add_one] at hle ⊢
    have hηlt : η < α := lt_of_lt_of_le (Order.lt_succ η) hle
    have hηs : η < s.len := lt_of_lt_of_le hηlt hαs
    have hηt : η < (trunc α s).len := by
      change η < min α s.len
      exact lt_min hηlt hηs
    rw [posCount_succ, posCount_succ, dif_pos hηt, dif_pos hηs]
    have hih := ih (le_of_lt hηlt)
    have hval : (trunc α s).val η hηt = s.val η hηs := rfl
    rw [hval, hih]
  | limit μ hμ ih =>
    intro hle
    rw [posCount_limit _ hμ, posCount_limit _ hμ]
    congr 1
    funext ⟨ζ, hζ⟩
    exact ih ζ hζ (le_of_lt (lt_of_lt_of_le hζ hle))

private lemma single_term_lt {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (sgn : Bool) (tail s : SignSeq) (htail : tail.len ≤ Ordinal.omega0) (hs : s.len < α) :
    (termSignSeq sgn tail s).len < α := by
  have hadd := eps_add_principal hα
  have hmul := eps_mul_principal hα
  have h1 : (1 : Ordinal.{0}) < α := eps_gt_one hα
  have hω : Ordinal.omega0 < α := eps_gt_omega0 hα
  have hbody : (omegaBody sgn s).len < α := by
    unfold omegaBody concatFamily
    dsimp only
    have hM : Ordinal.omega0 ^ s.len < α := eps_opow_lt hα hs
    have hle : cumLen (fun η => constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
        (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)) s.len ≤
        Ordinal.omega0 ^ s.len * s.len := by
      refine cumLen_le_mul _ _ s.len ?_
      intro η hη
      change Ordinal.omega0 ^ (posCount s η + 1) ≤ Ordinal.omega0 ^ s.len
      have hp : posCount s η + 1 ≤ s.len := by
        rw [← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (lt_of_le_of_lt (posCount_le s η) hη)
      exact Ordinal.opow_le_opow_right Ordinal.omega0_pos hp
    exact lt_of_le_of_lt hle (hmul hM hs)
  have hrt : (realTail s tail).len < α := by
    unfold realTail concatFamily
    dsimp only
    have hp : posCount s s.len < α := lt_of_le_of_lt (posCount_le s s.len) hs
    have hM : Ordinal.omega0 ^ posCount s s.len < α := eps_opow_lt hα hp
    have hle : cumLen (fun k => constSignSeq (Ordinal.omega0 ^ posCount s s.len)
        (if h : k < tail.len then tail.val k h else true)) tail.len ≤
        Ordinal.omega0 ^ posCount s s.len * tail.len :=
      cumLen_le_mul _ _ tail.len (fun _ _ => le_rfl)
    exact lt_of_le_of_lt hle (hmul hM (lt_of_le_of_lt htail hω))
  change (1 + (omegaBody sgn s).len) + (realTail s tail).len < α
  exact hadd (hadd h1 hbody) hrt

private lemma body_cumLen_eq_eps {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (sgn : Bool) (s : SignSeq) :
    let bodyTerms := fun η =>
      constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
        (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)
    cumLen bodyTerms α = α := by
  intro bodyTerms
  have hmul := eps_mul_principal hα
  have hlim := eps_isSuccLimit hα
  have : Nonempty (Set.Iio α) := ⟨⟨0, hlim.bot_lt⟩⟩
  apply le_antisymm
  · rw [cumLen_limit bodyTerms hlim]
    refine ciSup_le ?_
    rintro ⟨β, hβ⟩
    have hM : Ordinal.omega0 ^ β < α := eps_opow_lt hα hβ
    have hle : cumLen bodyTerms β ≤ Ordinal.omega0 ^ β * β := by
      refine cumLen_le_mul _ _ β ?_
      intro η hη
      change Ordinal.omega0 ^ (posCount s η + 1) ≤ Ordinal.omega0 ^ β
      have hp : posCount s η + 1 ≤ β := by
        rw [← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (lt_of_le_of_lt (posCount_le s η) hη)
      exact Ordinal.opow_le_opow_right Ordinal.omega0_pos hp
    exact le_of_lt (lt_of_le_of_lt hle (hmul hM hβ))
  · refine le_cumLen bodyTerms α ?_
    intro η _
    change 1 ≤ Ordinal.omega0 ^ (posCount s η + 1)
    exact Order.one_le_iff_pos.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)

private lemma single_term_ge {α : Ordinal.{0}} (hα : Ordinal.omega0 ^ α = α)
    (sgn : Bool) (tail s : SignSeq) (hs : α ≤ s.len) :
    α ≤ (termSignSeq sgn tail s).len ∧
    trunc α (termSignSeq sgn tail s) = termSignSeq sgn emptySignSeq (trunc α s) := by
  let bodyTerms := fun η =>
    constSignSeq (Ordinal.omega0 ^ (posCount s η + 1))
      (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn)
  let bodyTermsT := fun η =>
    constSignSeq (Ordinal.omega0 ^ (posCount (trunc α s) η + 1))
      (if h : η < (trunc α s).len then
        (if sgn then (trunc α s).val η h else !((trunc α s).val η h)) else sgn)
  have hlenT : (trunc α s).len = α := min_eq_left hs
  have hbody_eq : cumLen bodyTerms α = α := body_cumLen_eq_eps hα sgn s
  have hbody_ge : α ≤ (omegaBody sgn s).len := by
    change α ≤ cumLen bodyTerms s.len
    rw [← hbody_eq]
    exact cumLen_mono bodyTerms hs
  have hterm_ge : α ≤ (termSignSeq sgn tail s).len := by
    change α ≤ (1 + (omegaBody sgn s).len) + (realTail s tail).len
    exact le_trans hbody_ge (le_trans le_add_self le_self_add)
  have hbodyT_len : (omegaBody sgn (trunc α s)).len = α := by
    change cumLen bodyTermsT (trunc α s).len = α
    rw [hlenT]
    exact body_cumLen_eq_eps hα sgn (trunc α s)
  have hrt_empty : (realTail (trunc α s) emptySignSeq).len = 0 := by
    unfold realTail concatFamily emptySignSeq
    dsimp only
    exact cumLen_zero _
  have hrhs_len : (termSignSeq sgn emptySignSeq (trunc α s)).len = α := by
    change (1 + (omegaBody sgn (trunc α s)).len) + (realTail (trunc α s) emptySignSeq).len = α
    rw [hbodyT_len, hrt_empty, add_zero]
    exact eps_add_eq_self hα (eps_gt_one hα)
  have hcongr_terms : ∀ η < α, bodyTermsT η = bodyTerms η := by
    intro η hη
    have hηs : η < s.len := lt_of_lt_of_le hη hs
    have hηt : η < (trunc α s).len := by rwa [hlenT]
    dsimp only [bodyTermsT, bodyTerms]
    rw [posCount_trunc hs η (le_of_lt hη), dif_pos hηt, dif_pos hηs]
    rfl
  refine ⟨hterm_ge, ?_⟩
  apply signSeq_ext
  · change min α (termSignSeq sgn tail s).len = (termSignSeq sgn emptySignSeq (trunc α s)).len
    rw [min_eq_left hterm_ge, hrhs_len]
  · intro ξ h1 h2
    have hξα : ξ < α := by
      change ξ < min α _ at h1
      exact lt_of_lt_of_le h1 (min_le_left _ _)
    have hξ1 : ξ < (append (constSignSeq 1 sgn) (omegaBody sgn s)).len := by
      change ξ < 1 + (omegaBody sgn s).len
      exact lt_of_lt_of_le hξα (le_trans hbody_ge le_add_self)
    have hξ2 : ξ < (append (constSignSeq 1 sgn) (omegaBody sgn (trunc α s))).len := by
      change ξ < 1 + (omegaBody sgn (trunc α s)).len
      rw [hbodyT_len, eps_add_eq_self hα (eps_gt_one hα)]
      exact hξα
    have hlhs : (trunc α (termSignSeq sgn tail s)).val ξ h1 =
        (append (constSignSeq 1 sgn) (omegaBody sgn s)).val ξ hξ1 := by
      have h1' : ξ < (termSignSeq sgn tail s).len := lt_of_lt_of_le h1 (min_le_right _ _)
      change (termSignSeq sgn tail s).val ξ h1' = _
      exact append_val_left h1' hξ1
    have hrhs : (termSignSeq sgn emptySignSeq (trunc α s)).val ξ h2 =
        (append (constSignSeq 1 sgn) (omegaBody sgn (trunc α s))).val ξ hξ2 := by
      exact append_val_left _ hξ2
    rw [hlhs, hrhs]
    by_cases hξ0 : ξ < 1
    · rw [append_val_left hξ1 hξ0, append_val_left hξ2 hξ0]
    · have hle1 : (constSignSeq 1 sgn).len ≤ ξ := le_of_not_gt hξ0
      rw [append_val_right hξ1 hle1, append_val_right hξ2 hle1]
      set ξ' : Ordinal.{0} := ξ - 1
      have hξ'α : ξ' < α := lt_of_le_of_lt (Ordinal.sub_le_self ξ 1) hξα
      have hξ'1 : ξ' < cumLen bodyTerms α := by rwa [hbody_eq]
      have hspec := blockIdx_spec bodyTerms hξ'1
      set η : Ordinal.{0} := blockIdx bodyTerms ξ'
      have hηα : η < α := hspec.1
      have hcum_eq : cumLen bodyTermsT η = cumLen bodyTerms η :=
        cumLen_congr η (fun ζ hζ => hcongr_terms ζ (lt_trans hζ hηα))
      have hcum_succ_eq : cumLen bodyTermsT (Order.succ η) = cumLen bodyTerms (Order.succ η) := by
        rw [cumLen_succ, cumLen_succ, hcum_eq, hcongr_terms η hηα]
      have hbidx_eq : blockIdx bodyTermsT ξ' = η := by
        apply blockIdx_unique bodyTermsT
        · rw [hcum_eq]; exact hspec.2.1
        · rw [hcum_succ_eq]; exact hspec.2.2
      have hsub1 : ξ' < (concatFamily s.len bodyTerms).len :=
        lt_of_lt_of_le hξ'α hbody_ge
      have hsub2 : ξ' < (concatFamily (trunc α s).len bodyTermsT).len := by
        change ξ' < (omegaBody sgn (trunc α s)).len
        rwa [hbodyT_len]
      have hleft_val : (omegaBody sgn s).val (ξ - (constSignSeq 1 sgn).len) _ =
          (concatFamily s.len bodyTerms).val ξ' hsub1 := rfl
      have hright_val : (omegaBody sgn (trunc α s)).val (ξ - (constSignSeq 1 sgn).len) _ =
          (concatFamily (trunc α s).len bodyTermsT).val ξ' hsub2 := rfl
      rw [hleft_val, hright_val, concatFamily_val, concatFamily_val]
      have hηs : η < s.len := lt_of_lt_of_le hηα hs
      have hηt : η < (trunc α s).len := by rwa [hlenT]
      change (if h : η < s.len then (if sgn then s.val η h else !(s.val η h)) else sgn) =
        (if h : blockIdx bodyTermsT ξ' < (trunc α s).len then
          (if sgn then (trunc α s).val (blockIdx bodyTermsT ξ') h
            else !((trunc α s).val (blockIdx bodyTermsT ξ') h)) else sgn)
      rw [hbidx_eq, dif_pos hηs, dif_pos hηt]
      rfl

end OMA.P_mo_476742

theorem OMA.solution : type_of% @OMA.S_mo_476742.main := by
  intro α hα
  refine ⟨?_, ?_⟩
  · intro sgn tail s htail
    refine ⟨?_, ?_⟩
    · intro hs
      have hlt := OMA.P_mo_476742.single_term_lt hα sgn tail s htail hs
      exact ⟨hlt, OMA.P_mo_476742.trunc_eq_self (le_of_lt hlt)⟩
    · intro hs
      exact OMA.P_mo_476742.single_term_ge hα sgn tail s hs
  · intro γ sgn tail s htail
    dsimp only
    set terms := fun ι => OMA.S_mo_476742.termSignSeq (sgn ι) (tail ι) (s ι)
    set X := OMA.S_mo_476742.concatFamily γ terms
    refine ⟨fun hle => OMA.P_mo_476742.trunc_eq_self hle, ?_⟩
    intro hαX
    have hspec := OMA.P_mo_476742.blockIdx_spec terms hαX
    set β : Ordinal.{0} := OMA.S_mo_476742.blockIdx terms α
    refine ⟨β, ⟨hspec.1, hspec.2.1, hspec.2.2, ?_, ?_⟩, ?_⟩
    · intro heq
      apply OMA.P_mo_476742.signSeq_ext
      · change min α X.len = OMA.S_mo_476742.cumLen terms β
        rw [min_eq_left (le_of_lt hαX), heq]
      · intro ξ h1 h2
        have hξX : ξ < (OMA.S_mo_476742.concatFamily γ terms).len :=
          lt_of_lt_of_le h1 (min_le_right _ _)
        change (OMA.S_mo_476742.concatFamily γ terms).val ξ hξX =
          (OMA.S_mo_476742.concatFamily β terms).val ξ h2
        rw [OMA.P_mo_476742.concatFamily_val, OMA.P_mo_476742.concatFamily_val]
    · intro hlt
      have hsβ : α ≤ (s β).len := by
        by_contra hlt_s
        push Not at hlt_s
        have htβ : (terms β).len < α :=
          OMA.P_mo_476742.single_term_lt hα (sgn β) (tail β) (s β) (htail β hspec.1) hlt_s
        have hsum : OMA.S_mo_476742.cumLen terms (Order.succ β) < α := by
          rw [OMA.P_mo_476742.cumLen_succ]
          exact (OMA.P_mo_476742.eps_add_principal hα) hlt htβ
        exact not_lt_of_ge (le_of_lt hspec.2.2) hsum
      have hsingle := OMA.P_mo_476742.single_term_ge hα (sgn β) (tail β) (s β) hsβ
      refine ⟨hsβ, ?_⟩
      have hrhs_term_len :
          (OMA.S_mo_476742.termSignSeq (sgn β) OMA.S_mo_476742.emptySignSeq
            (OMA.S_mo_476742.trunc α (s β))).len = α := by
        have h1 := congrArg OMA.S_mo_476742.SignSeq.len hsingle.2
        change min α (terms β).len = _ at h1
        rw [min_eq_left hsingle.1] at h1
        exact h1.symm
      apply OMA.P_mo_476742.signSeq_ext
      · change min α X.len =
          OMA.S_mo_476742.cumLen terms β +
            (OMA.S_mo_476742.termSignSeq (sgn β) OMA.S_mo_476742.emptySignSeq
              (OMA.S_mo_476742.trunc α (s β))).len
        rw [min_eq_left (le_of_lt hαX), hrhs_term_len, OMA.P_mo_476742.eps_add_eq_self hα hlt]
      · intro ξ h1 h2
        have hξα : ξ < α := by
          change ξ < min α _ at h1
          exact lt_of_lt_of_le h1 (min_le_left _ _)
        by_cases hξβ : ξ < OMA.S_mo_476742.cumLen terms β
        · have hξβ' : ξ < (OMA.S_mo_476742.concatFamily β terms).len := hξβ
          rw [OMA.P_mo_476742.append_val_left h2 hξβ']
          have hξX : ξ < (OMA.S_mo_476742.concatFamily γ terms).len :=
            lt_of_lt_of_le h1 (min_le_right _ _)
          change (OMA.S_mo_476742.concatFamily γ terms).val ξ hξX =
            (OMA.S_mo_476742.concatFamily β terms).val ξ hξβ'
          rw [OMA.P_mo_476742.concatFamily_val, OMA.P_mo_476742.concatFamily_val]
        · have hleβ : OMA.S_mo_476742.cumLen terms β ≤ ξ := le_of_not_gt hξβ
          rw [OMA.P_mo_476742.append_val_right h2 hleβ]
          have hbidx : OMA.S_mo_476742.blockIdx terms ξ = β :=
            OMA.P_mo_476742.blockIdx_unique terms hleβ (lt_trans hξα hspec.2.2)
          have hξX : ξ < (OMA.S_mo_476742.concatFamily γ terms).len :=
            lt_of_lt_of_le h1 (min_le_right _ _)
          change (OMA.S_mo_476742.concatFamily γ terms).val ξ hξX = _
          rw [OMA.P_mo_476742.concatFamily_val]
          have hsub_lt_α : ξ - OMA.S_mo_476742.cumLen terms β < α :=
            lt_of_le_of_lt (Ordinal.sub_le_self _ _) hξα
          have hsub_lt_trunc :
              ξ - OMA.S_mo_476742.cumLen terms β < (OMA.S_mo_476742.trunc α (terms β)).len := by
            change _ < min α (terms β).len
            rw [min_eq_left hsingle.1]
            exact hsub_lt_α
          have hval_eq :
              (terms β).val (ξ - OMA.S_mo_476742.cumLen terms β)
                (lt_of_lt_of_le hsub_lt_α hsingle.1) =
              (OMA.S_mo_476742.termSignSeq (sgn β) OMA.S_mo_476742.emptySignSeq
                (OMA.S_mo_476742.trunc α (s β))).val
                (ξ - OMA.S_mo_476742.cumLen terms β)
                (by rw [hrhs_term_len]; exact hsub_lt_α) := by
            have hcongr := hsingle.2
            change (OMA.S_mo_476742.trunc α (terms β)).val
              (ξ - OMA.S_mo_476742.cumLen terms β) hsub_lt_trunc = _
            revert hsub_lt_trunc
            rw [hcongr]
            intro _
            rfl
          simp only [hbidx]
          exact hval_eq
    · rintro β' ⟨_, hle', hlt', _, _⟩
      exact (OMA.P_mo_476742.blockIdx_unique terms hle' hlt').symm
