import OMAStatements.S_mo_285479
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_285479

open OMA.S_mo_285479
open scoped BigOperators

/-! ### Part 1: Faithful 1-extension correspondence -/

private theorem part1_splits_iff_zero (K : Type) [CommRing K] (Q : FinQuiver)
    (ω : LinearMap.ker (diff1 K Q)) :
    (ext1ShortExact K Q ω).Splits ↔
      Submodule.Quotient.mk (p := (LinearMap.range (diff0 K Q)).comap
        (LinearMap.ker (diff1 K Q)).subtype) ω = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  change (ext1ShortExact K Q ω).Splits ↔ ω.1 ∈ LinearMap.range (diff0 K Q)
  constructor
  · rintro ⟨s, hs⟩
    let g : Cochain0 K Q := fun u v => (LinearMap.fst K _ _).comp (s.f u v)
    refine ⟨-g, ?_⟩
    rw [map_neg]
    apply Prod.ext
    · funext a j
      ext φ q
      have hL := congrArg Prod.fst (s.map_L a j φ)
      have hsec : (s.f (Q.src a) j φ).2 = φ := hs (Q.src a) j φ
      change g (Q.tgt a) j (dualL K Q a j φ) =
        regL K Q a j (g (Q.src a) j φ) + ω.1.1 a j (s.f (Q.src a) j φ).2 at hL
      rw [hsec] at hL
      have hLq := congrFun hL q
      rw [Pi.add_apply] at hLq
      simp only [Prod.fst_neg, Pi.neg_apply, LinearMap.neg_apply, diff0, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
      rw [hLq]; ring
    · funext i b
      ext φ q
      have hR := congrArg Prod.fst (s.map_R i b φ)
      have hsec : (s.f i (Q.tgt b) φ).2 = φ := hs i (Q.tgt b) φ
      change g i (Q.src b) (dualR K Q i b φ) =
        regR K Q i b (g i (Q.tgt b) φ) - ω.1.2 i b (s.f i (Q.tgt b) φ).2 at hR
      rw [hsec] at hR
      have hRq := congrFun hR q
      rw [Pi.sub_apply] at hRq
      simp only [Prod.snd_neg, Pi.neg_apply, LinearMap.neg_apply, diff0, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
      rw [hRq]; ring
  · rintro ⟨f, hf⟩
    refine ⟨{
      f := fun u v => LinearMap.prod (-f u v) LinearMap.id
      map_L := fun a j φ => by
        apply Prod.ext
        · funext q
          let φ' : QPath Q (Q.src a) j → K := φ
          have h1 : regL K Q a j (f (Q.src a) j φ') q -
              f (Q.tgt a) j (dualL K Q a j φ') q = ω.1.1 a j φ' q :=
            congrFun (LinearMap.congr_fun (congrFun (congrFun (congrArg Prod.fst hf) a) j) φ') q
          change -(f (Q.tgt a) j (dualL K Q a j φ') q) =
            regL K Q a j (-(f (Q.src a) j φ')) q + ω.1.1 a j φ' q
          rw [map_neg, Pi.neg_apply, ← h1]; ring
        · rfl
      map_R := fun i b φ => by
        apply Prod.ext
        · funext q
          let φ' : QPath Q i (Q.tgt b) → K := φ
          have h2 : f i (Q.src b) (dualR K Q i b φ') q -
              regR K Q i b (f i (Q.tgt b) φ') q = ω.1.2 i b φ' q :=
            congrFun (LinearMap.congr_fun (congrFun (congrFun (congrArg Prod.snd hf) i) b) φ') q
          change -(f i (Q.src b) (dualR K Q i b φ') q) =
            regR K Q i b (-(f i (Q.tgt b) φ')) q - ω.1.2 i b φ' q
          rw [map_neg, Pi.neg_apply, ← h2]; ring
        · rfl }, fun _ _ _ => rfl⟩

/-! ### Tree quiver combinatorics -/

private theorem qpath_eq_nil_or_cons {Q : FinQuiver} {u v : Q.V} (p : QPath Q u v) :
    (∃ h : u = v, p = h ▸ QPath.nil u) ∨
      ∃ (w : Q.V) (a : Q.E) (hs : Q.src a = w) (ht : Q.tgt a = v) (p' : QPath Q u w),
        p = QPath.cons a hs ht p' := by
  cases p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons a hs ht p' => exact Or.inr ⟨_, a, hs, ht, p', rfl⟩

private theorem qpath_cons_inj {Q : FinQuiver} {u v₁ v₂ w : Q.V}
    {a₁ a₂ : Q.E} {hs₁ : Q.src a₁ = v₁} {hs₂ : Q.src a₂ = v₂}
    {ht₁ : Q.tgt a₁ = w} {ht₂ : Q.tgt a₂ = w}
    {p₁ : QPath Q u v₁} {p₂ : QPath Q u v₂}
    (h : QPath.cons a₁ hs₁ ht₁ p₁ = QPath.cons a₂ hs₂ ht₂ p₂) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ HEq p₁ p₂ := by
  cases h; exact ⟨rfl, rfl, HEq.rfl⟩

private theorem uwalk_fwd_inj {Q : FinQuiver} {u v₁ v₂ w : Q.V}
    {a₁ a₂ : Q.E} {hs₁ : Q.src a₁ = v₁} {hs₂ : Q.src a₂ = v₂}
    {ht₁ : Q.tgt a₁ = w} {ht₂ : Q.tgt a₂ = w}
    {w₁ : UWalk Q u v₁} {w₂ : UWalk Q u v₂}
    (h : UWalk.fwd a₁ hs₁ ht₁ w₁ = UWalk.fwd a₂ hs₂ ht₂ w₂) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ HEq w₁ w₂ := by
  cases h; exact ⟨rfl, rfl, HEq.rfl⟩

private def qpathToUWalk {Q : FinQuiver} : ∀ {u v : Q.V}, QPath Q u v → UWalk Q u v
  | _, _, .nil v => .nil v
  | _, _, .cons a hs ht p => .fwd a hs ht (qpathToUWalk p)

private theorem qpathToUWalk_reduced {Q : FinQuiver} :
    ∀ {u v : Q.V} (p : QPath Q u v), (qpathToUWalk p).Reduced
  | _, _, .nil _ => by simp [qpathToUWalk, UWalk.Reduced]
  | _, _, .cons _ _ _ (.nil _) => by simp [qpathToUWalk, UWalk.Reduced]
  | _, _, .cons _ _ _ (.cons a' hs' ht' p') => by
      simpa [qpathToUWalk, UWalk.Reduced] using qpathToUWalk_reduced (.cons a' hs' ht' p')

private theorem qpathToUWalk_injective {Q : FinQuiver} {u v : Q.V} :
    Function.Injective (qpathToUWalk (Q := Q) (u := u) (v := v)) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ _ _ =>
      simp only [qpathToUWalk] at h
      cases h
  | cons a₁ hs₁ ht₁ p₁ ih =>
    cases p₂ with
    | nil =>
      simp only [qpathToUWalk] at h
      cases h
    | cons a₂ hs₂ ht₂ p₂ =>
      simp only [qpathToUWalk] at h
      rcases uwalk_fwd_inj h with ⟨rfl, rfl, hw⟩
      have hw' : qpathToUWalk p₁ = qpathToUWalk p₂ := eq_of_heq hw
      have hp := ih hw'
      subst hp
      rfl

private theorem tree_path_subsingleton {Q : FinQuiver} (hT : IsTreeQuiver Q) (u v : Q.V) :
    Subsingleton (QPath Q u v) := by
  refine ⟨fun p₁ p₂ => ?_⟩
  rcases hT u v with ⟨w, _, hw⟩
  exact qpathToUWalk_injective ((hw _ (qpathToUWalk_reduced p₁)).trans
    (hw _ (qpathToUWalk_reduced p₂)).symm)

private theorem tree_path_self_eq_nil {Q : FinQuiver} (hT : IsTreeQuiver Q) {v : Q.V}
    (p : QPath Q v v) : p = QPath.nil v :=
  (tree_path_subsingleton hT v v).elim p (QPath.nil v)

private theorem tree_no_self_loop {Q : FinQuiver} (hT : IsTreeQuiver Q) (a : Q.E) :
    Q.src a ≠ Q.tgt a := by
  intro h
  have hp : QPath.cons a rfl h.symm (QPath.nil (Q.src a)) = QPath.nil (Q.src a) :=
    tree_path_self_eq_nil hT _
  cases hp

private theorem tree_no_parallel {Q : FinQuiver} (hT : IsTreeQuiver Q) {a b : Q.E}
    (hs : Q.src a = Q.src b) (ht : Q.tgt a = Q.tgt b) : a = b := by
  have hp : QPath.cons a rfl rfl (QPath.nil (Q.src a)) =
      QPath.cons b hs.symm ht.symm (QPath.nil (Q.src a)) :=
    (tree_path_subsingleton hT (Q.src a) (Q.tgt a)).elim _ _
  exact (qpath_cons_inj hp).1

private theorem qpath_comp_eq_nil_right {Q : FinQuiver} {u v : Q.V}
    {q : QPath Q v u} {p : QPath Q u v} (h : q.comp p = QPath.nil u) : u = v := by
  cases q with
  | nil => rfl
  | cons _ _ _ _ => cases h

private theorem tree_no_cycle_path {Q : FinQuiver} (hT : IsTreeQuiver Q) {u v : Q.V}
    (p : QPath Q u v) (q : QPath Q v u) : u = v :=
  qpath_comp_eq_nil_right (tree_path_self_eq_nil hT (q.comp p))

private theorem tree_no_antiparallel {Q : FinQuiver} (hT : IsTreeQuiver Q) {a b : Q.E}
    (h1 : Q.src a = Q.tgt b) (h2 : Q.tgt a = Q.src b) : False := by
  have p : QPath Q (Q.src a) (Q.tgt a) := QPath.arrow a
  have q : QPath Q (Q.tgt a) (Q.src a) := h2 ▸ h1 ▸ QPath.arrow b
  exact tree_no_self_loop hT a (tree_no_cycle_path hT p q)

private theorem tree_no_path_tgt_to_src {Q : FinQuiver} (hT : IsTreeQuiver Q) (a : Q.E) :
    IsEmpty (QPath Q (Q.tgt a) (Q.src a)) :=
  ⟨fun p => tree_no_self_loop hT a (tree_no_cycle_path hT (QPath.arrow a) p)⟩

private theorem tree_arrow_unique {Q : FinQuiver} (hT : IsTreeQuiver Q) (a : Q.E)
    (p : QPath Q (Q.src a) (Q.tgt a)) : p = QPath.arrow a :=
  (tree_path_subsingleton hT _ _).elim p (QPath.arrow a)

private theorem tree_c1_L_support {Q : FinQuiver} (hT : IsTreeQuiver Q) {a : Q.E} {j : Q.V}
    (p : QPath Q (Q.src a) j) (q : QPath Q j (Q.tgt a)) : j = Q.src a ∨ j = Q.tgt a := by
  rcases qpath_eq_nil_or_cons q with ⟨hj, _⟩ | ⟨w, a', hs', ht', q', rfl⟩
  · exact Or.inr hj
  · have h := tree_arrow_unique hT a ((QPath.cons a' hs' ht' q').comp p)
    simp only [QPath.comp, QPath.arrow] at h
    rcases qpath_cons_inj h with ⟨rfl, rfl, hqp⟩
    exact Or.inl (qpath_comp_eq_nil_right (eq_of_heq hqp)).symm

private theorem tree_c1_R_support {Q : FinQuiver} (hT : IsTreeQuiver Q) {i : Q.V} {b : Q.E}
    (p : QPath Q i (Q.tgt b)) (q : QPath Q (Q.src b) i) : i = Q.src b ∨ i = Q.tgt b :=
  tree_c1_L_support hT q p

private def uwalkAppend {Q : FinQuiver} {u v w : Q.V} :
    UWalk Q v w → UWalk Q u v → UWalk Q u w
  | .nil _, w₁ => w₁
  | .fwd a hs ht w₂, w₁ => .fwd a hs ht (uwalkAppend w₂ w₁)
  | .bwd a ht hs w₂, w₁ => .bwd a ht hs (uwalkAppend w₂ w₁)

private theorem uwalkAppend_qpath_bwd_red {Q : FinQuiver} {r x u v : Q.V} {b : Q.E}
    (ht : Q.tgt b = x) (hs : Q.src b = u) (w₀ : UWalk Q r x)
    (hw : (UWalk.bwd b ht hs w₀).Reduced)
    (p : QPath Q u v) (hst : p.stripTail b = none) :
    (uwalkAppend (qpathToUWalk p) (UWalk.bwd b ht hs w₀)).Reduced := by
  induction p with
  | nil => simpa [qpathToUWalk, uwalkAppend] using hw
  | cons a hsa hta p' ih =>
    cases p' with
    | nil =>
      simp only [QPath.stripTail] at hst
      have hab : a ≠ b := by
        intro h; rw [dif_pos h] at hst; cases hst
      simpa [qpathToUWalk, uwalkAppend, UWalk.Reduced] using And.intro hab hw
    | cons a' hsa' hta' p'' =>
      simp only [QPath.stripTail] at hst
      have hst' : (QPath.cons a' hsa' hta' p'').stripTail b = none := by
        cases h : (QPath.cons a' hsa' hta' p'').stripTail b with
        | none => rfl
        | some _ => rw [h] at hst; simp at hst
      simpa [qpathToUWalk, uwalkAppend, UWalk.Reduced] using ih hst'

private theorem tree_no_path_same_src {Q : FinQuiver} (hT : IsTreeQuiver Q) {a b : Q.E}
    (hs : Q.src a = Q.src b) (hab : a ≠ b) : IsEmpty (QPath Q (Q.tgt a) (Q.tgt b)) := by
  refine ⟨fun p => ?_⟩
  rcases qpath_eq_nil_or_cons p with ⟨ht, _⟩ | ⟨w, a', hs', ht', p', rfl⟩
  · exact hab (tree_no_parallel hT hs ht)
  · have h := tree_arrow_unique hT b ((QPath.cons a' hs' ht' p').comp (hs ▸ QPath.arrow a))
    simp only [QPath.comp, QPath.arrow] at h
    rcases qpath_cons_inj h with ⟨rfl, rfl, hqp⟩
    have hcomp : p'.comp (hs ▸ QPath.arrow a) = QPath.nil (Q.src a') := eq_of_heq hqp
    have heq : Q.src a = Q.tgt a := hs.trans (qpath_comp_eq_nil_right hcomp)
    exact tree_no_self_loop hT a heq

private theorem tree_no_path_same_tgt {Q : FinQuiver} (hT : IsTreeQuiver Q) {a b : Q.E}
    (ht : Q.tgt a = Q.tgt b) (hab : a ≠ b) : IsEmpty (QPath Q (Q.src a) (Q.src b)) := by
  refine ⟨fun p => ?_⟩
  rcases qpath_eq_nil_or_cons p with ⟨hs, _⟩ | ⟨w, a', hs', ht', p', rfl⟩
  · exact hab (tree_no_parallel hT hs ht)
  · have h' : QPath.cons b rfl ht.symm (QPath.cons a' hs' ht' p') = QPath.arrow a :=
      (tree_path_subsingleton hT _ _).elim _ _
    simp only [QPath.arrow] at h'
    rcases qpath_cons_inj h' with ⟨hba, _, hqp⟩
    exact hab hba.symm

private theorem tree_c2_support {Q : FinQuiver} (hT : IsTreeQuiver Q) {a b : Q.E}
    (p : QPath Q (Q.src a) (Q.tgt b)) (q : QPath Q (Q.src b) (Q.tgt a)) :
    a = b ∨ Q.src a = Q.src b ∨ Q.tgt a = Q.tgt b ∨ Q.src a = Q.tgt b ∨ Q.tgt a = Q.src b := by
  by_contra h
  push Not at h
  rcases h with ⟨hab, hss, htt, hst, hts⟩
  rcases qpath_eq_nil_or_cons p with ⟨hp, _⟩ | ⟨w₁, a₁, hsa₁, hta₁, p₁, rfl⟩
  · exact hst hp
  · have ha₁b : a₁ ≠ b := by
      intro heq
      subst heq
      rcases qpath_eq_nil_or_cons q with ⟨hq, _⟩ | ⟨w₂, a₂, hsa₂, hta₂, q₂, rfl⟩
      · exact hts hq.symm
      · have hcomp := tree_arrow_unique hT a
          ((QPath.cons a₂ hsa₂ hta₂ q₂).comp (hsa₁ ▸ p₁))
        simp only [QPath.comp, QPath.arrow] at hcomp
        rcases qpath_cons_inj hcomp with ⟨rfl, rfl, hqp⟩
        have heq0 : Q.src a₂ = Q.src a₁ := qpath_comp_eq_nil_right (eq_of_heq hqp)
        exact hss heq0
    have hw₁ : (UWalk.bwd b rfl rfl (qpathToUWalk (QPath.cons a₁ hsa₁ hta₁ p₁))).Reduced := by
      simpa [qpathToUWalk, UWalk.Reduced] using
        And.intro ha₁b.symm (qpathToUWalk_reduced (QPath.cons a₁ hsa₁ hta₁ p₁))
    have hqtail : q.stripTail b = none := by
      cases hstq : q.stripTail b with
      | none => rfl
      | some q' =>
        exfalso
        rcases qpath_eq_nil_or_cons q' with ⟨hq', _⟩ | ⟨w₂, a₂, hsa₂, hta₂, q₂, rfl⟩
        · exact htt hq'.symm
        · have hcomp := tree_arrow_unique hT a
            ((QPath.cons a₂ hsa₂ hta₂ q₂).comp (QPath.cons a₁ hsa₁ hta₁ p₁))
          simp only [QPath.comp, QPath.arrow] at hcomp
          rcases qpath_cons_inj hcomp with ⟨rfl, rfl, hqp⟩
          have h0 : Q.src a₂ = Q.tgt b := qpath_comp_eq_nil_right (eq_of_heq hqp)
          exact hst h0
    have hw₂ : (uwalkAppend (qpathToUWalk q)
        (UWalk.bwd b rfl rfl (qpathToUWalk (QPath.cons a₁ hsa₁ hta₁ p₁)))).Reduced :=
      uwalkAppend_qpath_bwd_red rfl rfl _ hw₁ q hqtail
    rcases qpath_eq_nil_or_cons q with ⟨hq, _⟩ | ⟨w₂, b₁, hsb₁, htb₁, q₁, rfl⟩
    · exact hts hq.symm
    · have hb₁a : b₁ ≠ a := by
        intro heq
        subst heq
        have hcomp := tree_arrow_unique hT b
          ((QPath.cons a₁ hsa₁ hta₁ p₁).comp (hsb₁ ▸ q₁))
        simp only [QPath.comp, QPath.arrow] at hcomp
        rcases qpath_cons_inj hcomp with ⟨rfl, rfl, hqp⟩
        have heq0 : Q.src a₁ = Q.src b₁ := qpath_comp_eq_nil_right (eq_of_heq hqp)
        exact hss heq0.symm
      have hw₃ : (UWalk.bwd a rfl rfl (uwalkAppend (qpathToUWalk (QPath.cons b₁ hsb₁ htb₁ q₁))
          (UWalk.bwd b rfl rfl (qpathToUWalk (QPath.cons a₁ hsa₁ hta₁ p₁))))).Reduced := by
        simpa [qpathToUWalk, uwalkAppend, UWalk.Reduced] using And.intro hb₁a.symm hw₂
      rcases hT (Q.src a) (Q.src a) with ⟨w, _, hw⟩
      have hnil : (UWalk.nil (Q.src a)).Reduced := by simp [UWalk.Reduced]
      have heq := (hw _ hw₃).trans (hw _ hnil).symm
      cases heq

/-! ### Part 6: Kronecker quiver (`0 ⇉ 1`) -/

private abbrev kV0 : kroneckerQuiver.V := (0 : Fin 2)
private abbrev kV1 : kroneckerQuiver.V := (1 : Fin 2)
private abbrev kE0 : kroneckerQuiver.E := (0 : Fin 2)
private abbrev kE1 : kroneckerQuiver.E := (1 : Fin 2)
private abbrev kNil0 : QPath kroneckerQuiver kV0 kV0 := QPath.nil kV0
private abbrev kNil1 : QPath kroneckerQuiver kV1 kV1 := QPath.nil kV1
private abbrev kArr (a : kroneckerQuiver.E) : QPath kroneckerQuiver kV0 kV1 :=
  QPath.arrow (Q := kroneckerQuiver) a

private theorem kron_path00_eq_nil (p : QPath kroneckerQuiver kV0 kV0) : p = kNil0 := by
  rcases qpath_eq_nil_or_cons p with ⟨_, rfl⟩ | ⟨_, _, _, ht, _, _⟩
  · rfl
  · change (1 : Fin 2) = (0 : Fin 2) at ht
    exact absurd ht (by decide)

private theorem kron_path11_eq_nil (p : QPath kroneckerQuiver kV1 kV1) : p = kNil1 := by
  rcases qpath_eq_nil_or_cons p with ⟨_, rfl⟩ | ⟨_, _, hs, _, p', _⟩
  · rfl
  · rcases qpath_eq_nil_or_cons p' with ⟨h1, _⟩ | ⟨_, _, _, ht', _, _⟩
    · have h01 : (0 : Fin 2) = (1 : Fin 2) := hs.trans h1.symm
      exact absurd h01 (by decide)
    · have h10 : (1 : Fin 2) = (0 : Fin 2) := ht'.trans hs.symm
      exact absurd h10 (by decide)

private theorem kron_path10_empty : IsEmpty (QPath kroneckerQuiver kV1 kV0) :=
  ⟨fun p => by
    rcases qpath_eq_nil_or_cons p with ⟨h, _⟩ | ⟨_, _, _, ht, _, _⟩
    · change (1 : Fin 2) = (0 : Fin 2) at h; exact absurd h (by decide)
    · change (1 : Fin 2) = (0 : Fin 2) at ht; exact absurd ht (by decide)⟩

private def kronPath01ToFin : QPath kroneckerQuiver kV0 kV1 → Fin 2
  | .cons a _ _ _ => a

private theorem kronPath01_eq_kArr (p : QPath kroneckerQuiver kV0 kV1) :
    p = kArr (kronPath01ToFin p) := by
  rcases qpath_eq_nil_or_cons p with ⟨h, _⟩ | ⟨w, a, hs, ht, p', rfl⟩
  · change (0 : Fin 2) = (1 : Fin 2) at h; exact absurd h (by decide)
  · rcases qpath_eq_nil_or_cons p' with ⟨h0, rfl⟩ | ⟨_, _, _, ht', _, _⟩
    · subst h0; rfl
    · have h10 : (1 : Fin 2) = (0 : Fin 2) := ht'.trans hs.symm
      exact absurd h10 (by decide)

private theorem kronPath01ToFin_kArr (a : Fin 2) : kronPath01ToFin (kArr a) = a := rfl

private def kronDelta (K : Type) [CommRing K] (d : Fin 2) :
    QPath kroneckerQuiver kV0 kV1 → K :=
  fun p => if kronPath01ToFin p = d then 1 else 0

private theorem kron_fun_eq_sum (K : Type) [CommRing K]
    (φ : QPath kroneckerQuiver kV0 kV1 → K) :
    φ = φ (kArr kE0) • kronDelta K 0 + φ (kArr kE1) • kronDelta K 1 := by
  funext p
  rw [kronPath01_eq_kArr p]
  cases kronPath01ToFin p using Fin.cases with
  | zero => simp [kronDelta, kronPath01ToFin_kArr]
  | succ i =>
    fin_cases i
    simp [kronDelta, kronPath01ToFin_kArr]

private def kronX {K : Type} [CommRing K] (g : Cochain1 K kroneckerQuiver) (a c : Fin 2) : K :=
  g.1 a kV0 (fun _ => 1) (kArr c)

private def kronY {K : Type} [CommRing K] (g : Cochain1 K kroneckerQuiver) (a d : Fin 2) : K :=
  g.1 a kV1 (kronDelta K d) kNil1

private def kronU {K : Type} [CommRing K] (g : Cochain1 K kroneckerQuiver) (b d : Fin 2) : K :=
  g.2 kV0 b (kronDelta K d) kNil0

private def kronV {K : Type} [CommRing K] (g : Cochain1 K kroneckerQuiver) (b c : Fin 2) : K :=
  g.2 kV1 b (fun _ => 1) (kArr c)

private def kronE {K : Type} [CommRing K] (η : Cochain2 K kroneckerQuiver)
    (a b c d : Fin 2) : K :=
  η a b (kronDelta K d) (kArr c)

private theorem kron_diff0_x {K : Type} [CommRing K] (f : Cochain0 K kroneckerQuiver)
    (a c : Fin 2) :
    kronX (diff0 K kroneckerQuiver f) a c =
      (if c = a then f kV0 kV0 (fun _ => 1) kNil0 else 0) := by
  change regL K kroneckerQuiver a kV0 (f kV0 kV0 (fun _ => 1)) (kArr c) -
      f kV1 kV0 (dualL K kroneckerQuiver a kV0 (fun _ => 1)) (kArr c) = _
  have hempty : dualL K kroneckerQuiver a kV0 (fun _ => (1 : K)) = 0 := by
    funext p; exact kron_path10_empty.elim p
  have hf0 : f kV1 kV0 (dualL K kroneckerQuiver a kV0 (fun _ => 1)) (kArr c) = 0 := by
    rw [hempty]
    exact congrFun (map_zero (f kV1 kV0)) (kArr c)
  rw [hf0, sub_zero]
  fin_cases a <;> fin_cases c <;> rfl

private theorem kron_diff0_y {K : Type} [CommRing K] (f : Cochain0 K kroneckerQuiver)
    (a d : Fin 2) :
    kronY (diff0 K kroneckerQuiver f) a d =
      -(if a = d then f kV1 kV1 (fun _ => 1) kNil1 else 0) := by
  change regL K kroneckerQuiver a kV1 (f kV0 kV1 (kronDelta K d)) kNil1 -
      f kV1 kV1 (dualL K kroneckerQuiver a kV1 (kronDelta K d)) kNil1 = _
  have hreg : regL K kroneckerQuiver a kV1 (f kV0 kV1 (kronDelta K d)) kNil1 = 0 := rfl
  have hdl : dualL K kroneckerQuiver a kV1 (kronDelta K d) =
      (if a = d then (1 : K) else 0) • (fun _ : QPath kroneckerQuiver kV1 kV1 => (1 : K)) := by
    funext p
    rw [kron_path11_eq_nil p]
    simp [dualL, QPath.comp, QPath.arrow, kronDelta, kronPath01ToFin]; rfl
  rw [hreg, zero_sub, hdl, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases had : a = d <;> simp [had]

private theorem kron_diff0_u {K : Type} [CommRing K] (f : Cochain0 K kroneckerQuiver)
    (b d : Fin 2) :
    kronU (diff0 K kroneckerQuiver f) b d =
      (if b = d then f kV0 kV0 (fun _ => 1) kNil0 else 0) := by
  change f kV0 kV0 (dualR K kroneckerQuiver kV0 b (kronDelta K d)) kNil0 -
      regR K kroneckerQuiver kV0 b (f kV0 kV1 (kronDelta K d)) kNil0 = _
  have hreg : regR K kroneckerQuiver kV0 b (f kV0 kV1 (kronDelta K d)) kNil0 = 0 := rfl
  have hdr : dualR K kroneckerQuiver kV0 b (kronDelta K d) =
      (if b = d then (1 : K) else 0) • (fun _ : QPath kroneckerQuiver kV0 kV0 => (1 : K)) := by
    funext p
    rw [kron_path00_eq_nil p]
    simp [dualR, kronDelta, kronPath01ToFin]; rfl
  rw [hreg, sub_zero, hdr, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hbd : b = d <;> simp [hbd]

private theorem kron_diff0_v {K : Type} [CommRing K] (f : Cochain0 K kroneckerQuiver)
    (b c : Fin 2) :
    kronV (diff0 K kroneckerQuiver f) b c =
      -(if c = b then f kV1 kV1 (fun _ => 1) kNil1 else 0) := by
  change f kV1 kV0 (dualR K kroneckerQuiver kV1 b (fun _ => 1)) (kArr c) -
      regR K kroneckerQuiver kV1 b (f kV1 kV1 (fun _ => 1)) (kArr c) = _
  have hempty : dualR K kroneckerQuiver kV1 b (fun _ => (1 : K)) = 0 := by
    funext p; exact kron_path10_empty.elim p
  have hf0 : f kV1 kV0 (dualR K kroneckerQuiver kV1 b (fun _ => 1)) (kArr c) = 0 := by
    rw [hempty]
    exact congrFun (map_zero (f kV1 kV0)) (kArr c)
  rw [hf0, zero_sub]
  fin_cases b <;> fin_cases c <;> rfl

private theorem kron_diff1_eq {K : Type} [CommRing K] (g : Cochain1 K kroneckerQuiver)
    (a b c d : Fin 2) :
    kronE (diff1 K kroneckerQuiver g) a b c d =
      (if b = d then kronX g a c else 0) -
      (if c = b then kronY g a d else 0) -
      (if c = a then kronU g b d else 0) +
      (if a = d then kronV g b c else 0) := by
  have h1 : g.1 a kV0 (dualR K kroneckerQuiver kV0 b (kronDelta K d)) (kArr c) =
      if b = d then kronX g a c else 0 := by
    have hdr : dualR K kroneckerQuiver kV0 b (kronDelta K d) =
        (if b = d then (1 : K) else 0) • (fun _ : QPath kroneckerQuiver kV0 kV0 => (1 : K)) := by
      funext p; rw [kron_path00_eq_nil p]; simp [dualR, kronDelta, kronPath01ToFin]; rfl
    let g1 : (QPath kroneckerQuiver kV0 kV0 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
      g.1 a kV0
    change g1 (dualR K kroneckerQuiver kV0 b (kronDelta K d)) (kArr c) = _
    rw [hdr, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : b = d
    · simp [h, kronX, g1]; rfl
    · simp [h]
  have h2 : regR K kroneckerQuiver kV1 b (g.1 a kV1 (kronDelta K d)) (kArr c) =
      if c = b then kronY g a d else 0 := by
    fin_cases b <;> fin_cases c <;> rfl
  have h3 : regL K kroneckerQuiver a kV0 (g.2 kV0 b (kronDelta K d)) (kArr c) =
      if c = a then kronU g b d else 0 := by
    fin_cases a <;> fin_cases c <;> rfl
  have h4 : g.2 kV1 b (dualL K kroneckerQuiver a kV1 (kronDelta K d)) (kArr c) =
      if a = d then kronV g b c else 0 := by
    have hdl : dualL K kroneckerQuiver a kV1 (kronDelta K d) =
        (if a = d then (1 : K) else 0) • (fun _ : QPath kroneckerQuiver kV1 kV1 => (1 : K)) := by
      funext p; rw [kron_path11_eq_nil p]
      simp [dualL, QPath.comp, QPath.arrow, kronDelta, kronPath01ToFin]; rfl
    let g2 : (QPath kroneckerQuiver kV1 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
      g.2 kV1 b
    change g2 (dualL K kroneckerQuiver a kV1 (kronDelta K d)) (kArr c) = _
    rw [hdl, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : a = d
    · simp [h, kronV, g2]; rfl
    · simp [h]
  change g.1 a kV0 (dualR K kroneckerQuiver kV0 b (kronDelta K d)) (kArr c) -
    regR K kroneckerQuiver kV1 b (g.1 a kV1 (kronDelta K d)) (kArr c) -
    (regL K kroneckerQuiver a kV0 (g.2 kV0 b (kronDelta K d)) (kArr c) -
    g.2 kV1 b (dualL K kroneckerQuiver a kV1 (kronDelta K d)) (kArr c)) = _
  rw [h1, h2, h3, h4]
  ring

private def kronBuildC0 (K : Type) [CommRing K] (a0 a1 : K) : Cochain0 K kroneckerQuiver :=
  fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      { toFun := fun φ _ => φ kNil0 * a0
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    | ⟨1, _⟩, ⟨1, _⟩ =>
      { toFun := fun φ _ => φ kNil1 * a1
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    | _, _ => 0

private def kronBuildC1 (K : Type) [CommRing K]
    (x y u v : Fin 2 → Fin 2 → K) : Cochain1 K kroneckerQuiver :=
  (fun a j =>
    match j with
    | ⟨0, _⟩ =>
      { toFun := fun φ p => φ kNil0 * x a (kronPath01ToFin p)
        map_add' := fun φ₁ φ₂ => by
          funext p; change (φ₁ kNil0 + φ₂ kNil0) * _ = φ₁ kNil0 * _ + φ₂ kNil0 * _; ring
        map_smul' := fun c φ => by
          funext p; change (c * φ kNil0) * _ = c * (φ kNil0 * _); ring }
    | ⟨1, _⟩ =>
      { toFun := fun φ _ => φ (kArr kE0) * y a 0 + φ (kArr kE1) * y a 1
        map_add' := fun φ₁ φ₂ => by
          funext _
          change (φ₁ (kArr kE0) + φ₂ (kArr kE0)) * _ + (φ₁ (kArr kE1) + φ₂ (kArr kE1)) * _ =
            (φ₁ (kArr kE0) * _ + φ₁ (kArr kE1) * _) + (φ₂ (kArr kE0) * _ + φ₂ (kArr kE1) * _)
          ring
        map_smul' := fun c φ => by
          funext _
          change (c * φ (kArr kE0)) * _ + (c * φ (kArr kE1)) * _ =
            c * (φ (kArr kE0) * _ + φ (kArr kE1) * _)
          ring },
   fun i b =>
    match i with
    | ⟨0, _⟩ =>
      { toFun := fun φ _ => φ (kArr kE0) * u b 0 + φ (kArr kE1) * u b 1
        map_add' := fun φ₁ φ₂ => by
          funext _
          change (φ₁ (kArr kE0) + φ₂ (kArr kE0)) * _ + (φ₁ (kArr kE1) + φ₂ (kArr kE1)) * _ =
            (φ₁ (kArr kE0) * _ + φ₁ (kArr kE1) * _) + (φ₂ (kArr kE0) * _ + φ₂ (kArr kE1) * _)
          ring
        map_smul' := fun c φ => by
          funext _
          change (c * φ (kArr kE0)) * _ + (c * φ (kArr kE1)) * _ =
            c * (φ (kArr kE0) * _ + φ (kArr kE1) * _)
          ring }
    | ⟨1, _⟩ =>
      { toFun := fun φ p => φ kNil1 * v b (kronPath01ToFin p)
        map_add' := fun φ₁ φ₂ => by
          funext p; change (φ₁ kNil1 + φ₂ kNil1) * _ = φ₁ kNil1 * _ + φ₂ kNil1 * _; ring
        map_smul' := fun c φ => by
          funext p; change (c * φ kNil1) * _ = c * (φ kNil1 * _); ring })

private theorem kronX_build {K : Type} [CommRing K] (x y u v : Fin 2 → Fin 2 → K)
    (a c : Fin 2) : kronX (kronBuildC1 K x y u v) a c = x a c := by
  change (1 : K) * x a (kronPath01ToFin (kArr c)) = x a c
  rw [kronPath01ToFin_kArr, one_mul]

private theorem kronY_build {K : Type} [CommRing K] (x y u v : Fin 2 → Fin 2 → K)
    (a d : Fin 2) : kronY (kronBuildC1 K x y u v) a d = y a d := by
  change kronDelta K d (kArr kE0) * y a 0 + kronDelta K d (kArr kE1) * y a 1 = y a d
  fin_cases d <;> simp [kronDelta, kronPath01ToFin_kArr]

private theorem kronU_build {K : Type} [CommRing K] (x y u v : Fin 2 → Fin 2 → K)
    (b d : Fin 2) : kronU (kronBuildC1 K x y u v) b d = u b d := by
  change kronDelta K d (kArr kE0) * u b 0 + kronDelta K d (kArr kE1) * u b 1 = u b d
  fin_cases d <;> simp [kronDelta, kronPath01ToFin_kArr]

private theorem kronV_build {K : Type} [CommRing K] (x y u v : Fin 2 → Fin 2 → K)
    (b c : Fin 2) : kronV (kronBuildC1 K x y u v) b c = v b c := by
  change (1 : K) * v b (kronPath01ToFin (kArr c)) = v b c
  rw [kronPath01ToFin_kArr, one_mul]

private theorem kron_c1_ext {K : Type} [CommRing K] (g₁ g₂ : Cochain1 K kroneckerQuiver)
    (hx : ∀ a c, kronX g₁ a c = kronX g₂ a c)
    (hy : ∀ a d, kronY g₁ a d = kronY g₂ a d)
    (hu : ∀ b d, kronU g₁ b d = kronU g₂ b d)
    (hv : ∀ b c, kronV g₁ b c = kronV g₂ b c) : g₁ = g₂ := by
  apply Prod.ext
  · funext a j
    match j with
    | ⟨0, _⟩ =>
      ext φ p
      let φ' : QPath kroneckerQuiver kV0 kV0 → K := φ
      have hφ : φ' = φ' kNil0 • (fun _ => (1 : K)) := by
        funext q; rw [kron_path00_eq_nil q]; simp
      have hp := kronPath01_eq_kArr p
      change g₁.1 a kV0 φ' p = g₂.1 a kV0 φ' p
      rw [hφ, hp]
      let f1 : (QPath kroneckerQuiver kV0 kV0 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
        g₁.1 a kV0
      let f2 : (QPath kroneckerQuiver kV0 kV0 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
        g₂.1 a kV0
      change f1 (φ' kNil0 • fun _ => 1) (kArr (kronPath01ToFin p)) =
        f2 (φ' kNil0 • fun _ => 1) (kArr (kronPath01ToFin p))
      rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact congrArg (φ' kNil0 * ·) (hx a (kronPath01ToFin p))
    | ⟨1, _⟩ =>
      ext φ p
      let φ' : QPath kroneckerQuiver kV0 kV1 → K := φ
      let f1 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV1 kV1 → K) :=
        g₁.1 a kV1
      let f2 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV1 kV1 → K) :=
        g₂.1 a kV1
      change f1 φ' p = f2 φ' p
      rw [kron_path11_eq_nil p, kron_fun_eq_sum K φ', map_add, map_add,
        map_smul, map_smul, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change φ' (kArr kE0) * kronY g₁ a 0 + φ' (kArr kE1) * kronY g₁ a 1 =
        φ' (kArr kE0) * kronY g₂ a 0 + φ' (kArr kE1) * kronY g₂ a 1
      rw [hy a 0, hy a 1]
  · funext i b
    match i with
    | ⟨0, _⟩ =>
      ext φ p
      let φ' : QPath kroneckerQuiver kV0 kV1 → K := φ
      let f1 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV0 → K) :=
        g₁.2 kV0 b
      let f2 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV0 → K) :=
        g₂.2 kV0 b
      change f1 φ' p = f2 φ' p
      rw [kron_path00_eq_nil p, kron_fun_eq_sum K φ', map_add, map_add,
        map_smul, map_smul, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change φ' (kArr kE0) * kronU g₁ b 0 + φ' (kArr kE1) * kronU g₁ b 1 =
        φ' (kArr kE0) * kronU g₂ b 0 + φ' (kArr kE1) * kronU g₂ b 1
      rw [hu b 0, hu b 1]
    | ⟨1, _⟩ =>
      ext φ p
      let φ' : QPath kroneckerQuiver kV1 kV1 → K := φ
      have hφ : φ' = φ' kNil1 • (fun _ => (1 : K)) := by
        funext q; rw [kron_path11_eq_nil q]; simp
      have hp := kronPath01_eq_kArr p
      let f1 : (QPath kroneckerQuiver kV1 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
        g₁.2 kV1 b
      let f2 : (QPath kroneckerQuiver kV1 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
        g₂.2 kV1 b
      change f1 φ' p = f2 φ' p
      rw [hφ, hp, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact congrArg (φ' kNil1 * ·) (hv b (kronPath01ToFin p))

private theorem kron_c2_ext {K : Type} [CommRing K] (η₁ η₂ : Cochain2 K kroneckerQuiver)
    (hE : ∀ a b c d, kronE η₁ a b c d = kronE η₂ a b c d) : η₁ = η₂ := by
  funext a b
  ext φ p
  let φ' : QPath kroneckerQuiver kV0 kV1 → K := φ
  let f1 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
    η₁ a b
  let f2 : (QPath kroneckerQuiver kV0 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV1 → K) :=
    η₂ a b
  change f1 φ' p = f2 φ' p
  rw [kronPath01_eq_kArr p, kron_fun_eq_sum K φ', map_add, map_add,
    map_smul, map_smul, map_smul, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change φ' (kArr kE0) * kronE η₁ a b (kronPath01ToFin p) 0 +
      φ' (kArr kE1) * kronE η₁ a b (kronPath01ToFin p) 1 =
    φ' (kArr kE0) * kronE η₂ a b (kronPath01ToFin p) 0 +
      φ' (kArr kE1) * kronE η₂ a b (kronPath01ToFin p) 1
  rw [hE a b (kronPath01ToFin p) 0, hE a b (kronPath01ToFin p) 1]

private theorem part6_ext0 (K : Type) [CommRing K] :
    Subsingleton (Ext0 K kroneckerQuiver) := by
  refine ⟨fun f₁ f₂ => ?_⟩
  apply Subtype.ext
  funext i j
  ext φ p
  have hzero : ∀ (f : Ext0 K kroneckerQuiver) (i j : kroneckerQuiver.V)
      (φ : QPath kroneckerQuiver i j → K) (p : QPath kroneckerQuiver j i),
      f.1 i j φ p = 0 := by
    intro f i j φ p
    have h0 : f.1 kV0 kV0 (fun _ => 1) kNil0 = 0 := by
      have hx := kron_diff0_x f.1 0 0
      rw [f.2] at hx
      have h0' : kronX (0 : Cochain1 K kroneckerQuiver) 0 0 = 0 := rfl
      rw [h0'] at hx; simpa using hx.symm
    have h1 : f.1 kV1 kV1 (fun _ => 1) kNil1 = 0 := by
      have hy := kron_diff0_y f.1 0 0
      rw [f.2] at hy
      have h0' : kronY (0 : Cochain1 K kroneckerQuiver) 0 0 = 0 := rfl
      rw [h0'] at hy; simpa using hy.symm
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      let φ' : QPath kroneckerQuiver kV0 kV0 → K := φ
      let g0 : (QPath kroneckerQuiver kV0 kV0 → K) →ₗ[K] (QPath kroneckerQuiver kV0 kV0 → K) :=
        f.1 kV0 kV0
      change g0 φ' p = 0
      rw [kron_path00_eq_nil p]
      have hφ : φ' = φ' kNil0 • (fun _ => (1 : K)) := by
        funext q; rw [kron_path00_eq_nil q]; simp
      rw [hφ, map_smul, Pi.smul_apply, smul_eq_mul]
      change φ' kNil0 * f.1 kV0 kV0 (fun _ => 1) kNil0 = 0
      rw [h0, mul_zero]
    | ⟨0, _⟩, ⟨1, _⟩ => exact kron_path10_empty.elim p
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have hφ : φ = 0 := by funext q; exact kron_path10_empty.elim q
      rw [hφ, map_zero, Pi.zero_apply]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      let φ' : QPath kroneckerQuiver kV1 kV1 → K := φ
      let g1 : (QPath kroneckerQuiver kV1 kV1 → K) →ₗ[K] (QPath kroneckerQuiver kV1 kV1 → K) :=
        f.1 kV1 kV1
      change g1 φ' p = 0
      rw [kron_path11_eq_nil p]
      have hφ : φ' = φ' kNil1 • (fun _ => (1 : K)) := by
        funext q; rw [kron_path11_eq_nil q]; simp
      rw [hφ, map_smul, Pi.smul_apply, smul_eq_mul]
      change φ' kNil1 * f.1 kV1 kV1 (fun _ => 1) kNil1 = 0
      rw [h1, mul_zero]
  rw [hzero f₁, hzero f₂]

private theorem part6_ext1 (K : Type) [CommRing K] :
    Nonempty (Ext1 K kroneckerQuiver ≃ₗ[K] (Fin 3 → K)) := by
  let inv1 : LinearMap.ker (diff1 K kroneckerQuiver) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun g i =>
        match i with
        | ⟨0, _⟩ => kronU g.1 0 1
        | ⟨1, _⟩ => kronU g.1 1 0
        | ⟨2, _⟩ => kronV g.1 1 1 - kronV g.1 0 0
      map_add' := fun g₁ g₂ => by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ =>
          change (kronV g₁.1 1 1 + kronV g₂.1 1 1) - (kronV g₁.1 0 0 + kronV g₂.1 0 0) =
            (kronV g₁.1 1 1 - kronV g₁.1 0 0) + (kronV g₂.1 1 1 - kronV g₂.1 0 0)
          ring
      map_smul' := fun c g => by
        funext i
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ =>
          change c * kronV g.1 1 1 - c * kronV g.1 0 0 =
            c * (kronV g.1 1 1 - kronV g.1 0 0)
          ring }
  have hker_le : (LinearMap.range (diff0 K kroneckerQuiver)).comap
      (LinearMap.ker (diff1 K kroneckerQuiver)).subtype ≤ LinearMap.ker inv1 := by
    rintro ⟨g, hg⟩ ⟨f, hf⟩
    rw [LinearMap.mem_ker]
    funext i
    have hfu01 := kron_diff0_u f 0 1
    have hfu10 := kron_diff0_u f 1 0
    have hfv11 := kron_diff0_v f 1 1
    have hfv00 := kron_diff0_v f 0 0
    have hfg : diff0 K kroneckerQuiver f = g := hf
    rw [hfg] at hfu01 hfu10 hfv11 hfv00
    match i with
    | ⟨0, _⟩ => change kronU g 0 1 = 0; simpa using hfu01
    | ⟨1, _⟩ => change kronU g 1 0 = 0; simpa using hfu10
    | ⟨2, _⟩ => change kronV g 1 1 - kronV g 0 0 = 0; rw [hfv11, hfv00]; simp
  let toFun1 : Ext1 K kroneckerQuiver →ₗ[K] (Fin 3 → K) :=
    Submodule.liftQ _ inv1 hker_le
  have hbij : Function.Bijective toFun1 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ g =>
        rw [Submodule.Quotient.mk_eq_zero]
        change g.1 ∈ LinearMap.range (diff0 K kroneckerQuiver)
        have h0 : inv1 g = 0 := hq
        have hu01 : kronU g.1 0 1 = 0 := congrFun h0 0
        have hu10 : kronU g.1 1 0 = 0 := congrFun h0 1
        have hvdiff : kronV g.1 1 1 - kronV g.1 0 0 = 0 := congrFun h0 2
        have hv11 : kronV g.1 1 1 = kronV g.1 0 0 := sub_eq_zero.mp hvdiff
        have hE : ∀ a b c d : Fin 2,
            (if b = d then kronX g.1 a c else 0) -
            (if c = b then kronY g.1 a d else 0) -
            (if c = a then kronU g.1 b d else 0) +
            (if a = d then kronV g.1 b c else 0) = 0 := by
          intro a b c d
          have h1 := kron_diff1_eq g.1 a b c d
          rw [g.2] at h1
          have h2 : kronE (0 : Cochain2 K kroneckerQuiver) a b c d = 0 := rfl
          rw [h2] at h1
          exact h1.symm
        have e0001 := hE 0 0 0 1; simp at e0001
        have e0010 := hE 0 0 1 0; simp at e0010
        have e0100 := hE 0 1 0 0; simp at e0100
        have e0101 := hE 0 1 0 1; simp at e0101
        have e0110 := hE 0 1 1 0; simp at e0110
        have e1000 := hE 1 0 0 0; simp at e1000
        have e1001 := hE 1 0 0 1; simp at e1001
        have e1010 := hE 1 0 1 0; simp at e1010
        have e1011 := hE 1 0 1 1; simp at e1011
        have e1110 := hE 1 1 1 0; simp at e1110
        have e1111 := hE 1 1 1 1; simp at e1111
        have hy11 : kronY g.1 1 1 = kronV g.1 0 0 := by
          have h' := congrArg (· + kronY g.1 1 1) e1001
          simpa [add_assoc, add_comm, add_left_comm] using h'.symm
        have hx11 : kronX g.1 1 1 = kronU g.1 0 0 := sub_eq_zero.mp e1010
        have hu11 : kronU g.1 1 1 = kronU g.1 0 0 := by
          rw [hx11, hy11, hv11] at e1111
          have h' := congrArg (· + kronU g.1 1 1) e1111
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h'.symm
        have hx00 : kronX g.1 0 0 = kronU g.1 0 0 := by
          rw [← hu11]; exact sub_eq_zero.mp e0101
        have hv01 : kronV g.1 0 1 = 0 := by rw [hu01] at e1011; simpa using e1011
        have hx01 : kronX g.1 0 1 = 0 := by rw [hv01] at e0010; simpa using e0010
        have hv10 : kronV g.1 1 0 = 0 := by rw [hu10] at e0100; simpa using e0100
        have hy10 : kronY g.1 1 0 = 0 := by rw [hu10] at e1110; simpa using e1110
        have hx10 : kronX g.1 1 0 = 0 := by rw [hy10] at e1000; simpa using e1000
        have hy00 : kronY g.1 0 0 = kronV g.1 0 0 := by
          rw [hv11] at e0110
          have h' := congrArg (· + kronY g.1 0 0) e0110
          simpa [add_assoc, add_comm, add_left_comm] using h'.symm
        have hy01 : kronY g.1 0 1 = 0 := by rw [hu01] at e0001; simpa using e0001
        refine ⟨kronBuildC0 K (kronU g.1 0 0) (-kronV g.1 0 0), ?_⟩
        apply kron_c1_ext
        · intro a c
          rw [kron_diff0_x]
          change (if c = a then (1 : K) * kronU g.1 0 0 else 0) = kronX g.1 a c
          fin_cases a <;> fin_cases c <;> simp [hx00, hx01, hx10, hx11]
        · intro a d
          rw [kron_diff0_y]
          change -(if a = d then (1 : K) * (-kronV g.1 0 0) else 0) = kronY g.1 a d
          fin_cases a <;> fin_cases d <;> simp [hy00, hy01, hy10, hy11]
        · intro b d
          rw [kron_diff0_u]
          change (if b = d then (1 : K) * kronU g.1 0 0 else 0) = kronU g.1 b d
          fin_cases b <;> fin_cases d <;> simp [hu01, hu10, hu11]
        · intro b c
          rw [kron_diff0_v]
          change -(if c = b then (1 : K) * (-kronV g.1 0 0) else 0) = kronV g.1 b c
          fin_cases b <;> fin_cases c <;> simp [hv01, hv10, hv11]
    · intro w
      let c0 := w 0
      let c1 := w 1
      let c2 := w 2
      let g := kronBuildC1 K
        (fun a c => match a, c with
          | ⟨0, _⟩, ⟨0, _⟩ => c2 | ⟨0, _⟩, ⟨1, _⟩ => -c0
          | ⟨1, _⟩, ⟨0, _⟩ => -c1 | ⟨1, _⟩, ⟨1, _⟩ => 0)
        (fun a d => match a, d with
          | ⟨0, _⟩, ⟨0, _⟩ => c2 | ⟨0, _⟩, ⟨1, _⟩ => -c0
          | ⟨1, _⟩, ⟨0, _⟩ => -c1 | ⟨1, _⟩, ⟨1, _⟩ => 0)
        (fun b d => match b, d with
          | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => c0
          | ⟨1, _⟩, ⟨0, _⟩ => c1 | ⟨1, _⟩, ⟨1, _⟩ => c2)
        (fun b c => match b, c with
          | ⟨0, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨1, _⟩ => c0
          | ⟨1, _⟩, ⟨0, _⟩ => c1 | ⟨1, _⟩, ⟨1, _⟩ => c2)
      have hg : g ∈ LinearMap.ker (diff1 K kroneckerQuiver) := by
        rw [LinearMap.mem_ker]
        apply kron_c2_ext
        intro a b c d
        have h0 : kronE (0 : Cochain2 K kroneckerQuiver) a b c d = 0 := rfl
        rw [kron_diff1_eq, h0]
        simp only [g, kronX_build, kronY_build, kronU_build, kronV_build]
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp
      refine ⟨Submodule.Quotient.mk ⟨g, hg⟩, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => change kronU g 0 1 = w 0; rw [kronU_build]
      | ⟨1, _⟩ => change kronU g 1 0 = w 1; rw [kronU_build]
      | ⟨2, _⟩ => change kronV g 1 1 - kronV g 0 0 = w 2; rw [kronV_build, kronV_build]; simp [c2]
  exact ⟨LinearEquiv.ofBijective toFun1 hbij⟩

private theorem part6_ext2 (K : Type) [CommRing K] :
    Nonempty (Ext2 K kroneckerQuiver ≃ₗ[K] (Fin 5 → K)) := by
  let inv2Fun : Cochain2 K kroneckerQuiver → Fin 5 → K := fun η i =>
    match i with
    | ⟨0, _⟩ => kronE η 0 0 1 1
    | ⟨1, _⟩ => kronE η 0 0 0 1 + kronE η 0 0 1 0 - kronE η 0 1 1 1 - kronE η 1 0 1 1
    | ⟨2, _⟩ => kronE η 1 1 0 0
    | ⟨3, _⟩ => kronE η 1 1 0 1 + kronE η 1 1 1 0 - kronE η 0 1 0 0 - kronE η 1 0 0 0
    | ⟨4, _⟩ => kronE η 0 0 0 0 - kronE η 0 1 0 1 - kronE η 0 1 1 0 - kronE η 1 0 0 1 -
        kronE η 1 0 1 0 + kronE η 1 1 1 1
  let inv2 : Cochain2 K kroneckerQuiver →ₗ[K] (Fin 5 → K) :=
    { toFun := inv2Fun
      map_add' := fun η₁ η₂ => by
        funext i
        have ha : ∀ a b c d, kronE (η₁ + η₂) a b c d = kronE η₁ a b c d + kronE η₂ a b c d :=
          fun _ _ _ _ => rfl
        match i with
        | ⟨0, _⟩ => exact ha 0 0 1 1
        | ⟨1, _⟩ =>
          change kronE (η₁ + η₂) 0 0 0 1 + kronE (η₁ + η₂) 0 0 1 0 -
            kronE (η₁ + η₂) 0 1 1 1 - kronE (η₁ + η₂) 1 0 1 1 =
            (kronE η₁ 0 0 0 1 + kronE η₁ 0 0 1 0 - kronE η₁ 0 1 1 1 - kronE η₁ 1 0 1 1) +
            (kronE η₂ 0 0 0 1 + kronE η₂ 0 0 1 0 - kronE η₂ 0 1 1 1 - kronE η₂ 1 0 1 1)
          simp only [ha]; ring
        | ⟨2, _⟩ => exact ha 1 1 0 0
        | ⟨3, _⟩ =>
          change kronE (η₁ + η₂) 1 1 0 1 + kronE (η₁ + η₂) 1 1 1 0 -
            kronE (η₁ + η₂) 0 1 0 0 - kronE (η₁ + η₂) 1 0 0 0 =
            (kronE η₁ 1 1 0 1 + kronE η₁ 1 1 1 0 - kronE η₁ 0 1 0 0 - kronE η₁ 1 0 0 0) +
            (kronE η₂ 1 1 0 1 + kronE η₂ 1 1 1 0 - kronE η₂ 0 1 0 0 - kronE η₂ 1 0 0 0)
          simp only [ha]; ring
        | ⟨4, _⟩ =>
          change kronE (η₁ + η₂) 0 0 0 0 - kronE (η₁ + η₂) 0 1 0 1 -
            kronE (η₁ + η₂) 0 1 1 0 - kronE (η₁ + η₂) 1 0 0 1 -
            kronE (η₁ + η₂) 1 0 1 0 + kronE (η₁ + η₂) 1 1 1 1 =
            (kronE η₁ 0 0 0 0 - kronE η₁ 0 1 0 1 - kronE η₁ 0 1 1 0 - kronE η₁ 1 0 0 1 -
              kronE η₁ 1 0 1 0 + kronE η₁ 1 1 1 1) +
            (kronE η₂ 0 0 0 0 - kronE η₂ 0 1 0 1 - kronE η₂ 0 1 1 0 - kronE η₂ 1 0 0 1 -
              kronE η₂ 1 0 1 0 + kronE η₂ 1 1 1 1)
          simp only [ha]; ring
      map_smul' := fun c η => by
        funext i
        have hs : ∀ a b c' d, kronE (c • η) a b c' d = c * kronE η a b c' d :=
          fun _ _ _ _ => rfl
        match i with
        | ⟨0, _⟩ => exact hs 0 0 1 1
        | ⟨1, _⟩ =>
          change kronE (c • η) 0 0 0 1 + kronE (c • η) 0 0 1 0 -
            kronE (c • η) 0 1 1 1 - kronE (c • η) 1 0 1 1 =
            c * (kronE η 0 0 0 1 + kronE η 0 0 1 0 - kronE η 0 1 1 1 - kronE η 1 0 1 1)
          simp only [hs]; ring
        | ⟨2, _⟩ => exact hs 1 1 0 0
        | ⟨3, _⟩ =>
          change kronE (c • η) 1 1 0 1 + kronE (c • η) 1 1 1 0 -
            kronE (c • η) 0 1 0 0 - kronE (c • η) 1 0 0 0 =
            c * (kronE η 1 1 0 1 + kronE η 1 1 1 0 - kronE η 0 1 0 0 - kronE η 1 0 0 0)
          simp only [hs]; ring
        | ⟨4, _⟩ =>
          change kronE (c • η) 0 0 0 0 - kronE (c • η) 0 1 0 1 -
            kronE (c • η) 0 1 1 0 - kronE (c • η) 1 0 0 1 -
            kronE (c • η) 1 0 1 0 + kronE (c • η) 1 1 1 1 =
            c * (kronE η 0 0 0 0 - kronE η 0 1 0 1 - kronE η 0 1 1 0 - kronE η 1 0 0 1 -
              kronE η 1 0 1 0 + kronE η 1 1 1 1)
          simp only [hs]; ring }
  have hker_le : LinearMap.range (diff1 K kroneckerQuiver) ≤ LinearMap.ker inv2 := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    match i with
    | ⟨0, _⟩ => change kronE (diff1 K kroneckerQuiver g) 0 0 1 1 = 0; simp [kron_diff1_eq]
    | ⟨1, _⟩ =>
      change kronE (diff1 K kroneckerQuiver g) 0 0 0 1 +
          kronE (diff1 K kroneckerQuiver g) 0 0 1 0 -
          kronE (diff1 K kroneckerQuiver g) 0 1 1 1 -
          kronE (diff1 K kroneckerQuiver g) 1 0 1 1 = 0
      simp only [kron_diff1_eq]; simp; ring
    | ⟨2, _⟩ => change kronE (diff1 K kroneckerQuiver g) 1 1 0 0 = 0; simp [kron_diff1_eq]
    | ⟨3, _⟩ =>
      change kronE (diff1 K kroneckerQuiver g) 1 1 0 1 +
          kronE (diff1 K kroneckerQuiver g) 1 1 1 0 -
          kronE (diff1 K kroneckerQuiver g) 0 1 0 0 -
          kronE (diff1 K kroneckerQuiver g) 1 0 0 0 = 0
      simp only [kron_diff1_eq]; simp; ring
    | ⟨4, _⟩ =>
      change kronE (diff1 K kroneckerQuiver g) 0 0 0 0 -
          kronE (diff1 K kroneckerQuiver g) 0 1 0 1 -
          kronE (diff1 K kroneckerQuiver g) 0 1 1 0 -
          kronE (diff1 K kroneckerQuiver g) 1 0 0 1 -
          kronE (diff1 K kroneckerQuiver g) 1 0 1 0 +
          kronE (diff1 K kroneckerQuiver g) 1 1 1 1 = 0
      simp only [kron_diff1_eq]; simp; ring
  let toFun2 : Ext2 K kroneckerQuiver →ₗ[K] (Fin 5 → K) :=
    Submodule.liftQ _ inv2 hker_le
  have hbij : Function.Bijective toFun2 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ η =>
        rw [Submodule.Quotient.mk_eq_zero]
        have h0 : inv2 η = 0 := hq
        have hf0 : kronE η 0 0 1 1 = 0 := congrFun h0 0
        have hf1 : kronE η 0 0 0 1 + kronE η 0 0 1 0 - kronE η 0 1 1 1 -
            kronE η 1 0 1 1 = 0 := congrFun h0 1
        have hf2 : kronE η 1 1 0 0 = 0 := congrFun h0 2
        have hf3 : kronE η 1 1 0 1 + kronE η 1 1 1 0 - kronE η 0 1 0 0 -
            kronE η 1 0 0 0 = 0 := congrFun h0 3
        have hf4 : kronE η 0 0 0 0 - kronE η 0 1 0 1 - kronE η 0 1 1 0 - kronE η 1 0 0 1 -
            kronE η 1 0 1 0 + kronE η 1 1 1 1 = 0 := congrFun h0 4
        let g := kronBuildC1 K
          (fun a c => match a, c with
            | ⟨0, _⟩, ⟨0, _⟩ => kronE η 0 1 0 1 + kronE η 1 0 0 1 + kronE η 1 0 1 0 -
                kronE η 1 1 1 1
            | ⟨0, _⟩, ⟨1, _⟩ => kronE η 0 0 1 0 - kronE η 1 0 1 1
            | ⟨1, _⟩, ⟨0, _⟩ => kronE η 1 0 0 0 - kronE η 1 1 1 0
            | ⟨1, _⟩, ⟨1, _⟩ => kronE η 1 0 1 0)
          (fun a d => match a, d with
            | ⟨0, _⟩, ⟨0, _⟩ => -kronE η 0 1 1 0
            | ⟨0, _⟩, ⟨1, _⟩ => kronE η 0 0 1 0 - kronE η 0 1 1 1 - kronE η 1 0 1 1
            | ⟨1, _⟩, ⟨0, _⟩ => -kronE η 1 1 1 0
            | ⟨1, _⟩, ⟨1, _⟩ => -kronE η 1 0 0 1)
          (fun b d => if b = 1 ∧ d = 1 then kronE η 1 0 0 1 + kronE η 1 0 1 0 - kronE η 1 1 1 1 else 0)
          (fun b c => if b = 0 ∧ c = 1 then kronE η 1 0 1 1
            else if b = 1 ∧ c = 0 then kronE η 0 1 0 0 else 0)
        refine ⟨g, ?_⟩
        apply kron_c2_ext
        intro a b c d
        rw [kron_diff1_eq]
        simp only [g, kronX_build, kronY_build, kronU_build, kronV_build]
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> first | (ring_nf; done) | skip
        · have h' := congrArg (fun t => kronE η 0 0 0 0 - t) hf4
          rw [sub_zero] at h'
          rw [← h']; ring
        · have h' := congrArg (fun t => kronE η 0 0 0 1 - t) hf1
          rw [sub_zero] at h'
          rw [← h']; ring
        · exact hf0.symm
        · exact hf2.symm
        · have h' := congrArg (fun t => kronE η 1 1 0 1 - t) hf3
          rw [sub_zero] at h'
          rw [← h']; ring
    · intro w
      let cval : Fin 2 → Fin 2 → Fin 2 → Fin 2 → K := fun a b c d =>
        match a, b, c, d with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => w 4
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => w 1
        | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => w 0
        | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => w 2
        | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => w 3
        | _, _, _, _ => 0
      let η : Cochain2 K kroneckerQuiver := fun a b =>
        { toFun := fun φ p =>
            φ (kArr kE0) * cval a b (kronPath01ToFin p) 0 +
              φ (kArr kE1) * cval a b (kronPath01ToFin p) 1
          map_add' := fun φ₁ φ₂ => by
            funext p
            change (φ₁ (kArr kE0) + φ₂ (kArr kE0)) * _ + (φ₁ (kArr kE1) + φ₂ (kArr kE1)) * _ =
              (φ₁ (kArr kE0) * _ + φ₁ (kArr kE1) * _) + (φ₂ (kArr kE0) * _ + φ₂ (kArr kE1) * _)
            ring
          map_smul' := fun c φ => by
            funext p
            change (c * φ (kArr kE0)) * _ + (c * φ (kArr kE1)) * _ =
              c * (φ (kArr kE0) * _ + φ (kArr kE1) * _)
            ring }
      have hη : ∀ a b c d, kronE η a b c d = cval a b c d := by
        intro a b c d
        change kronDelta K d (kArr kE0) * cval a b (kronPath01ToFin (kArr c)) 0 +
            kronDelta K d (kArr kE1) * cval a b (kronPath01ToFin (kArr c)) 1 = cval a b c d
        rw [kronPath01ToFin_kArr]
        fin_cases d <;> simp [kronDelta, kronPath01ToFin_kArr]
      refine ⟨Submodule.Quotient.mk η, ?_⟩
      funext i
      match i with
      | ⟨0, _⟩ => change kronE η 0 0 1 1 = w 0; rw [hη]; rfl
      | ⟨1, _⟩ =>
        change kronE η 0 0 0 1 + kronE η 0 0 1 0 - kronE η 0 1 1 1 - kronE η 1 0 1 1 = w 1
        rw [hη, hη, hη, hη]; change w 1 + 0 - 0 - 0 = w 1; ring
      | ⟨2, _⟩ => change kronE η 1 1 0 0 = w 2; rw [hη]; rfl
      | ⟨3, _⟩ =>
        change kronE η 1 1 0 1 + kronE η 1 1 1 0 - kronE η 0 1 0 0 - kronE η 1 0 0 0 = w 3
        rw [hη, hη, hη, hη]; change w 3 + 0 - 0 - 0 = w 3; ring
      | ⟨4, _⟩ =>
        change kronE η 0 0 0 0 - kronE η 0 1 0 1 - kronE η 0 1 1 0 - kronE η 1 0 0 1 -
          kronE η 1 0 1 0 + kronE η 1 1 1 1 = w 4
        rw [hη, hη, hη, hη, hη, hη]; change w 4 - 0 - 0 - 0 - 0 + 0 = w 4; ring
  exact ⟨LinearEquiv.ofBijective toFun2 hbij⟩

private theorem part6_kronecker (K : Type) [CommRing K] :
    Subsingleton (Ext0 K kroneckerQuiver) ∧
    Nonempty (Ext1 K kroneckerQuiver ≃ₗ[K] (Fin 3 → K)) ∧
    Nonempty (Ext2 K kroneckerQuiver ≃ₗ[K] (Fin 5 → K)) :=
  ⟨part6_ext0 K, part6_ext1 K, part6_ext2 K⟩


/-! ### Section 3: Tree Quiver Coordinate System and Universal `diff0`/`diff1` Formulas -/

private theorem tree_fun_eq_smul {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) {u v : Q.V} (p₀ : QPath Q u v) (φ : QPath Q u v → K) :
    φ = φ p₀ • (fun _ => (1 : K)) := by
  funext q
  have hq : q = p₀ := (tree_path_subsingleton hT u v).elim q p₀
  subst hq
  simp

private theorem tree_lmap_eq_eval {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) {u v w z : Q.V}
    (L : (QPath Q u v → K) →ₗ[K] (QPath Q w z → K))
    (p₀ : QPath Q u v) (q₀ : QPath Q w z) (φ : QPath Q u v → K) (q : QPath Q w z) :
    L φ q = φ p₀ * L (fun _ => 1) q₀ := by
  have hq : q = q₀ := (tree_path_subsingleton hT w z).elim q q₀
  subst hq
  conv_lhs => rw [tree_fun_eq_smul hT p₀ φ]
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

private def aVal {K : Type} [CommRing K] {Q : FinQuiver} (f : Cochain0 K Q) (v : Q.V) : K :=
  f v v (fun _ => 1) (QPath.nil v)

private def xVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) : K :=
  g.1 e (Q.src e) (fun _ => 1) (QPath.arrow e)

private def yVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) : K :=
  g.1 e (Q.tgt e) (fun _ => 1) (QPath.nil (Q.tgt e))

private def uVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) : K :=
  g.2 (Q.src e) e (fun _ => 1) (QPath.nil (Q.src e))

private def vVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) : K :=
  g.2 (Q.tgt e) e (fun _ => 1) (QPath.arrow e)

private def LVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (v : Q.V) (e : Q.E) : K :=
  if Q.src e = v then xVal g e else if Q.tgt e = v then -yVal g e else 0

private def RVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (v : Q.V) (e : Q.E) : K :=
  if Q.src e = v then uVal g e else if Q.tgt e = v then -vVal g e else 0

private def deltaVal {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (v : Q.V) (e : Q.E) : K :=
  LVal g v e - RVal g v e

private theorem LVal_src {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) :
    LVal g (Q.src e) e = xVal g e := by simp [LVal]

private theorem LVal_tgt {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (g : Cochain1 K Q) (e : Q.E) :
    LVal g (Q.tgt e) e = -yVal g e := by
  simp [LVal, tree_no_self_loop hT e]

private theorem RVal_src {K : Type} [CommRing K] {Q : FinQuiver} (g : Cochain1 K Q) (e : Q.E) :
    RVal g (Q.src e) e = uVal g e := by simp [RVal]

private theorem RVal_tgt {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (g : Cochain1 K Q) (e : Q.E) :
    RVal g (Q.tgt e) e = -vVal g e := by
  simp [RVal, tree_no_self_loop hT e]

private def diagVal {K : Type} [CommRing K] {Q : FinQuiver} (η : Cochain2 K Q) (e : Q.E) : K :=
  η e e (fun _ => 1) (QPath.arrow e)

private def signedOffVal {K : Type} [CommRing K] {Q : FinQuiver}
    (η : Cochain2 K Q) (a b : Q.E) : K :=
  if hss : Q.src a = Q.src b then
    η a b (fun _ => 1) (hss ▸ QPath.arrow a)
  else if htt : Q.tgt a = Q.tgt b then
    η a b (fun _ => 1) (htt.symm ▸ QPath.arrow b)
  else if hst : Q.src a = Q.tgt b then
    -(η a b (fun _ => 1) ((QPath.arrow a).comp (hst.symm ▸ QPath.arrow b)))
  else if hts : Q.tgt a = Q.src b then
    -(η a b (fun _ => 1) (hts ▸ QPath.nil (Q.tgt a)))
  else 0

private theorem tree_c0_ext {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f₁ f₂ : Cochain0 K Q) (ha : ∀ v, aVal f₁ v = aVal f₂ v) : f₁ = f₂ := by
  funext i j
  ext φ p
  by_cases hij : i = j
  · subst hij
    rw [tree_lmap_eq_eval hT (f₁ i i) (QPath.nil i) (QPath.nil i),
        tree_lmap_eq_eval hT (f₂ i i) (QPath.nil i) (QPath.nil i)]
    exact congrArg (φ (QPath.nil i) * ·) (ha i)
  · have hφ : φ = 0 := by
      funext q
      exact False.elim (hij (tree_no_cycle_path hT q p))
    rw [hφ, map_zero, map_zero]

private theorem tree_c1_ext {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (g₁ g₂ : Cochain1 K Q)
    (hx : ∀ e, xVal g₁ e = xVal g₂ e) (hy : ∀ e, yVal g₁ e = yVal g₂ e)
    (hu : ∀ e, uVal g₁ e = uVal g₂ e) (hv : ∀ e, vVal g₁ e = vVal g₂ e) : g₁ = g₂ := by
  apply Prod.ext
  · funext a j
    ext φ p
    by_cases h1 : j = Q.src a
    · subst h1
      rw [tree_lmap_eq_eval hT (g₁.1 a (Q.src a)) (QPath.nil (Q.src a)) (QPath.arrow a),
          tree_lmap_eq_eval hT (g₂.1 a (Q.src a)) (QPath.nil (Q.src a)) (QPath.arrow a)]
      exact congrArg (φ (QPath.nil (Q.src a)) * ·) (hx a)
    · by_cases h2 : j = Q.tgt a
      · subst h2
        rw [tree_lmap_eq_eval hT (g₁.1 a (Q.tgt a)) (QPath.arrow a) (QPath.nil (Q.tgt a)),
            tree_lmap_eq_eval hT (g₂.1 a (Q.tgt a)) (QPath.arrow a) (QPath.nil (Q.tgt a))]
        exact congrArg (φ (QPath.arrow a) * ·) (hy a)
      · have hφ : φ = 0 := by
          funext q
          rcases tree_c1_L_support hT q p with rfl | rfl
          · exact False.elim (h1 rfl)
          · exact False.elim (h2 rfl)
        rw [hφ, map_zero, map_zero]
  · funext i b
    ext φ p
    by_cases h1 : i = Q.src b
    · subst h1
      rw [tree_lmap_eq_eval hT (g₁.2 (Q.src b) b) (QPath.arrow b) (QPath.nil (Q.src b)),
          tree_lmap_eq_eval hT (g₂.2 (Q.src b) b) (QPath.arrow b) (QPath.nil (Q.src b))]
      exact congrArg (φ (QPath.arrow b) * ·) (hu b)
    · by_cases h2 : i = Q.tgt b
      · subst h2
        rw [tree_lmap_eq_eval hT (g₁.2 (Q.tgt b) b) (QPath.nil (Q.tgt b)) (QPath.arrow b),
            tree_lmap_eq_eval hT (g₂.2 (Q.tgt b) b) (QPath.nil (Q.tgt b)) (QPath.arrow b)]
        exact congrArg (φ (QPath.nil (Q.tgt b)) * ·) (hv b)
      · have hφ : φ = 0 := by
          funext q
          rcases tree_c1_R_support hT q p with rfl | rfl
          · exact False.elim (h1 rfl)
          · exact False.elim (h2 rfl)
        rw [hφ, map_zero, map_zero]

private theorem tree_c2_ext {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (η₁ η₂ : Cochain2 K Q)
    (hd : ∀ e, diagVal η₁ e = diagVal η₂ e)
    (ho : ∀ a b, a ≠ b → signedOffVal η₁ a b = signedOffVal η₂ a b) : η₁ = η₂ := by
  funext a b
  ext φ p
  by_cases hab : a = b
  · subst hab
    rw [tree_lmap_eq_eval hT (η₁ a a) (QPath.arrow a) (QPath.arrow a),
        tree_lmap_eq_eval hT (η₂ a a) (QPath.arrow a) (QPath.arrow a)]
    exact congrArg (φ (QPath.arrow a) * ·) (hd a)
  · by_cases hss : Q.src a = Q.src b
    · have ho' := ho a b hab
      simp only [signedOffVal, dif_pos hss] at ho'
      rw [tree_lmap_eq_eval hT (η₁ a b) (hss ▸ QPath.arrow b) (hss ▸ QPath.arrow a),
          tree_lmap_eq_eval hT (η₂ a b) (hss ▸ QPath.arrow b) (hss ▸ QPath.arrow a)]
      exact congrArg (φ (hss ▸ QPath.arrow b) * ·) ho'
    · by_cases htt : Q.tgt a = Q.tgt b
      · have ho' := ho a b hab
        simp only [signedOffVal, dif_neg hss, dif_pos htt] at ho'
        rw [tree_lmap_eq_eval hT (η₁ a b) (htt.symm ▸ QPath.arrow a) (htt.symm ▸ QPath.arrow b),
            tree_lmap_eq_eval hT (η₂ a b) (htt.symm ▸ QPath.arrow a) (htt.symm ▸ QPath.arrow b)]
        exact congrArg (φ (htt.symm ▸ QPath.arrow a) * ·) ho'
      · by_cases hst : Q.src a = Q.tgt b
        · have ho' := ho a b hab
          simp only [signedOffVal, dif_neg hss, dif_neg htt, dif_pos hst] at ho'
          have ho'' := neg_inj.mp ho'
          rw [tree_lmap_eq_eval hT (η₁ a b) (hst ▸ QPath.nil (Q.src a))
                ((QPath.arrow a).comp (hst.symm ▸ QPath.arrow b)),
              tree_lmap_eq_eval hT (η₂ a b) (hst ▸ QPath.nil (Q.src a))
                ((QPath.arrow a).comp (hst.symm ▸ QPath.arrow b))]
          exact congrArg (φ (hst ▸ QPath.nil (Q.src a)) * ·) ho''
        · by_cases hts : Q.tgt a = Q.src b
          · have ho' := ho a b hab
            simp only [signedOffVal, dif_neg hss, dif_neg htt, dif_neg hst, dif_pos hts] at ho'
            have ho'' := neg_inj.mp ho'
            rw [tree_lmap_eq_eval hT (η₁ a b) ((QPath.arrow b).comp (hts.symm ▸ QPath.arrow a))
                  (hts ▸ QPath.nil (Q.tgt a)),
                tree_lmap_eq_eval hT (η₂ a b) ((QPath.arrow b).comp (hts.symm ▸ QPath.arrow a))
                  (hts ▸ QPath.nil (Q.tgt a))]
            exact congrArg (φ ((QPath.arrow b).comp (hts.symm ▸ QPath.arrow a)) * ·) ho''
          · have hφ : φ = 0 := by
              funext q
              rcases tree_c2_support hT q p with h | h | h | h | h
              · exact False.elim (hab h)
              · exact False.elim (hss h)
              · exact False.elim (htt h)
              · exact False.elim (hst h)
              · exact False.elim (hts h)
            rw [hφ, map_zero, map_zero]

private def treeBuildC0 (K : Type) [CommRing K] (Q : FinQuiver) (a : Q.V → K) : Cochain0 K Q :=
  fun i j =>
    if h : i = j then
      { toFun := fun φ _ => φ (h ▸ QPath.nil i) * a i
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    else 0

private def treeBuildC1 (K : Type) [CommRing K] (Q : FinQuiver)
    (x y u v : Q.E → K) : Cochain1 K Q :=
  (fun a j =>
    if hs : j = Q.src a then
      { toFun := fun φ _ => φ (hs.symm ▸ QPath.nil (Q.src a)) * x a
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    else if ht : j = Q.tgt a then
      { toFun := fun φ _ => φ (ht.symm ▸ QPath.arrow a) * y a
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    else 0,
   fun i b =>
    if hs : i = Q.src b then
      { toFun := fun φ _ => φ (hs.symm ▸ QPath.arrow b) * u b
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    else if ht : i = Q.tgt b then
      { toFun := fun φ _ => φ (ht.symm ▸ QPath.nil (Q.tgt b)) * v b
        map_add' := fun _ _ => by funext _; simp only [Pi.add_apply]; ring
        map_smul' := fun _ _ => by
          funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    else 0)

private theorem aVal_build {K : Type} [CommRing K] {Q : FinQuiver} (a : Q.V → K) (v : Q.V) :
    aVal (treeBuildC0 K Q a) v = a v := by
  simp [aVal, treeBuildC0]

private theorem xVal_build {K : Type} [CommRing K] {Q : FinQuiver}
    (x y u v : Q.E → K) (e : Q.E) :
    xVal (treeBuildC1 K Q x y u v) e = x e := by
  simp [xVal, treeBuildC1]

private theorem yVal_build {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (x y u v : Q.E → K) (e : Q.E) :
    yVal (treeBuildC1 K Q x y u v) e = y e := by
  have hne : Q.tgt e ≠ Q.src e := (tree_no_self_loop hT e).symm
  simp [yVal, treeBuildC1, hne]

private theorem uVal_build {K : Type} [CommRing K] {Q : FinQuiver}
    (x y u v : Q.E → K) (e : Q.E) :
    uVal (treeBuildC1 K Q x y u v) e = u e := by
  simp [uVal, treeBuildC1]

private theorem vVal_build {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (x y u v : Q.E → K) (e : Q.E) :
    vVal (treeBuildC1 K Q x y u v) e = v e := by
  have hne : Q.tgt e ≠ Q.src e := (tree_no_self_loop hT e).symm
  simp [vVal, treeBuildC1, hne]

private theorem tree_diff0_x {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f : Cochain0 K Q) (e : Q.E) :
    xVal (diff0 K Q f) e = aVal f (Q.src e) := by
  change regL K Q e (Q.src e) (f (Q.src e) (Q.src e) (fun _ => 1)) (QPath.arrow e) -
      f (Q.tgt e) (Q.src e) (dualL K Q e (Q.src e) (fun _ => 1)) (QPath.arrow e) = _
  have h0 : dualL K Q e (Q.src e) (fun _ => (1 : K)) = 0 := by
    funext p; exact (tree_no_path_tgt_to_src hT e).elim p
  rw [h0, map_zero, Pi.zero_apply, sub_zero]
  simp [regL, QPath.arrow, QPath.stripHead, aVal]

private theorem tree_diff0_y {K : Type} [CommRing K] {Q : FinQuiver}
    (f : Cochain0 K Q) (e : Q.E) :
    yVal (diff0 K Q f) e = -aVal f (Q.tgt e) := by
  change regL K Q e (Q.tgt e) (f (Q.src e) (Q.tgt e) (fun _ => 1)) (QPath.nil (Q.tgt e)) -
      f (Q.tgt e) (Q.tgt e) (dualL K Q e (Q.tgt e) (fun _ => 1)) (QPath.nil (Q.tgt e)) = _
  have hreg : regL K Q e (Q.tgt e) (f (Q.src e) (Q.tgt e) (fun _ => 1)) (QPath.nil (Q.tgt e)) = 0 := rfl
  have hdl : dualL K Q e (Q.tgt e) (fun _ => (1 : K)) = fun _ => 1 := rfl
  rw [hreg, hdl, zero_sub]
  rfl

private theorem tree_diff0_u {K : Type} [CommRing K] {Q : FinQuiver}
    (f : Cochain0 K Q) (e : Q.E) :
    uVal (diff0 K Q f) e = aVal f (Q.src e) := by
  change f (Q.src e) (Q.src e) (dualR K Q (Q.src e) e (fun _ => 1)) (QPath.nil (Q.src e)) -
      regR K Q (Q.src e) e (f (Q.src e) (Q.tgt e) (fun _ => 1)) (QPath.nil (Q.src e)) = _
  have hreg : regR K Q (Q.src e) e (f (Q.src e) (Q.tgt e) (fun _ => 1)) (QPath.nil (Q.src e)) = 0 := rfl
  have hdr : dualR K Q (Q.src e) e (fun _ => (1 : K)) = fun _ => 1 := rfl
  rw [hreg, hdr, sub_zero]
  rfl

private theorem tree_diff0_v {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f : Cochain0 K Q) (e : Q.E) :
    vVal (diff0 K Q f) e = -aVal f (Q.tgt e) := by
  change f (Q.tgt e) (Q.src e) (dualR K Q (Q.tgt e) e (fun _ => 1)) (QPath.arrow e) -
      regR K Q (Q.tgt e) e (f (Q.tgt e) (Q.tgt e) (fun _ => 1)) (QPath.arrow e) = _
  have h0 : dualR K Q (Q.tgt e) e (fun _ => (1 : K)) = 0 := by
    funext p; exact (tree_no_path_tgt_to_src hT e).elim p
  rw [h0, map_zero, Pi.zero_apply, zero_sub]
  simp [regR, QPath.arrow, QPath.stripTail, aVal]

private theorem tree_diff0_LVal {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f : Cochain0 K Q) {v : Q.V} {e : Q.E} (hv : Q.src e = v ∨ Q.tgt e = v) :
    LVal (diff0 K Q f) v e = aVal f v := by
  rcases hv with rfl | rfl
  · rw [LVal_src, tree_diff0_x hT]
  · rw [LVal_tgt hT, tree_diff0_y, neg_neg]

private theorem tree_diff0_RVal {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f : Cochain0 K Q) {v : Q.V} {e : Q.E} (hv : Q.src e = v ∨ Q.tgt e = v) :
    RVal (diff0 K Q f) v e = aVal f v := by
  rcases hv with rfl | rfl
  · rw [RVal_src, tree_diff0_u]
  · rw [RVal_tgt hT, tree_diff0_v hT, neg_neg]

private theorem tree_diff0_deltaVal {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (f : Cochain0 K Q) {v : Q.V} {e : Q.E} (hv : Q.src e = v ∨ Q.tgt e = v) :
    deltaVal (diff0 K Q f) v e = 0 := by
  rw [deltaVal, tree_diff0_LVal hT f hv, tree_diff0_RVal hT f hv, sub_self]

private theorem tree_diff1_diag {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (g : Cochain1 K Q) (e : Q.E) :
    diagVal (diff1 K Q g) e = deltaVal g (Q.src e) e + deltaVal g (Q.tgt e) e := by
  change (g.1 e (Q.src e) (dualR K Q (Q.src e) e (fun _ => 1)) (QPath.arrow e) -
      regR K Q (Q.tgt e) e (g.1 e (Q.tgt e) (fun _ => 1)) (QPath.arrow e)) -
    (regL K Q e (Q.src e) (g.2 (Q.src e) e (fun _ => 1)) (QPath.arrow e) -
      g.2 (Q.tgt e) e (dualL K Q e (Q.tgt e) (fun _ => 1)) (QPath.arrow e)) = _
  have h1 : g.1 e (Q.src e) (dualR K Q (Q.src e) e (fun _ => 1)) (QPath.arrow e) = xVal g e := rfl
  have h2 : regR K Q (Q.tgt e) e (g.1 e (Q.tgt e) (fun _ => 1)) (QPath.arrow e) = yVal g e := by
    simp [regR, QPath.arrow, QPath.stripTail, yVal]
  have h3 : regL K Q e (Q.src e) (g.2 (Q.src e) e (fun _ => 1)) (QPath.arrow e) = uVal g e := by
    simp [regL, QPath.arrow, QPath.stripHead, uVal]
  have h4 : g.2 (Q.tgt e) e (dualL K Q e (Q.tgt e) (fun _ => 1)) (QPath.arrow e) = vVal g e := rfl
  rw [h1, h2, h3, h4, deltaVal, deltaVal, LVal_src, RVal_src, LVal_tgt hT, RVal_tgt hT]
  ring

private theorem tree_diff1_signedOff {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (g : Cochain1 K Q) {v : Q.V} {a b : Q.E} (hab : a ≠ b)
    (ha : Q.src a = v ∨ Q.tgt a = v) (hb : Q.src b = v ∨ Q.tgt b = v) :
    signedOffVal (diff1 K Q g) a b = LVal g v a - RVal g v b := by
  rcases ha with rfl | rfl <;> rcases hb with hvb | hvb
  · have hss : Q.src a = Q.src b := hvb.symm
    rw [signedOffVal, dif_pos hss, LVal_src, RVal, if_pos hss.symm]
    change (g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) (hss ▸ QPath.arrow a) -
        regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) (hss ▸ QPath.arrow a)) -
      (regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) (hss ▸ QPath.arrow a) -
        g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) (hss ▸ QPath.arrow a)) = _
    have h2 : regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) (hss ▸ QPath.arrow a) = 0 := by
      have hp : ∀ (v : Q.V) (h : Q.src a = v),
          (h ▸ QPath.arrow a : QPath Q v (Q.tgt a)).stripTail b = none := by
        intro v h; subst h; simp [QPath.arrow, QPath.stripTail, hab]
      simp [regR, hp (Q.src b) hss]
    have h4 : dualL K Q a (Q.tgt b) (fun _ => (1 : K)) = 0 := by
      funext p; exact (tree_no_path_same_src hT hss hab).elim p
    have h4' : g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) (hss ▸ QPath.arrow a) = 0 := by
      rw [h4, map_zero, Pi.zero_apply]
    have h1 : g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) (hss ▸ QPath.arrow a) = xVal g a := by
      have hx : ∀ (v : Q.V) (h : Q.src a = v) (φ : QPath Q (Q.src a) v → K),
          (∀ p, φ p = 1) → g.1 a v φ (h ▸ QPath.arrow a) = xVal g a := by
        intro v h φ hφ; subst h; have : φ = fun _ => 1 := funext hφ; rw [this]; rfl
      exact hx (Q.src b) hss _ (fun _ => rfl)
    have h3 : regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) (hss ▸ QPath.arrow a) = uVal g b := by
      have hsh : ∀ (v : Q.V) (h : Q.src a = v),
          (h ▸ QPath.arrow a : QPath Q v (Q.tgt a)).stripHead a =
            some (h ▸ QPath.nil (Q.src a)) := by
        intro v h; subst h; simp [QPath.arrow, QPath.stripHead]
      simp only [regL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hsh (Q.src b) hss]
      have hu2 : ∀ (v : Q.V) (h : v = Q.src b),
          g.2 v b (fun _ => 1) (h ▸ QPath.nil v) = uVal g b := by
        intro v h; subst h; rfl
      exact hu2 (Q.src a) hss
    rw [h1, h2, h3, h4']; ring
  · have hst : Q.src a = Q.tgt b := hvb.symm
    have hss : Q.src a ≠ Q.src b := fun h => tree_no_self_loop hT b (h.symm.trans hst)
    have htt : Q.tgt a ≠ Q.tgt b := fun h => tree_no_self_loop hT a (hst.trans h.symm)
    rw [signedOffVal, dif_neg hss, dif_neg htt, dif_pos hst, LVal_src, RVal,
        if_neg (fun h : Q.src b = Q.src a => hss h.symm), if_pos hst.symm]
    let p₀ : QPath Q (Q.src b) (Q.tgt a) := (QPath.arrow a).comp (hst.symm ▸ QPath.arrow b)
    change -((g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ -
        regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀) -
      (regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ -
        g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀)) = _
    have h1 : dualR K Q (Q.src a) b (fun _ => (1 : K)) = 0 := by
      funext q; exact (tree_no_path_tgt_to_src hT b).elim (hst ▸ q)
    have h1' : g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ = 0 := by
      rw [h1, map_zero, Pi.zero_apply]
    have h4 : dualL K Q a (Q.tgt b) (fun _ => (1 : K)) = 0 := by
      funext q; exact (tree_no_path_tgt_to_src hT a).elim (hst.symm ▸ q)
    have h4' : g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀ = 0 := by
      rw [h4, map_zero, Pi.zero_apply]
    have h2 : regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀ = xVal g a := by
      have hstail : p₀.stripTail b = some (hst ▸ QPath.arrow a) := by
        have haux : ∀ (v : Q.V) (h : Q.tgt b = v) (hs : Q.src a = v),
            (QPath.cons a hs rfl (h ▸ QPath.arrow b)).stripTail b =
              some (QPath.cons a hs rfl (h ▸ QPath.nil (Q.tgt b))) := by
          intro v h hs; subst h; simp [QPath.arrow, QPath.stripTail]
        have hraw : p₀.stripTail b =
            some (QPath.cons a rfl rfl (hst.symm ▸ QPath.nil (Q.tgt b))) :=
          haux (Q.src a) hst.symm rfl
        rw [hraw]
        exact congrArg some ((tree_path_subsingleton hT _ _).elim _ _)
      simp only [regR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hstail]
      have h2b : ∀ (v : Q.V) (h : Q.src a = v),
          g.1 a v (fun _ => 1) (h ▸ QPath.arrow a) = xVal g a := by
        intro v h; subst h; rfl
      exact h2b (Q.tgt b) hst
    have h3 : regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ = vVal g b := by
      have hshead : p₀.stripHead a = some (hst.symm ▸ QPath.arrow b) := by
        simp [p₀, QPath.arrow, QPath.comp, QPath.stripHead]
      simp only [regL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hshead]
      have h3b : ∀ (v : Q.V) (h : Q.tgt b = v),
          g.2 v b (fun _ => 1) (h ▸ QPath.arrow b) = vVal g b := by
        intro v h; subst h; rfl
      exact h3b (Q.src a) hst.symm
    rw [h1', h2, h3, h4']; ring
  · have hts : Q.tgt a = Q.src b := hvb.symm
    have hss : Q.src a ≠ Q.src b := fun h => tree_no_self_loop hT a (h.trans hts.symm)
    have htt : Q.tgt a ≠ Q.tgt b := fun h => tree_no_self_loop hT b (hts.symm.trans h)
    have hst : Q.src a ≠ Q.tgt b := fun h => tree_no_antiparallel hT h hts
    rw [signedOffVal, dif_neg hss, dif_neg htt, dif_neg hst, dif_pos hts,
        LVal_tgt hT, RVal, if_pos hts.symm]
    let p₀ : QPath Q (Q.src b) (Q.tgt a) := hts ▸ QPath.nil (Q.tgt a)
    change -((g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ -
        regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀) -
      (regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ -
        g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀)) = _
    have h2 : regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀ = 0 := by
      have hp : p₀.stripTail b = none := by
        have aux : ∀ (v : Q.V) (h : Q.tgt a = v),
            (h ▸ QPath.nil (Q.tgt a) : QPath Q v (Q.tgt a)).stripTail b = none := by
          intro v h; subst h; rfl
        exact aux (Q.src b) hts
      simp only [regR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hp]
    have h3 : regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ = 0 := by
      have hp : p₀.stripHead a = none := by
        have aux : ∀ (v : Q.V) (h : Q.tgt a = v),
            (h ▸ QPath.nil (Q.tgt a) : QPath Q v (Q.tgt a)).stripHead a = none := by
          intro v h; subst h; rfl
        exact aux (Q.src b) hts
      simp only [regL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hp]
    have h1 : g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ = yVal g a := by
      have aux : ∀ (v : Q.V) (h : Q.tgt a = v) (φ : QPath Q (Q.src a) v → K),
          (∀ q, φ q = 1) → g.1 a v φ (h ▸ QPath.nil (Q.tgt a)) = yVal g a := by
        intro v h φ hφ; subst h; have : φ = fun _ => 1 := funext hφ; rw [this]; rfl
      exact aux (Q.src b) hts _ (fun _ => rfl)
    have h4 : g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀ = uVal g b := by
      have aux : ∀ (v : Q.V) (h : v = Q.src b) (φ : QPath Q v (Q.tgt b) → K),
          (∀ q, φ q = 1) → g.2 v b φ (h ▸ QPath.nil v) = uVal g b := by
        intro v h φ hφ; subst h; have : φ = fun _ => 1 := funext hφ; rw [this]; rfl
      exact aux (Q.tgt a) hts _ (fun _ => rfl)
    rw [h1, h2, h3, h4]; ring
  · have htt : Q.tgt a = Q.tgt b := hvb.symm
    have hss : Q.src a ≠ Q.src b := fun h => hab (tree_no_parallel hT h htt)
    rw [signedOffVal, dif_neg hss, dif_pos htt, LVal_tgt hT, RVal,
        if_neg (fun h : Q.src b = Q.tgt a => tree_no_self_loop hT b (h.trans htt)), if_pos htt.symm]
    let p₀ : QPath Q (Q.src b) (Q.tgt a) := htt.symm ▸ QPath.arrow b
    change (g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ -
        regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀) -
      (regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ -
        g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀) = _
    have h1 : dualR K Q (Q.src a) b (fun _ => (1 : K)) = 0 := by
      funext q; exact (tree_no_path_same_tgt hT htt hab).elim q
    have h1' : g.1 a (Q.src b) (dualR K Q (Q.src a) b (fun _ => 1)) p₀ = 0 := by
      rw [h1, map_zero, Pi.zero_apply]
    have h3 : regL K Q a (Q.src b) (g.2 (Q.src a) b (fun _ => 1)) p₀ = 0 := by
      have hp : ∀ (v : Q.V) (h : Q.tgt b = v),
          (h ▸ QPath.arrow b : QPath Q (Q.src b) v).stripHead a = none := by
        intro v h; subst h; simp [QPath.arrow, QPath.stripHead, hab.symm]
      dsimp only [p₀]
      simp [regL, hp (Q.tgt a) htt.symm]
    have h2 : regR K Q (Q.tgt a) b (g.1 a (Q.tgt b) (fun _ => 1)) p₀ = yVal g a := by
      have hstail : p₀.stripTail b = some (htt.symm ▸ QPath.nil (Q.tgt b)) := by
        have aux : ∀ (v : Q.V) (h : Q.tgt b = v),
            (h ▸ QPath.arrow b : QPath Q (Q.src b) v).stripTail b =
              some (h ▸ QPath.nil (Q.tgt b)) := by
          intro v h; subst h; simp [QPath.arrow, QPath.stripTail]
        exact aux (Q.tgt a) htt.symm
      simp only [regR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hstail]
      have aux2 : ∀ (v : Q.V) (h : v = Q.tgt a),
          g.1 a v (fun _ => 1) (h ▸ QPath.nil v) = yVal g a := by
        intro v h; subst h; rfl
      exact aux2 (Q.tgt b) htt.symm
    have h4 : g.2 (Q.tgt a) b (dualL K Q a (Q.tgt b) (fun _ => 1)) p₀ = vVal g b := by
      have aux : ∀ (v : Q.V) (h : Q.tgt b = v) (φ : QPath Q v (Q.tgt b) → K),
          (∀ q, φ q = 1) → g.2 v b φ (h ▸ QPath.arrow b) = vVal g b := by
        intro v h φ hφ; subst h; have : φ = fun _ => 1 := funext hφ; rw [this]; rfl
      exact aux (Q.tgt a) htt.symm _ (fun _ => rfl)
    rw [h1', h2, h3, h4]; ring

private theorem tree_mem_range_diff0_iff {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) {g : Cochain1 K Q} (hg : diff1 K Q g = 0) :
    g ∈ LinearMap.range (diff0 K Q) ↔
      ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) → deltaVal g v e = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ v e hv
    exact tree_diff0_deltaVal hT f hv
  · intro hδ
    let a : Q.V → K := fun v =>
      if h : ∃ e : Q.E, Q.src e = v ∨ Q.tgt e = v then LVal g v (Classical.choose h) else 0
    have ha_eq : ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) →
        a v = LVal g v e ∧ a v = RVal g v e := by
      intro v e hv
      have hex : ∃ e' : Q.E, Q.src e' = v ∨ Q.tgt e' = v := ⟨e, hv⟩
      have ha : a v = LVal g v (Classical.choose hex) := dif_pos hex
      have hch := Classical.choose_spec hex
      have hLR : LVal g v e = RVal g v e := sub_eq_zero.mp (hδ v e hv)
      by_cases heq : Classical.choose hex = e
      · rw [ha, heq]; exact ⟨rfl, hLR⟩
      · have hoff := tree_diff1_signedOff hT g heq hch hv
        rw [hg] at hoff
        have h0 : signedOffVal (0 : Cochain2 K Q) (Classical.choose hex) e = 0 := by
          unfold signedOffVal; split_ifs <;> simp
        rw [h0] at hoff
        have h1 : LVal g v (Classical.choose hex) = RVal g v e := sub_eq_zero.mp hoff.symm
        rw [ha, h1]; exact ⟨hLR.symm, rfl⟩
    refine ⟨treeBuildC0 K Q a, ?_⟩
    apply tree_c1_ext hT
    · intro e
      rw [tree_diff0_x hT, aVal_build, (ha_eq (Q.src e) e (Or.inl rfl)).1, LVal_src]
    · intro e
      rw [tree_diff0_y, aVal_build, (ha_eq (Q.tgt e) e (Or.inr rfl)).1, LVal_tgt hT, neg_neg]
    · intro e
      rw [tree_diff0_u, aVal_build, (ha_eq (Q.src e) e (Or.inl rfl)).2, RVal_src]
    · intro e
      rw [tree_diff0_v hT, aVal_build, (ha_eq (Q.tgt e) e (Or.inr rfl)).2, RVal_tgt hT, neg_neg]

/-! ### Section 4: Rooted Tree Structure, Unified `solveDiff1`, and Parts 2, 3, 4 -/

private def uwalkLen {Q : FinQuiver} : ∀ {u v : Q.V}, UWalk Q u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .fwd _ _ _ w => uwalkLen w + 1
  | _, _, .bwd _ _ _ w => uwalkLen w + 1

private theorem treeWalk_exists {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) :
    ∃ w : UWalk Q r v, w.Reduced := by
  rcases hT r v with ⟨w, hw, _⟩
  exact ⟨w, hw⟩

private noncomputable def treeWalk {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) :
    UWalk Q r v :=
  Classical.choose (treeWalk_exists hT r v)

private theorem treeWalk_reduced {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) :
    (treeWalk hT r v).Reduced :=
  Classical.choose_spec (treeWalk_exists hT r v)

private theorem treeWalk_unique {Q : FinQuiver} (hT : IsTreeQuiver Q) {r v : Q.V}
    (w : UWalk Q r v) (hw : w.Reduced) : w = treeWalk hT r v := by
  rcases hT r v with ⟨w₀, _, huniq⟩
  exact (huniq w hw).trans (huniq (treeWalk hT r v) (treeWalk_reduced hT r v)).symm

private theorem treeWalk_self {Q : FinQuiver} (hT : IsTreeQuiver Q) (r : Q.V) :
    treeWalk hT r r = UWalk.nil r :=
  (treeWalk_unique hT (UWalk.nil r) (by simp [UWalk.Reduced])).symm

private noncomputable def treeDist {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) : ℕ :=
  uwalkLen (treeWalk hT r v)

private theorem treeDist_eq_zero_iff {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) :
    treeDist hT r v = 0 ↔ v = r := by
  constructor
  · intro h
    cases hw : treeWalk hT r v with
    | nil => rfl
    | fwd _ _ _ _ => simp [treeDist, hw, uwalkLen] at h
    | bwd _ _ _ _ => simp [treeDist, hw, uwalkLen] at h
  · rintro rfl; simp [treeDist, treeWalk_self hT v, uwalkLen]

private theorem uwalk_step_tail_reduced {Q : FinQuiver} {r u v : Q.V} :
    ∀ (w : UWalk Q r v), w.Reduced →
      (∀ (a : Q.E) (hs : Q.src a = u) (ht : Q.tgt a = v) (w' : UWalk Q r u),
        w = UWalk.fwd a hs ht w' → w'.Reduced) ∧
      (∀ (a : Q.E) (ht : Q.tgt a = u) (hs : Q.src a = v) (w' : UWalk Q r u),
        w = UWalk.bwd a ht hs w' → w'.Reduced) := by
  intro w hw
  constructor
  · intro a hs ht w' h; subst h
    cases w' with
    | nil => simp [UWalk.Reduced]
    | fwd _ _ _ _ => simp only [UWalk.Reduced] at hw; exact hw
    | bwd _ _ _ _ => simp only [UWalk.Reduced] at hw; exact hw.2
  · intro a ht hs w' h; subst h
    cases w' with
    | nil => simp [UWalk.Reduced]
    | fwd _ _ _ _ => simp only [UWalk.Reduced] at hw; exact hw.2
    | bwd _ _ _ _ => simp only [UWalk.Reduced] at hw; exact hw

private theorem tree_parent_exists {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) (hv : v ≠ r) :
    ∃ (u : Q.V) (e : Q.E),
      ((Q.src e = u ∧ Q.tgt e = v) ∨ (Q.src e = v ∧ Q.tgt e = u)) ∧
      treeDist hT r u + 1 = treeDist hT r v ∧
      ((∃ (hs : Q.src e = u) (ht : Q.tgt e = v),
        treeWalk hT r v = UWalk.fwd e hs ht (treeWalk hT r u)) ∨
      (∃ (ht : Q.tgt e = u) (hs : Q.src e = v),
        treeWalk hT r v = UWalk.bwd e ht hs (treeWalk hT r u))) := by
  cases hw : treeWalk hT r v with
  | nil => exact False.elim (hv rfl)
  | fwd e hs ht w' =>
    have hw'red : w'.Reduced := (uwalk_step_tail_reduced _ (treeWalk_reduced hT r v)).1 e hs ht w' hw
    have hw'eq : w' = treeWalk hT r _ := treeWalk_unique hT w' hw'red
    refine ⟨_, e, Or.inl ⟨hs, ht⟩, ?_, Or.inl ⟨hs, ht, ?_⟩⟩
    · simp only [treeDist, hw, uwalkLen, hw'eq]
    · rw [← hw'eq]
  | bwd e ht hs w' =>
    have hw'red : w'.Reduced := (uwalk_step_tail_reduced _ (treeWalk_reduced hT r v)).2 e ht hs w' hw
    have hw'eq : w' = treeWalk hT r _ := treeWalk_unique hT w' hw'red
    refine ⟨_, e, Or.inr ⟨hs, ht⟩, ?_, Or.inr ⟨ht, hs, ?_⟩⟩
    · simp only [treeDist, hw, uwalkLen, hw'eq]
    · rw [← hw'eq]

private noncomputable def parentVert {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V)
    (hv : v ≠ r) : Q.V :=
  Classical.choose (tree_parent_exists hT r v hv)

private noncomputable def parentEdge {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V)
    (hv : v ≠ r) : Q.E :=
  Classical.choose (Classical.choose_spec (tree_parent_exists hT r v hv))

private theorem parent_spec {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) (hv : v ≠ r) :
    let u := parentVert hT r v hv
    let e := parentEdge hT r v hv
    ((Q.src e = u ∧ Q.tgt e = v) ∨ (Q.src e = v ∧ Q.tgt e = u)) ∧
    treeDist hT r u + 1 = treeDist hT r v ∧
    ((∃ (hs : Q.src e = u) (ht : Q.tgt e = v),
      treeWalk hT r v = UWalk.fwd e hs ht (treeWalk hT r u)) ∨
    (∃ (ht : Q.tgt e = u) (hs : Q.src e = v),
      treeWalk hT r v = UWalk.bwd e ht hs (treeWalk hT r u))) :=
  Classical.choose_spec (Classical.choose_spec (tree_parent_exists hT r v hv))

private theorem parentEdge_inc_child {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) (hv : v ≠ r) :
    Q.src (parentEdge hT r v hv) = v ∨ Q.tgt (parentEdge hT r v hv) = v := by
  rcases (parent_spec hT r v hv).1 with ⟨_, ht⟩ | ⟨hs, _⟩
  · exact Or.inr ht
  · exact Or.inl hs

private theorem parentEdge_inc_parent {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) (hv : v ≠ r) :
    Q.src (parentEdge hT r v hv) = parentVert hT r v hv ∨
    Q.tgt (parentEdge hT r v hv) = parentVert hT r v hv := by
  rcases (parent_spec hT r v hv).1 with ⟨hs, _⟩ | ⟨_, ht⟩
  · exact Or.inl hs
  · exact Or.inr ht

private theorem parentVert_dist_lt {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V) (hv : v ≠ r) :
    treeDist hT r (parentVert hT r v hv) < treeDist hT r v := by
  have h := (parent_spec hT r v hv).2.1
  omega

private theorem uwalk_bwd_inj {Q : FinQuiver} {u v₁ v₂ w : Q.V}
    {a₁ a₂ : Q.E} {ht₁ : Q.tgt a₁ = v₁} {hs₁ : Q.src a₁ = w}
    {ht₂ : Q.tgt a₂ = v₂} {hs₂ : Q.src a₂ = w}
    {w₁ : UWalk Q u v₁} {w₂ : UWalk Q u v₂}
    (h : UWalk.bwd a₁ ht₁ hs₁ w₁ = UWalk.bwd a₂ ht₂ hs₂ w₂) :
    a₁ = a₂ ∧ v₁ = v₂ ∧ HEq w₁ w₂ := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem tree_edge_parent_dichotomy {Q : FinQuiver} (hT : IsTreeQuiver Q) (r : Q.V)
    (e : Q.E) :
    (∃ (hv : Q.tgt e ≠ r), parentEdge hT r (Q.tgt e) hv = e ∧ parentVert hT r (Q.tgt e) hv = Q.src e) ∨
    (∃ (hv : Q.src e ≠ r), parentEdge hT r (Q.src e) hv = e ∧ parentVert hT r (Q.src e) hv = Q.tgt e) := by
  have hstep : ∀ (w : UWalk Q r (Q.src e)), w.Reduced →
      (UWalk.fwd e rfl rfl w).Reduced ∨
      ∃ (w' : UWalk Q r (Q.tgt e)), w = UWalk.bwd e rfl rfl w' := by
    intro w hw
    cases w with
    | nil => exact Or.inl (by simp [UWalk.Reduced])
    | fwd a hs ht w' => exact Or.inl (by simpa [UWalk.Reduced] using hw)
    | bwd a ht hs w' =>
      by_cases hae : a = e
      · subst hae; subst ht; exact Or.inr ⟨w', rfl⟩
      · exact Or.inl (by simpa [UWalk.Reduced] using And.intro (Ne.symm hae) hw)
  rcases hstep (treeWalk hT r (Q.src e)) (treeWalk_reduced hT r (Q.src e)) with hred | ⟨w', hw'⟩
  · have hwt : treeWalk hT r (Q.tgt e) = UWalk.fwd e rfl rfl (treeWalk hT r (Q.src e)) :=
      (treeWalk_unique hT _ hred).symm
    have hne : Q.tgt e ≠ r := by
      intro heq
      have h0 : treeDist hT r (Q.tgt e) = 0 := (treeDist_eq_zero_iff hT r _).mpr heq
      simp [treeDist, hwt, uwalkLen] at h0
    refine Or.inl ⟨hne, ?_, ?_⟩
    · rcases (parent_spec hT r (Q.tgt e) hne).2.2 with ⟨hs, ht, hwalk⟩ | ⟨ht, hs, hwalk⟩
      · rw [hwt] at hwalk
        rcases uwalk_fwd_inj hwalk with ⟨h1, _, _⟩
        exact h1.symm
      · rw [hwt] at hwalk; cases hwalk
    · rcases (parent_spec hT r (Q.tgt e) hne).2.2 with ⟨hs, ht, hwalk⟩ | ⟨ht, hs, hwalk⟩
      · rw [hwt] at hwalk
        rcases uwalk_fwd_inj hwalk with ⟨_, h2, _⟩
        exact h2.symm
      · rw [hwt] at hwalk; cases hwalk
  · have hne : Q.src e ≠ r := by
      intro heq
      have h0 : treeDist hT r (Q.src e) = 0 := (treeDist_eq_zero_iff hT r _).mpr heq
      simp [treeDist, hw', uwalkLen] at h0
    have hw'red : w'.Reduced :=
      (uwalk_step_tail_reduced _ (treeWalk_reduced hT r (Q.src e))).2 e rfl rfl w' hw'
    have hw'eq : w' = treeWalk hT r (Q.tgt e) := treeWalk_unique hT w' hw'red
    rw [hw'eq] at hw'
    refine Or.inr ⟨hne, ?_, ?_⟩
    · rcases (parent_spec hT r (Q.src e) hne).2.2 with ⟨hs, ht, hwalk⟩ | ⟨ht, hs, hwalk⟩
      · rw [hw'] at hwalk; cases hwalk
      · rw [hw'] at hwalk
        rcases uwalk_bwd_inj hwalk with ⟨h1, _, _⟩
        exact h1.symm
    · rcases (parent_spec hT r (Q.src e) hne).2.2 with ⟨hs, ht, hwalk⟩ | ⟨ht, hs, hwalk⟩
      · rw [hw'] at hwalk; cases hwalk
      · rw [hw'] at hwalk
        rcases uwalk_bwd_inj hwalk with ⟨_, h2, _⟩
        exact h2.symm

private theorem parentEdge_ne_parent_parentEdge {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V)
    (hv : v ≠ r) (hur : parentVert hT r v hv ≠ r) :
    parentEdge hT r v hv ≠ parentEdge hT r (parentVert hT r v hv) hur := by
  intro heq
  let u := parentVert hT r v hv
  let e := parentEdge hT r v hv
  have h1 : treeDist hT r u < treeDist hT r v := parentVert_dist_lt hT r v hv
  have h2 : treeDist hT r (parentVert hT r u hur) < treeDist hT r u := parentVert_dist_lt hT r u hur
  have hpu_inc : Q.src e = parentVert hT r u hur ∨ Q.tgt e = parentVert hT r u hur := by
    change Q.src (parentEdge hT r v hv) = _ ∨ Q.tgt (parentEdge hT r v hv) = _
    rw [heq]; exact parentEdge_inc_parent hT r u hur
  have hv_eq : v = parentVert hT r u hur := by
    rcases (parent_spec hT r v hv).1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rcases hpu_inc with h1' | h2'
      · exact False.elim (by
          have hequ : u = parentVert hT r u hur := hs.symm.trans h1'
          rw [← hequ] at h2; exact lt_irrefl _ h2)
      · exact ht.symm.trans h2'
    · rcases hpu_inc with h1' | h2'
      · exact hs.symm.trans h1'
      · exact False.elim (by
          have hequ : u = parentVert hT r u hur := ht.symm.trans h2'
          rw [← hequ] at h2; exact lt_irrefl _ h2)
  rw [hv_eq] at h1
  exact lt_asymm h2 h1

private theorem tree_vertexDeg_eq {Q : FinQuiver} (hT : IsTreeQuiver Q) (v : Q.V) :
    vertexDeg Q v = (Finset.univ.filter (fun e : Q.E => Q.src e = v ∨ Q.tgt e = v)).card := by
  unfold vertexDeg
  have hdisj : Disjoint
      (Finset.univ.filter (fun a : Q.E => Q.src a = v))
      (Finset.univ.filter (fun a : Q.E => Q.tgt a = v)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact tree_no_self_loop hT e (h1.2.trans h2.2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext e
  simp [Finset.mem_union, Finset.mem_filter]

private theorem tree_ext0_subsingleton {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (hcard : 2 ≤ Fintype.card Q.V) :
    Subsingleton (Ext0 K Q) := by
  refine ⟨fun f₁ f₂ => ?_⟩
  apply Subtype.ext
  apply tree_c0_ext hT
  intro v
  have hex : ∃ u : Q.V, u ≠ v := by
    by_contra h
    push Not at h
    have hsub : Subsingleton Q.V := ⟨fun x y => (h x).trans (h y).symm⟩
    have hle : Fintype.card Q.V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases hex with ⟨u, huv⟩
  have hinc := parentEdge_inc_child hT u v huv.symm
  have h1 : aVal f₁.1 v = 0 := by
    rw [← tree_diff0_LVal hT f₁.1 hinc, f₁.2]; simp [LVal, xVal, yVal]
  have h2 : aVal f₂.1 v = 0 := by
    rw [← tree_diff0_LVal hT f₂.1 hinc, f₂.2]; simp [LVal, xVal, yVal]
  rw [h1, h2]

/-! #### Part 2: Type `A₁` (`|Q₀| = 1`) -/

private theorem part2_A1 (K : Type) [CommRing K] (Q : FinQuiver)
    (hT : IsTreeQuiver Q) (hcard : Fintype.card Q.V = 1) :
    Nonempty (Ext0 K Q ≃ₗ[K] K) ∧ Subsingleton (Ext1 K Q) ∧ Subsingleton (Ext2 K Q) := by
  have hsubV : Subsingleton Q.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hneV : Nonempty Q.V := Fintype.card_pos_iff.mp (by omega)
  have hemptyE : IsEmpty Q.E := ⟨fun e => tree_no_self_loop hT e (Subsingleton.elim _ _)⟩
  have hsubC1 : Subsingleton (Cochain1 K Q) := by
    refine ⟨fun g₁ g₂ => ?_⟩
    apply Prod.ext
    · funext a _; exact hemptyE.elim a
    · funext _ b; exact hemptyE.elim b
  have hsubC2 : Subsingleton (Cochain2 K Q) := by
    refine ⟨fun η₁ η₂ => ?_⟩
    funext a _; exact hemptyE.elim a
  have hExt1 : Subsingleton (Ext1 K Q) := by
    refine ⟨fun x y => ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b =>
        congr 1; apply Subtype.ext; exact Subsingleton.elim a.1 b.1
  have hExt2 : Subsingleton (Ext2 K Q) := by
    refine ⟨fun x y => ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | _ a =>
      induction y using Submodule.Quotient.induction_on with
      | _ b => congr 1; exact Subsingleton.elim a b
  obtain ⟨v₀⟩ := hneV
  let toFun : Ext0 K Q →ₗ[K] K :=
    { toFun := fun f => aVal f.1 v₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective toFun := by
    constructor
    · intro f₁ f₂ h
      apply Subtype.ext
      apply tree_c0_ext hT
      intro v
      rw [Subsingleton.elim v v₀]
      exact h
    · intro c
      let f := treeBuildC0 K Q (fun _ => c)
      have hf : f ∈ LinearMap.ker (diff0 K Q) := by
        rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
      exact ⟨⟨f, hf⟩, aVal_build (fun _ => c) v₀⟩
  exact ⟨⟨LinearEquiv.ofBijective toFun hbij⟩, hExt1, hExt2⟩

/-! #### Part 4: Branching Trees (`∃ v, 3 ≤ vertexDeg Q v`) -/

private theorem deg_ge_three_exists_two_other {Q : FinQuiver} (hT : IsTreeQuiver Q) {v : Q.V}
    (hdeg : 3 ≤ vertexDeg Q v) (e : Q.E) :
    ∃ e₁ e₂ : Q.E,
      (Q.src e₁ = v ∨ Q.tgt e₁ = v) ∧ (Q.src e₂ = v ∨ Q.tgt e₂ = v) ∧
      e₁ ≠ e ∧ e₂ ≠ e ∧ e₁ ≠ e₂ := by
  let S := Finset.univ.filter (fun a : Q.E => Q.src a = v ∨ Q.tgt a = v)
  have hScard : 3 ≤ S.card := by rw [← tree_vertexDeg_eq hT v]; exact hdeg
  have hcard' : 2 ≤ (S.erase e).card := by
    by_cases he : e ∈ S
    · rw [Finset.card_erase_of_mem he]; omega
    · rw [Finset.erase_eq_of_notMem he]; omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase e).card)
  rw [Finset.mem_erase, Finset.mem_filter] at he₁ he₂
  exact ⟨e₁, e₂, he₁.2.2, he₂.2.2, he₁.1, he₂.1, hne⟩

private theorem part4_branching (K : Type) [CommRing K] (Q : FinQuiver)
    (hT : IsTreeQuiver Q) (hbr : ∃ v : Q.V, 3 ≤ vertexDeg Q v) :
    Subsingleton (Ext0 K Q) ∧ Subsingleton (Ext1 K Q) := by
  rcases hbr with ⟨v₀, hv₀⟩
  have hcard : 2 ≤ Fintype.card Q.V := by
    have hpos : 0 < (Finset.univ.filter (fun e : Q.E => Q.src e = v₀ ∨ Q.tgt e = v₀)).card := by
      rw [← tree_vertexDeg_eq hT v₀]; omega
    obtain ⟨e, _⟩ := Finset.card_pos.mp hpos
    exact Fintype.one_lt_card_iff.mpr ⟨Q.src e, Q.tgt e, tree_no_self_loop hT e⟩
  refine ⟨tree_ext0_subsingleton hT hcard, ⟨fun q₁ q₂ => ?_⟩⟩
  have hzero : ∀ q : Ext1 K Q, q = 0 := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ g =>
      rw [Submodule.Quotient.mk_eq_zero]
      change g.1 ∈ LinearMap.range (diff0 K Q)
      rw [tree_mem_range_diff0_iff hT g.2]
      have hdiag : ∀ e : Q.E, deltaVal g.1 (Q.src e) e + deltaVal g.1 (Q.tgt e) e = 0 := by
        intro e
        have h := tree_diff1_diag hT g.1 e
        rw [g.2] at h; exact h.symm
      have hoff : ∀ {v : Q.V} {a b : Q.E}, a ≠ b →
          (Q.src a = v ∨ Q.tgt a = v) → (Q.src b = v ∨ Q.tgt b = v) →
          LVal g.1 v a = RVal g.1 v b := by
        intro v a b hab ha hb
        have h := tree_diff1_signedOff hT g.1 hab ha hb
        rw [g.2] at h
        have h0 : signedOffVal (0 : Cochain2 K Q) a b = 0 := by
          unfold signedOffVal; split_ifs <;> simp
        rw [h0] at h
        exact sub_eq_zero.mp h.symm
      have hv₀_delta : ∀ e : Q.E, (Q.src e = v₀ ∨ Q.tgt e = v₀) → deltaVal g.1 v₀ e = 0 := by
        intro e he
        obtain ⟨e₁, e₂, he₁, he₂, h1, h2, h12⟩ := deg_ge_three_exists_two_other hT hv₀ e
        have hL1 : LVal g.1 v₀ e = RVal g.1 v₀ e₁ := hoff h1.symm he he₁
        have hL2 : LVal g.1 v₀ e₂ = RVal g.1 v₀ e₁ := hoff h12.symm he₂ he₁
        have hL3 : LVal g.1 v₀ e₂ = RVal g.1 v₀ e := hoff h2 he₂ he
        rw [deltaVal, hL1, ← hL2, hL3, sub_self]
      have hchild : ∀ (n : ℕ) (v : Q.V), treeDist hT v₀ v = n →
          ∀ (hv : v ≠ v₀), deltaVal g.1 v (parentEdge hT v₀ v hv) = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro v hdist hv
          let u := parentVert hT v₀ v hv
          let e := parentEdge hT v₀ v hv
          have hu_lt : treeDist hT v₀ u < n := by rw [← hdist]; exact parentVert_dist_lt hT v₀ v hv
          have hu_inc : Q.src e = u ∨ Q.tgt e = u := parentEdge_inc_parent hT v₀ v hv
          have hδu : deltaVal g.1 u e = 0 := by
            by_cases hur : u = v₀
            · rw [hur]; exact hv₀_delta e (hur ▸ hu_inc)
            · have hδup : deltaVal g.1 u (parentEdge hT v₀ u hur) = 0 :=
                ih (treeDist hT v₀ u) hu_lt u rfl hur
              have hne_ep : e ≠ parentEdge hT v₀ u hur := parentEdge_ne_parent_parentEdge hT v₀ v hv hur
              have hLRp : LVal g.1 u (parentEdge hT v₀ u hur) = RVal g.1 u (parentEdge hT v₀ u hur) :=
                sub_eq_zero.mp hδup
              have hinc_p := parentEdge_inc_child hT v₀ u hur
              have h1 := hoff hne_ep hu_inc hinc_p
              have h2 := hoff hne_ep.symm hinc_p hu_inc
              rw [deltaVal, h1, ← hLRp, h2, sub_self]
          rcases (parent_spec hT v₀ v hv).1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · have hd := hdiag e
            rw [hs, ht, hδu, zero_add] at hd; exact hd
          · have hd := hdiag e
            rw [hs, ht, hδu, add_zero] at hd; exact hd
      intro v e hv
      rcases tree_edge_parent_dichotomy hT v₀ e with ⟨hne, heq, _⟩ | ⟨hne, heq, _⟩
      · have hδt : deltaVal g.1 (Q.tgt e) e = 0 := by
          have h' := hchild (treeDist hT v₀ (Q.tgt e)) (Q.tgt e) rfl hne; rw [heq] at h'; exact h'
        rcases hv with rfl | rfl
        · have hd := hdiag e; rw [hδt, add_zero] at hd; exact hd
        · exact hδt
      · have hδs : deltaVal g.1 (Q.src e) e = 0 := by
          have h' := hchild (treeDist hT v₀ (Q.src e)) (Q.src e) rfl hne; rw [heq] at h'; exact h'
        rcases hv with rfl | rfl
        · exact hδs
        · have hd := hdiag e; rw [hδs, zero_add] at hd; exact hd
  rw [hzero q₁, hzero q₂]

/-! #### Unified Outward-from-Root `diff1` Solver (for Parts 3 & 5) -/

private theorem tree_other_end_ne_parent {Q : FinQuiver} (hT : IsTreeQuiver Q) (r v : Q.V)
    (hv : v ≠ r) {e : Q.E} (he : e ≠ parentEdge hT r v hv) :
    (Q.src e = v → ∃ (hw : Q.tgt e ≠ r),
        parentEdge hT r (Q.tgt e) hw = e ∧ parentVert hT r (Q.tgt e) hw = v) ∧
    (Q.tgt e = v → ∃ (hw : Q.src e ≠ r),
        parentEdge hT r (Q.src e) hw = e ∧ parentVert hT r (Q.src e) hw = v) := by
  constructor
  · intro hs
    rcases tree_edge_parent_dichotomy hT r e with h | ⟨hvs, hpe, _⟩
    · rcases h with ⟨hw, hpe, hpv⟩; exact ⟨hw, hpe, hpv.trans hs⟩
    · exfalso
      have hpe' : parentEdge hT r v hv = e := by
        have : ∀ (h1 : Q.src e ≠ r) (h2 : v ≠ r), Q.src e = v →
            parentEdge hT r (Q.src e) h1 = parentEdge hT r v h2 := by
          intro h1 h2 h; subst h; rfl
        exact (this hvs hv hs).symm.trans hpe
      exact he hpe'.symm
  · intro ht
    rcases tree_edge_parent_dichotomy hT r e with ⟨hvt, hpe, _⟩ | h
    · exfalso
      have hpe' : parentEdge hT r v hv = e := by
        have : ∀ (h1 : Q.tgt e ≠ r) (h2 : v ≠ r), Q.tgt e = v →
            parentEdge hT r (Q.tgt e) h1 = parentEdge hT r v h2 := by
          intro h1 h2 h; subst h; rfl
        exact (this hvt hv ht).symm.trans hpe
      exact he hpe'.symm
    · rcases h with ⟨hw, hpe, hpv⟩; exact ⟨hw, hpe, hpv.trans ht⟩

private theorem deg_le_two_unique_other {Q : FinQuiver} (hT : IsTreeQuiver Q) {v : Q.V}
    (hdeg : vertexDeg Q v ≤ 2) {e₁ e₂ e₃ : Q.E}
    (h1 : Q.src e₁ = v ∨ Q.tgt e₁ = v)
    (h2 : Q.src e₂ = v ∨ Q.tgt e₂ = v)
    (h3 : Q.src e₃ = v ∨ Q.tgt e₃ = v)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) : e₂ = e₃ := by
  by_contra h23
  let S := Finset.univ.filter (fun e : Q.E => Q.src e = v ∨ Q.tgt e = v)
  have hsub : ({e₁, e₂, e₃} : Finset Q.E) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, h1⟩
    · exact ⟨Finset.mem_univ _, h2⟩
    · exact ⟨Finset.mem_univ _, h3⟩
  have hcard3 : ({e₁, e₂, e₃} : Finset Q.E).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle := Finset.card_le_card hsub
  rw [hcard3] at hle
  rw [tree_vertexDeg_eq hT v] at hdeg; change S.card ≤ 2 at hdeg; omega

private noncomputable def deltaNode {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (r : Q.V) (δr : Q.E → K) (η : Cochain2 K Q) : Q.V → K :=
  WellFounded.fix (InvImage.wf (treeDist hT r) wellFounded_lt) fun v rec =>
    if hv : v = r then 0
    else
      let e := parentEdge hT r v hv
      let u := parentVert hT r v hv
      if hu : u = r then diagVal η e - δr e
      else
        let ep := parentEdge hT r u hu
        let du := rec u (parentVert_dist_lt hT r v hv)
        diagVal η e - (signedOffVal η ep e + signedOffVal η e ep - du)

private theorem deltaNode_eq {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (r : Q.V) (δr : Q.E → K) (η : Cochain2 K Q)
    (v : Q.V) (hv : v ≠ r) :
    let e := parentEdge hT r v hv
    let u := parentVert hT r v hv
    deltaNode hT r δr η v =
      if hu : u = r then diagVal η e - δr e
      else
        let ep := parentEdge hT r u hu
        diagVal η e - (signedOffVal η ep e + signedOffVal η e ep - deltaNode hT r δr η u) := by
  dsimp only
  conv_lhs => unfold deltaNode; rw [WellFounded.fix_eq]
  rw [dif_neg hv]
  rfl

private theorem tree_solve_diff1 {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (r : Q.V)
    (hdeg : ∀ v : Q.V, v ≠ r → vertexDeg Q v ≤ 2)
    (η : Cochain2 K Q)
    (Lr Rr : Q.E → K)
    (hroot_off : ∀ a b : Q.E, a ≠ b →
      (Q.src a = r ∨ Q.tgt a = r) → (Q.src b = r ∨ Q.tgt b = r) →
      Lr a - Rr b = signedOffVal η a b) :
    η ∈ LinearMap.range (diff1 K Q) := by
  let δr : Q.E → K := fun e => Lr e - Rr e
  let dN : Q.V → K := deltaNode hT r δr η
  let Lloc : Q.V → Q.E → K := fun v e =>
    if hv : v = r then Lr e
    else if e = parentEdge hT r v hv then dN v
    else signedOffVal η e (parentEdge hT r v hv)
  let Rloc : Q.V → Q.E → K := fun v e =>
    if hv : v = r then Rr e
    else if e = parentEdge hT r v hv then 0
    else dN v - signedOffVal η (parentEdge hT r v hv) e
  let g : Cochain1 K Q :=
    treeBuildC1 K Q
      (fun e => Lloc (Q.src e) e)
      (fun e => -Lloc (Q.tgt e) e)
      (fun e => Rloc (Q.src e) e)
      (fun e => -Rloc (Q.tgt e) e)
  have hLval : ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) → LVal g v e = Lloc v e := by
    intro v e hv
    rcases hv with rfl | rfl
    · rw [LVal_src, xVal_build]
    · rw [LVal_tgt hT, yVal_build hT, neg_neg]
  have hRval : ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) → RVal g v e = Rloc v e := by
    intro v e hv
    rcases hv with rfl | rfl
    · rw [RVal_src, uVal_build]
    · rw [RVal_tgt hT, vVal_build hT, neg_neg]
  refine ⟨g, ?_⟩
  apply tree_c2_ext hT
  · intro e
    rw [tree_diff1_diag hT g e]
    have hδ_at : ∀ (v : Q.V) (hv : v ≠ r),
        parentEdge hT r v hv = e →
        deltaVal g (parentVert hT r v hv) e + deltaVal g v e = diagVal η e := by
      intro v hv heq
      let u := parentVert hT r v hv
      have hu_inc : Q.src e = u ∨ Q.tgt e = u := by
        rw [← heq]; exact parentEdge_inc_parent hT r v hv
      have hv_inc : Q.src e = v ∨ Q.tgt e = v := by
        rw [← heq]; exact parentEdge_inc_child hT r v hv
      have hδv : deltaVal g v e = dN v := by
        rw [deltaVal, hLval v e hv_inc, hRval v e hv_inc]
        simp [Lloc, Rloc, hv, heq]
      have hrec := deltaNode_eq hT r δr η v hv
      rw [heq] at hrec
      by_cases hur : u = r
      · have hδu : deltaVal g u e = δr e := by
          rw [deltaVal, hLval u e hu_inc, hRval u e hu_inc]
          simp [Lloc, Rloc, hur, δr]
        have hrec' : dN v = diagVal η e - δr e := by
          change deltaNode hT r δr η v = _; rw [hrec, dif_pos hur]
        rw [hδu, hδv, hrec']; ring
      · have hne_ep : e ≠ parentEdge hT r u hur := heq ▸ parentEdge_ne_parent_parentEdge hT r v hv hur
        have hδu : deltaVal g u e =
            signedOffVal η (parentEdge hT r u hur) e + signedOffVal η e (parentEdge hT r u hur) - dN u := by
          rw [deltaVal, hLval u e hu_inc, hRval u e hu_inc]
          simp only [Lloc, Rloc, dif_neg hur, if_neg hne_ep]
          ring
        have hrec' : dN v = diagVal η e -
            (signedOffVal η (parentEdge hT r u hur) e + signedOffVal η e (parentEdge hT r u hur) - dN u) := by
          change deltaNode hT r δr η v = _; rw [hrec, dif_neg hur]
        rw [hδu, hδv, hrec']; ring
    rcases tree_edge_parent_dichotomy hT r e with ⟨hv, heq, hpv⟩ | ⟨hv, heq, hpv⟩
    · have h := hδ_at (Q.tgt e) hv heq
      rw [hpv] at h; exact h
    · have h := hδ_at (Q.src e) hv heq
      rw [hpv, add_comm] at h; exact h
  · intro a b hab
    have hcase : ∀ (v : Q.V), (Q.src a = v ∨ Q.tgt a = v) → (Q.src b = v ∨ Q.tgt b = v) →
        signedOffVal (diff1 K Q g) a b = signedOffVal η a b := by
      intro v ha hb
      rw [tree_diff1_signedOff hT g hab ha hb, hLval v a ha, hRval v b hb]
      by_cases hvr : v = r
      · subst hvr
        simp only [Lloc, Rloc, dif_pos rfl]
        exact hroot_off a b hab ha hb
      · have hdv := hdeg v hvr
        have hpe_inc := parentEdge_inc_child hT r v hvr
        by_cases ha_pe : a = parentEdge hT r v hvr
        · have hb_ne : b ≠ parentEdge hT r v hvr := fun h => hab (ha_pe.trans h.symm)
          simp only [Lloc, Rloc, dif_neg hvr, if_pos ha_pe, if_neg hb_ne]
          rw [← ha_pe]; ring
        · have hb_pe : b = parentEdge hT r v hvr := by
            by_contra hb_ne
            exact hab (deg_le_two_unique_other hT hdv hpe_inc ha hb
              (Ne.symm ha_pe) (Ne.symm hb_ne))
          simp only [Lloc, Rloc, dif_neg hvr]; rw [if_neg ha_pe, if_pos hb_pe, sub_zero, ← hb_pe]
    by_cases hss : Q.src a = Q.src b
    · exact hcase (Q.src a) (Or.inl rfl) (Or.inl hss.symm)
    · by_cases htt : Q.tgt a = Q.tgt b
      · exact hcase (Q.tgt a) (Or.inr rfl) (Or.inr htt.symm)
      · by_cases hst : Q.src a = Q.tgt b
        · exact hcase (Q.src a) (Or.inl rfl) (Or.inr hst.symm)
        · by_cases hts : Q.tgt a = Q.src b
          · exact hcase (Q.tgt a) (Or.inr rfl) (Or.inl hts.symm)
          · unfold signedOffVal
            simp only [dif_neg hss, dif_neg htt, dif_neg hst, dif_neg hts]

/-! #### Part 3: Type `Aₙ` (`n ≥ 2`, `∀ v, vertexDeg Q v ≤ 2`) -/

private def firstEdge {Q : FinQuiver} : ∀ {r v : Q.V}, UWalk Q r v → Option Q.E
  | _, _, .nil _ => none
  | _, _, .fwd a _ _ w => match firstEdge w with | some e => some e | none => some a
  | _, _, .bwd a _ _ w => match firstEdge w with | some e => some e | none => some a

private theorem firstEdge_isSome_of_ne {Q : FinQuiver} {r u : Q.V} (w : UWalk Q r u) (hu : u ≠ r) :
    ∃ e : Q.E, firstEdge w = some e := by
  cases w with
  | nil => exact False.elim (hu rfl)
  | fwd a _ _ w' =>
    cases h : firstEdge w' with
    | none => exact ⟨a, by simp [firstEdge, h]⟩
    | some e => exact ⟨e, by simp [firstEdge, h]⟩
  | bwd a _ _ w' =>
    cases h : firstEdge w' with
    | none => exact ⟨a, by simp [firstEdge, h]⟩
    | some e => exact ⟨e, by simp [firstEdge, h]⟩

private theorem firstEdge_step_of_ne {Q : FinQuiver} {r u v : Q.V} {a : Q.E}
    (w : UWalk Q r u) (hw : u ≠ r) :
    (∀ (hs : Q.src a = u) (ht : Q.tgt a = v),
      firstEdge (UWalk.fwd a hs ht w) = firstEdge w) ∧
    (∀ (ht : Q.tgt a = u) (hs : Q.src a = v),
      firstEdge (UWalk.bwd a ht hs w) = firstEdge w) := by
  obtain ⟨e, he⟩ := firstEdge_isSome_of_ne w hw
  exact ⟨fun _ _ => by simp [firstEdge, he], fun _ _ => by simp [firstEdge, he]⟩

private theorem part3_An (K : Type) [CommRing K] (Q : FinQuiver)
    (hT : IsTreeQuiver Q) (hcard : 2 ≤ Fintype.card Q.V)
    (hdeg : ∀ v : Q.V, vertexDeg Q v ≤ 2) :
    Subsingleton (Ext0 K Q) ∧
    Nonempty (Ext1 K Q ≃ₗ[K] K) ∧
    Subsingleton (Ext2 K Q) ∧
    ∃ ω : LinearMap.ker (diff1 K Q),
      (∀ x : Ext1 K Q, ∃ c : K, x = c • Submodule.Quotient.mk ω) ∧
      (Nontrivial K → ¬ (ext1ShortExact K Q ω).Splits) := by
  have hExt0 : Subsingleton (Ext0 K Q) := tree_ext0_subsingleton hT hcard
  obtain ⟨v₁, v₂, hv₁₂⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Q.V)
  let e₀ : Q.E := parentEdge hT v₁ v₂ hv₁₂.symm
  let r : Q.V := Q.src e₀
  have hExt2 : Subsingleton (Ext2 K Q) := by
    refine ⟨fun x y => ?_⟩
    have hzero : ∀ q : Ext2 K Q, q = 0 := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ η =>
        rw [Submodule.Quotient.mk_eq_zero]
        let Lr : Q.E → K := fun e => if e = e₀ then 0 else signedOffVal η e e₀
        let Rr : Q.E → K := fun e => if e = e₀ then 0 else -signedOffVal η e₀ e
        apply tree_solve_diff1 hT r (fun v _ => hdeg v) η Lr Rr
        intro a b hab ha hb
        have he₀_inc : Q.src e₀ = r ∨ Q.tgt e₀ = r := Or.inl rfl
        by_cases ha0 : a = e₀
        · have hb0 : b ≠ e₀ := fun h => hab (ha0.trans h.symm)
          simp only [Lr, Rr]; rw [if_pos ha0, if_neg hb0, zero_sub, neg_neg, ha0]
        · have hb0 : b = e₀ := by
            by_contra hb0'
            exact hab (deg_le_two_unique_other hT (hdeg r) he₀_inc ha hb (Ne.symm ha0) (Ne.symm hb0'))
          simp only [Lr, Rr]; rw [if_neg ha0, if_pos hb0, sub_zero, hb0]
    rw [hzero x, hzero y]
  let vSign : Q.V → K := fun v =>
    if firstEdge (treeWalk hT r v) = some e₀ then (1 : K) else -1
  let eSign : Q.E → K := fun e =>
    if treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) then vSign (Q.tgt e) else vSign (Q.src e)
  have hvSign_step : ∀ (v : Q.V) (hv : v ≠ r),
      let u := parentVert hT r v hv
      u ≠ r → vSign v = vSign u := by
    intro v hv u hu
    rcases (parent_spec hT r v hv).2.2 with ⟨hs, ht, hwalk⟩ | ⟨ht, hs, hwalk⟩
    · simp only [vSign, hwalk]
      rw [(firstEdge_step_of_ne (treeWalk hT r u) hu).1 hs ht]
    · simp only [vSign, hwalk]
      rw [(firstEdge_step_of_ne (treeWalk hT r u) hu).2 ht hs]
  have heSign_parent : ∀ (v : Q.V) (hv : v ≠ r),
      eSign (parentEdge hT r v hv) = vSign v := by
    intro v hv
    let e := parentEdge hT r v hv
    have hlt := parentVert_dist_lt hT r v hv
    rcases (parent_spec hT r v hv).1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hlt' : treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) := by rw [hs, ht]; exact hlt
      change (if treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) then vSign (Q.tgt e) else vSign (Q.src e)) = vSign v
      rw [if_pos hlt', ht]
    · have hgt' : ¬ treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) := by
        rw [hs, ht]; omega
      change (if treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) then vSign (Q.tgt e) else vSign (Q.src e)) = vSign v
      rw [if_neg hgt', hs]
  have heSign_e0 : eSign e₀ = 1 := by
    have hwt : treeWalk hT r (Q.tgt e₀) = UWalk.fwd e₀ rfl rfl (UWalk.nil r) :=
      (treeWalk_unique hT _ (by simp [UWalk.Reduced])).symm
    have hds : treeDist hT r (Q.src e₀) = 0 := (treeDist_eq_zero_iff hT r _).mpr rfl
    have hdt : treeDist hT r (Q.tgt e₀) = 1 := by simp [treeDist, hwt, uwalkLen]
    have hlt : treeDist hT r (Q.src e₀) < treeDist hT r (Q.tgt e₀) := by omega
    simp only [eSign, if_pos hlt, vSign, hwt, firstEdge, ↓reduceIte]
  have heSign_root_ne : ∀ e : Q.E, (Q.src e = r ∨ Q.tgt e = r) → e ≠ e₀ → eSign e = -1 := by
    intro e hinc hne
    rcases hinc with hs | ht
    · have hwt : treeWalk hT r (Q.tgt e) = UWalk.fwd e hs rfl (UWalk.nil r) :=
        (treeWalk_unique hT _ (by simp [UWalk.Reduced])).symm
      have hds : treeDist hT r (Q.src e) = 0 := (treeDist_eq_zero_iff hT r _).mpr hs
      have hdt : treeDist hT r (Q.tgt e) = 1 := by simp [treeDist, hwt, uwalkLen]
      have hlt : treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) := by omega
      simp only [eSign, if_pos hlt, vSign, hwt, firstEdge, Option.some.injEq, if_neg hne]
    · have hws : treeWalk hT r (Q.src e) = UWalk.bwd e ht rfl (UWalk.nil r) :=
        (treeWalk_unique hT _ (by simp [UWalk.Reduced])).symm
      have hdt : treeDist hT r (Q.tgt e) = 0 := (treeDist_eq_zero_iff hT r _).mpr ht
      have hds : treeDist hT r (Q.src e) = 1 := by simp [treeDist, hws, uwalkLen]
      have hgt : ¬ treeDist hT r (Q.src e) < treeDist hT r (Q.tgt e) := by omega
      simp only [eSign, if_neg hgt, vSign, hws, firstEdge, Option.some.injEq, if_neg hne]
  let Lω : Q.V → Q.E → K := fun v e =>
    if hv : v = r then (if e = e₀ then 1 else 0)
    else if e = parentEdge hT r v hv then 0 else eSign e
  let Rω : Q.V → Q.E → K := fun v e =>
    if hv : v = r then (if e = e₀ then 0 else 1)
    else if e = parentEdge hT r v hv then eSign e else 0
  let ωRaw : Cochain1 K Q :=
    treeBuildC1 K Q
      (fun e => Lω (Q.src e) e)
      (fun e => -Lω (Q.tgt e) e)
      (fun e => Rω (Q.src e) e)
      (fun e => -Rω (Q.tgt e) e)
  have hLω : ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) → LVal ωRaw v e = Lω v e := by
    intro v e hv
    rcases hv with rfl | rfl
    · rw [LVal_src, xVal_build]
    · rw [LVal_tgt hT, yVal_build hT, neg_neg]
  have hRω : ∀ (v : Q.V) (e : Q.E), (Q.src e = v ∨ Q.tgt e = v) → RVal ωRaw v e = Rω v e := by
    intro v e hv
    rcases hv with rfl | rfl
    · rw [RVal_src, uVal_build]
    · rw [RVal_tgt hT, vVal_build hT, neg_neg]
  have hω_ker : ωRaw ∈ LinearMap.ker (diff1 K Q) := by
    rw [LinearMap.mem_ker]
    apply tree_c2_ext hT
    · intro e
      change diagVal (diff1 K Q ωRaw) e = 0
      rw [tree_diff1_diag hT ωRaw e]
      have hδ_edge : ∀ (v : Q.V) (hv : v ≠ r), parentEdge hT r v hv = e →
          deltaVal ωRaw (parentVert hT r v hv) e + deltaVal ωRaw v e = 0 := by
        intro v hv heq
        let u := parentVert hT r v hv
        have hu_inc : Q.src e = u ∨ Q.tgt e = u := by
          rw [← heq]; exact parentEdge_inc_parent hT r v hv
        have hv_inc : Q.src e = v ∨ Q.tgt e = v := by
          rw [← heq]; exact parentEdge_inc_child hT r v hv
        have hδv : deltaVal ωRaw v e = -eSign e := by
          rw [deltaVal, hLω v e hv_inc, hRω v e hv_inc]
          simp [Lω, Rω, hv, heq]
        have hδu : deltaVal ωRaw u e = eSign e := by
          rw [deltaVal, hLω u e hu_inc, hRω u e hu_inc]
          by_cases hur : u = r
          · by_cases he0 : e = e₀
            · subst he0; simp [Lω, Rω, hur, heSign_e0]
            · simp [Lω, Rω, hur, he0, heSign_root_ne e (hur ▸ hu_inc) he0]
          · have hne_ep : e ≠ parentEdge hT r u hur := heq ▸ parentEdge_ne_parent_parentEdge hT r v hv hur
            simp [Lω, Rω, hur, hne_ep]
        rw [hδu, hδv, add_neg_cancel]
      rcases tree_edge_parent_dichotomy hT r e with ⟨hv, heq, hpv⟩ | ⟨hv, heq, hpv⟩
      · have h := hδ_edge (Q.tgt e) hv heq; rw [hpv] at h; exact h
      · have h := hδ_edge (Q.src e) hv heq; rw [hpv, add_comm] at h; exact h
    · intro a b hab
      have h0 : signedOffVal (0 : Cochain2 K Q) a b = 0 := by
        unfold signedOffVal; split_ifs <;> simp
      rw [h0]
      have hcase : ∀ (v : Q.V), (Q.src a = v ∨ Q.tgt a = v) → (Q.src b = v ∨ Q.tgt b = v) →
          signedOffVal (diff1 K Q ωRaw) a b = 0 := by
        intro v ha hb
        rw [tree_diff1_signedOff hT ωRaw hab ha hb, hLω v a ha, hRω v b hb]
        by_cases hvr : v = r
        · subst hvr
          have he₀_inc : Q.src e₀ = r ∨ Q.tgt e₀ = r := Or.inl rfl
          by_cases ha0 : a = e₀
          · have hb0 : b ≠ e₀ := fun h => hab (ha0.trans h.symm)
            simp [Lω, Rω, ha0, hb0]
          · have hb0 : b = e₀ := by
              by_contra hb0'
              exact hab (deg_le_two_unique_other hT (hdeg r) he₀_inc ha hb (Ne.symm ha0) (Ne.symm hb0'))
            simp [Lω, Rω, ha0, hb0]
        · have hpe_inc := parentEdge_inc_child hT r v hvr
          by_cases ha_pe : a = parentEdge hT r v hvr
          · have hb_ne : b ≠ parentEdge hT r v hvr := fun h => hab (ha_pe.trans h.symm)
            simp [Lω, Rω, hvr, ha_pe, hb_ne]
          · have hb_pe : b = parentEdge hT r v hvr := by
              by_contra hb_ne
              exact hab (deg_le_two_unique_other hT (hdeg v) hpe_inc ha hb (Ne.symm ha_pe) (Ne.symm hb_ne))
            simp only [Lω, Rω, dif_neg hvr, if_neg ha_pe, if_pos hb_pe]
            have ha_eq : eSign a = vSign v := by
              rcases ha with hsa | hta
              · obtain ⟨hw, hpe, hpv⟩ := (tree_other_end_ne_parent hT r v hvr ha_pe).1 hsa
                rw [← hpe, heSign_parent _ hw, hvSign_step _ hw (by rw [hpv]; exact hvr), hpv]
              · obtain ⟨hw, hpe, hpv⟩ := (tree_other_end_ne_parent hT r v hvr ha_pe).2 hta
                rw [← hpe, heSign_parent _ hw, hvSign_step _ hw (by rw [hpv]; exact hvr), hpv]
            rw [ha_eq, hb_pe, heSign_parent v hvr, sub_self]
      by_cases hss : Q.src a = Q.src b
      · exact hcase (Q.src a) (Or.inl rfl) (Or.inl hss.symm)
      · by_cases htt : Q.tgt a = Q.tgt b
        · exact hcase (Q.tgt a) (Or.inr rfl) (Or.inr htt.symm)
        · by_cases hst : Q.src a = Q.tgt b
          · exact hcase (Q.src a) (Or.inl rfl) (Or.inr hst.symm)
          · by_cases hts : Q.tgt a = Q.src b
            · exact hcase (Q.tgt a) (Or.inr rfl) (Or.inl hts.symm)
            · unfold signedOffVal
              simp only [dif_neg hss, dif_neg htt, dif_neg hst, dif_neg hts]
  let ω : LinearMap.ker (diff1 K Q) := ⟨ωRaw, hω_ker⟩
  have hω_delta : deltaVal ω.1 r e₀ = 1 := by
    rw [deltaVal, hLω r e₀ (Or.inl rfl), hRω r e₀ (Or.inl rfl)]
    simp [Lω, Rω]
  let inv1 : LinearMap.ker (diff1 K Q) →ₗ[K] K :=
    { toFun := fun g => deltaVal g.1 r e₀
      map_add' := fun g₁ g₂ => by
        dsimp only [r]
        simp only [deltaVal, LVal_src, RVal_src, Submodule.coe_add]
        change (xVal g₁.1 e₀ + xVal g₂.1 e₀) - (uVal g₁.1 e₀ + uVal g₂.1 e₀) = _
        ring
      map_smul' := fun c g => by
        dsimp only [r]
        simp only [deltaVal, LVal_src, RVal_src, SetLike.val_smul, smul_eq_mul, RingHom.id_apply]
        change (c * xVal g.1 e₀) - (c * uVal g.1 e₀) = _
        ring }
  have hker_le : (LinearMap.range (diff0 K Q)).comap
      (LinearMap.ker (diff1 K Q)).subtype ≤ LinearMap.ker inv1 := by
    rintro ⟨g, hg⟩ ⟨f, hf⟩
    rw [LinearMap.mem_ker]
    change deltaVal g r e₀ = 0
    have hfg : diff0 K Q f = g := hf
    rw [← hfg]
    exact tree_diff0_deltaVal hT f (Or.inl rfl)
  let toFun1 : Ext1 K Q →ₗ[K] K := Submodule.liftQ _ inv1 hker_le
  have hbij : Function.Bijective toFun1 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ g =>
        rw [Submodule.Quotient.mk_eq_zero]
        change g.1 ∈ LinearMap.range (diff0 K Q)
        rw [tree_mem_range_diff0_iff hT g.2]
        have hδ0 : deltaVal g.1 r e₀ = 0 := hq
        have hdiag : ∀ e : Q.E, deltaVal g.1 (Q.src e) e + deltaVal g.1 (Q.tgt e) e = 0 := by
          intro e
          have h := tree_diff1_diag hT g.1 e
          rw [g.2] at h; exact h.symm
        have hoff : ∀ {v : Q.V} {a b : Q.E}, a ≠ b →
            (Q.src a = v ∨ Q.tgt a = v) → (Q.src b = v ∨ Q.tgt b = v) →
            LVal g.1 v a = RVal g.1 v b := by
          intro v a b hab ha hb
          have h := tree_diff1_signedOff hT g.1 hab ha hb
          rw [g.2] at h
          have h0 : signedOffVal (0 : Cochain2 K Q) a b = 0 := by
            unfold signedOffVal; split_ifs <;> simp
          rw [h0] at h
          exact sub_eq_zero.mp h.symm
        have hr_delta : ∀ e : Q.E, (Q.src e = r ∨ Q.tgt e = r) → deltaVal g.1 r e = 0 := by
          intro e he
          by_cases he0 : e = e₀
          · rw [he0]; exact hδ0
          · have h1 := hoff he0 he (Or.inl rfl)
            have h2 := hoff (Ne.symm he0) (Or.inl rfl) he
            have h3 : LVal g.1 r e₀ = RVal g.1 r e₀ := sub_eq_zero.mp hδ0
            rw [deltaVal, h1, ← h3, h2, sub_self]
        have hchild : ∀ (n : ℕ) (v : Q.V), treeDist hT r v = n →
            ∀ (hv : v ≠ r), deltaVal g.1 v (parentEdge hT r v hv) = 0 := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih =>
            intro v hdist hv
            let u := parentVert hT r v hv
            let e := parentEdge hT r v hv
            have hu_lt : treeDist hT r u < n := by rw [← hdist]; exact parentVert_dist_lt hT r v hv
            have hu_inc : Q.src e = u ∨ Q.tgt e = u := parentEdge_inc_parent hT r v hv
            have hδu : deltaVal g.1 u e = 0 := by
              by_cases hur : u = r
              · rw [hur]; exact hr_delta e (hur ▸ hu_inc)
              · have hδup : deltaVal g.1 u (parentEdge hT r u hur) = 0 :=
                  ih (treeDist hT r u) hu_lt u rfl hur
                have hne_ep : e ≠ parentEdge hT r u hur := parentEdge_ne_parent_parentEdge hT r v hv hur
                have hLRp : LVal g.1 u (parentEdge hT r u hur) = RVal g.1 u (parentEdge hT r u hur) :=
                  sub_eq_zero.mp hδup
                have hinc_p := parentEdge_inc_child hT r u hur
                have h1 := hoff hne_ep hu_inc hinc_p
                have h2 := hoff hne_ep.symm hinc_p hu_inc
                rw [deltaVal, h1, ← hLRp, h2, sub_self]
            rcases (parent_spec hT r v hv).1 with ⟨hs, ht⟩ | ⟨hs, ht⟩
            · have hd := hdiag e; rw [hs, ht, hδu, zero_add] at hd; exact hd
            · have hd := hdiag e; rw [hs, ht, hδu, add_zero] at hd; exact hd
        intro v e hv
        rcases tree_edge_parent_dichotomy hT r e with ⟨hne, heq, _⟩ | ⟨hne, heq, _⟩
        · have hδt : deltaVal g.1 (Q.tgt e) e = 0 := by
            have h' := hchild (treeDist hT r (Q.tgt e)) (Q.tgt e) rfl hne; rw [heq] at h'; exact h'
          rcases hv with rfl | rfl
          · have hd := hdiag e; rw [hδt, add_zero] at hd; exact hd
          · exact hδt
        · have hδs : deltaVal g.1 (Q.src e) e = 0 := by
            have h' := hchild (treeDist hT r (Q.src e)) (Q.src e) rfl hne; rw [heq] at h'; exact h'
          rcases hv with rfl | rfl
          · exact hδs
          · have hd := hdiag e; rw [hδs, zero_add] at hd; exact hd
    · intro c
      refine ⟨c • Submodule.Quotient.mk ω, ?_⟩
      rw [map_smul, smul_eq_mul]
      change c * deltaVal ω.1 r e₀ = c
      rw [hω_delta, mul_one]
  refine ⟨hExt0, ⟨LinearEquiv.ofBijective toFun1 hbij⟩, hExt2, ω, ?_, ?_⟩
  · intro x
    refine ⟨toFun1 x, ?_⟩
    apply hbij.1
    rw [map_smul, smul_eq_mul]
    change toFun1 x = toFun1 x * deltaVal ω.1 r e₀
    rw [hω_delta, mul_one]
  · intro hnt hsplit
    have hq0 := (part1_splits_iff_zero K Q ω).mp hsplit
    have h0 : toFun1 (Submodule.Quotient.mk ω) = 0 := by rw [hq0, map_zero]
    change deltaVal ω.1 r e₀ = 0 at h0
    rw [hω_delta] at h0
    exact zero_ne_one h0.symm


/-! ### Section 5: Unique Trivalent Vertex Trees (`Ext² ≃ₗ[K] K`, Projective Resolution, Pushout `BimoduleExact4`) -/

private noncomputable def evalOpt {Q : FinQuiver} {K : Type} [CommRing K] {x y : Q.V}
    (F : QPath Q x y → K) : K := by
  classical
  exact if h : Nonempty (QPath Q x y) then F (Classical.choice h) else 0

private theorem evalOpt_eq {Q : FinQuiver} {K : Type} [CommRing K] (hT : IsTreeQuiver Q)
    {x y : Q.V} (p : QPath Q x y) (F : QPath Q x y → K) : evalOpt F = F p := by
  classical
  have hne : Nonempty (QPath Q x y) := ⟨p⟩
  unfold evalOpt
  rw [dif_pos hne]
  exact congrArg F ((tree_path_subsingleton hT x y).elim _ p)

private theorem evalOpt_of_isEmpty {Q : FinQuiver} {K : Type} [CommRing K]
    {x y : Q.V} (h : IsEmpty (QPath Q x y)) (F : QPath Q x y → K) : evalOpt F = 0 := by
  classical
  unfold evalOpt
  rw [dif_neg (not_nonempty_iff.mpr h)]

private theorem evalOpt_congr {Q : FinQuiver} {K : Type} [CommRing K]
    {x y : Q.V} {F G : QPath Q x y → K} (h : ∀ p, F p = G p) : evalOpt F = evalOpt G := by
  classical
  unfold evalOpt
  split_ifs with hne
  · exact h _
  · rfl

private theorem evalOpt_zero {Q : FinQuiver} {K : Type} [CommRing K] {x y : Q.V} :
    evalOpt (Q := Q) (K := K) (x := x) (y := y) (fun _ => 0) = 0 := by
  classical
  unfold evalOpt; split_ifs <;> rfl

private theorem evalOpt_add {Q : FinQuiver} {K : Type} [CommRing K] {x y : Q.V}
    (F G : QPath Q x y → K) :
    evalOpt (fun p => F p + G p) = evalOpt F + evalOpt G := by
  classical
  unfold evalOpt; split_ifs <;> simp

private theorem evalOpt_sub {Q : FinQuiver} {K : Type} [CommRing K] {x y : Q.V}
    (F G : QPath Q x y → K) :
    evalOpt (fun p => F p - G p) = evalOpt F - evalOpt G := by
  classical
  unfold evalOpt; split_ifs <;> simp

private theorem evalOpt_smul {Q : FinQuiver} {K : Type} [CommRing K] {x y : Q.V}
    (c : K) (F : QPath Q x y → K) :
    evalOpt (fun p => c * F p) = c * evalOpt F := by
  classical
  unfold evalOpt; split_ifs <;> simp

private theorem evalOpt_sum {Q : FinQuiver} {K : Type} [CommRing K] {ι : Type*}
    (s : Finset ι) {x y : Q.V} (F : ι → QPath Q x y → K) :
    evalOpt (fun p => ∑ i ∈ s, F i p) = ∑ i ∈ s, evalOpt (F i) := by
  classical
  unfold evalOpt; split_ifs <;> simp

private theorem evalOpt_comm {Q : FinQuiver} {K : Type} [CommRing K]
    {x₁ y₁ x₂ y₂ : Q.V} (f : QPath Q x₁ y₁ → QPath Q x₂ y₂ → K) :
    evalOpt (fun p => evalOpt (fun q => f p q)) = evalOpt (fun q => evalOpt (fun p => f p q)) := by
  classical
  unfold evalOpt
  split_ifs <;> rfl

private theorem qpath_stripHead_stripTail_comm {Q : FinQuiver} {u v : Q.V}
    (a b : Q.E) (q : QPath Q u v) :
    (q.stripHead a).bind (QPath.stripTail b) = (q.stripTail b).bind (QPath.stripHead a) := by
  cases q with
  | nil => rfl
  | cons a' hs' ht' p' =>
    cases p' with
    | nil =>
      simp only [QPath.stripHead, QPath.stripTail]
      by_cases h1 : a' = a <;> by_cases h2 : a' = b
      · subst h1; subst h2; subst hs'; subst ht'; simp [QPath.stripTail, QPath.stripHead]
      · subst h1; subst hs'; simp [h2, QPath.stripTail]
      · subst h2; subst ht'; simp [h1, QPath.stripHead]
      · simp [h1, h2]
    | cons a'' hs'' ht'' p'' =>
      simp only [QPath.stripHead, QPath.stripTail]
      cases hst : QPath.stripTail b (.cons a'' hs'' ht'' p'') with
      | none =>
        by_cases h1 : a' = a
        · subst h1; subst hs'; simpa [Option.bind] using hst
        · simp [h1]
      | some r =>
        by_cases h1 : a' = a
        · subst h1; subst hs'; simpa [QPath.stripHead] using hst
        · simp [QPath.stripHead, h1]

private theorem qpath_comp_arrow_stripTail_eq {Q : FinQuiver} {u : Q.V} (a : Q.E)
    (p : QPath Q (Q.tgt a) u) :
    (p.comp (QPath.arrow a)).stripTail a = some p := by
  induction p with
  | nil => simp [QPath.arrow, QPath.comp, QPath.stripTail]
  | cons a' hs ht p' ih =>
    cases p' with
    | nil => simp [QPath.comp, QPath.arrow, QPath.stripTail]
    | cons a'' hs'' ht'' p'' =>
      simp only [QPath.comp, QPath.stripTail] at ih ⊢
      rw [ih]; rfl

private theorem qpath_comp_arrow_stripTail_ne {Q : FinQuiver} {u : Q.V} {a b : Q.E} (hab : a ≠ b)
    (p : QPath Q (Q.tgt a) u) :
    (p.comp (QPath.arrow a)).stripTail b = none := by
  induction p with
  | nil => simp [QPath.arrow, QPath.comp, QPath.stripTail, hab]
  | cons a' hs ht p' ih =>
    cases p' with
    | nil => simp [QPath.comp, QPath.arrow, QPath.stripTail, hab]
    | cons a'' hs'' ht'' p'' =>
      simp only [QPath.comp, QPath.stripTail] at ih ⊢
      rw [ih]; rfl

private theorem qpath_cons_exists_tail {Q : FinQuiver} {u v : Q.V} (p : QPath Q u v) :
    ∀ {w : Q.V} (a : Q.E) (hs : Q.src a = v) (ht : Q.tgt a = w),
      ∃ (b : Q.E) (hb : Q.src b = u) (q : QPath Q (Q.tgt b) w),
        QPath.cons a hs ht p = q.comp (hb ▸ QPath.arrow b) := by
  induction p with
  | nil =>
    intro w a hs ht
    refine ⟨a, hs, ht ▸ QPath.nil (Q.tgt a), ?_⟩
    subst hs; subst ht; rfl
  | cons a' hs' ht' p' ih =>
    intro w a hs ht
    obtain ⟨b, hb, q', hq'⟩ := ih a' hs' ht'
    refine ⟨b, hb, QPath.cons a hs ht q', ?_⟩
    rw [hq']; rfl

private theorem qpath_ne_exists_tail {Q : FinQuiver} {u v : Q.V} (p : QPath Q u v) (huv : u ≠ v) :
    ∃ (b : Q.E) (hb : Q.src b = u) (q : QPath Q (Q.tgt b) v),
      p = q.comp (hb ▸ QPath.arrow b) := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons a hs ht p' => exact qpath_cons_exists_tail p' a hs ht

private theorem tree_sum_evalOpt_tgt {Q : FinQuiver} {K : Type} [CommRing K]
    (hT : IsTreeQuiver Q) (u : Q.V) (F : ∀ x : Q.V, QPath Q x u → K) :
    (∑ x : Q.V, evalOpt (F x)) =
      F u (QPath.nil u) +
      ∑ a : Q.E, if h : Q.tgt a = u then
        ∑ x : Q.V, evalOpt (fun p : QPath Q x (Q.src a) => F x (QPath.cons a rfl h p))
      else 0 := by
  have hswap : (∑ a : Q.E, if h : Q.tgt a = u then
      ∑ x : Q.V, evalOpt (fun p : QPath Q x (Q.src a) => F x (QPath.cons a rfl h p)) else 0) =
      ∑ x : Q.V, ∑ a : Q.E, if h : Q.tgt a = u then
        evalOpt (fun p : QPath Q x (Q.src a) => F x (QPath.cons a rfl h p)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hswap]
  have hsingle : F u (QPath.nil u) =
      ∑ x : Q.V, if h : x = u then F x (h ▸ QPath.nil x) else 0 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hxu; simp [hxu]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxu : x = u
  · subst hxu
    rw [evalOpt_eq hT (QPath.nil x), dif_pos rfl]
    have hrest : (∑ a : Q.E, if h : Q.tgt a = x then
        evalOpt (fun p : QPath Q x (Q.src a) => F x (QPath.cons a rfl h p)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · apply evalOpt_of_isEmpty
        exact ⟨fun p => (tree_no_path_tgt_to_src hT a).elim (h ▸ p)⟩
      · rfl
    rw [hrest, add_zero]
  · rw [dif_neg hxu, zero_add]
    by_cases hne : Nonempty (QPath Q x u)
    · rcases hne with ⟨p⟩
      cases p with
      | nil => exact (hxu rfl).elim
      | cons a₀ hs₀ ht₀ p₀ =>
        rw [evalOpt_eq hT (QPath.cons a₀ hs₀ ht₀ p₀)]
        rw [Finset.sum_eq_single a₀]
        · rw [dif_pos ht₀, evalOpt_eq hT (hs₀ ▸ p₀)]
          exact congrArg (F x) ((tree_path_subsingleton hT x u).elim _ _)
        · intro a _ haa0
          split_ifs with ha
          · apply evalOpt_of_isEmpty
            refine ⟨fun p' => haa0 ?_⟩
            have heq : QPath.cons a rfl ha p' = QPath.cons a₀ hs₀ ht₀ p₀ :=
              (tree_path_subsingleton hT x u).elim _ _
            exact (qpath_cons_inj heq).1
          · rfl
        · intro h; exact (h (Finset.mem_univ a₀)).elim
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · apply evalOpt_of_isEmpty
        exact ⟨fun p' => hne ⟨QPath.cons a rfl ha p'⟩⟩
      · rfl

private theorem tree_sum_evalOpt_src {Q : FinQuiver} {K : Type} [CommRing K]
    (hT : IsTreeQuiver Q) (v : Q.V) (F : ∀ y : Q.V, QPath Q v y → K) :
    (∑ y : Q.V, evalOpt (F y)) =
      F v (QPath.nil v) +
      ∑ b : Q.E, if h : Q.src b = v then
        ∑ y : Q.V, evalOpt (fun q : QPath Q (Q.tgt b) y => F y (q.comp (h ▸ QPath.arrow b)))
      else 0 := by
  have hswap : (∑ b : Q.E, if h : Q.src b = v then
      ∑ y : Q.V, evalOpt (fun q : QPath Q (Q.tgt b) y => F y (q.comp (h ▸ QPath.arrow b))) else 0) =
      ∑ y : Q.V, ∑ b : Q.E, if h : Q.src b = v then
        evalOpt (fun q : QPath Q (Q.tgt b) y => F y (q.comp (h ▸ QPath.arrow b))) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [hswap]
  have hsingle : F v (QPath.nil v) =
      ∑ y : Q.V, if h : y = v then F y (h ▸ QPath.nil v) else 0 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro y _ hyv; simp [hyv]
    · intro h; exact (h (Finset.mem_univ v)).elim
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyv : y = v
  · subst hyv
    rw [evalOpt_eq hT (QPath.nil y), dif_pos rfl]
    have hrest : (∑ b : Q.E, if h : Q.src b = y then
        evalOpt (fun q : QPath Q (Q.tgt b) y => F y (q.comp (h ▸ QPath.arrow b))) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · apply evalOpt_of_isEmpty
        exact ⟨fun q => (tree_no_path_tgt_to_src hT b).elim (h ▸ q)⟩
      · rfl
    rw [hrest, add_zero]
  · rw [dif_neg hyv, zero_add]
    by_cases hne : Nonempty (QPath Q v y)
    · rcases hne with ⟨q⟩
      obtain ⟨b₀, hb₀, q₀, hq₀⟩ := qpath_ne_exists_tail q (Ne.symm hyv)
      rw [evalOpt_eq hT q, Finset.sum_eq_single b₀]
      · rw [dif_pos hb₀, evalOpt_eq hT q₀]
        exact congrArg (F y) ((tree_path_subsingleton hT v y).elim _ _)
      · intro b _ hbb0
        split_ifs with hb
        · apply evalOpt_of_isEmpty
          refine ⟨fun q' => hbb0 ?_⟩
          have heq : q'.comp (hb ▸ QPath.arrow b) = q₀.comp (hb₀ ▸ QPath.arrow b₀) :=
            (tree_path_subsingleton hT v y).elim _ _
          have hst1 : (q'.comp (hb ▸ QPath.arrow b)).stripTail b = some q' := by
            subst hb; exact qpath_comp_arrow_stripTail_eq b q'
          have hst2 : (q₀.comp (hb₀ ▸ QPath.arrow b₀)).stripTail b = none := by
            subst hb₀; exact qpath_comp_arrow_stripTail_ne (Ne.symm hbb0) q₀
          rw [heq, hst2] at hst1
          simp at hst1
        · rfl
      · intro h; exact (h (Finset.mem_univ b₀)).elim
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with hb
      · apply evalOpt_of_isEmpty
        exact ⟨fun q' => hne ⟨q'.comp (hb ▸ QPath.arrow b)⟩⟩
      · rfl

/-! #### One-sided Left & Right Contracting Homotopies for the Standard Bimodule Resolution -/

private noncomputable def resEpsL {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V)
    (x : ∀ u : Q.V, QPath Q u i → QPath Q u v → K) (w : QPath Q i v) : K :=
  ∑ u : Q.V, evalOpt (fun p : QPath Q u i => x u p (w.comp p))

private def resDL {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V)
    (y : ∀ a : Q.E, QPath Q (Q.tgt a) i → QPath Q (Q.src a) v → K)
    (u : Q.V) (p : QPath Q u i) (r : QPath Q u v) : K :=
  (∑ a : Q.E, if h : Q.src a = u then
      match p.stripTail a with | some p₁ => y a p₁ (h ▸ r) | none => 0
    else 0) -
  (∑ a : Q.E, if h : Q.tgt a = u then
      y a (h ▸ p) ((h ▸ r).comp (QPath.arrow a))
    else 0)

private def resS0L {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V)
    (φ : QPath Q i v → K) (u : Q.V) (_ : QPath Q u i) (r : QPath Q u v) : K :=
  if h : u = i then φ (h ▸ r) else 0

private noncomputable def resS1L {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V)
    (x : ∀ u : Q.V, QPath Q u i → QPath Q u v → K)
    (a : Q.E) (p₁ : QPath Q (Q.tgt a) i) (r : QPath Q (Q.src a) v) : K :=
  ∑ u : Q.V, evalOpt (fun t : QPath Q u (Q.src a) =>
    x u ((p₁.comp (QPath.arrow a)).comp t) (r.comp t))

private theorem resEpsL_s0L {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i v : Q.V) (φ : QPath Q i v → K) (w : QPath Q i v) :
    resEpsL i v (resS0L i v φ) w = φ w := by
  unfold resEpsL resS0L
  rw [Finset.sum_eq_single i]
  · rw [evalOpt_eq hT (QPath.nil i), dif_pos rfl]
    exact congrArg φ ((tree_path_subsingleton hT i v).elim _ _)
  · intro u _ hui
    simp only [dif_neg hui, evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem resEpsL_dL {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i v : Q.V) (y : ∀ a : Q.E, QPath Q (Q.tgt a) i → QPath Q (Q.src a) v → K)
    (w : QPath Q i v) :
    resEpsL i v (resDL i v y) w = 0 := by
  unfold resEpsL resDL
  simp_rw [evalOpt_sub, Finset.sum_sub_distrib, evalOpt_sum]
  rw [sub_eq_zero, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (Q.src a), Finset.sum_eq_single (Q.tgt a)]
  · simp only [↓reduceDIte]
    by_cases hne : Nonempty (QPath Q (Q.tgt a) i)
    · rcases hne with ⟨p₁⟩
      rw [evalOpt_eq hT (p₁.comp (QPath.arrow a)), evalOpt_eq hT p₁,
          qpath_comp_arrow_stripTail_eq a p₁]
      exact congrArg (y a p₁) ((tree_path_subsingleton hT (Q.src a) v).elim _ _)
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      by_cases hne2 : Nonempty (QPath Q (Q.src a) i)
      · rcases hne2 with ⟨p⟩
        rw [evalOpt_eq hT p]
        cases hst : p.stripTail a with
        | none => rfl
        | some p₁ => exact (hne ⟨p₁⟩).elim
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _
  · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem resS1L_dL {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i v : Q.V) (y : ∀ a : Q.E, QPath Q (Q.tgt a) i → QPath Q (Q.src a) v → K)
    (a : Q.E) (p₁ : QPath Q (Q.tgt a) i) (r : QPath Q (Q.src a) v) :
    resS1L i v (resDL i v y) a p₁ r = y a p₁ r := by
  unfold resS1L resDL
  simp_rw [evalOpt_sub, Finset.sum_sub_distrib, evalOpt_sum]
  conv_lhs =>
    arg 1; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (Q.src a), Finset.sum_eq_single (Q.tgt a)]
    · simp only [↓reduceDIte]
      rw [evalOpt_eq hT (QPath.nil (Q.src a)),
          evalOpt_of_isEmpty (tree_no_path_tgt_to_src hT a), sub_zero]
      have hst : ((p₁.comp (QPath.arrow a)).comp (QPath.nil (Q.src a))).stripTail a = some p₁ := by
        have heq : (p₁.comp (QPath.arrow a)).comp (QPath.nil (Q.src a)) = p₁.comp (QPath.arrow a) :=
          (tree_path_subsingleton hT _ _).elim _ _
        rw [heq]; exact qpath_comp_arrow_stripTail_eq a p₁
      rw [hst]
      exact congrArg (y a p₁) ((tree_path_subsingleton hT _ _).elim _ _)
    · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a' _ ha'
    rw [Finset.sum_eq_single (Q.src a'), Finset.sum_eq_single (Q.tgt a')]
    · simp only [↓reduceDIte]
      rw [sub_eq_zero]
      by_cases hne : Nonempty (QPath Q (Q.tgt a') (Q.src a))
      · rcases hne with ⟨t'⟩
        rw [evalOpt_eq hT (t'.comp (QPath.arrow a')), evalOpt_eq hT t']
        have hst : ((p₁.comp (QPath.arrow a)).comp (t'.comp (QPath.arrow a'))).stripTail a' =
            some ((p₁.comp (QPath.arrow a)).comp t') := by
          have heq : (p₁.comp (QPath.arrow a)).comp (t'.comp (QPath.arrow a')) =
              ((p₁.comp (QPath.arrow a)).comp t').comp (QPath.arrow a') :=
            (tree_path_subsingleton hT _ _).elim _ _
          rw [heq]; exact qpath_comp_arrow_stripTail_eq a' _
        rw [hst]
        exact congrArg (y a' _) ((tree_path_subsingleton hT _ _).elim _ _)
      · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
        by_cases hne2 : Nonempty (QPath Q (Q.src a') (Q.src a))
        · rcases hne2 with ⟨t⟩
          rw [evalOpt_eq hT t]
          cases hst : ((p₁.comp (QPath.arrow a)).comp t).stripTail a' with
          | none => rfl
          | some p' =>
            by_cases hss : Q.src a' = Q.src a
            · have heq : (p₁.comp (QPath.arrow a)).comp t = hss.symm ▸ (p₁.comp (QPath.arrow a)) :=
                (tree_path_subsingleton hT _ _).elim _ _
              have hnone : (hss.symm ▸ (p₁.comp (QPath.arrow a)) : QPath Q (Q.src a') i).stripTail a' = none := by
                have haux : ∀ (v : Q.V) (h : Q.src a = v),
                    (h ▸ (p₁.comp (QPath.arrow a)) : QPath Q v i).stripTail a' = none := by
                  intro v h; subst h; exact qpath_comp_arrow_stripTail_ne ha'.symm p₁
                exact haux (Q.src a') hss.symm
              rw [heq, hnone] at hst; simp at hst
            · obtain ⟨b, hb, t', _⟩ := qpath_ne_exists_tail t hss
              by_cases hba : b = a'
              · subst hba; exact (hne ⟨t'⟩).elim
              · have heq : (p₁.comp (QPath.arrow a)).comp t =
                    ((p₁.comp (QPath.arrow a)).comp t').comp (hb ▸ QPath.arrow b) :=
                  (tree_path_subsingleton hT _ _).elim _ _
                have hnone : (((p₁.comp (QPath.arrow a)).comp t').comp (hb ▸ QPath.arrow b)).stripTail a' = none := by
                  have haux : ∀ (v : Q.V) (h : Q.src b = v),
                      (((p₁.comp (QPath.arrow a)).comp t').comp (h ▸ QPath.arrow b)).stripTail a' = none := by
                    intro v h; subst h; exact qpath_comp_arrow_stripTail_ne hba _
                  exact haux (Q.src a') hb
                rw [heq, hnone] at hst; simp at hst
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _
    · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu; simp only [dif_neg (Ne.symm hu), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ a)).elim

private theorem resDL_s1L_add_s0L_epsL {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i v : Q.V) (x : ∀ u : Q.V, QPath Q u i → QPath Q u v → K)
    (u : Q.V) (p : QPath Q u i) (r : QPath Q u v) :
    resDL i v (resS1L i v x) u p r + resS0L i v (resEpsL i v x) u p r = x u p r := by
  unfold resDL resS1L resS0L resEpsL
  by_cases hui : u = i
  · subst hui
    have hp : p = QPath.nil u := (tree_path_subsingleton hT u u).elim _ _
    subst hp
    have h1 : (∑ a : Q.E, if h : Q.src a = u then
        match (QPath.nil u).stripTail a with
        | some p₁ => ∑ u' : Q.V, evalOpt (fun t : QPath Q u' (Q.src a) =>
            x u' ((p₁.comp (QPath.arrow a)).comp t) ((h ▸ r).comp t))
        | none => 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs <;> rfl
    rw [h1, zero_sub, dif_pos rfl]
    have hsum := tree_sum_evalOpt_tgt hT u (fun u' t => x u' t (r.comp t))
    rw [hsum]
    have h0 : x u (QPath.nil u) (r.comp (QPath.nil u)) = x u (QPath.nil u) r :=
      congrArg (x u (QPath.nil u)) ((tree_path_subsingleton hT u v).elim _ _)
    rw [h0, neg_add_eq_sub, sub_eq_iff_eq_add]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · subst h
      refine Finset.sum_congr rfl fun u' _ => evalOpt_congr fun t => ?_
      have h1' : QPath.cons a rfl rfl t = ((QPath.nil (Q.tgt a)).comp (QPath.arrow a)).comp t :=
        (tree_path_subsingleton hT u' (Q.tgt a)).elim _ _
      have h2' : r.comp (QPath.cons a rfl rfl t) = (r.comp (QPath.arrow a)).comp t :=
        (tree_path_subsingleton hT u' v).elim _ _
      rw [h2', h1']
    · rfl
  · rw [dif_neg hui, add_zero]
    obtain ⟨a₀, ha₀, p₀, hp₀⟩ := qpath_ne_exists_tail p hui
    have h1 : (∑ a : Q.E, if h : Q.src a = u then
        match p.stripTail a with
        | some p₁ => ∑ u' : Q.V, evalOpt (fun t : QPath Q u' (Q.src a) =>
            x u' ((p₁.comp (QPath.arrow a)).comp t) ((h ▸ r).comp t))
        | none => 0 else 0) =
        ∑ u' : Q.V, evalOpt (fun t : QPath Q u' u => x u' (p.comp t) (r.comp t)) := by
      rw [Finset.sum_eq_single a₀]
      · rw [dif_pos ha₀]
        have hst : p.stripTail a₀ = some p₀ := by
          rw [hp₀]; subst ha₀; exact qpath_comp_arrow_stripTail_eq a₀ p₀
        rw [hst]
        subst ha₀
        refine Finset.sum_congr rfl fun u' _ => evalOpt_congr fun t => ?_
        have heq : (p₀.comp (QPath.arrow a₀)).comp t = p.comp t :=
          (tree_path_subsingleton hT u' i).elim _ _
        rw [heq]
      · intro a _ haa0
        split_ifs with ha
        · have hst : p.stripTail a = none := by
            rw [hp₀]; subst ha₀; exact qpath_comp_arrow_stripTail_ne (Ne.symm haa0) p₀
          rw [hst]
        · rfl
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    rw [h1, tree_sum_evalOpt_tgt hT u (fun u' t => x u' (p.comp t) (r.comp t))]
    have hmatch : (∑ a : Q.E, if h : Q.tgt a = u then
        ∑ u' : Q.V, evalOpt (fun t : QPath Q u' (Q.src a) =>
          x u' (((h ▸ p).comp (QPath.arrow a)).comp t) (((h ▸ r).comp (QPath.arrow a)).comp t))
        else 0) =
        ∑ a : Q.E, if h : Q.tgt a = u then
          ∑ u' : Q.V, evalOpt (fun t : QPath Q u' (Q.src a) =>
            x u' (p.comp (QPath.cons a rfl h t)) (r.comp (QPath.cons a rfl h t)))
        else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · subst h
        refine Finset.sum_congr rfl fun u' _ => evalOpt_congr fun t => ?_
        have h1' : (p.comp (QPath.arrow a)).comp t = p.comp (QPath.cons a rfl rfl t) :=
          (tree_path_subsingleton hT u' i).elim _ _
        have h2' : (r.comp (QPath.arrow a)).comp t = r.comp (QPath.cons a rfl rfl t) :=
          (tree_path_subsingleton hT u' v).elim _ _
        rw [h1', h2']
      · rfl
    rw [hmatch]
    have h0 : x u (p.comp (QPath.nil u)) (r.comp (QPath.nil u)) = x u p r := by
      have hp' : p.comp (QPath.nil u) = p := (tree_path_subsingleton hT u i).elim _ _
      have hr' : r.comp (QPath.nil u) = r := (tree_path_subsingleton hT u v).elim _ _
      rw [hp', hr']
    rw [h0]; ring

private noncomputable def resEpsR {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V)
    (x : ∀ v : Q.V, QPath Q j v → QPath Q u v → K) (w : QPath Q u j) : K :=
  ∑ v : Q.V, evalOpt (fun q : QPath Q j v => x v q (q.comp w))

private def resDR {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V)
    (y : ∀ b : Q.E, QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K)
    (v : Q.V) (q : QPath Q j v) (r : QPath Q u v) : K :=
  (∑ b : Q.E, if h : Q.src b = v then
      y b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r))
    else 0) -
  (∑ b : Q.E, if h : Q.tgt b = v then
      match q.stripHead b with | some q₁ => y b q₁ (h ▸ r) | none => 0
    else 0)

private def resS0R {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V)
    (φ : QPath Q u j → K) (v : Q.V) (_ : QPath Q j v) (r : QPath Q u v) : K :=
  if h : v = j then φ (h ▸ r) else 0

private noncomputable def resS1R {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V)
    (x : ∀ v : Q.V, QPath Q j v → QPath Q u v → K)
    (b : Q.E) (q₁ : QPath Q j (Q.src b)) (r : QPath Q u (Q.tgt b)) : K :=
  -(∑ v : Q.V, evalOpt (fun t : QPath Q (Q.tgt b) v =>
    x v (t.comp (QPath.cons b rfl rfl q₁)) (t.comp r)))

private theorem resEpsR_s0R {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (u j : Q.V) (φ : QPath Q u j → K) (w : QPath Q u j) :
    resEpsR u j (resS0R u j φ) w = φ w := by
  unfold resEpsR resS0R
  rw [Finset.sum_eq_single j]
  · rw [evalOpt_eq hT (QPath.nil j), dif_pos rfl]
    exact congrArg φ ((tree_path_subsingleton hT u j).elim _ _)
  · intro v _ hvj
    simp only [dif_neg hvj, evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ j)).elim

private theorem resEpsR_dR {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (u j : Q.V) (y : ∀ b : Q.E, QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K)
    (w : QPath Q u j) :
    resEpsR u j (resDR u j y) w = 0 := by
  unfold resEpsR resDR
  simp_rw [evalOpt_sub, Finset.sum_sub_distrib, evalOpt_sum]
  rw [sub_eq_zero, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (Q.src b), Finset.sum_eq_single (Q.tgt b)]
  · simp only [↓reduceDIte]
    by_cases hne : Nonempty (QPath Q j (Q.src b))
    · rcases hne with ⟨q₁⟩
      rw [evalOpt_eq hT q₁, evalOpt_eq hT (QPath.cons b rfl rfl q₁)]
      simp only [QPath.stripHead, ↓reduceDIte]
      exact congrArg (y b q₁) ((tree_path_subsingleton hT u (Q.tgt b)).elim _ _)
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      symm
      by_cases hne2 : Nonempty (QPath Q j (Q.tgt b))
      · rcases hne2 with ⟨q⟩
        rw [evalOpt_eq hT q]
        cases hsh : q.stripHead b with
        | none => rfl
        | some q₁ => exact (hne ⟨q₁⟩).elim
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _
  · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem resS1R_dR {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (u j : Q.V) (y : ∀ b : Q.E, QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K)
    (b : Q.E) (q₁ : QPath Q j (Q.src b)) (r : QPath Q u (Q.tgt b)) :
    resS1R u j (resDR u j y) b q₁ r = y b q₁ r := by
  unfold resS1R resDR
  simp_rw [evalOpt_sub, Finset.sum_sub_distrib, evalOpt_sum]
  rw [neg_sub]
  conv_lhs =>
    arg 1; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single (Q.tgt b), Finset.sum_eq_single (Q.src b)]
    · simp only [↓reduceDIte]
      rw [evalOpt_eq hT (QPath.nil (Q.tgt b)),
          evalOpt_of_isEmpty (tree_no_path_tgt_to_src hT b), sub_zero]
      have hsh : ((QPath.nil (Q.tgt b)).comp (QPath.cons b rfl rfl q₁)).stripHead b = some q₁ := by
        simp [QPath.comp, QPath.stripHead]
      rw [hsh]
      exact congrArg (y b q₁) ((tree_path_subsingleton hT _ _).elim _ _)
    · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro b' _ hb'
    rw [Finset.sum_eq_single (Q.tgt b'), Finset.sum_eq_single (Q.src b')]
    · simp only [↓reduceDIte]
      rw [sub_eq_zero]
      by_cases hne : Nonempty (QPath Q (Q.tgt b) (Q.src b'))
      · rcases hne with ⟨t'⟩
        rw [evalOpt_eq hT (QPath.cons b' rfl rfl t'), evalOpt_eq hT t']
        have hsh : ((QPath.cons b' rfl rfl t').comp (QPath.cons b rfl rfl q₁)).stripHead b' =
            some (t'.comp (QPath.cons b rfl rfl q₁)) := by
          simp [QPath.comp, QPath.stripHead]
        rw [hsh]
        exact congrArg (y b' _) ((tree_path_subsingleton hT _ _).elim _ _)
      · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
        by_cases hne2 : Nonempty (QPath Q (Q.tgt b) (Q.tgt b'))
        · rcases hne2 with ⟨t⟩
          rw [evalOpt_eq hT t]
          have hnone : (t.comp (QPath.cons b rfl rfl q₁)).stripHead b' = none := by
            have haux : ∀ (v : Q.V) (t₀ : QPath Q (Q.tgt b) v),
                v = Q.tgt b' →
                (t₀.comp (QPath.cons b rfl rfl q₁)).stripHead b' = none := by
              intro v t₀ hv
              cases t₀ with
              | nil => simp [QPath.comp, QPath.stripHead, hb'.symm]
              | cons c hs ht t'' =>
                simp only [QPath.comp, QPath.stripHead]
                split_ifs with hcb
                · subst hcb; exact (hne ⟨hs ▸ t''⟩).elim
                · rfl
            exact haux (Q.tgt b') t rfl
          rw [hnone]
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _
    · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro v _ hv; simp only [dif_neg (Ne.symm hv), evalOpt_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro h; exact (h (Finset.mem_univ b)).elim

private theorem resDR_s1R_add_s0R_epsR {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (u j : Q.V) (x : ∀ v : Q.V, QPath Q j v → QPath Q u v → K)
    (v : Q.V) (q : QPath Q j v) (r : QPath Q u v) :
    resDR u j (resS1R u j x) v q r + resS0R u j (resEpsR u j x) v q r = x v q r := by
  unfold resDR resS1R resS0R resEpsR
  by_cases hvj : v = j
  · subst hvj
    have hq : q = QPath.nil v := (tree_path_subsingleton hT v v).elim _ _
    subst hq
    have h2 : (∑ b : Q.E, if h : Q.tgt b = v then
        match (QPath.nil v).stripHead b with
        | some q₁ => -(∑ v' : Q.V, evalOpt (fun t : QPath Q (Q.tgt b) v' =>
            x v' (t.comp (QPath.cons b rfl rfl q₁)) (t.comp (h ▸ r))))
        | none => 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs <;> rfl
    rw [h2, sub_zero, dif_pos rfl]
    have hsum := tree_sum_evalOpt_src hT v (fun v' t => x v' t (t.comp r))
    rw [hsum]
    have h0 : x v (QPath.nil v) ((QPath.nil v).comp r) = x v (QPath.nil v) r :=
      congrArg (x v (QPath.nil v)) ((tree_path_subsingleton hT u v).elim _ _)
    rw [h0, add_comm (x v (QPath.nil v) r), ← add_assoc]
    conv_lhs => arg 1; rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_zero (fun b _ => ?_), zero_add]
    split_ifs with h
    · subst h
      rw [neg_add_eq_zero]
      refine Finset.sum_congr rfl fun v' _ => evalOpt_congr fun t => ?_
      have h1' : t.comp (QPath.cons b rfl rfl (QPath.nil (Q.src b))) = t.comp (QPath.arrow b) :=
        (tree_path_subsingleton hT (Q.src b) v').elim _ _
      have h2' : t.comp (QPath.cons b rfl rfl r) = (t.comp (QPath.arrow b)).comp r :=
        (tree_path_subsingleton hT u v').elim _ _
      rw [h1', h2']
    · exact add_zero 0
  · rw [dif_neg hvj, add_zero]
    cases q with
    | nil => exact (hvj rfl).elim
    | cons b₀ hs₀ ht₀ q₀ =>
      have h2 : (∑ b : Q.E, if h : Q.tgt b = v then
          match (QPath.cons b₀ hs₀ ht₀ q₀).stripHead b with
          | some q₁ => -(∑ v' : Q.V, evalOpt (fun t : QPath Q (Q.tgt b) v' =>
              x v' (t.comp (QPath.cons b rfl rfl q₁)) (t.comp (h ▸ r))))
          | none => 0 else 0) =
          -(∑ v' : Q.V, evalOpt (fun t : QPath Q v v' =>
            x v' (t.comp (QPath.cons b₀ hs₀ ht₀ q₀)) (t.comp r))) := by
        rw [Finset.sum_eq_single b₀]
        · rw [dif_pos ht₀]
          simp only [QPath.stripHead, ↓reduceDIte]
          subst ht₀
          congr 1
          refine Finset.sum_congr rfl fun v' _ => evalOpt_congr fun t => ?_
          have heq : t.comp (QPath.cons b₀ rfl rfl (hs₀ ▸ q₀)) =
              t.comp (QPath.cons b₀ hs₀ rfl q₀) :=
            (tree_path_subsingleton hT j v').elim _ _
          rw [heq]
        · intro b _ hbb0
          split_ifs with hb
          · simp only [QPath.stripHead, Ne.symm hbb0, ↓reduceDIte]
          · rfl
        · intro h; exact (h (Finset.mem_univ b₀)).elim
      rw [h2, sub_neg_eq_add,
          tree_sum_evalOpt_src hT v (fun v' t => x v' (t.comp (QPath.cons b₀ hs₀ ht₀ q₀)) (t.comp r))]
      have hmatch : (∑ b : Q.E, if h : Q.src b = v then
          -(∑ v' : Q.V, evalOpt (fun t : QPath Q (Q.tgt b) v' =>
            x v' (t.comp (QPath.cons b rfl rfl (h ▸ QPath.cons b₀ hs₀ ht₀ q₀)))
              (t.comp (QPath.cons b rfl rfl (h ▸ r)))))
          else 0) =
          -(∑ b : Q.E, if h : Q.src b = v then
            ∑ v' : Q.V, evalOpt (fun t : QPath Q (Q.tgt b) v' =>
              x v' ((t.comp (h ▸ QPath.arrow b)).comp (QPath.cons b₀ hs₀ ht₀ q₀))
                ((t.comp (h ▸ QPath.arrow b)).comp r))
          else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · subst h
          congr 1
          refine Finset.sum_congr rfl fun v' _ => evalOpt_congr fun t => ?_
          have h1' : t.comp (QPath.cons b rfl rfl (QPath.cons b₀ hs₀ ht₀ q₀)) =
              (t.comp (QPath.arrow b)).comp (QPath.cons b₀ hs₀ ht₀ q₀) :=
            (tree_path_subsingleton hT j v').elim _ _
          have h2' : t.comp (QPath.cons b rfl rfl r) =
              (t.comp (QPath.arrow b)).comp r :=
            (tree_path_subsingleton hT u v').elim _ _
          rw [h1', h2']
        · rw [neg_zero]
      rw [hmatch]
      have h0 : x v ((QPath.nil v).comp (QPath.cons b₀ hs₀ ht₀ q₀)) ((QPath.nil v).comp r) =
          x v (QPath.cons b₀ hs₀ ht₀ q₀) r := by
        have hq' : (QPath.nil v).comp (QPath.cons b₀ hs₀ ht₀ q₀) = QPath.cons b₀ hs₀ ht₀ q₀ :=
          (tree_path_subsingleton hT j v).elim _ _
        have hr' : (QPath.nil v).comp r = r := (tree_path_subsingleton hT u v).elim _ _
        rw [hq', hr']
      rw [h0]; ring

/-! #### Standard 3-Term Projective `A^e`-Resolution of `D(A)` on a Tree Quiver -/

private def resP0 (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := ∀ (u v : Q.V), QPath Q u i → QPath Q j v → QPath Q u v → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L c j :=
    { toFun := fun x u v p q r => match p.stripHead c with | some p' => x u v p' q r | none => 0
      map_add' := fun _ _ => by funext u v p q r; cases h : p.stripHead c <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext u v p q r; cases h : p.stripHead c <;> simp [h, Pi.smul_apply] }
  R i d :=
    { toFun := fun x u v p q r => match q.stripTail d with | some q' => x u v p q' r | none => 0
      map_add' := fun _ _ => by funext u v p q r; cases h : q.stripTail d <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext u v p q r; cases h : q.stripTail d <;> simp [h, Pi.smul_apply] }
  comm _ _ _ := by
    funext u v p q r
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    cases p.stripHead _ <;> cases q.stripTail _ <;> rfl

private def resP1L (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := ∀ (a : Q.E) (v : Q.V), QPath Q (Q.tgt a) i → QPath Q j v → QPath Q (Q.src a) v → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L c j :=
    { toFun := fun x a v p q r => match p.stripHead c with | some p' => x a v p' q r | none => 0
      map_add' := fun _ _ => by funext a v p q r; cases h : p.stripHead c <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext a v p q r; cases h : p.stripHead c <;> simp [h, Pi.smul_apply] }
  R i d :=
    { toFun := fun x a v p q r => match q.stripTail d with | some q' => x a v p q' r | none => 0
      map_add' := fun _ _ => by funext a v p q r; cases h : q.stripTail d <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext a v p q r; cases h : q.stripTail d <;> simp [h, Pi.smul_apply] }
  comm _ _ _ := by
    funext a v p q r
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    cases p.stripHead _ <;> cases q.stripTail _ <;> rfl

private def resP1R (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := ∀ (u : Q.V) (b : Q.E), QPath Q u i → QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L c j :=
    { toFun := fun x u b p q r => match p.stripHead c with | some p' => x u b p' q r | none => 0
      map_add' := fun _ _ => by funext u b p q r; cases h : p.stripHead c <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext u b p q r; cases h : p.stripHead c <;> simp [h, Pi.smul_apply] }
  R i d :=
    { toFun := fun x u b p q r => match q.stripTail d with | some q' => x u b p q' r | none => 0
      map_add' := fun _ _ => by funext u b p q r; cases h : q.stripTail d <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext u b p q r; cases h : q.stripTail d <;> simp [h, Pi.smul_apply] }
  comm _ _ _ := by
    funext u b p q r
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    cases p.stripHead _ <;> cases q.stripTail _ <;> rfl

private def resP1 (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := (resP1L K Q).obj i j × (resP1R K Q).obj i j
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L c j := LinearMap.prodMap ((resP1L K Q).L c j) ((resP1R K Q).L c j)
  R i d := LinearMap.prodMap ((resP1L K Q).R i d) ((resP1R K Q).R i d)
  comm a b m := Prod.ext ((resP1L K Q).comm a b m.1) ((resP1R K Q).comm a b m.2)

private def resP2 (K : Type) [CommRing K] (Q : FinQuiver) : Bimodule K Q where
  obj i j := ∀ (a b : Q.E), QPath Q (Q.tgt a) i → QPath Q j (Q.src b) → QPath Q (Q.src a) (Q.tgt b) → K
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L c j :=
    { toFun := fun z a b p q r => match p.stripHead c with | some p' => z a b p' q r | none => 0
      map_add' := fun _ _ => by funext a b p q r; cases h : p.stripHead c <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext a b p q r; cases h : p.stripHead c <;> simp [h, Pi.smul_apply] }
  R i d :=
    { toFun := fun z a b p q r => match q.stripTail d with | some q' => z a b p q' r | none => 0
      map_add' := fun _ _ => by funext a b p q r; cases h : q.stripTail d <;> simp [h, Pi.add_apply]
      map_smul' := fun _ _ => by funext a b p q r; cases h : q.stripTail d <;> simp [h, Pi.smul_apply] }
  comm _ _ _ := by
    funext a b p q r
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    cases p.stripHead _ <;> cases q.stripTail _ <;> rfl

private noncomputable def resEps {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q) :
    BimoduleHom (resP0 K Q) (dualBimodule K Q) where
  f i j :=
    { toFun := fun x w => resEpsL i j (fun u p => resEpsR u j (fun v q r => x u v p q r)) w
      map_add' := fun x₁ x₂ => by
        funext w
        change resEpsL i j (fun u p => resEpsR u j (fun v q r => x₁ u v p q r + x₂ u v p q r)) w =
          resEpsL i j (fun u p => resEpsR u j (fun v q r => x₁ u v p q r)) w +
          resEpsL i j (fun u p => resEpsR u j (fun v q r => x₂ u v p q r)) w
        unfold resEpsL resEpsR
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← evalOpt_add]
        refine evalOpt_congr fun p => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact evalOpt_add _ _
      map_smul' := fun c x => by
        funext w
        change resEpsL i j (fun u p => resEpsR u j (fun v q r => c * x u v p q r)) w =
          c * resEpsL i j (fun u p => resEpsR u j (fun v q r => x u v p q r)) w
        unfold resEpsL resEpsR
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← evalOpt_smul]
        refine evalOpt_congr fun p => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact evalOpt_smul c _ }
  map_L c j x := by
    funext w
    change resEpsL (Q.tgt c) j (fun u p => resEpsR u j (fun v q r =>
        match p.stripHead c with | some p' => x u v p' q r | none => 0)) w =
      resEpsL (Q.src c) j (fun u p => resEpsR u j (fun v q r => x u v p q r)) (w.comp (QPath.arrow c))
    unfold resEpsL resEpsR
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hne : Nonempty (QPath Q u (Q.src c))
    · rcases hne with ⟨p'⟩
      rw [evalOpt_eq hT (QPath.cons c rfl rfl p'), evalOpt_eq hT p']
      simp only [QPath.stripHead, ↓reduceDIte]
      refine Finset.sum_congr rfl fun v _ => evalOpt_congr fun q => ?_
      exact congrArg (x u v p' q) ((tree_path_subsingleton hT u v).elim _ _)
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      by_cases hne2 : Nonempty (QPath Q u (Q.tgt c))
      · rcases hne2 with ⟨p⟩
        rw [evalOpt_eq hT p]
        cases hsh : p.stripHead c with
        | none => simp only [hsh, evalOpt_zero, Finset.sum_const_zero]
        | some p' => exact (hne ⟨p'⟩).elim
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _
  map_R i d x := by
    funext w
    change resEpsL i (Q.src d) (fun u p => resEpsR u (Q.src d) (fun v q r =>
        match q.stripTail d with | some q' => x u v p q' r | none => 0)) w =
      resEpsL i (Q.tgt d) (fun u p => resEpsR u (Q.tgt d) (fun v q r => x u v p q r)) (QPath.cons d rfl rfl w)
    unfold resEpsL resEpsR
    refine Finset.sum_congr rfl fun u _ => evalOpt_congr fun p => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hne : Nonempty (QPath Q (Q.tgt d) v)
    · rcases hne with ⟨q'⟩
      rw [evalOpt_eq hT (q'.comp (QPath.arrow d)), evalOpt_eq hT q']
      dsimp only
      rw [qpath_comp_arrow_stripTail_eq d q']
      exact congrArg (x u v p q') ((tree_path_subsingleton hT u v).elim _ _)
    · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hne)]
      by_cases hne2 : Nonempty (QPath Q (Q.src d) v)
      · rcases hne2 with ⟨q⟩
        rw [evalOpt_eq hT q]
        dsimp only
        cases hst : q.stripTail d with
        | none => rfl
        | some q' => exact (hne ⟨q'⟩).elim
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hne2) _

private theorem resDL_comm_stripHead {K : Type} [CommRing K] {Q : FinQuiver}
    (c : Q.E) (v u : Q.V)
    (y : ∀ a : Q.E, QPath Q (Q.tgt a) (Q.src c) → QPath Q (Q.src a) v → K)
    (p : QPath Q u (Q.tgt c)) (r : QPath Q u v) :
    resDL (Q.tgt c) v (fun a p₁ r₁ => match p₁.stripHead c with | some p' => y a p' r₁ | none => 0) u p r =
      match p.stripHead c with | some p' => resDL (Q.src c) v y u p' r | none => 0 := by
  unfold resDL
  cases hsh : p.stripHead c with
  | none =>
    dsimp only
    rw [sub_eq_zero]
    trans (0 : K)
    · refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · have hc := qpath_stripHead_stripTail_comm c a p
        rw [hsh] at hc
        cases hst : p.stripTail a with
        | none => rfl
        | some p₁ =>
          rw [hst] at hc
          simp only [Option.bind] at hc
          dsimp only; rw [← hc]
      · rfl
    · symm
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h
      · subst h; rw [hsh]
      · rfl
  | some p' =>
    dsimp only
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · have hc := qpath_stripHead_stripTail_comm c a p
        rw [hsh] at hc
        cases hst : p.stripTail a with
        | none =>
          rw [hst] at hc; simp only [Option.bind] at hc; dsimp only; rw [hc]
        | some p₁ =>
          rw [hst] at hc; simp only [Option.bind] at hc; dsimp only; rw [← hc]
          cases p'.stripTail a <;> rfl
      · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · subst h; rw [hsh]
      · rfl

private theorem resDR_comm_stripTail {K : Type} [CommRing K] {Q : FinQuiver}
    (u : Q.V) (d : Q.E) (v : Q.V)
    (y : ∀ b : Q.E, QPath Q (Q.tgt d) (Q.src b) → QPath Q u (Q.tgt b) → K)
    (q : QPath Q (Q.src d) v) (r : QPath Q u v) :
    resDR u (Q.src d) (fun b q₁ r₁ => match q₁.stripTail d with | some q' => y b q' r₁ | none => 0) v q r =
      match q.stripTail d with | some q' => resDR u (Q.tgt d) y v q' r | none => 0 := by
  unfold resDR
  cases hst : q.stripTail d with
  | none =>
    dsimp only
    rw [sub_eq_zero]
    trans (0 : K)
    · refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · subst h; rw [hst]
      · rfl
    · symm
      refine Finset.sum_eq_zero fun b _ => ?_
      split_ifs with h
      · have hc := qpath_stripHead_stripTail_comm b d q
        rw [hst] at hc
        cases hsh : q.stripHead b with
        | none => rfl
        | some q₁ =>
          rw [hsh] at hc; simp only [Option.bind] at hc; dsimp only; rw [hc]
      · rfl
  | some q' =>
    dsimp only
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · subst h; rw [hst]
      · rfl
    · refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · have hc := qpath_stripHead_stripTail_comm b d q
        rw [hst] at hc
        cases hsh : q.stripHead b with
        | none =>
          rw [hsh] at hc; simp only [Option.bind] at hc; dsimp only; rw [← hc]
        | some q₁ =>
          rw [hsh] at hc; simp only [Option.bind] at hc; dsimp only; rw [hc]
          cases q'.stripHead b <;> rfl
      · rfl

private theorem resDL_add {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V)
    (y₁ y₂ : ∀ a : Q.E, QPath Q (Q.tgt a) i → QPath Q (Q.src a) v → K)
    (u : Q.V) (p : QPath Q u i) (r : QPath Q u v) :
    resDL i v (fun a p₁ r₁ => y₁ a p₁ r₁ + y₂ a p₁ r₁) u p r =
      resDL i v y₁ u p r + resDL i v y₂ u p r := by
  unfold resDL
  have h1 : (∑ a : Q.E, if h : Q.src a = u then
      match p.stripTail a with | some p₁ => y₁ a p₁ (h ▸ r) + y₂ a p₁ (h ▸ r) | none => 0 else 0) =
      (∑ a : Q.E, if h : Q.src a = u then match p.stripTail a with | some p₁ => y₁ a p₁ (h ▸ r) | none => 0 else 0) +
      (∑ a : Q.E, if h : Q.src a = u then match p.stripTail a with | some p₁ => y₂ a p₁ (h ▸ r) | none => 0 else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> [cases p.stripTail a <;> simp; simp]
  have h2 : (∑ a : Q.E, if h : Q.tgt a = u then
      y₁ a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) + y₂ a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) else 0) =
      (∑ a : Q.E, if h : Q.tgt a = u then y₁ a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) else 0) +
      (∑ a : Q.E, if h : Q.tgt a = u then y₂ a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> simp
  rw [h1, h2]; ring

private theorem resDL_smul {K : Type} [CommRing K] {Q : FinQuiver} (i v : Q.V) (c : K)
    (y : ∀ a : Q.E, QPath Q (Q.tgt a) i → QPath Q (Q.src a) v → K)
    (u : Q.V) (p : QPath Q u i) (r : QPath Q u v) :
    resDL i v (fun a p₁ r₁ => c * y a p₁ r₁) u p r = c * resDL i v y u p r := by
  unfold resDL
  have h1 : (∑ a : Q.E, if h : Q.src a = u then
      match p.stripTail a with | some p₁ => c * y a p₁ (h ▸ r) | none => 0 else 0) =
      c * (∑ a : Q.E, if h : Q.src a = u then match p.stripTail a with | some p₁ => y a p₁ (h ▸ r) | none => 0 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> [cases p.stripTail a <;> simp; simp]
  have h2 : (∑ a : Q.E, if h : Q.tgt a = u then
      c * y a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) else 0) =
      c * (∑ a : Q.E, if h : Q.tgt a = u then y a (h ▸ p) ((h ▸ r).comp (QPath.arrow a)) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; split_ifs <;> simp
  rw [h1, h2]; ring

private theorem resDR_add {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V)
    (y₁ y₂ : ∀ b : Q.E, QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K)
    (v : Q.V) (q : QPath Q j v) (r : QPath Q u v) :
    resDR u j (fun b q₁ r₁ => y₁ b q₁ r₁ + y₂ b q₁ r₁) v q r =
      resDR u j y₁ v q r + resDR u j y₂ v q r := by
  unfold resDR
  have h1 : (∑ b : Q.E, if h : Q.src b = v then
      y₁ b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) + y₂ b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) else 0) =
      (∑ b : Q.E, if h : Q.src b = v then y₁ b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) else 0) +
      (∑ b : Q.E, if h : Q.src b = v then y₂ b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> simp
  have h2 : (∑ b : Q.E, if h : Q.tgt b = v then
      match q.stripHead b with | some q₁ => y₁ b q₁ (h ▸ r) + y₂ b q₁ (h ▸ r) | none => 0 else 0) =
      (∑ b : Q.E, if h : Q.tgt b = v then match q.stripHead b with | some q₁ => y₁ b q₁ (h ▸ r) | none => 0 else 0) +
      (∑ b : Q.E, if h : Q.tgt b = v then match q.stripHead b with | some q₁ => y₂ b q₁ (h ▸ r) | none => 0 else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> [cases q.stripHead b <;> simp; simp]
  rw [h1, h2]; ring

private theorem resDR_smul {K : Type} [CommRing K] {Q : FinQuiver} (u j : Q.V) (c : K)
    (y : ∀ b : Q.E, QPath Q j (Q.src b) → QPath Q u (Q.tgt b) → K)
    (v : Q.V) (q : QPath Q j v) (r : QPath Q u v) :
    resDR u j (fun b q₁ r₁ => c * y b q₁ r₁) v q r = c * resDR u j y v q r := by
  unfold resDR
  have h1 : (∑ b : Q.E, if h : Q.src b = v then
      c * y b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) else 0) =
      c * (∑ b : Q.E, if h : Q.src b = v then y b (h ▸ q) (QPath.cons b rfl rfl (h ▸ r)) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> simp
  have h2 : (∑ b : Q.E, if h : Q.tgt b = v then
      match q.stripHead b with | some q₁ => c * y b q₁ (h ▸ r) | none => 0 else 0) =
      c * (∑ b : Q.E, if h : Q.tgt b = v then match q.stripHead b with | some q₁ => y b q₁ (h ▸ r) | none => 0 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> [cases q.stripHead b <;> simp; simp]
  rw [h1, h2]; ring

private def resD1 (K : Type) [CommRing K] (Q : FinQuiver) :
    BimoduleHom (resP1 K Q) (resP0 K Q) where
  f i j :=
    { toFun := fun xy u v p q r =>
        resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p r +
        resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r
      map_add' := fun x₁ x₂ => by
        funext u v p q r
        change resDL i v (fun a p₁ r₁ => x₁.1 a v p₁ q r₁ + x₂.1 a v p₁ q r₁) u p r +
            resDR u j (fun b q₁ r₁ => x₁.2 u b p q₁ r₁ + x₂.2 u b p q₁ r₁) v q r =
          (resDL i v (fun a p₁ r₁ => x₁.1 a v p₁ q r₁) u p r +
            resDR u j (fun b q₁ r₁ => x₁.2 u b p q₁ r₁) v q r) +
          (resDL i v (fun a p₁ r₁ => x₂.1 a v p₁ q r₁) u p r +
            resDR u j (fun b q₁ r₁ => x₂.2 u b p q₁ r₁) v q r)
        rw [resDL_add, resDR_add]; ring
      map_smul' := fun c x => by
        funext u v p q r
        change resDL i v (fun a p₁ r₁ => c * x.1 a v p₁ q r₁) u p r +
            resDR u j (fun b q₁ r₁ => c * x.2 u b p q₁ r₁) v q r =
          c * (resDL i v (fun a p₁ r₁ => x.1 a v p₁ q r₁) u p r +
            resDR u j (fun b q₁ r₁ => x.2 u b p q₁ r₁) v q r)
        rw [resDL_smul, resDR_smul]; ring }
  map_L c j xy := by
    funext u v p q r
    change resDL (Q.tgt c) v (fun a p₁ r₁ => match p₁.stripHead c with | some p' => xy.1 a v p' q r₁ | none => 0) u p r +
        resDR u j (fun b q₁ r₁ => match p.stripHead c with | some p' => xy.2 u b p' q₁ r₁ | none => 0) v q r =
      match p.stripHead c with
      | some p' => resDL (Q.src c) v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p' r +
          resDR u j (fun b q₁ r₁ => xy.2 u b p' q₁ r₁) v q r
      | none => 0
    rw [resDL_comm_stripHead c v u (fun a p₁ r₁ => xy.1 a v p₁ q r₁) p r]
    cases hsh : p.stripHead c with
    | none =>
      simp only [zero_add]
      unfold resDR
      have h1 : (∑ b : Q.E, if h : Q.src b = v then (0 : K) else 0) = 0 := by simp
      have h2 : (∑ b : Q.E, if h : Q.tgt b = v then match q.stripHead b with | some _ => (0 : K) | none => 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_; split_ifs <;> [cases q.stripHead b <;> rfl; rfl]
      rw [h1, h2, sub_zero]
    | some p' => rfl
  map_R i d xy := by
    funext u v p q r
    change resDL i v (fun a p₁ r₁ => match q.stripTail d with | some q' => xy.1 a v p₁ q' r₁ | none => 0) u p r +
        resDR u (Q.src d) (fun b q₁ r₁ => match q₁.stripTail d with | some q' => xy.2 u b p q' r₁ | none => 0) v q r =
      match q.stripTail d with
      | some q' => resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q' r₁) u p r +
          resDR u (Q.tgt d) (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q' r
      | none => 0
    rw [resDR_comm_stripTail u d v (fun b q₁ r₁ => xy.2 u b p q₁ r₁) q r]
    cases hst : q.stripTail d with
    | none =>
      simp only [add_zero]
      unfold resDL
      have h1 : (∑ a : Q.E, if h : Q.src a = u then match p.stripTail a with | some _ => (0 : K) | none => 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_; split_ifs <;> [cases p.stripTail a <;> rfl; rfl]
      have h2 : (∑ a : Q.E, if h : Q.tgt a = u then (0 : K) else 0) = 0 := by simp
      rw [h1, h2, sub_zero]
    | some q' => rfl

private def resD2 (K : Type) [CommRing K] (Q : FinQuiver) :
    BimoduleHom (resP2 K Q) (resP1 K Q) where
  f i j :=
    { toFun := fun z =>
        (fun a v p q r => resDR (Q.src a) j (fun b q₁ r₁ => z a b p q₁ r₁) v q r,
         fun u b p q r => -(resDL i (Q.tgt b) (fun a p₁ r₁ => z a b p₁ q r₁) u p r))
      map_add' := fun z₁ z₂ => by
        apply Prod.ext
        · funext a v p q r
          change resDR (Q.src a) j (fun b q₁ r₁ => z₁ a b p q₁ r₁ + z₂ a b p q₁ r₁) v q r =
            resDR (Q.src a) j (fun b q₁ r₁ => z₁ a b p q₁ r₁) v q r +
            resDR (Q.src a) j (fun b q₁ r₁ => z₂ a b p q₁ r₁) v q r
          exact resDR_add _ _ _ _ _ _ _
        · funext u b p q r
          change -(resDL i (Q.tgt b) (fun a p₁ r₁ => z₁ a b p₁ q r₁ + z₂ a b p₁ q r₁) u p r) =
            -(resDL i (Q.tgt b) (fun a p₁ r₁ => z₁ a b p₁ q r₁) u p r) +
            -(resDL i (Q.tgt b) (fun a p₁ r₁ => z₂ a b p₁ q r₁) u p r)
          rw [resDL_add]; ring
      map_smul' := fun c z => by
        apply Prod.ext
        · funext a v p q r
          change resDR (Q.src a) j (fun b q₁ r₁ => c * z a b p q₁ r₁) v q r =
            c * resDR (Q.src a) j (fun b q₁ r₁ => z a b p q₁ r₁) v q r
          exact resDR_smul _ _ _ _ _ _ _
        · funext u b p q r
          change -(resDL i (Q.tgt b) (fun a p₁ r₁ => c * z a b p₁ q r₁) u p r) =
            c * -(resDL i (Q.tgt b) (fun a p₁ r₁ => z a b p₁ q r₁) u p r)
          rw [resDL_smul]; ring }
  map_L c j z := by
    apply Prod.ext
    · funext a v p q r
      change resDR (Q.src a) j (fun b q₁ r₁ => match p.stripHead c with | some p' => z a b p' q₁ r₁ | none => 0) v q r =
        match p.stripHead c with | some p' => resDR (Q.src a) j (fun b q₁ r₁ => z a b p' q₁ r₁) v q r | none => 0
      cases hsh : p.stripHead c with
      | none =>
        unfold resDR
        have h1 : (∑ b : Q.E, if h : Q.src b = v then (0 : K) else 0) = 0 := by simp
        have h2 : (∑ b : Q.E, if h : Q.tgt b = v then match q.stripHead b with | some _ => (0 : K) | none => 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_; split_ifs <;> [cases q.stripHead b <;> rfl; rfl]
        rw [h1, h2, sub_zero]
      | some p' => rfl
    · funext u b p q r
      change -(resDL (Q.tgt c) (Q.tgt b) (fun a p₁ r₁ => match p₁.stripHead c with | some p' => z a b p' q r₁ | none => 0) u p r) =
        match p.stripHead c with | some p' => -(resDL (Q.src c) (Q.tgt b) (fun a p₁ r₁ => z a b p₁ q r₁) u p' r) | none => 0
      rw [resDL_comm_stripHead c (Q.tgt b) u (fun a p₁ r₁ => z a b p₁ q r₁) p r]
      cases p.stripHead c
      · exact neg_zero
      · rfl
  map_R i d z := by
    apply Prod.ext
    · funext a v p q r
      change resDR (Q.src a) (Q.src d) (fun b q₁ r₁ => match q₁.stripTail d with | some q' => z a b p q' r₁ | none => 0) v q r =
        match q.stripTail d with | some q' => resDR (Q.src a) (Q.tgt d) (fun b q₁ r₁ => z a b p q₁ r₁) v q' r | none => 0
      exact resDR_comm_stripTail (Q.src a) d v (fun b q₁ r₁ => z a b p q₁ r₁) q r
    · funext u b p q r
      change -(resDL i (Q.tgt b) (fun a p₁ r₁ => match q.stripTail d with | some q' => z a b p₁ q' r₁ | none => 0) u p r) =
        match q.stripTail d with | some q' => -(resDL i (Q.tgt b) (fun a p₁ r₁ => z a b p₁ q' r₁) u p r) | none => 0
      cases hst : q.stripTail d with
      | none =>
        unfold resDL
        have h1 : (∑ a : Q.E, if h : Q.src a = u then match p.stripTail a with | some _ => (0 : K) | none => 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_; split_ifs <;> [cases p.stripTail a <;> rfl; rfl]
        have h2 : (∑ a : Q.E, if h : Q.tgt a = u then (0 : K) else 0) = 0 := by simp
        rw [h1, h2, sub_zero, neg_zero]
      | some q' => rfl

private theorem resDL_resDR_comm {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) (z : (resP2 K Q).obj i j)
    (u v : Q.V) (p : QPath Q u i) (q : QPath Q j v) (r : QPath Q u v) :
    resDL i v (fun a p₁ r₁ => resDR (Q.src a) j (fun b q₁ r₂ => z a b p₁ q₁ r₂) v q r₁) u p r =
      resDR u j (fun b q₁ r₁ => resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁) v q r := by
  let A : Q.E → Q.E → K := fun a b =>
    if ha : Q.src a = u then if hb : Q.src b = v then
      match p.stripTail a with
      | some p₁ => z a b p₁ (hb ▸ q) (QPath.cons b rfl rfl (hb ▸ (ha ▸ r)))
      | none => 0
    else 0 else 0
  let B : Q.E → Q.E → K := fun a b =>
    if ha : Q.src a = u then if hb : Q.tgt b = v then
      match p.stripTail a with
      | some p₁ => match q.stripHead b with | some q₁ => z a b p₁ q₁ (hb ▸ (ha ▸ r)) | none => 0
      | none => 0
    else 0 else 0
  let C : Q.E → Q.E → K := fun a b =>
    if ha : Q.tgt a = u then if hb : Q.src b = v then
      z a b (ha ▸ p) (hb ▸ q) (QPath.cons b rfl rfl (hb ▸ ((ha ▸ r).comp (QPath.arrow a))))
    else 0 else 0
  let D : Q.E → Q.E → K := fun a b =>
    if ha : Q.tgt a = u then if hb : Q.tgt b = v then
      match q.stripHead b with
      | some q₁ => z a b (ha ▸ p) q₁ (hb ▸ ((ha ▸ r).comp (QPath.arrow a)))
      | none => 0
    else 0 else 0
  have hLHS : resDL i v (fun a p₁ r₁ => resDR (Q.src a) j (fun b q₁ r₂ => z a b p₁ q₁ r₂) v q r₁) u p r =
      ((∑ a, ∑ b, A a b) - (∑ a, ∑ b, B a b)) - ((∑ a, ∑ b, C a b) - (∑ a, ∑ b, D a b)) := by
    unfold resDL resDR
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [A, B]
      split_ifs with ha
      · cases p.stripTail a with
        | none => simp
        | some p₁ => rfl
      · simp
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [C, D]
      split_ifs with ha
      · rfl
      · simp
  have hRHS : resDR u j (fun b q₁ r₁ => resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁) v q r =
      ((∑ b, ∑ a, A a b) - (∑ b, ∑ a, C a b)) - ((∑ b, ∑ a, B a b) - (∑ b, ∑ a, D a b)) := by
    unfold resDR resDL
    congr 1
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [A, C]
      split_ifs with hb
      · congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha
          · cases p.stripTail a with
            | none => rfl
            | some p₁ => exact congrArg (z a b p₁ (hb ▸ q)) ((tree_path_subsingleton hT _ _).elim _ _)
          · rfl
        · refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha
          · exact congrArg (z a b (ha ▸ p) (hb ▸ q)) ((tree_path_subsingleton hT _ _).elim _ _)
          · rfl
      · simp
    · rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [B, D]
      split_ifs with hb
      · cases hq : q.stripHead b with
        | none =>
          dsimp only
          symm
          rw [sub_eq_zero]
          trans (0 : K)
          · refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs
            · cases p.stripTail a <;> rfl
            · rfl
          · symm
            refine Finset.sum_eq_zero fun a _ => ?_
            split_ifs <;> rfl
        | some q₁ =>
          dsimp only
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs with ha
            · cases p.stripTail a with
              | none => rfl
              | some p₁ => exact congrArg (z a b p₁ q₁) ((tree_path_subsingleton hT _ _).elim _ _)
            · rfl
          · refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs with ha
            · exact congrArg (z a b (ha ▸ p) q₁) ((tree_path_subsingleton hT _ _).elim _ _)
            · rfl
      · simp
  rw [hLHS, hRHS, Finset.sum_comm (f := A), Finset.sum_comm (f := B),
      Finset.sum_comm (f := C), Finset.sum_comm (f := D)]
  ring

private theorem resEps_d1 {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) (xy : (resP1 K Q).obj i j) :
    (resEps hT).f i j ((resD1 K Q).f i j xy) = 0 := by
  funext w
  change resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p r +
      resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r)) w = 0
  have hadd : resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p r +
      resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r)) w =
      resEpsL i j (fun u p => resEpsR u j (fun v q r => resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p r)) w +
      resEpsL i j (fun u p => resEpsR u j (fun v q r => resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r)) w := by
    unfold resEpsL resEpsR
    simp_rw [evalOpt_add, Finset.sum_add_distrib, evalOpt_add, Finset.sum_add_distrib]
  rw [hadd]
  have h2 : resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r)) w = 0 := by
    unfold resEpsL
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [evalOpt_congr (fun p => resEpsR_dR hT u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) (w.comp p)),
        evalOpt_zero]
  have h1 : resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p r)) w = 0 := by
    unfold resEpsL resEpsR
    simp_rw [evalOpt_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hne : Nonempty (QPath Q j v)
    · rcases hne with ⟨q⟩
      have hterm : (∑ u : Q.V, evalOpt (fun p : QPath Q u i =>
          evalOpt (fun q' : QPath Q j v => resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q' r₁) u p (q'.comp (w.comp p))))) =
          resEpsL i v (resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁)) (q.comp w) := by
        unfold resEpsL
        refine Finset.sum_congr rfl fun u _ => evalOpt_congr fun p => ?_
        rw [evalOpt_eq hT q]
        exact congrArg (resDL i v (fun a p₁ r₁ => xy.1 a v p₁ q r₁) u p)
          ((tree_path_subsingleton hT u v).elim _ _)
      rw [hterm, resEpsL_dL hT]
    · refine Finset.sum_eq_zero fun u _ => ?_
      rw [evalOpt_congr (fun _ => evalOpt_of_isEmpty (not_nonempty_iff.mp hne) _), evalOpt_zero]
  rw [h1, h2, add_zero]

private theorem resD1_d2 {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) (z : (resP2 K Q).obj i j) :
    (resD1 K Q).f i j ((resD2 K Q).f i j z) = 0 := by
  funext u v p q r
  change resDL i v (fun a p₁ r₁ => resDR (Q.src a) j (fun b q₁ r₂ => z a b p₁ q₁ r₂) v q r₁) u p r +
      resDR u j (fun b q₁ r₁ => -(resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁)) v q r = 0
  have hneg : resDR u j (fun b q₁ r₁ => -(resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁)) v q r =
      -(resDR u j (fun b q₁ r₁ => resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁) v q r) := by
    have hsm := resDR_smul u j (-1 : K) (fun b q₁ r₁ => resDL i (Q.tgt b) (fun a p₁ r₂ => z a b p₁ q₁ r₂) u p r₁) v q r
    simpa [neg_one_mul] using hsm
  rw [hneg, resDL_resDR_comm hT i j z u v p q r, add_neg_cancel]

private theorem resD2_inj {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) : Function.Injective ((resD2 K Q).f i j) := by
  intro z₁ z₂ hz
  have hfst : ∀ a v p q r,
      resDR (Q.src a) j (fun b q₁ r₁ => z₁ a b p q₁ r₁) v q r =
      resDR (Q.src a) j (fun b q₁ r₁ => z₂ a b p q₁ r₁) v q r := by
    intro a v p q r
    exact congrFun (congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst hz) a) v) p) q) r
  funext a b p q r
  rw [← resS1R_dR hT (Q.src a) j (fun b' q₁ r₁ => z₁ a b' p q₁ r₁) b q r,
      ← resS1R_dR hT (Q.src a) j (fun b' q₁ r₁ => z₂ a b' p q₁ r₁) b q r]
  unfold resS1R
  apply congrArg (fun t : K => -t)
  refine Finset.sum_congr rfl fun v _ => evalOpt_congr fun t => hfst a v p _ _

private theorem resEps_surj {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) : Function.Surjective ((resEps (K := K) hT).f i j) := by
  intro φ
  let φ' : QPath Q i j → K := φ
  refine ⟨(fun u v p q r => resS0L (K := K) i v (fun r' => resS0R (K := K) i j φ' v q r') u p r : (resP0 K Q).obj i j), ?_⟩
  funext w
  change resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resS0L i v (fun r' => resS0R i j φ' v q r') u p r)) w = φ' w
  have h1 : ∀ u (p : QPath Q u i) (r' : QPath Q u j),
      resEpsR u j (fun v q r => resS0L i v (fun r₂ => resS0R i j φ' v q r₂) u p r) r' =
        resS0L i j φ' u p r' := by
    intro u p r'
    by_cases hui : u = i
    · subst hui
      have hcon : (fun v q r => resS0L u v (fun r₂ => resS0R u j φ' v q r₂) u p r) = resS0R u j φ' := by
        funext v q r; simp [resS0L]
      rw [hcon, resEpsR_s0R hT]; simp [resS0L]
    · unfold resEpsR
      simp only [resS0L, dif_neg hui, evalOpt_zero, Finset.sum_const_zero]
  have h2 : resEpsL i j (fun u p => resEpsR u j (fun v q r =>
      resS0L i v (fun r' => resS0R i j φ' v q r') u p r)) w =
      resEpsL i j (resS0L i j φ') w := by
    unfold resEpsL
    refine Finset.sum_congr rfl fun u _ => evalOpt_congr fun p => h1 u p (w.comp p)
  rw [h2, resEpsL_s0L hT]

private theorem resExact_P0 {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) (w : (resP0 K Q).obj i j) (hw : (resEps hT).f i j w = 0) :
    ∃ xy : (resP1 K Q).obj i j, (resD1 K Q).f i j xy = w := by
  let x : (resP1L K Q).obj i j := fun a v p q r => resS1L i v (fun u p' r' => w u v p' q r') a p r
  let y : (resP1R K Q).obj i j := fun u b p q r =>
    resS1R u j (fun v q' r' => resS0L i v (resEpsL i v (fun u' p' r₂ => w u' v p' q' r₂)) u p r') b q r
  refine ⟨(x, y), ?_⟩
  funext u v p q r
  have hL := resDL_s1L_add_s0L_epsL hT i v (fun u' p' r' => w u' v p' q r') u p r
  have hR := resDR_s1R_add_s0R_epsR hT u j
    (fun v' q' r' => resS0L i v' (resEpsL i v' (fun u' p' r₂ => w u' v' p' q' r₂)) u p r') v q r
  have hzero : resS0R u j (resEpsR u j
      (fun v' q' r' => resS0L i v' (resEpsL i v' (fun u' p' r₂ => w u' v' p' q' r₂)) u p r')) v q r = 0 := by
    unfold resS0R
    split_ifs with hvj
    · subst hvj
      by_cases hui : u = i
      · subst hui
        have hswap : resEpsR u v (fun v' q' r' =>
            resS0L u v' (resEpsL u v' (fun u' p' r₂ => w u' v' p' q' r₂)) u p r') r =
            (resEps hT).f u v w r := by
          simp only [resS0L, ↓reduceDIte]
          change resEpsR u v (fun v' q' r' => resEpsL u v' (fun u' p' r₂ => w u' v' p' q' r₂) r') r =
            resEpsL u v (fun u' p' => resEpsR u' v (fun v' q' r₂ => w u' v' p' q' r₂)) r
          unfold resEpsR resEpsL
          simp_rw [evalOpt_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u' _ => ?_
          refine Finset.sum_congr rfl fun v' _ => ?_
          rw [evalOpt_comm]
          refine evalOpt_congr fun p' => evalOpt_congr fun q' => ?_
          exact congrArg (w u' v' p' q') ((tree_path_subsingleton hT u' v').elim _ _)
        rw [hswap, hw]; rfl
      · unfold resEpsR
        simp only [resS0L, dif_neg hui, evalOpt_zero, Finset.sum_const_zero]
    · rfl
  rw [hzero, add_zero] at hR
  change resDL i v (fun a p₁ r₁ => resS1L i v (fun u' p' r' => w u' v p' q r') a p₁ r₁) u p r +
      resDR u j (fun b q₁ r₁ => y u b p q₁ r₁) v q r = w u v p q r
  rw [hR]; exact hL

private theorem resExact_P1 {K : Type} [CommRing K] {Q : FinQuiver} (hT : IsTreeQuiver Q)
    (i j : Q.V) (xy : (resP1 K Q).obj i j) (hxy : (resD1 K Q).f i j xy = 0) :
    ∃ z : (resP2 K Q).obj i j, (resD2 K Q).f i j z = xy := by
  let z : (resP2 K Q).obj i j := fun a b p q r =>
    resS1R (Q.src a) j (fun v q' r' => xy.1 a v p q' r') b q r
  have hepsRx : ∀ (a : Q.E) (p : QPath Q (Q.tgt a) i) (r : QPath Q (Q.src a) j),
      resEpsR (Q.src a) j (fun v q r' => xy.1 a v p q r') r = 0 := by
    intro a p r
    have hdl0 : ∀ (u : Q.V) (p' : QPath Q u i) (r' : QPath Q u j),
        resDL i j (fun a' p₁ r₁ => resEpsR (Q.src a') j (fun v q r₂ => xy.1 a' v p₁ q r₂) r₁) u p' r' = 0 := by
      intro u p' r'
      have hcomm : resDL i j (fun a' p₁ r₁ => resEpsR (Q.src a') j (fun v q r₂ => xy.1 a' v p₁ q r₂) r₁) u p' r' =
          resEpsR u j (fun v q r₂ => resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p' r₂) r' := by
        unfold resDL resEpsR
        simp_rw [evalOpt_sub, Finset.sum_sub_distrib, evalOpt_sum]
        conv_rhs =>
          arg 1; rw [Finset.sum_comm]
        conv_rhs =>
          arg 2; rw [Finset.sum_comm]
        congr 1
        · refine Finset.sum_congr rfl fun a' _ => ?_
          split_ifs with h
          · cases hst : p'.stripTail a' with
            | none => simp only [evalOpt_zero, Finset.sum_const_zero]
            | some p₁ =>
              refine Finset.sum_congr rfl fun v _ => evalOpt_congr fun q => ?_
              exact congrArg (xy.1 a' v p₁ q) ((tree_path_subsingleton hT (Q.src a') v).elim _ _)
          · simp only [evalOpt_zero, Finset.sum_const_zero]
        · refine Finset.sum_congr rfl fun a' _ => ?_
          split_ifs with h
          · refine Finset.sum_congr rfl fun v _ => evalOpt_congr fun q => ?_
            exact congrArg (xy.1 a' v (h ▸ p') q) ((tree_path_subsingleton hT (Q.src a') v).elim _ _)
          · simp only [evalOpt_zero, Finset.sum_const_zero]
      rw [hcomm]
      have hxy' : ∀ v (q : QPath Q j v) (r₂ : QPath Q u v),
          resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p' r₂ =
            -(resDR u j (fun b q₁ r₃ => xy.2 u b p' q₁ r₃) v q r₂) := by
        intro v q r₂
        have h0 := congrFun (congrFun (congrFun (congrFun (congrFun hxy u) v) p') q) r₂
        change resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p' r₂ +
            resDR u j (fun b q₁ r₃ => xy.2 u b p' q₁ r₃) v q r₂ = 0 at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hneg : resEpsR u j (fun v q r₂ => resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p' r₂) r' =
          -(resEpsR u j (fun v q r₂ => resDR u j (fun b q₁ r₃ => xy.2 u b p' q₁ r₃) v q r₂) r') := by
        unfold resEpsR
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcon : evalOpt (fun q : QPath Q j v => resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p' (q.comp r')) =
            evalOpt (fun q : QPath Q j v => (-1 : K) * resDR u j (fun b q₁ r₃ => xy.2 u b p' q₁ r₃) v q (q.comp r')) :=
          evalOpt_congr fun q => by rw [hxy' v q (q.comp r'), neg_one_mul]
        rw [hcon, evalOpt_smul, neg_one_mul]
      rw [hneg, resEpsR_dR hT, neg_zero]
    rw [← resS1L_dL hT i j (fun a' p₁ r₁ => resEpsR (Q.src a') j (fun v q r₂ => xy.1 a' v p₁ q r₂) r₁) a p r]
    unfold resS1L
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [evalOpt_congr (fun t => hdl0 u _ _), evalOpt_zero]
  have hz1 : ((resD2 K Q).f i j z).1 = xy.1 := by
    funext a v p q r
    change resDR (Q.src a) j (fun b q₁ r₁ => resS1R (Q.src a) j (fun v' q' r' => xy.1 a v' p q' r') b q₁ r₁) v q r =
      xy.1 a v p q r
    have hR := resDR_s1R_add_s0R_epsR hT (Q.src a) j (fun v' q' r' => xy.1 a v' p q' r') v q r
    have h0 : resS0R (Q.src a) j (resEpsR (Q.src a) j (fun v' q' r' => xy.1 a v' p q' r')) v q r = 0 := by
      unfold resS0R; split_ifs with h
      · exact hepsRx a p (h ▸ r)
      · rfl
    rw [h0, add_zero] at hR
    exact hR
  have hz2 : ((resD2 K Q).f i j z).2 = xy.2 := by
    have hdr_eq : ∀ u v p q r,
        resDR u j (fun b q₁ r₁ => ((resD2 K Q).f i j z).2 u b p q₁ r₁) v q r =
          resDR u j (fun b q₁ r₁ => xy.2 u b p q₁ r₁) v q r := by
      intro u v p q r
      have h1 := congrFun (congrFun (congrFun (congrFun (congrFun (resD1_d2 hT i j z) u) v) p) q) r
      have h2 := congrFun (congrFun (congrFun (congrFun (congrFun hxy u) v) p) q) r
      change resDL i v (fun a' p₁ r₃ => ((resD2 K Q).f i j z).1 a' v p₁ q r₃) u p r +
          resDR u j (fun b q₁ r₃ => ((resD2 K Q).f i j z).2 u b p q₁ r₃) v q r = 0 at h1
      change resDL i v (fun a' p₁ r₃ => xy.1 a' v p₁ q r₃) u p r +
          resDR u j (fun b q₁ r₃ => xy.2 u b p q₁ r₃) v q r = 0 at h2
      rw [hz1] at h1
      exact add_left_cancel (h1.trans h2.symm)
    funext u b p q r
    rw [← resS1R_dR hT u j (fun b' q₁ r₁ => ((resD2 K Q).f i j z).2 u b' p q₁ r₁) b q r,
        ← resS1R_dR hT u j (fun b' q₁ r₁ => xy.2 u b' p q₁ r₁) b q r]
    unfold resS1R
    apply congrArg (fun t : K => -t)
    refine Finset.sum_congr rfl fun v _ => evalOpt_congr fun t => hdr_eq u v p _ _
  exact ⟨z, Prod.ext hz1 hz2⟩

/-! #### Cochain2 → BimoduleHom `P₂ → A` and Pushout `BimoduleExact4` -/

private noncomputable def cochain2ToBimoduleHom {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (η : Cochain2 K Q) :
    BimoduleHom (resP2 K Q) (regBimodule K Q) where
  f i j :=
    { toFun := fun z _ =>
        ∑ a : Q.E, ∑ b : Q.E,
          evalOpt (fun p : QPath Q (Q.tgt a) i =>
            evalOpt (fun q : QPath Q j (Q.src b) =>
              evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z a b p q) m)))
      map_add' := fun z₁ z₂ => by
        funext w
        change (∑ a : Q.E, ∑ b : Q.E,
          evalOpt (fun p : QPath Q (Q.tgt a) i =>
            evalOpt (fun q : QPath Q j (Q.src b) =>
              evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z₁ a b p q + z₂ a b p q) m)))) =
          (∑ a : Q.E, ∑ b : Q.E,
            evalOpt (fun p : QPath Q (Q.tgt a) i =>
              evalOpt (fun q : QPath Q j (Q.src b) =>
                evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z₁ a b p q) m)))) +
          (∑ a : Q.E, ∑ b : Q.E,
            evalOpt (fun p : QPath Q (Q.tgt a) i =>
              evalOpt (fun q : QPath Q j (Q.src b) =>
                evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z₂ a b p q) m))))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← evalOpt_add]
        refine evalOpt_congr fun p => ?_
        rw [← evalOpt_add]
        refine evalOpt_congr fun q => ?_
        rw [← evalOpt_add]
        refine evalOpt_congr fun m => ?_
        rw [map_add]; rfl
      map_smul' := fun c z => by
        funext w
        change (∑ a : Q.E, ∑ b : Q.E,
          evalOpt (fun p : QPath Q (Q.tgt a) i =>
            evalOpt (fun q : QPath Q j (Q.src b) =>
              evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (c • z a b p q) m)))) =
          c * (∑ a : Q.E, ∑ b : Q.E,
            evalOpt (fun p : QPath Q (Q.tgt a) i =>
              evalOpt (fun q : QPath Q j (Q.src b) =>
                evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z a b p q) m))))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← evalOpt_smul]
        refine evalOpt_congr fun p => ?_
        rw [← evalOpt_smul]
        refine evalOpt_congr fun q => ?_
        rw [← evalOpt_smul]
        refine evalOpt_congr fun m => ?_
        rw [map_smul]; rfl }
  map_L c j z := by
    funext w
    change (∑ a : Q.E, ∑ b : Q.E,
        evalOpt (fun p : QPath Q (Q.tgt a) (Q.tgt c) =>
          evalOpt (fun q : QPath Q j (Q.src b) =>
            evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) =>
              η a b (fun r => match p.stripHead c with | some p' => z a b p' q r | none => 0) m)))) =
      match w.stripHead c with
      | some w' => ∑ a : Q.E, ∑ b : Q.E,
          evalOpt (fun p : QPath Q (Q.tgt a) (Q.src c) =>
            evalOpt (fun q : QPath Q j (Q.src b) =>
              evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z a b p q) m)))
      | none => 0
    cases hsh : w.stripHead c with
    | none =>
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hp : Nonempty (QPath Q (Q.tgt a) (Q.tgt c))
      · rcases hp with ⟨p⟩
        rw [evalOpt_eq hT p]
        by_cases hq : Nonempty (QPath Q j (Q.src b))
        · rcases hq with ⟨q⟩
          rw [evalOpt_eq hT q]
          by_cases hm : Nonempty (QPath Q (Q.src b) (Q.tgt a))
          · rcases hm with ⟨m⟩
            rw [evalOpt_eq hT m]
            cases hp' : p.stripHead c with
            | none =>
              have h0 : (fun (_ : QPath Q (Q.src a) (Q.tgt b)) => (0 : K)) = 0 := rfl
              rw [h0, map_zero, Pi.zero_apply]
            | some p' =>
              have hw : w = QPath.cons c rfl rfl (p'.comp (m.comp q)) :=
                (tree_path_subsingleton hT j (Q.tgt c)).elim _ _
              rw [hw] at hsh
              simp [QPath.stripHead] at hsh
          · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hm) _
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hq) _
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hp) _
    | some w' =>
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hp' : Nonempty (QPath Q (Q.tgt a) (Q.src c))
      · rcases hp' with ⟨p'⟩
        rw [evalOpt_eq hT (QPath.cons c rfl rfl p'), evalOpt_eq hT p']
        simp only [QPath.stripHead, ↓reduceDIte]
      · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hp')]
        by_cases hp : Nonempty (QPath Q (Q.tgt a) (Q.tgt c))
        · rcases hp with ⟨p⟩
          rw [evalOpt_eq hT p]
          cases hps : p.stripHead c with
          | none =>
            have h0 : (fun (_ : QPath Q (Q.src a) (Q.tgt b)) => (0 : K)) = 0 := rfl
            simp only [h0, map_zero, Pi.zero_apply, evalOpt_zero]
          | some p'' => exact (hp' ⟨p''⟩).elim
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hp) _
  map_R i d z := by
    funext w
    change (∑ a : Q.E, ∑ b : Q.E,
        evalOpt (fun p : QPath Q (Q.tgt a) i =>
          evalOpt (fun q : QPath Q (Q.src d) (Q.src b) =>
            evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) =>
              η a b (fun r => match q.stripTail d with | some q' => z a b p q' r | none => 0) m)))) =
      match w.stripTail d with
      | some w' => ∑ a : Q.E, ∑ b : Q.E,
          evalOpt (fun p : QPath Q (Q.tgt a) i =>
            evalOpt (fun q : QPath Q (Q.tgt d) (Q.src b) =>
              evalOpt (fun m : QPath Q (Q.src b) (Q.tgt a) => η a b (z a b p q) m)))
      | none => 0
    cases hst : w.stripTail d with
    | none =>
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hp : Nonempty (QPath Q (Q.tgt a) i)
      · rcases hp with ⟨p⟩
        rw [evalOpt_eq hT p]
        by_cases hq : Nonempty (QPath Q (Q.src d) (Q.src b))
        · rcases hq with ⟨q⟩
          rw [evalOpt_eq hT q]
          by_cases hm : Nonempty (QPath Q (Q.src b) (Q.tgt a))
          · rcases hm with ⟨m⟩
            rw [evalOpt_eq hT m]
            cases hq' : q.stripTail d with
            | none =>
              have h0 : (fun (_ : QPath Q (Q.src a) (Q.tgt b)) => (0 : K)) = 0 := rfl
              rw [h0, map_zero, Pi.zero_apply]
            | some q' =>
              have hw : w = (p.comp (m.comp q')).comp (QPath.arrow d) :=
                (tree_path_subsingleton hT (Q.src d) i).elim _ _
              rw [hw, qpath_comp_arrow_stripTail_eq d] at hst
              simp at hst
          · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hm) _
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hq) _
      · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hp) _
    | some w' =>
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      refine evalOpt_congr fun p => ?_
      by_cases hq' : Nonempty (QPath Q (Q.tgt d) (Q.src b))
      · rcases hq' with ⟨q'⟩
        rw [evalOpt_eq hT (q'.comp (QPath.arrow d)), evalOpt_eq hT q',
            qpath_comp_arrow_stripTail_eq d q']
      · rw [evalOpt_of_isEmpty (not_nonempty_iff.mp hq')]
        by_cases hq : Nonempty (QPath Q (Q.src d) (Q.src b))
        · rcases hq with ⟨q⟩
          rw [evalOpt_eq hT q]
          cases hqs : q.stripTail d with
          | none =>
            have h0 : (fun (_ : QPath Q (Q.src a) (Q.tgt b)) => (0 : K)) = 0 := rfl
            simp only [h0, map_zero, Pi.zero_apply, evalOpt_zero]
          | some q'' => exact (hq' ⟨q''⟩).elim
        · exact evalOpt_of_isEmpty (not_nonempty_iff.mp hq) _

private noncomputable def pushoutRel {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (η : Cochain2 K Q) (i j : Q.V) :
    Submodule K ((regBimodule K Q).obj i j × (resP1 K Q).obj i j) :=
  LinearMap.range (LinearMap.prod ((cochain2ToBimoduleHom hT η).f i j) (-((resD2 K Q).f i j)))

private noncomputable def pushoutBimodule {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (η : Cochain2 K Q) : Bimodule K Q where
  obj i j := ((regBimodule K Q).obj i j × (resP1 K Q).obj i j) ⧸ pushoutRel hT η i j
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  L a j :=
    Submodule.mapQ (pushoutRel hT η (Q.src a) j) (pushoutRel hT η (Q.tgt a) j)
      (LinearMap.prodMap ((regBimodule K Q).L a j) ((resP1 K Q).L a j)) (by
        rintro _ ⟨z, rfl⟩
        refine ⟨(resP2 K Q).L a j z, ?_⟩
        apply Prod.ext
        · exact (cochain2ToBimoduleHom hT η).map_L a j z
        · change -((resD2 K Q).f (Q.tgt a) j ((resP2 K Q).L a j z)) =
            (resP1 K Q).L a j (-((resD2 K Q).f (Q.src a) j z))
          rw [(resD2 K Q).map_L a j z, map_neg])
  R i b :=
    Submodule.mapQ (pushoutRel hT η i (Q.tgt b)) (pushoutRel hT η i (Q.src b))
      (LinearMap.prodMap ((regBimodule K Q).R i b) ((resP1 K Q).R i b)) (by
        rintro _ ⟨z, rfl⟩
        refine ⟨(resP2 K Q).R i b z, ?_⟩
        apply Prod.ext
        · exact (cochain2ToBimoduleHom hT η).map_R i b z
        · change -((resD2 K Q).f i (Q.src b) ((resP2 K Q).R i b z)) =
            (resP1 K Q).R i b (-((resD2 K Q).f i (Q.tgt b) z))
          rw [(resD2 K Q).map_R i b z, map_neg])
  comm a b m := by
    induction m using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [Submodule.mapQ_apply, LinearMap.prodMap_apply]
      exact congrArg Submodule.Quotient.mk
        (Prod.ext ((regBimodule K Q).comm a b x.1) ((resP1 K Q).comm a b x.2))

private noncomputable def pushoutExact4 {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (η : Cochain2 K Q) :
    BimoduleExact4 (regBimodule K Q) (dualBimodule K Q) where
  M0 := pushoutBimodule hT η
  M1 := resP0 K Q
  i :=
    { f := fun i j => (pushoutRel hT η i j).mkQ.comp (LinearMap.inl K _ _)
      map_L := fun a j m => by
        change Submodule.Quotient.mk (p := pushoutRel hT η (Q.tgt a) j) ((regBimodule K Q).L a j m, 0) =
          Submodule.Quotient.mk (p := pushoutRel hT η (Q.tgt a) j) ((regBimodule K Q).L a j m, (resP1 K Q).L a j 0)
        rw [map_zero]
      map_R := fun i b m => by
        change Submodule.Quotient.mk (p := pushoutRel hT η i (Q.src b)) ((regBimodule K Q).R i b m, 0) =
          Submodule.Quotient.mk (p := pushoutRel hT η i (Q.src b)) ((regBimodule K Q).R i b m, (resP1 K Q).R i b 0)
        rw [map_zero] }
  p :=
    { f := fun i j =>
        Submodule.liftQ (pushoutRel hT η i j)
          (((resD1 K Q).f i j).comp (LinearMap.snd K _ _)) (by
            rintro _ ⟨z, rfl⟩
            change (resD1 K Q).f i j (-((resD2 K Q).f i j z)) = 0
            rw [map_neg, resD1_d2 hT, neg_zero])
      map_L := fun a j m => by
        induction m using Submodule.Quotient.induction_on with
        | _ x =>
          change (resD1 K Q).f (Q.tgt a) j ((resP1 K Q).L a j x.2) =
            (resP0 K Q).L a j ((resD1 K Q).f (Q.src a) j x.2)
          exact (resD1 K Q).map_L a j x.2
      map_R := fun i b m => by
        induction m using Submodule.Quotient.induction_on with
        | _ x =>
          change (resD1 K Q).f i (Q.src b) ((resP1 K Q).R i b x.2) =
            (resP0 K Q).R i b ((resD1 K Q).f i (Q.tgt b) x.2)
          exact (resD1 K Q).map_R i b x.2 }
  q := resEps hT
  i_inj := fun i j a₁ a₂ h => by
    have hsub : (a₁ - a₂, (0 : (resP1 K Q).obj i j)) ∈ pushoutRel hT η i j := by
      have h0 : Submodule.Quotient.mk (p := pushoutRel hT η i j) (a₁ - a₂, 0) = 0 := by
        have : ((a₁ - a₂, (0 : (resP1 K Q).obj i j))) = (a₁, 0) - (a₂, 0) := by
          apply Prod.ext
          · rfl
          · exact (sub_self (0 : (resP1 K Q).obj i j)).symm
        rw [this, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact h
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    rcases hsub with ⟨z, hz⟩
    have hz2 : (resD2 K Q).f i j z = 0 := neg_eq_zero.mp (congrArg Prod.snd hz)
    have hz0 : z = 0 := resD2_inj hT i j (hz2.trans (map_zero _).symm)
    have ha : a₁ - a₂ = 0 := by
      have h1 := congrArg Prod.fst hz
      rw [hz0, map_zero] at h1
      exact h1.symm
    exact sub_eq_zero.mp ha
  exact_M0 := fun i j m => by
    induction m using Submodule.Quotient.induction_on with
    | _ x =>
      change (resD1 K Q).f i j x.2 = 0 ↔
        ∃ a : (regBimodule K Q).obj i j,
          Submodule.Quotient.mk (p := pushoutRel hT η i j) (a, 0) = Submodule.Quotient.mk x
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := resExact_P1 hT i j x.2 hx
        refine ⟨x.1 + (cochain2ToBimoduleHom hT η).f i j z, ?_⟩
        rw [Submodule.Quotient.eq]
        refine ⟨z, ?_⟩
        apply Prod.ext
        · funext w
          change (cochain2ToBimoduleHom hT η).f i j z w = x.1 w + (cochain2ToBimoduleHom hT η).f i j z w - x.1 w
          ring
        · change -((resD2 K Q).f i j z) = 0 - x.2
          rw [hz, zero_sub]
      · rintro ⟨a, ha⟩
        have hmem : (a, (0 : (resP1 K Q).obj i j)) - x ∈ pushoutRel hT η i j :=
          (Submodule.Quotient.eq _).mp ha
        rcases hmem with ⟨z, hz⟩
        have hz2 : (resD2 K Q).f i j z = x.2 := by
          have h2 := congrArg Prod.snd hz
          change -((resD2 K Q).f i j z) = 0 - x.2 at h2
          rw [zero_sub] at h2
          exact neg_inj.mp h2
        rw [← hz2]
        exact resD1_d2 hT i j z
  exact_M1 := fun i j y => by
    constructor
    · intro hy
      obtain ⟨xy, hxy⟩ := resExact_P0 hT i j y hy
      exact ⟨Submodule.Quotient.mk (0, xy), hxy⟩
    · rintro ⟨m, rfl⟩
      induction m using Submodule.Quotient.induction_on with
      | _ x => exact resEps_d1 hT i j x.2
  q_surj := resEps_surj hT

private def delta1L {K : Type} [CommRing K] {Q : FinQuiver}
    (a : Q.E) (j : Q.V) (φ : QPath Q (Q.src a) j → K) : (resP1L K Q).obj (Q.tgt a) j :=
  fun a' v _ _ r =>
    if ha : a' = a then if hv : v = j then φ (hv ▸ (ha ▸ r)) else 0 else 0

private def delta1R {K : Type} [CommRing K] {Q : FinQuiver}
    (i : Q.V) (b : Q.E) (φ : QPath Q i (Q.tgt b) → K) : (resP1R K Q).obj i (Q.src b) :=
  fun u b' _ _ r =>
    if hu : u = i then if hb : b' = b then φ (hb ▸ (hu ▸ r)) else 0 else 0

private def delta2 {K : Type} [CommRing K] {Q : FinQuiver}
    (a b : Q.E) (φ : QPath Q (Q.src a) (Q.tgt b) → K) : (resP2 K Q).obj (Q.tgt a) (Q.src b) :=
  fun a' b' _ _ r =>
    if ha : a' = a then if hb : b' = b then φ (hb ▸ (ha ▸ r)) else 0 else 0

private theorem pushoutExact4_retraction_mem_range {K : Type} [CommRing K] {Q : FinQuiver}
    (hT : IsTreeQuiver Q) (η : Cochain2 K Q)
    (hret : (pushoutExact4 hT η).HasLeftRetraction) :
    η ∈ LinearMap.range (diff1 K Q) := by
  rcases hret with ⟨r, hr⟩
  let h : BimoduleHom (resP1 K Q) (regBimodule K Q) :=
    { f := fun i j => (r.f i j).comp ((pushoutRel hT η i j).mkQ.comp (LinearMap.inr K _ _))
      map_L := fun a j x => by
        change r.f (Q.tgt a) j (Submodule.Quotient.mk (p := pushoutRel hT η (Q.tgt a) j) (0, (resP1 K Q).L a j x)) =
          (regBimodule K Q).L a j (r.f (Q.src a) j (Submodule.Quotient.mk (p := pushoutRel hT η (Q.src a) j) (0, x)))
        have hL := r.map_L a j (Submodule.Quotient.mk (p := pushoutRel hT η (Q.src a) j) (0, x))
        change r.f (Q.tgt a) j (Submodule.Quotient.mk (p := pushoutRel hT η (Q.tgt a) j)
            ((regBimodule K Q).L a j 0, (resP1 K Q).L a j x)) = _ at hL
        rw [map_zero] at hL
        exact hL
      map_R := fun i b x => by
        change r.f i (Q.src b) (Submodule.Quotient.mk (p := pushoutRel hT η i (Q.src b)) (0, (resP1 K Q).R i b x)) =
          (regBimodule K Q).R i b (r.f i (Q.tgt b) (Submodule.Quotient.mk (p := pushoutRel hT η i (Q.tgt b)) (0, x)))
        have hR := r.map_R i b (Submodule.Quotient.mk (p := pushoutRel hT η i (Q.tgt b)) (0, x))
        change r.f i (Q.src b) (Submodule.Quotient.mk (p := pushoutRel hT η i (Q.src b))
            ((regBimodule K Q).R i b 0, (resP1 K Q).R i b x)) = _ at hR
        rw [map_zero] at hR
        exact hR }
  have hcomp : ∀ i j (z : (resP2 K Q).obj i j),
      h.f i j ((resD2 K Q).f i j z) = (cochain2ToBimoduleHom hT η).f i j z := by
    intro i j z
    have hq0 : Submodule.Quotient.mk (p := pushoutRel hT η i j)
        ((cochain2ToBimoduleHom hT η).f i j z, -((resD2 K Q).f i j z)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have hsplit : (((cochain2ToBimoduleHom hT η).f i j z, -((resD2 K Q).f i j z)) :
        (regBimodule K Q).obj i j × (resP1 K Q).obj i j) =
        ((cochain2ToBimoduleHom hT η).f i j z, 0) - (0, (resD2 K Q).f i j z) := by
      apply Prod.ext <;> simp
    rw [hsplit, Submodule.Quotient.mk_sub] at hq0
    let x1 : (pushoutExact4 hT η).M0.obj i j :=
      Submodule.Quotient.mk (p := pushoutRel hT η i j) ((cochain2ToBimoduleHom hT η).f i j z, 0)
    let x2 : (pushoutExact4 hT η).M0.obj i j :=
      Submodule.Quotient.mk (p := pushoutRel hT η i j) (0, (resD2 K Q).f i j z)
    have hq0' : x1 - x2 = 0 := hq0
    have hr0 : r.f i j x1 - r.f i j x2 = 0 := by
      rw [← map_sub, hq0', map_zero]
    have hri : r.f i j x1 = (cochain2ToBimoduleHom hT η).f i j z := hr i j _
    exact (sub_eq_zero.mp hr0).symm.trans hri
  let g1 : ∀ (a : Q.E) (j : Q.V), (QPath Q (Q.src a) j → K) →ₗ[K] (QPath Q j (Q.tgt a) → K) :=
    fun a j =>
      { toFun := fun φ => h.f (Q.tgt a) j (delta1L a j φ, 0)
        map_add' := fun φ₁ φ₂ => by
          let u1 : (resP1 K Q).obj (Q.tgt a) j := (delta1L a j φ₁, 0)
          let u2 : (resP1 K Q).obj (Q.tgt a) j := (delta1L a j φ₂, 0)
          let u12 : (resP1 K Q).obj (Q.tgt a) j := (delta1L a j (φ₁ + φ₂), 0)
          have hd : u12 = u1 + u2 := by
            apply Prod.ext
            · funext a' v p q r
              change delta1L a j (φ₁ + φ₂) a' v p q r = delta1L a j φ₁ a' v p q r + delta1L a j φ₂ a' v p q r
              unfold delta1L; split_ifs <;> simp [Pi.add_apply]
            · exact (add_zero (0 : (resP1R K Q).obj (Q.tgt a) j)).symm
          change h.f (Q.tgt a) j u12 = h.f (Q.tgt a) j u1 + h.f (Q.tgt a) j u2
          rw [hd, map_add]
        map_smul' := fun c φ => by
          let u : (resP1 K Q).obj (Q.tgt a) j := (delta1L a j φ, 0)
          let cu : (resP1 K Q).obj (Q.tgt a) j := (delta1L a j (c • φ), 0)
          have hd : cu = c • u := by
            apply Prod.ext
            · funext a' v p q r
              change delta1L a j (c • φ) a' v p q r = c * delta1L a j φ a' v p q r
              unfold delta1L; split_ifs <;> simp [Pi.smul_apply]
            · exact (smul_zero c : c • (0 : (resP1R K Q).obj (Q.tgt a) j) = 0).symm
          change h.f (Q.tgt a) j cu = c • h.f (Q.tgt a) j u
          rw [hd, map_smul] }
  let g2 : ∀ (i : Q.V) (b : Q.E), (QPath Q i (Q.tgt b) → K) →ₗ[K] (QPath Q (Q.src b) i → K) :=
    fun i b =>
      { toFun := fun φ => h.f i (Q.src b) (0, delta1R i b φ)
        map_add' := fun φ₁ φ₂ => by
          let u1 : (resP1 K Q).obj i (Q.src b) := (0, delta1R i b φ₁)
          let u2 : (resP1 K Q).obj i (Q.src b) := (0, delta1R i b φ₂)
          let u12 : (resP1 K Q).obj i (Q.src b) := (0, delta1R i b (φ₁ + φ₂))
          have hd : u12 = u1 + u2 := by
            apply Prod.ext
            · exact (add_zero (0 : (resP1L K Q).obj i (Q.src b))).symm
            · funext u b' p q r
              change delta1R i b (φ₁ + φ₂) u b' p q r = delta1R i b φ₁ u b' p q r + delta1R i b φ₂ u b' p q r
              unfold delta1R; split_ifs <;> simp [Pi.add_apply]
          change h.f i (Q.src b) u12 = h.f i (Q.src b) u1 + h.f i (Q.src b) u2
          rw [hd, map_add]
        map_smul' := fun c φ => by
          let u : (resP1 K Q).obj i (Q.src b) := (0, delta1R i b φ)
          let cu : (resP1 K Q).obj i (Q.src b) := (0, delta1R i b (c • φ))
          have hd : cu = c • u := by
            apply Prod.ext
            · exact (smul_zero c : c • (0 : (resP1L K Q).obj i (Q.src b)) = 0).symm
            · funext u b' p q r
              change delta1R i b (c • φ) u b' p q r = c * delta1R i b φ u b' p q r
              unfold delta1R; split_ifs <;> simp [Pi.smul_apply]
          change h.f i (Q.src b) cu = c • h.f i (Q.src b) u
          rw [hd, map_smul] }
  refine ⟨(g1, g2), ?_⟩
  funext a b
  ext φ w
  have heq := congrFun (hcomp (Q.tgt a) (Q.src b) (delta2 a b φ)) w
  have hrhs : (cochain2ToBimoduleHom hT η).f (Q.tgt a) (Q.src b) (delta2 a b φ) w = η a b φ w := by
    change (∑ a' : Q.E, ∑ b' : Q.E,
        evalOpt (fun p : QPath Q (Q.tgt a') (Q.tgt a) =>
          evalOpt (fun q : QPath Q (Q.src b) (Q.src b') =>
            evalOpt (fun m : QPath Q (Q.src b') (Q.tgt a') => η a' b' (delta2 a b φ a' b' p q) m)))) = η a b φ w
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [evalOpt_eq hT (QPath.nil (Q.tgt a)), evalOpt_eq hT (QPath.nil (Q.src b)), evalOpt_eq hT w]
        have hfun : delta2 a b φ a b (QPath.nil (Q.tgt a)) (QPath.nil (Q.src b)) = φ := by
          funext r; simp [delta2]
        rw [hfun]
      · intro b' _ hb'
        have h0 : ∀ p q, delta2 a b φ a b' p q = 0 := fun p q => by
          funext r; simp [delta2, hb']
        simp only [h0, map_zero, Pi.zero_apply, evalOpt_zero]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      have h0 : ∀ p q, delta2 a b φ a' b' p q = 0 := fun p q => by
        funext r; simp [delta2, ha']
      simp only [h0, map_zero, Pi.zero_apply, evalOpt_zero]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  let t1 : (resP1 K Q).obj (Q.tgt a) (Q.src b) := (delta1L a (Q.src b) (dualR K Q (Q.src a) b φ), 0)
  let t2 : (resP1 K Q).obj (Q.tgt a) (Q.tgt b) := (delta1L a (Q.tgt b) φ, 0)
  let t3 : (resP1 K Q).obj (Q.src a) (Q.src b) := (0, delta1R (Q.src a) b φ)
  let t4 : (resP1 K Q).obj (Q.tgt a) (Q.src b) := (0, delta1R (Q.tgt a) b (dualL K Q a (Q.tgt b) φ))
  have hd2_eq : (resD2 K Q).f (Q.tgt a) (Q.src b) (delta2 a b φ) =
      (t1 - (resP1 K Q).R (Q.tgt a) b t2) - ((resP1 K Q).L a (Q.src b) t3 - t4) := by
    apply Prod.ext
    · funext a' v p q r
      change resDR (Q.src a') (Q.src b) (fun b' q₁ r₁ => delta2 a b φ a' b' p q₁ r₁) v q r =
        (delta1L a (Q.src b) (dualR K Q (Q.src a) b φ) a' v p q r -
          match q.stripTail b with | some q' => delta1L a (Q.tgt b) φ a' v p q' r | none => 0) -
        ((match p.stripHead a with | some _ => (0 : K) | none => 0) - 0)
      have h0 : (match p.stripHead a with | some _ => (0 : K) | none => 0) = 0 := by
        cases p.stripHead a <;> rfl
      rw [h0, sub_zero, sub_zero]
      unfold resDR
      dsimp only
      congr 1
      · rw [Finset.sum_eq_single b]
        · by_cases hb : Q.src b = v
          · by_cases ha : a' = a
            · subst hb; subst ha; simp [delta2, delta1L, dualR]
            · simp [delta2, delta1L, hb, ha]
          · simp [delta1L, hb, Ne.symm hb]
        · intro b' _ hb'
          split_ifs with hb
          · simp [delta2, hb']
          · rfl
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · rw [Finset.sum_eq_single b]
        · by_cases hbv : Q.tgt b = v
          · subst hbv
            rw [dif_pos rfl]
            have hq : q = QPath.arrow b := (tree_path_subsingleton hT (Q.src b) (Q.tgt b)).elim _ _
            rw [hq]
            simp only [QPath.arrow, QPath.stripHead, QPath.stripTail, ↓reduceDIte]
            by_cases ha : a' = a
            · subst ha; simp [delta2, delta1L]
            · simp [delta2, delta1L, ha]
          · rw [dif_neg hbv]
            symm
            cases hqt : q.stripTail b with
            | none => rfl
            | some q' => simp [delta1L, Ne.symm hbv]
        · intro b' _ hb'
          split_ifs with hb
          · cases q.stripHead b' <;> simp [delta2, hb']
          · rfl
        · intro hb; exact (hb (Finset.mem_univ b)).elim
    · funext u b' p q r
      change -(resDL (Q.tgt a) (Q.tgt b') (fun a' p₁ r₁ => delta2 a b φ a' b' p₁ q r₁) u p r) =
        (0 - (match q.stripTail b with | some _ => (0 : K) | none => 0)) -
        ((match p.stripHead a with | some p' => delta1R (Q.src a) b φ u b' p' q r | none => 0) -
          delta1R (Q.tgt a) b (dualL K Q a (Q.tgt b) φ) u b' p q r)
      have h0 : (match q.stripTail b with | some _ => (0 : K) | none => 0) = 0 := by
        cases q.stripTail b <;> rfl
      rw [h0, sub_zero, zero_sub, neg_sub]
      unfold resDL
      dsimp only
      rw [neg_sub]
      congr 1
      · rw [Finset.sum_eq_single a]
        · by_cases ha : Q.tgt a = u
          · by_cases hb : b' = b
            · subst ha; subst hb; simp [delta2, delta1R, dualL]
            · simp [delta2, delta1R, ha, hb]
          · simp [delta1R, ha, Ne.symm ha]
        · intro a' _ ha'
          split_ifs with ha
          · simp [delta2, ha']
          · rfl
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · rw [Finset.sum_eq_single a]
        · by_cases hau : Q.src a = u
          · subst hau
            rw [dif_pos rfl]
            have hp : p = QPath.arrow a := (tree_path_subsingleton hT (Q.src a) (Q.tgt a)).elim _ _
            rw [hp]
            simp only [QPath.arrow, QPath.stripTail, QPath.stripHead, ↓reduceDIte]
            by_cases hb : b' = b
            · subst hb; simp [delta2, delta1R]
            · simp [delta2, delta1R, hb]
          · rw [dif_neg hau]
            symm
            cases hph : p.stripHead a with
            | none => rfl
            | some p' => simp [delta1R, Ne.symm hau]
        · intro a' _ ha'
          split_ifs with ha
          · cases p.stripTail a' <;> simp [delta2, ha']
          · rfl
        · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hd2_eq, map_sub, map_sub, map_sub, h.map_R, h.map_L] at heq
  rw [hrhs] at heq
  exact heq

/-! #### Part 5: Unique Trivalent Vertex Trees (`Dₙ`, `E₆`, `E₇`, `E₈`) -/

private theorem part5_trivalent (K : Type) [CommRing K] (Q : FinQuiver)
    (hT : IsTreeQuiver Q)
    (htri : ∃ v₀ : Q.V, vertexDeg Q v₀ = 3 ∧ ∀ v : Q.V, v ≠ v₀ → vertexDeg Q v ≤ 2) :
    Subsingleton (Ext0 K Q) ∧
    Subsingleton (Ext1 K Q) ∧
    Nonempty (Ext2 K Q ≃ₗ[K] K) ∧
    ∃ E : BimoduleExact4 (regBimodule K Q) (dualBimodule K Q),
      Nontrivial K → ¬ E.HasLeftRetraction := by
  rcases htri with ⟨v₀, hv₀, hother⟩
  have ⟨hExt0, hExt1⟩ := part4_branching K Q hT ⟨v₀, by omega⟩
  have hcard : (Finset.univ.filter (fun e : Q.E => Q.src e = v₀ ∨ Q.tgt e = v₀)).card = 3 := by
    rw [← tree_vertexDeg_eq hT v₀]; exact hv₀
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp hcard
  have hinc : ∀ e : Q.E, (Q.src e = v₀ ∨ Q.tgt e = v₀) ↔ (e = e₁ ∨ e = e₂ ∨ e = e₃) := by
    intro e
    have hmem : e ∈ Finset.univ.filter (fun e : Q.E => Q.src e = v₀ ∨ Q.tgt e = v₀) ↔
        e ∈ ({e₁, e₂, e₃} : Finset Q.E) := by rw [hS]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using hmem
  have he1 : Q.src e₁ = v₀ ∨ Q.tgt e₁ = v₀ := (hinc e₁).mpr (Or.inl rfl)
  have he2 : Q.src e₂ = v₀ ∨ Q.tgt e₂ = v₀ := (hinc e₂).mpr (Or.inr (Or.inl rfl))
  have he3 : Q.src e₃ = v₀ ∨ Q.tgt e₃ = v₀ := (hinc e₃).mpr (Or.inr (Or.inr rfl))
  have hsigned_add : ∀ (η₁ η₂ : Cochain2 K Q) (a b : Q.E),
      signedOffVal (η₁ + η₂) a b = signedOffVal η₁ a b + signedOffVal η₂ a b := by
    intro η₁ η₂ a b; unfold signedOffVal; split_ifs <;> simp [add_comm]
  have hsigned_smul : ∀ (c : K) (η : Cochain2 K Q) (a b : Q.E),
      signedOffVal (c • η) a b = c * signedOffVal η a b := by
    intro c η a b; unfold signedOffVal; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, mul_neg]
  let Ψ : Cochain2 K Q →ₗ[K] K :=
    { toFun := fun η =>
        signedOffVal η e₁ e₂ - signedOffVal η e₁ e₃ + signedOffVal η e₂ e₃ -
        signedOffVal η e₂ e₁ + signedOffVal η e₃ e₁ - signedOffVal η e₃ e₂
      map_add' := fun η₁ η₂ => by simp only [hsigned_add]; ring
      map_smul' := fun c η => by simp only [hsigned_smul, smul_eq_mul, RingHom.id_apply]; ring }
  have hker_le : LinearMap.range (diff1 K Q) ≤ LinearMap.ker Ψ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    change signedOffVal (diff1 K Q g) e₁ e₂ - signedOffVal (diff1 K Q g) e₁ e₃ +
      signedOffVal (diff1 K Q g) e₂ e₃ - signedOffVal (diff1 K Q g) e₂ e₁ +
      signedOffVal (diff1 K Q g) e₃ e₁ - signedOffVal (diff1 K Q g) e₃ e₂ = 0
    rw [tree_diff1_signedOff hT g h12 he1 he2,
        tree_diff1_signedOff hT g h13 he1 he3,
        tree_diff1_signedOff hT g h23 he2 he3,
        tree_diff1_signedOff hT g h12.symm he2 he1,
        tree_diff1_signedOff hT g h13.symm he3 he1,
        tree_diff1_signedOff hT g h23.symm he3 he2]
    ring
  let sgn12 : K := if Q.src e₁ = Q.src e₂ ∨ Q.tgt e₁ = Q.tgt e₂ then 1 else -1
  let η₀ : Cochain2 K Q := fun a b =>
    if h : a = e₁ ∧ b = e₂ then
      { toFun := fun φ _ => sgn12 * evalOpt (fun q : QPath Q (Q.src a) (Q.tgt b) => φ q)
        map_add' := fun _ _ => by funext _; simp [evalOpt_add, mul_add]
        map_smul' := fun _ _ => by funext _; simp [evalOpt_smul, mul_left_comm] }
    else 0
  have hne12 : Nonempty (QPath Q (Q.src e₁) (Q.tgt e₂)) := by
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact ⟨(h1.trans h2.symm).symm ▸ QPath.arrow e₂⟩
    · exact ⟨(h1.trans h2.symm).symm ▸ QPath.nil (Q.tgt e₂)⟩
    · exact ⟨(QPath.arrow e₂).comp ((h1.trans h2.symm) ▸ QPath.arrow e₁)⟩
    · exact ⟨(h1.trans h2.symm) ▸ QPath.arrow e₁⟩
  have hη₀_val : ∀ a b, signedOffVal η₀ a b = if a = e₁ ∧ b = e₂ then 1 else 0 := by
    intro a b
    by_cases hab : a = e₁ ∧ b = e₂
    · rcases hab with ⟨ha1, hb2⟩
      rw [ha1, hb2, if_pos ⟨rfl, rfl⟩]
      rcases hne12 with ⟨q₀⟩
      have hev : ∀ p : QPath Q (Q.src e₂) (Q.tgt e₁), η₀ e₁ e₂ (fun _ => 1) p = sgn12 := by
        intro p
        simp only [η₀, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
        rw [evalOpt_eq hT q₀, mul_one]
      unfold signedOffVal
      by_cases hss : Q.src e₁ = Q.src e₂
      · rw [dif_pos hss, hev]; simp [sgn12, hss]
      · rw [dif_neg hss]
        by_cases htt : Q.tgt e₁ = Q.tgt e₂
        · rw [dif_pos htt, hev]; simp [sgn12, htt]
        · rw [dif_neg htt]
          by_cases hst : Q.src e₁ = Q.tgt e₂
          · rw [dif_pos hst, hev]; simp [sgn12, hss, htt]
          · rw [dif_neg hst]
            have hts : Q.tgt e₁ = Q.src e₂ := by
              rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
              · exact (hss (h1.trans h2.symm)).elim
              · exact (hst (h1.trans h2.symm)).elim
              · exact h1.trans h2.symm
              · exact (htt (h1.trans h2.symm)).elim
            rw [dif_pos hts, hev]; simp [sgn12, hss, htt]
    · rw [if_neg hab]
      unfold signedOffVal
      split_ifs <;> simp [η₀, hab]
  have hΨ_η₀ : Ψ η₀ = 1 := by
    change signedOffVal η₀ e₁ e₂ - signedOffVal η₀ e₁ e₃ + signedOffVal η₀ e₂ e₃ -
      signedOffVal η₀ e₂ e₁ + signedOffVal η₀ e₃ e₁ - signedOffVal η₀ e₃ e₂ = 1
    simp only [hη₀_val, h12, h12.symm, h13.symm, h23.symm, and_self, and_false,
      false_and, ↓reduceIte]
    ring
  let toFun2 : Ext2 K Q →ₗ[K] K := Submodule.liftQ _ Ψ hker_le
  have hbij : Function.Bijective toFun2 := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ η =>
        rw [Submodule.Quotient.mk_eq_zero]
        have hΨ0 : Ψ η = 0 := hq
        let Lr : Q.E → K := fun e =>
          if e = e₁ then signedOffVal η e₃ e₁ - signedOffVal η e₃ e₂ + signedOffVal η e₁ e₂
          else if e = e₂ then signedOffVal η e₂ e₁
          else if e = e₃ then signedOffVal η e₃ e₁
          else 0
        let Rr : Q.E → K := fun e =>
          if e = e₁ then 0
          else if e = e₂ then signedOffVal η e₃ e₁ - signedOffVal η e₃ e₂
          else if e = e₃ then signedOffVal η e₂ e₁ - signedOffVal η e₂ e₃
          else 0
        apply tree_solve_diff1 hT v₀ hother η Lr Rr
        intro a b hab ha hb
        rcases (hinc a).mp ha with ha1 | ha2 | ha3 <;>
        rcases (hinc b).mp hb with hb1 | hb2 | hb3
        · exact (hab (ha1.trans hb1.symm)).elim
        · rw [ha1, hb2]; simp only [Lr, Rr, ↓reduceIte, h12.symm]; ring
        · rw [ha1, hb3]; simp only [Lr, Rr, ↓reduceIte, h13.symm, h23.symm]
          have h' : signedOffVal η e₁ e₃ =
              signedOffVal η e₁ e₂ + signedOffVal η e₂ e₃ - signedOffVal η e₂ e₁ +
              signedOffVal η e₃ e₁ - signedOffVal η e₃ e₂ := by
            have := congrArg (fun t => signedOffVal η e₁ e₃ + t) hΨ0
            change signedOffVal η e₁ e₃ + (signedOffVal η e₁ e₂ - signedOffVal η e₁ e₃ +
              signedOffVal η e₂ e₃ - signedOffVal η e₂ e₁ + signedOffVal η e₃ e₁ -
              signedOffVal η e₃ e₂) = signedOffVal η e₁ e₃ + 0 at this
            rw [add_zero] at this
            rw [← this]; ring
          rw [h']; ring
        · rw [ha2, hb1]; simp only [Lr, Rr, ↓reduceIte, h12.symm]; ring
        · exact (hab (ha2.trans hb2.symm)).elim
        · rw [ha2, hb3]; simp only [Lr, Rr, ↓reduceIte, h12.symm, h13.symm, h23.symm]; ring
        · rw [ha3, hb1]; simp only [Lr, Rr, ↓reduceIte, h13.symm, h23.symm]; ring
        · rw [ha3, hb2]; simp only [Lr, Rr, ↓reduceIte, h12.symm, h13.symm, h23.symm]; ring
        · exact (hab (ha3.trans hb3.symm)).elim
    · intro c
      refine ⟨c • Submodule.Quotient.mk η₀, ?_⟩
      rw [map_smul, smul_eq_mul]
      change c * Ψ η₀ = c
      rw [hΨ_η₀, mul_one]
  refine ⟨hExt0, hExt1, ⟨LinearEquiv.ofBijective toFun2 hbij⟩, pushoutExact4 hT η₀, ?_⟩
  intro hnt hret
  have hmem := pushoutExact4_retraction_mem_range hT η₀ hret
  have h0 : Ψ η₀ = 0 := LinearMap.mem_ker.mp (hker_le hmem)
  rw [hΨ_η₀] at h0
  exact zero_ne_one h0.symm

end OMA.P_mo_285479

theorem OMA.solution : type_of% @OMA.S_mo_285479.main :=
  ⟨OMA.P_mo_285479.part1_splits_iff_zero,
   OMA.P_mo_285479.part2_A1,
   OMA.P_mo_285479.part3_An,
   OMA.P_mo_285479.part4_branching,
   OMA.P_mo_285479.part5_trivalent,
   OMA.P_mo_285479.part6_kronecker⟩
