import OMAStatements.S_mo_323325
import Mathlib.Logic.Basic

/-!
# Proof of Ultrapower Rigidity via Katětov's Three-Set Lemma (mo-323325)

Proves all four parts of `OMA.S_mo_323325.main`:
1. Katětov's Three-Set Lemma for arbitrary `g : I → I` via connected components of the
   functional graph, distance to the chosen representative's forward orbit, and parity coloring.
2. Rudin–Keisler ultrafilter rigidity (`g_*(U) = U → {i | g i = i} ∈ U`).
3. Rigidity of `V^I / U` under any self-embedding `(k, kI)` preserving all lifted unary
   predicates `P : I → Prop` and lifted unary functions `f : I → V`.
4. Single-sorted rigidity of `X^I / U` for the full structure `X` on `I`.
-/

open OMA.S_mo_323325

private def iter {I : Type} (g : I → I) : Nat → I → I
  | 0, x => x
  | n + 1, x => g (iter g n x)

private lemma iter_add {I : Type} (g : I → I) (m n : Nat) (x : I) :
    iter g (m + n) x = iter g m (iter g n x) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg g ih

private lemma iter_succ_right {I : Type} (g : I → I) (m : Nat) (x : I) :
    iter g (m + 1) x = iter g m (g x) :=
  iter_add g m 1 x

private lemma nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Classical.em (∃ k < n, P k) with ⟨k, hk, hPk⟩ | hno
    · exact ih k hk hPk
    · exact ⟨n, hn, fun k hk hPk => hno ⟨k, hk, hPk⟩⟩

private def sameComp {I : Type} (g : I → I) (x y : I) : Prop :=
  ∃ m n : Nat, iter g m x = iter g n y

private def compSetoid {I : Type} (g : I → I) : Setoid I where
  r := sameComp g
  iseqv :=
    { refl := fun _ => ⟨0, 0, rfl⟩
      symm := fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩
      trans := fun {x y z} ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ =>
        ⟨m₂ + m₁, n₁ + n₂, by
          calc
            iter g (m₂ + m₁) x = iter g m₂ (iter g m₁ x) := iter_add g m₂ m₁ x
            _ = iter g m₂ (iter g n₁ y) := congrArg (iter g m₂) h₁
            _ = iter g (m₂ + n₁) y := (iter_add g m₂ n₁ y).symm
            _ = iter g (n₁ + m₂) y := by rw [Nat.add_comm]
            _ = iter g n₁ (iter g m₂ y) := iter_add g n₁ m₂ y
            _ = iter g n₁ (iter g n₂ z) := congrArg (iter g n₁) h₂
            _ = iter g (n₁ + n₂) z := (iter_add g n₁ n₂ z).symm⟩ }

private noncomputable def compRepOf {I : Type} (g : I → I)
    (q : Quotient (compSetoid g)) : I :=
  Classical.choose (Quotient.exists_rep q)

private noncomputable def compRep {I : Type} (g : I → I) (x : I) : I :=
  compRepOf g (Quotient.mk (compSetoid g) x)

private lemma compRep_equiv {I : Type} (g : I → I) (x : I) :
    sameComp g x (compRep g x) :=
  (compSetoid g).iseqv.symm
    (Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (compSetoid g) x))))

private lemma compRep_step {I : Type} (g : I → I) (x : I) :
    compRep g (g x) = compRep g x :=
  congrArg (compRepOf g) (Quotient.sound ⟨0, 1, rfl⟩)

private lemma compRep_iter {I : Type} (g : I → I) (m : Nat) (x : I) :
    compRep g (iter g m x) = compRep g x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (compRep_step g (iter g m x)).trans ih

private noncomputable def orbitDist {I : Type} (g : I → I) (x : I) : Nat :=
  Classical.choose (nat_exists_min (fun m => ∃ n, iter g m x = iter g n (compRep g x))
    (compRep_equiv g x))

private lemma orbitDist_spec {I : Type} (g : I → I) (x : I) :
    ∃ n, iter g (orbitDist g x) x = iter g n (compRep g x) :=
  (Classical.choose_spec
    (nat_exists_min (fun m => ∃ n, iter g m x = iter g n (compRep g x)) (compRep_equiv g x))).1

private lemma orbitDist_min {I : Type} (g : I → I) (x : I) :
    ∀ k < orbitDist g x, ¬ ∃ n, iter g k x = iter g n (compRep g x) :=
  (Classical.choose_spec
    (nat_exists_min (fun m => ∃ n, iter g m x = iter g n (compRep g x)) (compRep_equiv g x))).2

private lemma orbitDist_le {I : Type} (g : I → I) (x : I) {m : Nat}
    (hm : ∃ n, iter g m x = iter g n (compRep g x)) : orbitDist g x ≤ m :=
  Nat.le_of_not_lt fun hlt => orbitDist_min g x m hlt hm

private lemma orbitDist_zero_step {I : Type} (g : I → I) {x : I}
    (hx : orbitDist g x = 0) : orbitDist g (g x) = 0 := by
  obtain ⟨n, hn⟩ := orbitDist_spec g x
  rw [hx] at hn
  have h0 : ∃ n', iter g 0 (g x) = iter g n' (compRep g (g x)) :=
    ⟨n + 1, by rw [compRep_step]; exact congrArg g hn⟩
  exact Nat.eq_zero_of_le_zero (orbitDist_le g (g x) h0)

private lemma orbitDist_succ_step {I : Type} (g : I → I) {x : I} {m : Nat}
    (hx : orbitDist g x = m + 1) : orbitDist g (g x) = m := by
  obtain ⟨n, hn⟩ := orbitDist_spec g x
  rw [hx, iter_succ_right] at hn
  have hle : orbitDist g (g x) ≤ m :=
    orbitDist_le g (g x) ⟨n, by rw [compRep_step]; exact hn⟩
  have hge : m ≤ orbitDist g (g x) := by
    refine Nat.le_of_not_lt fun hlt' => ?_
    obtain ⟨n', hn'⟩ := orbitDist_spec g (g x)
    rw [compRep_step] at hn'
    have hlt1 : orbitDist g (g x) + 1 < orbitDist g x := by
      rw [hx]
      exact Nat.succ_lt_succ hlt'
    exact orbitDist_min g x (orbitDist g (g x) + 1) hlt1
      ⟨n', by rw [iter_succ_right]; exact hn'⟩
  exact Nat.le_antisymm hle hge

private noncomputable def orbitHit {I : Type} (g : I → I) (x : I) : I :=
  iter g (orbitDist g x) x

private lemma orbitDist_hit_zero {I : Type} (g : I → I) (x : I) :
    orbitDist g (orbitHit g x) = 0 := by
  obtain ⟨n, hn⟩ := orbitDist_spec g x
  have h0 : ∃ n', iter g 0 (orbitHit g x) = iter g n' (compRep g (orbitHit g x)) :=
    ⟨n, by dsimp [orbitHit]; rw [compRep_iter]; exact hn⟩
  exact Nat.eq_zero_of_le_zero (orbitDist_le g (orbitHit g x) h0)

private lemma orbitHit_succ_step {I : Type} (g : I → I) {x : I} {m : Nat}
    (hx : orbitDist g x = m + 1) : orbitHit g (g x) = orbitHit g x := by
  dsimp [orbitHit]
  rw [orbitDist_succ_step g hx, hx, iter_succ_right]

private noncomputable def orbitIdx {I : Type} (g : I → I) (x : I)
    (hx : orbitDist g x = 0) : Nat :=
  Classical.choose (nat_exists_min (fun n => x = iter g n (compRep g x))
    (by
      obtain ⟨n, hn⟩ := orbitDist_spec g x
      rw [hx] at hn
      exact ⟨n, hn⟩))

private lemma orbitIdx_spec {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0) :
    x = iter g (orbitIdx g x hx) (compRep g x) :=
  (Classical.choose_spec
    (nat_exists_min (fun n => x = iter g n (compRep g x))
      (by
        obtain ⟨n, hn⟩ := orbitDist_spec g x
        rw [hx] at hn
        exact ⟨n, hn⟩))).1

private lemma orbitIdx_min {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0) :
    ∀ k < orbitIdx g x hx, x ≠ iter g k (compRep g x) :=
  (Classical.choose_spec
    (nat_exists_min (fun n => x = iter g n (compRep g x))
      (by
        obtain ⟨n, hn⟩ := orbitDist_spec g x
        rw [hx] at hn
        exact ⟨n, hn⟩))).2

private lemma orbitIdx_le {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0) {n : Nat}
    (hn : x = iter g n (compRep g x)) : orbitIdx g x hx ≤ n :=
  Nat.le_of_not_lt fun hlt => orbitIdx_min g x hx n hlt hn

private lemma orbitIdx_step_le {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0) :
    orbitIdx g (g x) (orbitDist_zero_step g hx) ≤ orbitIdx g x hx + 1 := by
  apply orbitIdx_le
  rw [compRep_step]
  exact congrArg g (orbitIdx_spec g x hx)

private lemma orbitIdx_closing_next {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0)
    (hne : g x ≠ x) (hle : orbitIdx g (g x) (orbitDist_zero_step g hx) ≤ orbitIdx g x hx) :
    ¬ (orbitIdx g (g (g x)) (orbitDist_zero_step g (orbitDist_zero_step g hx)) ≤
      orbitIdx g (g x) (orbitDist_zero_step g hx)) := by
  intro hle2
  let r := compRep g x
  let N := orbitIdx g x hx
  let k := orbitIdx g (g x) (orbitDist_zero_step g hx)
  let j := orbitIdx g (g (g x)) (orbitDist_zero_step g (orbitDist_zero_step g hx))
  have hk_lt : k < N := by
    apply Nat.lt_of_le_of_ne hle
    intro heq
    have hgx : g x = iter g k r := by
      have h := orbitIdx_spec g (g x) (orbitDist_zero_step g hx)
      rw [compRep_step] at h
      exact h
    have hx' : x = iter g N r := orbitIdx_spec g x hx
    have heq' : k = N := heq
    rw [heq'] at hgx
    exact hne (hgx.trans hx'.symm)
  have hcycle : iter g (k + 1) r = iter g j r := by
    have h1 : g x = iter g k r := by
      have h := orbitIdx_spec g (g x) (orbitDist_zero_step g hx)
      rw [compRep_step] at h
      exact h
    have h2 : g (g x) = iter g j r := by
      have h := orbitIdx_spec g (g (g x)) (orbitDist_zero_step g (orbitDist_zero_step g hx))
      rw [compRep_step, compRep_step] at h
      exact h
    calc
      iter g (k + 1) r = g (iter g k r) := rfl
      _ = g (g x) := congrArg g h1.symm
      _ = iter g j r := h2
  have hbound : ∀ t : Nat, ∃ l ≤ k, iter g (k + t) r = iter g l r := by
    intro t
    induction t with
    | zero => exact ⟨k, Nat.le_refl k, rfl⟩
    | succ t ih =>
      obtain ⟨l, hl, hlt⟩ := ih
      by_cases hlk : l < k
      · exact ⟨l + 1, hlk, by
          show g (iter g (k + t) r) = g (iter g l r)
          exact congrArg g hlt⟩
      · have hleq : l = k := Nat.le_antisymm hl (Nat.le_of_not_lt hlk)
        exact ⟨j, hle2, by
          calc
            iter g (k + (t + 1)) r = g (iter g (k + t) r) := rfl
            _ = g (iter g l r) := congrArg g hlt
            _ = iter g (k + 1) r := by rw [hleq]; rfl
            _ = iter g j r := hcycle⟩
  obtain ⟨l, hl, hN⟩ := hbound (N - k)
  have hadd : k + (N - k) = N := Nat.add_sub_cancel' (Nat.le_of_lt hk_lt)
  rw [hadd] at hN
  have hxl : x = iter g l r := (orbitIdx_spec g x hx).trans hN
  exact orbitIdx_min g x hx l (Nat.lt_of_le_of_lt hl hk_lt) hxl

private noncomputable def orbColor {I : Type} (g : I → I) (x : I)
    (hx : orbitDist g x = 0) : Fin 3 :=
  @ite _ (orbitIdx g (g x) (orbitDist_zero_step g hx) ≤ orbitIdx g x hx)
    (Classical.propDecidable _)
    ⟨2, by decide⟩
    (if orbitIdx g x hx % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)

private lemma orbColor_ne {I : Type} (g : I → I) (x : I) (hx : orbitDist g x = 0)
    (hne : g x ≠ x) :
    orbColor g (g x) (orbitDist_zero_step g hx) ≠ orbColor g x hx := by
  dsimp [orbColor]
  by_cases h1 : orbitIdx g (g x) (orbitDist_zero_step g hx) ≤ orbitIdx g x hx
  · have h2 := orbitIdx_closing_next g x hx hne h1
    rw [if_pos h1, if_neg h2]
    split <;> decide
  · rw [if_neg h1]
    have hstep : orbitIdx g (g x) (orbitDist_zero_step g hx) = orbitIdx g x hx + 1 :=
      Nat.le_antisymm (orbitIdx_step_le g x hx) (Nat.lt_of_not_ge h1)
    by_cases h2 : orbitIdx g (g (g x)) (orbitDist_zero_step g (orbitDist_zero_step g hx)) ≤
        orbitIdx g (g x) (orbitDist_zero_step g hx)
    · rw [if_pos h2]
      split <;> decide
    · rw [if_neg h2, hstep]
      by_cases hp : orbitIdx g x hx % 2 = 0
      · have hp1 : (orbitIdx g x hx + 1) % 2 ≠ 0 := by omega
        rw [if_pos hp, if_neg hp1]
        decide
      · have hp1 : (orbitIdx g x hx + 1) % 2 = 0 := by omega
        rw [if_neg hp, if_pos hp1]
        decide

private noncomputable def katetovColor {I : Type} (g : I → I) (x : I) : Fin 3 :=
  if h0 : orbitDist g x = 0 then
    orbColor g x h0
  else
    let c0 := orbColor g (orbitHit g x) (orbitDist_hit_zero g x)
    if c0.val = 2 then
      if orbitDist g x % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    else
      if (c0.val + orbitDist g x) % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩

private lemma katetov_three_set {I : Type} (g : I → I) :
    ∃ c : I → Fin 3, ∀ i : I, g i ≠ i → c (g i) ≠ c i := by
  refine ⟨katetovColor g, fun x hne => ?_⟩
  cases hm : orbitDist g x with
  | zero =>
    have hg0 : orbitDist g (g x) = 0 := orbitDist_zero_step g hm
    dsimp [katetovColor]
    rw [dif_pos hm, dif_pos hg0]
    exact orbColor_ne g x hm hne
  | succ m =>
    have hgm : orbitDist g (g x) = m := orbitDist_succ_step g hm
    cases m with
    | zero =>
      have hhit : orbitHit g x = g x := by
        dsimp [orbitHit]
        rw [hm]
        rfl
      dsimp [katetovColor]
      rw [dif_pos hgm, dif_neg (by rw [hm]; exact Nat.succ_ne_zero 0)]
      have hc0 : orbColor g (orbitHit g x) (orbitDist_hit_zero g x) = orbColor g (g x) hgm := by
        congr 1
      rw [hc0, hm]
      let c := orbColor g (g x) hgm
      have hval : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
      rcases hval with h0 | h1 | h2
      · rw [if_neg (by omega), if_neg (by omega)]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · rw [if_neg (by omega), if_pos (by omega)]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
      · rw [if_pos h2, if_neg (by decide : ¬ (1 % 2 = 0))]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp at hv
        omega
    | succ k =>
      dsimp [katetovColor]
      rw [dif_neg (by rw [hgm]; exact Nat.succ_ne_zero k),
        dif_neg (by rw [hm]; exact Nat.succ_ne_zero (k + 1))]
      have hhit : orbitHit g (g x) = orbitHit g x := orbitHit_succ_step g hm
      have hc0 : orbColor g (orbitHit g (g x)) (orbitDist_hit_zero g (g x)) =
          orbColor g (orbitHit g x) (orbitDist_hit_zero g x) := by
        congr 1
      rw [hc0, hgm, hm]
      let c := orbColor g (orbitHit g x) (orbitDist_hit_zero g x)
      by_cases h2 : c.val = 2
      · rw [if_pos h2, if_pos h2]
        by_cases hp : (k + 1) % 2 = 0
        · rw [if_pos hp, if_neg (by omega)]
          decide
        · rw [if_neg hp, if_pos (by omega)]
          decide
      · rw [if_neg h2, if_neg h2]
        by_cases hp : (c.val + (k + 1)) % 2 = 0
        · rw [if_pos hp, if_neg (by omega)]
          decide
        · rw [if_neg hp, if_pos (by omega)]
          decide

private lemma rudin_keisler_rigidity {I : Type} (U : UltrafilterData I) (g : I → I)
    (hpush : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i))) :
    U.U (fun i => g i = i) := by
  rcases U.ultra (fun i => g i = i) with hfix | hnofix
  · exact hfix
  · exfalso
    obtain ⟨c, hc⟩ := katetov_three_set g
    let P : Fin 3 → I → Prop := fun r i => g i ≠ i ∧ c i = r
    have hex : ∃ r : Fin 3, U.U (P r) := by
      rcases U.ultra (P ⟨0, by decide⟩) with h0 | hn0
      · exact ⟨⟨0, by decide⟩, h0⟩
      · rcases U.ultra (P ⟨1, by decide⟩) with h1 | hn1
        · exact ⟨⟨1, by decide⟩, h1⟩
        · refine ⟨⟨2, by decide⟩, U.upward (fun i hi => ?_)
            (U.inter hnofix (U.inter hn0 hn1))⟩
          refine ⟨hi.1, ?_⟩
          apply Fin.ext
          have h0' : (c i).val ≠ 0 := fun hv => hi.2.1 ⟨hi.1, Fin.ext hv⟩
          have h1' : (c i).val ≠ 1 := fun hv => hi.2.2 ⟨hi.1, Fin.ext hv⟩
          have hlt : (c i).val < 3 := (c i).isLt
          show (c i).val = 2
          omega
    obtain ⟨r, hr⟩ := hex
    have hr' : U.U (fun i => P r (g i)) := hpush (P r) hr
    have hfalse : U.U (fun _ => False) :=
      U.upward (fun i hi => hc i hi.1.1 (hi.2.2.trans hi.1.2.symm)) (U.inter hr hr')
    exact U.empty hfalse

private lemma ult_rigidity {I V : Type} (U : UltrafilterData I)
    (k : Ult I V U → Ult I V U) (kI : Ult I I U → Ult I I U)
    (hpred : ∀ (P : I → Prop) (x : Ult I I U), ultPred U P x → ultPred U P (kI x))
    (hfunc : ∀ (f : I → V) (x : Ult I I U), k (ultFunc U f x) = ultFunc U f (kI x)) :
    kI (ultGen U) = ultGen U ∧ ∀ y : Ult I V U, k y = y := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep (kI (ultGen U))
  have hpush : ∀ P : I → Prop, U.U P → U.U (fun i => P (g i)) := by
    intro P hP
    have hgen : ultPred U P (ultGen U) := ⟨id, rfl, hP⟩
    obtain ⟨g', hg', hPg'⟩ := hpred P (ultGen U) hgen
    have hgg' : U.U (fun i => g' i = g i) := Quotient.exact (hg'.trans hg.symm)
    refine U.upward (fun i hi => ?_) (U.inter hgg' hPg')
    rw [← hi.1]
    exact hi.2
  have hfix : U.U (fun i => g i = i) := rudin_keisler_rigidity U g hpush
  have hkI : kI (ultGen U) = ultGen U := hg.symm.trans (Quotient.sound hfix)
  refine ⟨hkI, fun y => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep y
  have hrep : ultFunc U f (ultGen U) = Quotient.mk (ultSetoid I V U) f := rfl
  rw [← hrep, hfunc f (ultGen U), hkI]

theorem OMA.solution : type_of% @OMA.S_mo_323325.main :=
  ⟨fun g => katetov_three_set g,
   fun U g hpush => rudin_keisler_rigidity U g hpush,
   fun U k kI hpred hfunc => ult_rigidity U k kI hpred hfunc,
   fun U e hpred hfunc => (ult_rigidity U e e hpred hfunc).2⟩
