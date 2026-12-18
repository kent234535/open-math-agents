import OMAStatements.S_mo_163258

/-!
# Proof of MathOverflow 163258: Cardinals Below the Critical Point of a Generic Embedding

Complete proof of `OMA.S_mo_163258.main`:
1. Łoś transfer for the diagonal embedding `j_U : P → Ult(P, U)`.
2. Chain-condition transfer `CompleteFor U (I × I) → HasCC P I → HasCC (ultPoset P U) I`.
3. Uncountability preservation for c.c.c. forcing posets and for `(β × β)`-complete
   ultrapowers `Ult(P, U)` of c.c.c. forcing posets.
4. Concrete sharpness counterexample `cantorAtomPoset`: countable (hence c.c.c. and
   `HasCC _ (Nat → Bool)`), yet `Ult(cantorAtomPoset, U)` acquires a continuum-sized
   antichain for every non-principal ultrafilter `U` on `Nat`.
-/

namespace OMA.P_mo_163258

open OMA.S_mo_163258
open Classical

/-! ## Section 1: Basic Ultrafilter and Pairing Utilities -/

private theorem uf_nonempty {κ : Type} (U : Ultrafilter κ) {A : κ → Prop}
    (hA : U.sets A) : ∃ α : κ, A α := by
  exact Classical.byContradiction (fun hno =>
    U.empty_not_mem (U.upward hA (fun α hα => hno ⟨α, hα⟩)))

private def pairNat (a b : Nat) : Nat :=
  (2 * b + 1) * 2 ^ a

private def unpairNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let p := unpairNat ((n + 1) / 2)
      (p.1 + 1, p.2)
    else
      (0, (n + 1) / 2)

private theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  induction a with
  | zero =>
    have hpos : pairNat 0 b = (2 * b) + 1 := by
      unfold pairNat
      have : (2 : Nat) ^ 0 = 1 := rfl
      rw [this, Nat.mul_one]
    rw [hpos]
    unfold unpairNat
    have hmod : (2 * b + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod]
    exact Prod.ext rfl (by omega)
  | succ a ih =>
    have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
    have hval : pairNat (a + 1) b = 2 * pairNat a b := by
      unfold pairNat
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm ((2 * b + 1) * 2 ^ a) 2]
    have hpos : 0 < pairNat a b := by
      unfold pairNat
      have hp : 0 < 2 ^ a := Nat.pow_pos (by decide : 0 < 2)
      exact Nat.mul_pos (by omega) hp
    have hsucc : ∃ m, pairNat (a + 1) b = m + 1 := ⟨pairNat (a + 1) b - 1, by omega⟩
    rcases hsucc with ⟨m, hm⟩
    rw [hm]
    unfold unpairNat
    have hmod : (m + 1) % 2 = 0 := by omega
    have hdiv : (m + 1) / 2 = pairNat a b := by omega
    rw [if_pos hmod, hdiv, ih]

private theorem countable_union_of_countable {β : Type} (S : Nat → β → Prop)
    (hcov : ∀ b : β, ∃ n : Nat, S n b)
    (hcnt : ∀ n : Nat, IsCountablePred (S n)) :
    ¬ IsUncountable β := by
  intro hunc
  apply hunc
  let enc : Nat → (Nat → Option β) := fun n => Classical.choose (hcnt n)
  have henc : ∀ n b, S n b → ∃ k, enc n k = some b := fun n => Classical.choose_spec (hcnt n)
  refine ⟨fun m => let p := unpairNat m; enc p.1 p.2, ?_⟩
  intro b
  rcases hcov b with ⟨n, hn⟩
  rcases henc n b hn with ⟨k, hk⟩
  refine ⟨pairNat n k, ?_⟩
  dsimp only
  rw [unpairNat_pairNat]
  exact hk

/-! ## Section 2: Part 1 — Łoś Transfer for Diagonal Embedding -/

private theorem part1_los_transfer (P : ForcingPoset) (κ : Type) (U : Ultrafilter κ) (p q : P.P) :
    ((ultPoset P U).le (diagEmbed P U p) (diagEmbed P U q) ↔ P.le p q) ∧
    (Compat (ultPoset P U) (diagEmbed P U p) (diagEmbed P U q) ↔ Compat P p q) := by
  constructor
  · constructor
    · intro h
      rcases uf_nonempty U h with ⟨_, hpq⟩
      exact hpq
    · intro h
      exact U.upward U.univ_mem (fun _ _ => h)
  · constructor
    · rintro ⟨x, hxp, hxq⟩
      induction x using Quot.ind with
      | _ f =>
        have hinter : U.sets (fun α => P.le (f α) p ∧ P.le (f α) q) := U.inter_mem hxp hxq
        rcases uf_nonempty U hinter with ⟨α, h1, h2⟩
        exact ⟨f α, h1, h2⟩
    · rintro ⟨r, hrp, hrq⟩
      refine ⟨diagEmbed P U r, ?_, ?_⟩
      · exact U.upward U.univ_mem (fun _ _ => hrp)
      · exact U.upward U.univ_mem (fun _ _ => hrq)

/-! ## Section 3: Part 2 — Chain-Condition Transfer under Completeness -/

private theorem ult_incompat_sets (P : ForcingPoset) {κ : Type} (U : Ultrafilter κ)
    (f g : κ → P.P)
    (hinc : Incompat (ultPoset P U) (Quot.mk (UltEq P U) f) (Quot.mk (UltEq P U) g)) :
    U.sets (fun α => Incompat P (f α) (g α)) := by
  rcases U.ultra (fun α => Incompat P (f α) (g α)) with hmem | hcomp_mem
  · exact hmem
  · exfalso
    have hcompat : U.sets (fun α => Compat P (f α) (g α)) :=
      U.upward hcomp_mem (fun α h => Classical.byContradiction h)
    let r : κ → P.P := fun α =>
      if h : Compat P (f α) (g α) then Classical.choose h else f α
    apply hinc
    refine ⟨Quot.mk (UltEq P U) r, ?_, ?_⟩
    · exact U.upward hcompat (fun α h => by
        show P.le (if h' : Compat P (f α) (g α) then Classical.choose h' else f α) (f α)
        rw [dif_pos h]
        exact (Classical.choose_spec h).1)
    · exact U.upward hcompat (fun α h => by
        show P.le (if h' : Compat P (f α) (g α) then Classical.choose h' else f α) (g α)
        rw [dif_pos h]
        exact (Classical.choose_spec h).2)

private theorem part2_cc_transfer (P : ForcingPoset) (κ I : Type) (U : Ultrafilter κ)
    (hcomp : CompleteFor U (I × I)) (hcc : HasCC P I) :
    HasCC (ultPoset P U) I := by
  rintro ⟨g, hg⟩
  let f : I → κ → P.P := fun i => Classical.choose (Quot.exists_rep (g i))
  have hf : ∀ i, Quot.mk (UltEq P U) (f i) = g i :=
    fun i => Classical.choose_spec (Quot.exists_rep (g i))
  let A : (I × I) → κ → Prop := fun p α => p.1 ≠ p.2 → Incompat P (f p.1 α) (f p.2 α)
  have hA : ∀ p : I × I, U.sets (A p) := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact U.upward U.univ_mem (fun _ _ hne => absurd hij hne)
    · have hinc : Incompat (ultPoset P U) (Quot.mk (UltEq P U) (f i)) (Quot.mk (UltEq P U) (f j)) := by
        rw [hf i, hf j]
        exact hg i j hij
      exact U.upward (ult_incompat_sets P U (f i) (f j) hinc) (fun _ h _ => h)
  rcases uf_nonempty U (hcomp A hA) with ⟨α, hα⟩
  exact hcc ⟨fun i => f i α, fun i j hij => hα (i, j) hij⟩

/-! ## Section 4: Part 3 — Uncountability Preservation (c.c.c. and Complete Ultrapowers) -/

private theorem hasCC_of_hasCCC_uncountable {P : ForcingPoset} {I : Type}
    (hccc : HasCCC P) (hunc : IsUncountable I) : HasCC P I := by
  rintro ⟨f, hf⟩
  have hfinj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    exact Classical.byContradiction (fun hne =>
      hf i j hne ⟨f i, P.le_refl (f i), hij ▸ P.le_refl (f i)⟩)
  let A : P.P → Prop := fun p => ∃ i : I, f i = p
  have hA_anti : ∀ p q, A p → A q → p ≠ q → Incompat P p q := by
    rintro p q ⟨i, rfl⟩ ⟨j, rfl⟩ hpq
    exact hf i j (fun hij => hpq (congrArg f hij))
  rcases hccc A hA_anti with ⟨e, he⟩
  apply hunc
  refine ⟨fun n => match e n with
    | none => none
    | some p => if h : ∃ i : I, f i = p then some (Classical.choose h) else none, ?_⟩
  intro i
  rcases he (f i) ⟨i, rfl⟩ with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  dsimp only
  rw [hn]
  dsimp only
  have hex : ∃ j : I, f j = f i := ⟨i, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (hfinj _ i (Classical.choose_spec hex))

private theorem part3a_ccc_preserves_uncountable (P : ForcingPoset) (β : Type)
    (hne : Nonempty P.P) (hccc : HasCCC P) (hunc : IsUncountable β)
    (N : ForcingFunName P β) : ¬ ForcesSurj N := by
  intro hsurj
  rcases hne with ⟨p0⟩
  let V : Nat → β → Prop := fun n b => ∃ q : P.P, P.le q p0 ∧ N.forces q n b
  have hcov : ∀ b : β, ∃ n : Nat, V n b := by
    intro b
    rcases hsurj b p0 with ⟨q, hqp, n, hfn⟩
    exact ⟨n, q, hqp, hfn⟩
  have hcnt : ∀ n : Nat, IsCountablePred (V n) := by
    intro n
    let wit : ∀ b : β, V n b → P.P := fun b h => Classical.choose h
    have hwit : ∀ b (h : V n b), N.forces (wit b h) n b :=
      fun b h => (Classical.choose_spec h).2
    let A : P.P → Prop := fun q => ∃ b : β, ∃ h : V n b, q = wit b h
    have hA_anti : ∀ p q, A p → A q → p ≠ q → Incompat P p q := by
      rintro p q ⟨b1, h1, rfl⟩ ⟨b2, h2, rfl⟩ hpq hcompat
      have hb : b1 = b2 := N.forces_unique (hwit b1 h1) (hwit b2 h2) hcompat
      subst hb
      exact hpq rfl
    rcases hccc A hA_anti with ⟨e, he⟩
    refine ⟨fun k => match e k with
      | none => none
      | some q => if h : ∃ b : β, ∃ hv : V n b, q = wit b hv then some (Classical.choose h) else none, ?_⟩
    intro b hb
    rcases he (wit b hb) ⟨b, hb, rfl⟩ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp only
    rw [hk]
    dsimp only
    have hex : ∃ b' : β, ∃ hv : V n b', wit b hb = wit b' hv := ⟨b, hb, rfl⟩
    rw [dif_pos hex]
    rcases Classical.choose_spec hex with ⟨hv', hqeq⟩
    have hb_eq : Classical.choose hex = b :=
      N.forces_unique (hwit _ hv') (hwit b hb) ⟨wit b hb, hqeq ▸ P.le_refl _, P.le_refl _⟩
    exact congrArg some hb_eq
  exact countable_union_of_countable V hcov hcnt hunc

private theorem completeFor_subtype_prod {κ β : Type} (U : Ultrafilter κ) (S : β → Prop)
    (hcomp : CompleteFor U (β × β)) : CompleteFor U ({ b : β // S b } × { b : β // S b }) := by
  intro A hA
  let A' : (β × β) → κ → Prop := fun p α =>
    if h : S p.1 ∧ S p.2 then A (⟨p.1, h.1⟩, ⟨p.2, h.2⟩) α else True
  have hA' : ∀ p : β × β, U.sets (A' p) := by
    intro ⟨b1, b2⟩
    by_cases h : S b1 ∧ S b2
    · exact U.upward (hA (⟨b1, h.1⟩, ⟨b2, h.2⟩)) (fun α hα => by
        show (if h' : S b1 ∧ S b2 then A (⟨b1, h'.1⟩, ⟨b2, h'.2⟩) α else True)
        rw [dif_pos h]
        exact hα)
    · exact U.upward U.univ_mem (fun α _ => by
        show (if h' : S b1 ∧ S b2 then A (⟨b1, h'.1⟩, ⟨b2, h'.2⟩) α else True)
        rw [dif_neg h]
        trivial)
  exact U.upward (hcomp A' hA') (fun α hα ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩ => by
    have h := hα (b1, b2)
    show A (⟨b1, h1⟩, ⟨b2, h2⟩) α
    have h' : (if h' : S b1 ∧ S b2 then A (⟨b1, h'.1⟩, ⟨b2, h'.2⟩) α else True) := h
    rw [dif_pos ⟨h1, h2⟩] at h'
    exact h')

private theorem part3b_ult_preserves_uncountable (P : ForcingPoset) (κ β : Type)
    (U : Ultrafilter κ) (hne : Nonempty P.P) (hccc : HasCCC P)
    (hunc : IsUncountable β) (hcomp : CompleteFor U (β × β))
    (N : ForcingFunName (ultPoset P U) β) : ¬ ForcesSurj N := by
  intro hsurj
  rcases hne with ⟨p0⟩
  let q_of : β → (ultPoset P U).P := fun b =>
    Classical.choose (hsurj b (diagEmbed P U p0))
  have hq_spec : ∀ b : β, ∃ n : Nat, N.forces (q_of b) n b :=
    fun b => (Classical.choose_spec (hsurj b (diagEmbed P U p0))).2
  let n_of : β → Nat := fun b => Classical.choose (hq_spec b)
  have hn_spec : ∀ b : β, N.forces (q_of b) (n_of b) b :=
    fun b => Classical.choose_spec (hq_spec b)
  let S : Nat → β → Prop := fun n b => n_of b = n
  have hcov : ∀ b : β, ∃ n : Nat, S n b := fun b => ⟨n_of b, rfl⟩
  have hcnt : ∀ n : Nat, IsCountablePred (S n) := by
    intro n
    let In := { b : β // S n b }
    have hanti : IsAntichain (ultPoset P U) (fun x : In => q_of x.1) := by
      rintro ⟨bx, hx⟩ ⟨by_, hy⟩ hxy hcompat
      have hfx : N.forces (q_of bx) n bx := by
        have h : n_of bx = n := hx
        rw [← h]
        exact hn_spec bx
      have hfy : N.forces (q_of by_) n by_ := by
        have h : n_of by_ = n := hy
        rw [← h]
        exact hn_spec by_
      have hval : bx = by_ := N.forces_unique hfx hfy hcompat
      exact hxy (Subtype.ext hval)
    have hnot_unc : ¬ IsUncountable In := by
      intro huncIn
      have hccP : HasCC P In := hasCC_of_hasCCC_uncountable hccc huncIn
      have hccU : HasCC (ultPoset P U) In :=
        part2_cc_transfer P κ In U (completeFor_subtype_prod U (S n) hcomp) hccP
      exact hccU ⟨fun x => q_of x.1, hanti⟩
    have hex : ∃ e : Nat → Option In, ∀ x : In, ∃ k, e k = some x :=
      Classical.byContradiction hnot_unc
    rcases hex with ⟨e, he⟩
    refine ⟨fun k => (e k).map Subtype.val, ?_⟩
    intro b hb
    rcases he ⟨b, hb⟩ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp only
    rw [hk]
    rfl
  exact countable_union_of_countable S hcov hcnt hunc

/-! ## Section 5: Part 4 — Sharpness via `cantorAtomPoset` -/

private def enumCantor : Nat → Option cantorAtomPoset.P
  | 0 => some none
  | m + 1 =>
    let p := unpairNat m
    if h : p.2 < 2 ^ p.1 then some (some ⟨p.1, ⟨p.2, h⟩⟩) else none

private theorem enumCantor_surj (x : cantorAtomPoset.P) : ∃ m, enumCantor m = some x := by
  cases x with
  | none => exact ⟨0, rfl⟩
  | some s =>
    rcases s with ⟨n, ⟨k, hk⟩⟩
    refine ⟨pairNat n k + 1, ?_⟩
    show (let p := unpairNat (pairNat n k);
      if h : p.2 < 2 ^ p.1 then some (some ⟨p.1, ⟨p.2, h⟩⟩ : cantorAtomPoset.P) else none) =
      some (some ⟨n, ⟨k, hk⟩⟩ : cantorAtomPoset.P)
    rw [unpairNat_pairNat]
    dsimp only
    rw [dif_pos hk]

private theorem cantorAtomPoset_hasCCC : HasCCC cantorAtomPoset := by
  intro A _
  refine ⟨enumCantor, ?_⟩
  intro x _
  exact enumCantor_surj x

private theorem nat_to_bool_uncountable : IsUncountable (Nat → Bool) := by
  rintro ⟨e, he⟩
  let d : Nat → Bool := fun n =>
    match e n with
    | some f => !(f n)
    | none => false
  rcases he d with ⟨n, hn⟩
  have hval : d n = !(d n) := by
    show (match e n with | some f => !(f n) | none => false) = !(d n)
    rw [hn]
  cases h : d n <;> rw [h] at hval <;> exact Bool.noConfusion hval

private def bitVal : Bool → Nat
  | false => 0
  | true => 1

private def prefixCode (s : Nat → Bool) : (n : Nat) → Fin (2 ^ n)
  | 0 => ⟨0, by decide⟩
  | n + 1 =>
    ⟨2 * (prefixCode s n).val + bitVal (s n), by
      have h := (prefixCode s n).isLt
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      cases s n <;> dsimp [bitVal] <;> omega⟩

private theorem prefixCode_ne_of_bit_ne (s t : Nat → Bool) {m n : Nat}
    (hmn : m < n) (hbit : s m ≠ t m) : prefixCode s n ≠ prefixCode t n := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro heq
    have hval := congrArg Fin.val heq
    change 2 * (prefixCode s n).val + bitVal (s n) =
      2 * (prefixCode t n).val + bitVal (t n) at hval
    by_cases hmn' : m = n
    · subst hmn'
      cases hs : s m <;> cases ht : t m
      · exact hbit (hs.trans ht.symm)
      · rw [hs, ht] at hval; dsimp [bitVal] at hval; omega
      · rw [hs, ht] at hval; dsimp [bitVal] at hval; omega
      · exact hbit (hs.trans ht.symm)
    · have hlt : m < n := by omega
      have hprev : (prefixCode s n).val = (prefixCode t n).val := by
        cases hs : s n <;> cases ht : t n <;> rw [hs, ht] at hval <;> dsimp [bitVal] at hval <;> omega
      exact ih hlt (Fin.ext hprev)

private theorem part4b_ult_cantor_not_cc (U : Ultrafilter Nat) (hcof : IsCofiniteFilter U) :
    ¬ HasCC (ultPoset cantorAtomPoset U) (Nat → Bool) := by
  intro hcc
  apply hcc
  refine ⟨fun s => Quot.mk (UltEq cantorAtomPoset U) (fun n => some ⟨n, prefixCode s n⟩), ?_⟩
  intro s t hst hcompat
  have hex_diff : ∃ m : Nat, s m ≠ t m :=
    Classical.byContradiction (fun hno =>
      hst (funext (fun m => Classical.byContradiction (fun hne => hno ⟨m, hne⟩))))
  rcases hex_diff with ⟨m, hm⟩
  rcases hcompat with ⟨x, hxs, hxt⟩
  induction x using Quot.ind with
  | _ g =>
    have htail : U.sets (fun n => m + 1 ≤ n) := hcof (m + 1)
    have hall : U.sets (fun n =>
        (m + 1 ≤ n) ∧
        (cantorAtomPoset.le (g n) (some ⟨n, prefixCode s n⟩) ∧
         cantorAtomPoset.le (g n) (some ⟨n, prefixCode t n⟩))) :=
      U.inter_mem htail (U.inter_mem hxs hxt)
    rcases uf_nonempty U hall with ⟨n, hn, h1, h2⟩
    have hg1 : g n = some ⟨n, prefixCode s n⟩ := by
      rcases h1 with hnone | heq
      · cases hnone
      · exact heq
    have hg2 : g n = some ⟨n, prefixCode t n⟩ := by
      rcases h2 with hnone | heq
      · cases hnone
      · exact heq
    have heq : (some ⟨n, prefixCode s n⟩ : cantorAtomPoset.P) = some ⟨n, prefixCode t n⟩ :=
      hg1.symm.trans hg2
    have hsig : (⟨n, prefixCode s n⟩ : Sigma fun k : Nat => Fin (2 ^ k)) = ⟨n, prefixCode t n⟩ :=
      Option.some.inj heq
    have hfin : prefixCode s n = prefixCode t n := eq_of_heq (Sigma.mk.inj hsig).2
    exact prefixCode_ne_of_bit_ne s t (by omega) hm hfin

end OMA.P_mo_163258

theorem OMA.solution : type_of% @OMA.S_mo_163258.main :=
  ⟨OMA.P_mo_163258.part1_los_transfer,
   OMA.P_mo_163258.part2_cc_transfer,
   ⟨OMA.P_mo_163258.part3a_ccc_preserves_uncountable,
    OMA.P_mo_163258.part3b_ult_preserves_uncountable⟩,
   ⟨⟨OMA.P_mo_163258.cantorAtomPoset_hasCCC,
     OMA.P_mo_163258.hasCC_of_hasCCC_uncountable
       OMA.P_mo_163258.cantorAtomPoset_hasCCC
       OMA.P_mo_163258.nat_to_bool_uncountable⟩,
    OMA.P_mo_163258.part4b_ult_cantor_not_cc⟩⟩
