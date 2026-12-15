import OMAStatements.S_mo_293378

/-!
# Proof of MathOverflow 293378: Combinatorial characterizations of potentially countably chromatic graphs

Complete proof of `OMA.S_mo_293378.main`:
1. Uncountable clique obstruction (`K_{ℵ₁}`): forbids `G.Coloring ℕ` and yields an uncountable
   antichain in `finitePartialColorings G`.
2. Density of vertex-coloring sets `D_v` in `finitePartialColorings G` and construction of a
   proper `ℕ`-coloring from any pairwise-compatible family meeting every `D_v`.
3. Erdős–Hajnal shift graph `shiftGraph I` is triangle-free (`CliqueFree 3`) and satisfies
   `Nonempty ((shiftGraph I).Coloring ℕ) ↔ #I ≤ 𝔠` for every linear order `I`.
4. Explicit triangle-free uncountably chromatic graph `shiftGraph (Set (ℕ → Bool))`.
-/

namespace MO293378Proof

open OMA.S_mo_293378 SimpleGraph Cardinal

/-!
## Section 1: Uncountable Clique Obstruction
-/

section CliqueObstruction

private theorem uncountable_clique_obstruction (V : Type 0) (G : SimpleGraph V)
    (κ : Type 0) (ι : κ ↪ V) (hκ : ℵ₀ < #κ)
    (hadj : ∀ a b, a ≠ b → G.Adj (ι a) (ι b)) :
    IsEmpty (G.Coloring ℕ) ∧
    ∃ p : κ → finitePartialColorings G,
      ∀ a b, a ≠ b →
        ¬ ∃ r : finitePartialColorings G,
            (∀ v n, (p a).1 v = some n → r.1 v = some n) ∧
            (∀ v n, (p b).1 v = some n → r.1 v = some n) := by
  classical
  constructor
  · refine ⟨fun c => ?_⟩
    have hinj : Function.Injective (fun a => c (ι a)) := by
      intro a b hab
      by_contra hne
      exact c.valid (hadj a b hne) hab
    have hle : #κ ≤ #ℕ := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_nat] at hle
    exact not_lt_of_ge hle hκ
  · refine ⟨fun a =>
      ⟨fun v => if v = ι a then some 0 else none,
        by
          refine (Set.finite_singleton (ι a)).subset fun v hv => ?_
          by_cases h : v = ι a
          · exact h
          · simp [h] at hv,
        by
          intro u v n huv hu hv
          by_cases h1 : u = ι a
          · subst h1
            simp only [ite_true, Option.some.injEq] at hu
            subst hu
            by_cases h2 : v = ι a
            · subst h2
              exact G.loopless.irrefl (ι a) huv
            · simp [h2] at hv
          · simp [h1] at hu⟩, ?_⟩
    rintro a b hab ⟨r, hra, hrb⟩
    have ha : r.1 (ι a) = some 0 := hra (ι a) 0 (by simp)
    have hb : r.1 (ι b) = some 0 := hrb (ι b) 0 (by simp)
    exact r.2.2 (ι a) (ι b) 0 (hadj a b hab) ha hb

end CliqueObstruction

/-!
## Section 2: Density and Generic Coloring in `finitePartialColorings G`
-/

section ForcingPoset

private theorem forcing_density (V : Type 0) (G : SimpleGraph V)
    (p : finitePartialColorings G) (v : V) :
    ∃ q : finitePartialColorings G,
      (∀ u n, p.1 u = some n → q.1 u = some n) ∧ (q.1 v).isSome := by
  classical
  cases h : p.1 v with
  | some n =>
    exact ⟨p, fun _ _ hu => hu, by simp [h]⟩
  | none =>
    let used : Set ℕ := (fun u => (p.1 u).getD 0) '' { u | (p.1 u).isSome }
    have hfin : used.Finite := p.2.1.image _
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset hfin.toFinset
    have hc_not : c ∉ used := by
      intro hmem
      exact hc (hfin.mem_toFinset.mpr hmem)
    have hc_fresh : ∀ u, p.1 u ≠ some c := by
      intro u hu
      apply hc_not
      refine ⟨u, ?_, ?_⟩
      · simp [hu]
      · simp [hu]
    refine ⟨⟨fun u => if u = v then some c else p.1 u, ?_, ?_⟩, ?_, ?_⟩
    · refine (p.2.1.insert v).subset fun u hu => ?_
      by_cases huv : u = v
      · exact Or.inl huv
      · simp only [Set.mem_ofPred_eq, huv, ite_false] at hu
        exact Or.inr hu
    · intro u w n huw hu hw
      by_cases huv : u = v
      · subst huv
        simp only [ite_true, Option.some.injEq] at hu
        subst hu
        by_cases hwv : w = u
        · subst hwv
          exact G.loopless.irrefl w huw
        · simp only [hwv, ite_false] at hw
          exact hc_fresh w hw
      · simp only [huv, ite_false] at hu
        by_cases hwv : w = v
        · subst hwv
          simp only [ite_true, Option.some.injEq] at hw
          subst hw
          exact hc_fresh u hu
        · simp only [hwv, ite_false] at hw
          exact p.2.2 u w n huw hu hw
    · intro u n hu
      by_cases huv : u = v
      · subst huv
        rw [h] at hu
        cases hu
      · simp [huv, hu]
    · simp

private theorem forcing_generic_coloring (V : Type 0) (G : SimpleGraph V)
    (H : Set (finitePartialColorings G))
    (hcompat : ∀ p ∈ H, ∀ q ∈ H,
      ∃ r ∈ H,
        (∀ u n, p.1 u = some n → r.1 u = some n) ∧
        (∀ u n, q.1 u = some n → r.1 u = some n))
    (hdense : ∀ v : V, ∃ p ∈ H, (p.1 v).isSome) :
    Nonempty (G.Coloring ℕ) := by
  classical
  have hchoice : ∀ v : V, ∃ p ∈ H, ∃ n : ℕ, p.1 v = some n := by
    intro v
    rcases hdense v with ⟨p, hpH, hsome⟩
    cases hval : p.1 v with
    | none => simp [hval] at hsome
    | some n => exact ⟨p, hpH, n, hval⟩
  let col : V → ℕ := fun v => Classical.choose (Classical.choose_spec (hchoice v)).2
  have hcol : ∀ v : V, ∃ p ∈ H, p.1 v = some (col v) := by
    intro v
    exact ⟨Classical.choose (hchoice v), (Classical.choose_spec (hchoice v)).1,
      Classical.choose_spec (Classical.choose_spec (hchoice v)).2⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv hEq
  rcases hcol u with ⟨pu, hpuH, hpu⟩
  rcases hcol v with ⟨pv, hpvH, hpv⟩
  rcases hcompat pu hpuH pv hpvH with ⟨r, _, hru, hrv⟩
  have hru' : r.1 u = some (col u) := hru u (col u) hpu
  have hrv' : r.1 v = some (col u) := by
    rw [hEq]
    exact hrv v (col v) hpv
  exact r.2.2 u v (col u) huv hru' hrv'

end ForcingPoset

/-!
## Section 3: Erdős–Hajnal Shift Graph Theorem
-/

section ShiftGraph

private theorem shiftGraph_cliqueFree_three (I : Type 0) [LinearOrder I] :
    (shiftGraph I).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.card_eq with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h1 : (shiftGraph I).Adj x y := hs.isClique (by simp) (by simp) hxy
  have h2 : (shiftGraph I).Adj y z := hs.isClique (by simp) (by simp) hyz
  have h3 : (shiftGraph I).Adj x z := hs.isClique (by simp) (by simp) hxz
  rcases x with ⟨⟨a₁, b₁⟩, h₁⟩
  rcases y with ⟨⟨a₂, b₂⟩, h₂⟩
  rcases z with ⟨⟨a₃, b₃⟩, h₃⟩
  dsimp only [shiftGraph] at h1 h2 h3 h₁ h₂ h₃
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact ne_of_lt h₂ (h1.symm.trans (h3.trans h2.symm))
  · rw [h1] at h₁; rw [h2] at h₂; rw [h3] at h₃
    exact lt_irrefl a₁ (lt_trans h₁ (lt_trans h₂ h₃))
  · exact ne_of_lt h₃ (h3.symm.trans (h1.trans h2.symm))
  · exact ne_of_lt h₁ (h3.symm.trans (h2.trans h1.symm))
  · exact ne_of_lt h₁ (h1.symm.trans (h2.trans h3.symm))
  · exact ne_of_lt h₃ (h2.symm.trans (h1.trans h3.symm))
  · rw [h1] at h₂; rw [h3] at h₁; rw [h2] at h₃
    exact lt_irrefl a₂ (lt_trans h₂ (lt_trans h₁ h₃))
  · exact ne_of_lt h₂ (h2.symm.trans (h3.trans h1.symm))

private theorem shiftGraph_colorable_iff (I : Type 0) [LinearOrder I] :
    Nonempty ((shiftGraph I).Coloring ℕ) ↔ #I ≤ Cardinal.continuum := by
  constructor
  · rintro ⟨c⟩
    let S : I → Set ℕ := fun b => { n | ∃ a, ∃ h : a < b, c ⟨(a, b), h⟩ = n }
    have hinj : Function.Injective S := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : c ⟨(a, b), hlt⟩ ∈ S b := ⟨a, hlt, rfl⟩
        rw [← hab] at hmem
        rcases hmem with ⟨d, hd, hcd⟩
        exact c.valid (show (shiftGraph I).Adj ⟨(d, a), hd⟩ ⟨(a, b), hlt⟩ from Or.inl rfl) hcd
      · have hmem : c ⟨(b, a), hgt⟩ ∈ S a := ⟨b, hgt, rfl⟩
        rw [hab] at hmem
        rcases hmem with ⟨d, hd, hcd⟩
        exact c.valid (show (shiftGraph I).Adj ⟨(d, b), hd⟩ ⟨(b, a), hgt⟩ from Or.inl rfl) hcd
    have hle : #I ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hinj
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0] at hle
    exact hle
  · intro hle
    classical
    have hcont : #(ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.two_power_aleph0]
    rw [← hcont, Cardinal.le_def] at hle
    rcases hle with ⟨f⟩
    have hdiff : ∀ x : { p : I × I // p.1 < p.2 }, ∃ n : ℕ, f x.1.1 n ≠ f x.1.2 n := by
      intro x
      by_contra hall
      have hfeq : f x.1.1 = f x.1.2 := funext fun n => by
        by_contra hne
        exact hall ⟨n, hne⟩
      exact ne_of_lt x.2 (f.injective hfeq)
    let code : ℕ × Bool → ℕ := fun p => if p.2 then 2 * p.1 + 1 else 2 * p.1
    have hcode_inj : Function.Injective code := by
      rintro ⟨n₁, b₁⟩ ⟨n₂, b₂⟩ h
      cases b₁ <;> cases b₂ <;> simp only [code, Bool.false_eq_true, ↓reduceIte] at h
      · exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by decide) h) rfl
      · exfalso
        have hmod := congrArg (· % 2) h
        simp only [Nat.mul_mod_right, Nat.mul_add_mod] at hmod
        exact absurd hmod (by decide)
      · exfalso
        have hmod := congrArg (· % 2) h
        simp only [Nat.mul_mod_right, Nat.mul_add_mod] at hmod
        exact absurd hmod (by decide)
      · exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj h)) rfl
    let col : { p : I × I // p.1 < p.2 } → ℕ := fun x =>
      let n := Nat.find (hdiff x)
      code (n, f x.1.1 n)
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hxy hEq
    have hpair := hcode_inj hEq
    set nx := Nat.find (hdiff x) with hnx_def
    set ny := Nat.find (hdiff y) with hny_def
    have hn : nx = ny := congrArg Prod.fst hpair
    have hb : f x.1.1 nx = f y.1.1 ny := congrArg Prod.snd hpair
    rw [← hn] at hb
    rcases hxy with hxy | hxy
    · have hne : f x.1.1 nx ≠ f x.1.2 nx := by
        rw [hnx_def]
        exact Nat.find_spec (hdiff x)
      rw [hxy] at hne
      exact hne hb
    · have hne : f y.1.1 ny ≠ f y.1.2 ny := by
        rw [hny_def]
        exact Nat.find_spec (hdiff y)
      rw [← hn, hxy] at hne
      exact hne hb.symm

private theorem exists_triangleFree_uncountably_chromatic :
    ∃ (I : Type 0) (_ : LinearOrder I),
      (shiftGraph I).CliqueFree 3 ∧ IsEmpty ((shiftGraph I).Coloring ℕ) := by
  classical
  let I : Type 0 := Set (ℕ → Bool)
  let inst : LinearOrder I := linearOrderOfSTO WellOrderingRel
  refine ⟨I, inst, shiftGraph_cliqueFree_three I, ⟨fun c => ?_⟩⟩
  have hle : #I ≤ Cardinal.continuum := (shiftGraph_colorable_iff I).mp ⟨c⟩
  have hgt : Cardinal.continuum < #I := by
    have hcont : #(ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.two_power_aleph0]
    change Cardinal.continuum < #(Set (ℕ → Bool))
    rw [Cardinal.mk_set, hcont]
    exact Cardinal.cantor Cardinal.continuum
  exact not_lt_of_ge hle hgt

end ShiftGraph

end MO293378Proof

/-- Complete proof of `OMA.S_mo_293378.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_293378.main :=
  ⟨MO293378Proof.uncountable_clique_obstruction,
   fun V G => ⟨MO293378Proof.forcing_density V G, MO293378Proof.forcing_generic_coloring V G⟩,
   fun I _ => ⟨MO293378Proof.shiftGraph_cliqueFree_three I, MO293378Proof.shiftGraph_colorable_iff I⟩,
   MO293378Proof.exists_triangleFree_uncountably_chromatic⟩
