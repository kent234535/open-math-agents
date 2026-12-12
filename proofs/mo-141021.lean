import OMAStatements.S_mo_141021
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

namespace OMA

open OMA.S_mo_141021

/-! ### Part 1: Homotopy exact sequence, fiber-over-0 identification, and semidirect iff -/

private lemma galoisAction_zero {G A : Type*} [Group G] [AddCommGroup A]
    (alpha : GaloisAction G A) (g : G) : alpha.act g 0 = 0 := by
  have h := alpha.map_add g 0 0
  rw [add_zero] at h
  have h2 : alpha.act g 0 + alpha.act g 0 = 0 + alpha.act g 0 := by
    rw [← h, zero_add]
  exact add_right_cancel h2

private lemma exists_unique_conj {N P G : Type*} [Group N] [Group P] [Group G]
    (E : ShortExactSeq N P G) (p : P) (n : N) :
    ∃! n' : N, IsConjIn E p n n' := by
  have hq : E.q (p * E.i n * p⁻¹) = 1 := by
    have hqn : E.q (E.i n) = 1 := (E.exact (E.i n)).mpr ⟨n, rfl⟩
    rw [map_mul, map_mul, map_inv, hqn, mul_one, mul_inv_cancel]
  obtain ⟨n', hn'⟩ := (E.exact _).mp hq
  refine ⟨n', hn', fun m hm => E.inj (hm.trans hn'.symm)⟩

private lemma pi_inv {N A : Type*} [Group N] [AddCommGroup A]
    (pi : N → A) (h_mul : ∀ n₁ n₂, pi (n₁ * n₂) = pi n₁ + pi n₂) (h_one : pi 1 = 0)
    (n : N) : pi n⁻¹ = -pi n := by
  have h : pi n + pi n⁻¹ = 0 := by
    rw [← h_mul, mul_inv_cancel, h_one]
  exact eq_neg_of_add_eq_zero_right h

private lemma fiber_conj_eq {N P G A : Type*} [Group N] [Group P] [Group G] [AddCommGroup A]
    (E : ShortExactSeq N P G) (s : G →* P) (hs : ∀ g, E.q (s g) = g)
    (F : EtaleCoverFiber E s A) (g : G) (p : P) (n n' : N)
    (hp : E.q p = g) (hc : IsConjIn E p n n') :
    F.pi n' = F.alpha.act g (F.pi n) := by
  -- First compute conjugation by `s g` via the fiber action at `0 : A`.
  obtain ⟨n₁, hn₁, _⟩ := exists_unique_conj E (s g) n
  have hsec : F.pi n₁ = F.alpha.act g (F.pi n) := by
    have hL : F.piAct (E.i n₁) 0 = F.pi n₁ := by
      rw [F.piAct_geom, zero_add]
    have hR : F.piAct (s g * E.i n * (s g)⁻¹) 0 = F.alpha.act g (F.pi n) := by
      rw [F.piAct_mul, F.piAct_mul, ← map_inv s, F.piAct_sec, F.piAct_sec,
        galoisAction_zero, F.piAct_geom, zero_add]
    rw [← hL, hn₁, hR]
  -- Now compare arbitrary lift `p` with `s g`: `p = E.i n₀ * s g`.
  have hqdiff : E.q (p * (s g)⁻¹) = 1 := by
    rw [map_mul, map_inv, hp, hs g, mul_inv_cancel]
  obtain ⟨n₀, hn₀⟩ := (E.exact _).mp hqdiff
  have hp_eq : p = E.i n₀ * s g := by
    calc
      p = p * (s g)⁻¹ * s g := by group
      _ = E.i n₀ * s g := by rw [hn₀]
  have hconj_eq : E.i n' = E.i (n₀ * n₁ * n₀⁻¹) := by
    rw [hc, hp_eq, map_mul, map_mul, map_inv, mul_inv_rev]
    calc
      E.i n₀ * s g * E.i n * ((s g)⁻¹ * (E.i n₀)⁻¹)
          = E.i n₀ * (s g * E.i n * (s g)⁻¹) * (E.i n₀)⁻¹ := by group
      _ = E.i n₀ * E.i n₁ * (E.i n₀)⁻¹ := by rw [← hn₁]
  have hn'_eq : n' = n₀ * n₁ * n₀⁻¹ := E.inj hconj_eq
  rw [hn'_eq, F.pi_mul, F.pi_mul, pi_inv F.pi F.pi_mul F.pi_one, add_assoc,
    add_comm (F.pi n₁) (-F.pi n₀), ← add_assoc, add_neg_cancel, zero_add, hsec]

private theorem prove_part1 : Part1 := by
  intro N P G _ _ _ E s hs
  refine ⟨exists_unique_conj E, ?_, ?_⟩
  · -- Fiber-over-0 identification and section-independence
    intro A _ F
    refine ⟨fiber_conj_eq E s hs F, ?_⟩
    intro s' hs' g n n₁ n₂ h1 h2
    rw [fiber_conj_eq E s hs F g (s g) n n₁ (hs g) h1,
      fiber_conj_eq E s hs F g (s' g) n n₂ (hs' g) h2]
  · -- Semidirect `P`-action iff equivariance of `pi`
    intro A _ alpha pi hpi_mul hpi_one
    constructor
    · intro hequiv
      have hdecomp_ex : ∀ p : P, ∃ n : N, E.i n = p * (s (E.q p))⁻¹ := by
        intro p
        apply (E.exact _).mp
        rw [map_mul, map_inv, hs, mul_inv_cancel]
      let decomp : P → N := fun p => Classical.choose (hdecomp_ex p)
      have hdecomp : ∀ p : P, E.i (decomp p) = p * (s (E.q p))⁻¹ :=
        fun p => Classical.choose_spec (hdecomp_ex p)
      have hdecomp_unique : ∀ (p : P) (n : N), E.i n = p * (s (E.q p))⁻¹ → decomp p = n := by
        intro p n hn
        exact E.inj ((hdecomp p).trans hn.symm)
      let piAct : P → A → A := fun p x => alpha.act (E.q p) x + pi (decomp p)
      refine ⟨piAct, ?_, ?_, ?_, ?_⟩
      · intro x
        have hd1 : decomp 1 = 1 := hdecomp_unique 1 1 (by simp)
        simp [piAct, hd1, hpi_one, alpha.map_one]
      · intro p₁ p₂ x
        let n₁ := decomp p₁
        let n₂ := decomp p₂
        have hp₁ : p₁ = E.i n₁ * s (E.q p₁) := by
          calc
            p₁ = p₁ * (s (E.q p₁))⁻¹ * s (E.q p₁) := by group
            _ = E.i n₁ * s (E.q p₁) := by rw [← hdecomp p₁]
        have hp₂ : p₂ = E.i n₂ * s (E.q p₂) := by
          calc
            p₂ = p₂ * (s (E.q p₂))⁻¹ * s (E.q p₂) := by group
            _ = E.i n₂ * s (E.q p₂) := by rw [← hdecomp p₂]
        obtain ⟨n₂', hn₂', _⟩ := exists_unique_conj E (s (E.q p₁)) n₂
        have hdecomp_mul : decomp (p₁ * p₂) = n₁ * n₂' := by
          apply hdecomp_unique
          rw [map_mul, hn₂', map_mul E.q, map_mul s]
          calc
            E.i n₁ * (s (E.q p₁) * E.i n₂ * (s (E.q p₁))⁻¹)
                = (E.i n₁ * s (E.q p₁)) * (E.i n₂ * s (E.q p₂)) * (s (E.q p₁) * s (E.q p₂))⁻¹ := by
                    rw [mul_inv_rev]; group
            _ = p₁ * p₂ * (s (E.q p₁) * s (E.q p₂))⁻¹ := by rw [← hp₁, ← hp₂]
        dsimp only [piAct]
        rw [map_mul E.q, hdecomp_mul, hpi_mul, hequiv (E.q p₁) n₂ n₂' hn₂',
          alpha.map_mul, alpha.map_add, add_comm (pi n₁) (alpha.act (E.q p₁) (pi n₂)),
          ← add_assoc]
      · intro n x
        have hqn : E.q (E.i n) = 1 := (E.exact (E.i n)).mpr ⟨n, rfl⟩
        have hdn : decomp (E.i n) = n := by
          apply hdecomp_unique
          rw [hqn, map_one, inv_one, mul_one]
        dsimp only [piAct]
        rw [hqn, alpha.map_one, hdn]
      · intro g x
        have hds : decomp (s g) = 1 := by
          apply hdecomp_unique
          rw [hs g, mul_inv_cancel, map_one]
        dsimp only [piAct]
        rw [hs g, hds, hpi_one, add_zero]
    · rintro ⟨piAct, h1, hmul, hgeom, hsec⟩ g n n' hc
      let F : EtaleCoverFiber E s A :=
        ⟨alpha, pi, hpi_mul, hpi_one, piAct, h1, hmul, hgeom, hsec⟩
      exact fiber_conj_eq E s hs F g (s g) n n' (hs g) hc

/-! ### Part 2: Inverse limit Tate module `T_ℓ = lim_← A_k` and Kummer 1-cocycle -/

private lemma tateLimit_ext {N P G : Type*} [Group N] [Group P] [Group G]
    {E : ShortExactSeq N P G} {s : G →* P} {T : TateSystem E s}
    {t₁ t₂ : TateLimit T} (h : ∀ k, t₁.val k = t₂.val k) : t₁ = t₂ := by
  cases t₁
  cases t₂
  congr
  exact funext h

private theorem prove_part2 : Part2 := by
  intro N P G _ _ _ E s T hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `tateAlpha` respects `tateAdd`
    intro g t₁ t₂
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    exact (T.fiber k).alpha.map_add g (t₁.val k) (t₂.val k)
  · -- `tateAlpha` respects identity
    intro t
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    exact (T.fiber k).alpha.map_one (t.val k)
  · -- `tateAlpha` respects multiplication
    intro g₁ g₂ t
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    exact (T.fiber k).alpha.map_mul g₁ g₂ (t.val k)
  · -- Exact identification on `T_ℓ` for any lift `p` of `g`
    intro g p n n' hp hc
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    exact fiber_conj_eq E s hs (T.fiber k) g p n n' hp hc
  · -- Uniqueness on the `ℓ`-adic quotient when `tatePi T` is surjective
    intro hsurj rhoL hrho g t
    obtain ⟨n, rfl⟩ := hsurj t
    obtain ⟨n', hn', _⟩ := exists_unique_conj E (s g) n
    rw [hrho g n n' hn']
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    exact fiber_conj_eq E s hs (T.fiber k) g (s g) n n' (hs g) hn'
  · -- Kummer 1-cocycle identity for change of section `s ↦ s'`
    intro s' _ g₁ g₂ c₁ c₂ c₁₂ hc₁ hc₂ hc₁₂
    obtain ⟨c₂', hc₂', _⟩ := exists_unique_conj E (s g₁) c₂
    have heq : E.i c₁₂ = E.i (c₁ * c₂') := by
      rw [hc₁₂, map_mul s', map_mul s, mul_inv_rev, map_mul E.i, hc₁, hc₂']
      calc
        s' g₁ * s' g₂ * ((s g₂)⁻¹ * (s g₁)⁻¹)
            = (s' g₁ * (s g₁)⁻¹) * (s g₁ * (s' g₂ * (s g₂)⁻¹) * (s g₁)⁻¹) := by group
        _ = (s' g₁ * (s g₁)⁻¹) * (s g₁ * E.i c₂ * (s g₁)⁻¹) := by rw [← hc₂]
    have hc12_eq : c₁₂ = c₁ * c₂' := E.inj heq
    apply tateLimit_ext
    intro k
    let _ := T.instAdd k
    change (T.fiber k).pi c₁₂ =
      (T.fiber k).pi c₁ + (T.fiber k).alpha.act g₁ ((T.fiber k).pi c₂)
    rw [hc12_eq, (T.fiber k).pi_mul,
      fiber_conj_eq E s hs (T.fiber k) g₁ (s g₁) c₂ c₂' (hs g₁) hc₂']

/-! ### Part 3: Concrete arithmetic realization on `T_ℓ = lim_← (ℤ/ℓ^kℤ)²` with `G = ℤ/2ℤ` -/

private lemma modPair_ext {m : Nat} {a b : ModPair m} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a
  cases b
  simp only [ModPair.mk.injEq]
  exact ⟨hx, hy⟩

private def modAdd (m : Nat) (hm : 0 < m) (a b : ModPair m) : ModPair m :=
  ⟨(a.x + b.x) % m, (a.y + b.y) % m, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

private def modZero (m : Nat) (hm : 0 < m) : ModPair m :=
  ⟨0, 0, hm, hm⟩

private def modNeg (m : Nat) (hm : 0 < m) (a : ModPair m) : ModPair m :=
  ⟨(m - a.x) % m, (m - a.y) % m, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

private lemma nat_neg_add_mod (m a : Nat) (ha : a < m) : ((m - a) % m + a) % m = 0 := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt ha), Nat.mod_self]

private lemma mod_unique_inv {m A B C : Nat} (hA : A < m) (hB : B < m) (hC : C < m)
    (h1 : (A + C) % m = 0) (h2 : (B + C) % m = 0) : A = B := by
  by_cases hC0 : C = 0
  · rw [hC0, Nat.add_zero, Nat.mod_eq_of_lt hA] at h1
    rw [hC0, Nat.add_zero, Nat.mod_eq_of_lt hB] at h2
    exact h1.trans h2.symm
  · have hCpos : 0 < C := Nat.pos_of_ne_zero hC0
    have hAC : A + C = m := by
      have hdvd : m ∣ A + C := Nat.dvd_of_mod_eq_zero h1
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq, hq1, Nat.mul_one]
    have hBC : B + C = m := by
      have hdvd : m ∣ B + C := Nat.dvd_of_mod_eq_zero h2
      rcases hdvd with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      rw [hq, hq1, Nat.mul_one]
    omega

private lemma modAdd_assoc (m : Nat) (hm : 0 < m) (a b c : ModPair m) :
    modAdd m hm (modAdd m hm a b) c = modAdd m hm a (modAdd m hm b c) := by
  apply modPair_ext <;>
    simp only [modAdd, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma modAdd_zero_left (m : Nat) (hm : 0 < m) (a : ModPair m) :
    modAdd m hm (modZero m hm) a = a := by
  apply modPair_ext
  · simp only [modAdd, modZero, Nat.zero_add, Nat.mod_eq_of_lt a.hx]
  · simp only [modAdd, modZero, Nat.zero_add, Nat.mod_eq_of_lt a.hy]

private lemma modAdd_zero_right (m : Nat) (hm : 0 < m) (a : ModPair m) :
    modAdd m hm a (modZero m hm) = a := by
  apply modPair_ext
  · simp only [modAdd, modZero, Nat.add_zero, Nat.mod_eq_of_lt a.hx]
  · simp only [modAdd, modZero, Nat.add_zero, Nat.mod_eq_of_lt a.hy]

private lemma modAdd_comm (m : Nat) (hm : 0 < m) (a b : ModPair m) :
    modAdd m hm a b = modAdd m hm b a := by
  apply modPair_ext <;> simp only [modAdd, Nat.add_comm]

private lemma modAdd_neg_left (m : Nat) (hm : 0 < m) (a : ModPair m) :
    modAdd m hm (modNeg m hm a) a = modZero m hm := by
  apply modPair_ext
  · exact nat_neg_add_mod m a.x a.hx
  · exact nat_neg_add_mod m a.y a.hy

private def modProj (ℓ k : Nat) (hℓ : 0 < ℓ) (a : ModPair (ℓ ^ (k + 1))) : ModPair (ℓ ^ k) :=
  ⟨a.x % ℓ ^ k, a.y % ℓ ^ k, Nat.mod_lt _ (Nat.pow_pos hℓ), Nat.mod_lt _ (Nat.pow_pos hℓ)⟩

private lemma modProj_mod (ℓ k n : Nat) : (n % ℓ ^ (k + 1)) % ℓ ^ k = n % ℓ ^ k := by
  have hdvd : ℓ ^ k ∣ ℓ ^ (k + 1) := ⟨ℓ, by rw [Nat.pow_succ]⟩
  exact Nat.mod_mod_of_dvd n hdvd

private def modConj (m : Nat) (hm : 0 < m) (b : Bool) (a : ModPair m) : ModPair m :=
  if b then ⟨a.x, (m - a.y) % m, a.hx, Nat.mod_lt _ hm⟩ else a

private lemma modConj_add (m : Nat) (hm : 0 < m) (b : Bool) (u v : ModPair m) :
    modConj m hm b (modAdd m hm u v) = modAdd m hm (modConj m hm b u) (modConj m hm b v) := by
  cases b
  · rfl
  · apply modPair_ext
    · rfl
    · simp only [modConj, modAdd, ↓reduceIte]
      have h1 : ((m - (u.y + v.y) % m) % m + (u.y + v.y) % m) % m = 0 :=
        nat_neg_add_mod m ((u.y + v.y) % m) (Nat.mod_lt _ hm)
      have h2 : (((m - u.y) % m + (m - v.y) % m) % m + (u.y + v.y) % m) % m = 0 := by
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
        have hsum : (m - u.y) % m + (m - v.y) % m + (u.y + v.y) =
            ((m - u.y) % m + u.y) + ((m - v.y) % m + v.y) := by omega
        rw [hsum, Nat.add_mod, nat_neg_add_mod m u.y u.hy, nat_neg_add_mod m v.y v.hy]
        simp
      exact mod_unique_inv (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) h1 h2

private lemma modConj_invol (m : Nat) (hm : 0 < m) (b : Bool) (a : ModPair m) :
    modConj m hm b (modConj m hm b a) = a := by
  cases b
  · rfl
  · apply modPair_ext
    · rfl
    · simp only [modConj, ↓reduceIte]
      have hy : a.y < m := a.hy
      by_cases hy0 : a.y = 0
      · simp [hy0]
      · have hlt : m - a.y < m := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (Nat.le_of_lt hy), Nat.mod_eq_of_lt hy]

private lemma nat_neg_proj (ℓ k y : Nat) (hℓ : 0 < ℓ) (hy : y < ℓ ^ (k + 1)) :
    ((ℓ ^ (k + 1) - y) % ℓ ^ (k + 1)) % ℓ ^ k = (ℓ ^ k - y % ℓ ^ k) % ℓ ^ k := by
  rw [modProj_mod]
  have hm0 : 0 < ℓ ^ k := Nat.pow_pos hℓ
  have hdiv : ℓ ^ (k + 1) = ℓ ^ k * ℓ := Nat.pow_succ ℓ k
  have h1 : ((ℓ ^ (k + 1) - y) % ℓ ^ k + y % ℓ ^ k) % ℓ ^ k = 0 := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.sub_add_cancel (Nat.le_of_lt hy),
      hdiv, Nat.mul_mod_right]
  have h2 : ((ℓ ^ k - y % ℓ ^ k) % ℓ ^ k + y % ℓ ^ k) % ℓ ^ k = 0 :=
    nat_neg_add_mod (ℓ ^ k) (y % ℓ ^ k) (Nat.mod_lt _ hm0)
  exact mod_unique_inv (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) h1 h2

private lemma modProj_conj (ℓ k : Nat) (hℓ : 0 < ℓ) (b : Bool) (a : ModPair (ℓ ^ (k + 1))) :
    modProj ℓ k hℓ (modConj (ℓ ^ (k + 1)) (Nat.pow_pos hℓ) b a) =
      modConj (ℓ ^ k) (Nat.pow_pos hℓ) b (modProj ℓ k hℓ a) := by
  cases b
  · rfl
  · apply modPair_ext
    · rfl
    · exact nat_neg_proj ℓ k a.y hℓ a.hy

private theorem prove_part3 : Part3 := by
  intro ℓ hℓ3
  have hℓ : 0 < ℓ := by omega
  let mkAddComm : ∀ (m : Nat) (hm : 0 < m), AddCommGroup (ModPair m) := fun m hm =>
    { add := modAdd m hm
      zero := modZero m hm
      neg := modNeg m hm
      nsmul := @nsmulRec (ModPair m) ⟨modZero m hm⟩ ⟨modAdd m hm⟩
      zsmul := @zsmulRec (ModPair m) ⟨modZero m hm⟩ ⟨modAdd m hm⟩ ⟨modNeg m hm⟩
        (@nsmulRec (ModPair m) ⟨modZero m hm⟩ ⟨modAdd m hm⟩)
      add_assoc := modAdd_assoc m hm
      zero_add := modAdd_zero_left m hm
      add_zero := modAdd_zero_right m hm
      add_comm := modAdd_comm m hm
      neg_add_cancel := modAdd_neg_left m hm }
  let boolGroup : Group Bool :=
    { mul := xor
      one := false
      inv := id
      mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
      one_mul := fun a => by cases a <;> rfl
      mul_one := fun a => by cases a <;> rfl
      inv_mul_cancel := fun a => by cases a <;> rfl }
  let N : Type := { f : ∀ k : Nat, ModPair (ℓ ^ k) // ∀ k, modProj ℓ k hℓ (f (k + 1)) = f k }
  let nAdd : N → N → N := fun f g =>
    ⟨fun k => modAdd (ℓ ^ k) (Nat.pow_pos hℓ) (f.val k) (g.val k), fun k => by
      apply modPair_ext
      · have hf : (f.val (k + 1)).x % ℓ ^ k = (f.val k).x := congrArg ModPair.x (f.property k)
        have hg : (g.val (k + 1)).x % ℓ ^ k = (g.val k).x := congrArg ModPair.x (g.property k)
        show ((f.val (k + 1)).x + (g.val (k + 1)).x) % ℓ ^ (k + 1) % ℓ ^ k =
          ((f.val k).x + (g.val k).x) % ℓ ^ k
        rw [modProj_mod, Nat.add_mod, hf, hg]
      · have hf : (f.val (k + 1)).y % ℓ ^ k = (f.val k).y := congrArg ModPair.y (f.property k)
        have hg : (g.val (k + 1)).y % ℓ ^ k = (g.val k).y := congrArg ModPair.y (g.property k)
        show ((f.val (k + 1)).y + (g.val (k + 1)).y) % ℓ ^ (k + 1) % ℓ ^ k =
          ((f.val k).y + (g.val k).y) % ℓ ^ k
        rw [modProj_mod, Nat.add_mod, hf, hg]⟩
  let nOne : N := ⟨fun k => modZero (ℓ ^ k) (Nat.pow_pos hℓ), fun k => by
    apply modPair_ext <;> simp [modProj, modZero]⟩
  let nInv : N → N := fun f =>
    ⟨fun k => modNeg (ℓ ^ k) (Nat.pow_pos hℓ) (f.val k), fun k => by
      have hf := f.property k
      apply modPair_ext
      · have hfx : (f.val (k + 1)).x % ℓ ^ k = (f.val k).x := congrArg ModPair.x hf
        show ((ℓ ^ (k + 1) - (f.val (k + 1)).x) % ℓ ^ (k + 1)) % ℓ ^ k =
          (ℓ ^ k - (f.val k).x) % ℓ ^ k
        rw [nat_neg_proj ℓ k (f.val (k + 1)).x hℓ (f.val (k + 1)).hx, hfx]
      · have hfy : (f.val (k + 1)).y % ℓ ^ k = (f.val k).y := congrArg ModPair.y hf
        show ((ℓ ^ (k + 1) - (f.val (k + 1)).y) % ℓ ^ (k + 1)) % ℓ ^ k =
          (ℓ ^ k - (f.val k).y) % ℓ ^ k
        rw [nat_neg_proj ℓ k (f.val (k + 1)).y hℓ (f.val (k + 1)).hy, hfy]⟩
  let nGroup : Group N :=
    { mul := nAdd
      one := nOne
      inv := nInv
      mul_assoc := fun a b c => Subtype.ext (funext fun k =>
        modAdd_assoc (ℓ ^ k) (Nat.pow_pos hℓ) (a.val k) (b.val k) (c.val k))
      one_mul := fun a => Subtype.ext (funext fun k =>
        modAdd_zero_left (ℓ ^ k) (Nat.pow_pos hℓ) (a.val k))
      mul_one := fun a => Subtype.ext (funext fun k =>
        modAdd_zero_right (ℓ ^ k) (Nat.pow_pos hℓ) (a.val k))
      inv_mul_cancel := fun a => Subtype.ext (funext fun k =>
        modAdd_neg_left (ℓ ^ k) (Nat.pow_pos hℓ) (a.val k)) }
  let tauN : Bool → N → N := fun b f =>
    ⟨fun k => modConj (ℓ ^ k) (Nat.pow_pos hℓ) b (f.val k), fun k => by
      rw [modProj_conj, f.property k]⟩
  have htauN_mul : ∀ b f g, tauN b (nAdd f g) = nAdd (tauN b f) (tauN b g) := by
    intro b f g
    apply Subtype.ext; funext k
    exact modConj_add (ℓ ^ k) (Nat.pow_pos hℓ) b (f.val k) (g.val k)
  have htauN_one : ∀ b, tauN b nOne = nOne := by
    intro b
    apply Subtype.ext; funext k
    cases b
    · rfl
    · apply modPair_ext <;> simp [tauN, modConj, nOne, modZero]
  have htauN_comp : ∀ b₁ b₂ f, tauN (xor b₁ b₂) f = tauN b₁ (tauN b₂ f) := by
    intro b₁ b₂ f
    apply Subtype.ext; funext k
    cases b₁ <;> cases b₂
    · rfl
    · rfl
    · rfl
    · exact (modConj_invol (ℓ ^ k) (Nat.pow_pos hℓ) true (f.val k)).symm
  let P : Type := N × Bool
  let pMul : P → P → P := fun x y => (nAdd x.1 (tauN x.2 y.1), xor x.2 y.2)
  let pOne : P := (nOne, false)
  let pInv : P → P := fun x => (tauN x.2 (nInv x.1), x.2)
  let pGroup : Group P :=
    { mul := pMul
      one := pOne
      inv := pInv
      div := fun x y => pMul x (pInv y)
      npow := @npowRec P ⟨pOne⟩ ⟨pMul⟩
      zpow := @zpowRec P ⟨pOne⟩ ⟨pMul⟩ ⟨pInv⟩ (@npowRec P ⟨pOne⟩ ⟨pMul⟩)
      mul_assoc := fun ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ => by
        apply Prod.ext
        · change nAdd (nAdd x1 (tauN x2 y1)) (tauN (xor x2 y2) z1) =
            nAdd x1 (tauN x2 (nAdd y1 (tauN y2 z1)))
          rw [htauN_mul, ← htauN_comp]
          exact nGroup.mul_assoc x1 (tauN x2 y1) (tauN (xor x2 y2) z1)
        · cases x2 <;> cases y2 <;> cases z2 <;> rfl
      one_mul := fun ⟨x1, x2⟩ => by
        apply Prod.ext
        · exact nGroup.one_mul x1
        · cases x2 <;> rfl
      mul_one := fun ⟨x1, x2⟩ => by
        apply Prod.ext
        · change nAdd x1 (tauN x2 nOne) = x1
          rw [htauN_one]
          exact nGroup.mul_one x1
        · cases x2 <;> rfl
      inv_mul_cancel := fun ⟨x1, x2⟩ => by
        apply Prod.ext
        · change nAdd (tauN x2 (nInv x1)) (tauN x2 x1) = nOne
          rw [← htauN_mul]
          have hcan : nAdd (nInv x1) x1 = nOne := nGroup.inv_mul_cancel x1
          rw [hcan, htauN_one]
        · cases x2 <;> rfl }
  let _ : Group N := nGroup
  let _ : Group P := pGroup
  let _ : Group Bool := boolGroup
  let iHom : N →* P :=
    { toFun := fun n => (n, false)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let qHom : P →* Bool :=
    { toFun := Prod.snd
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let E : ShortExactSeq N P Bool :=
    { i := iHom
      q := qHom
      inj := fun _ _ h => congrArg Prod.fst h
      surj := fun b => ⟨(nOne, b), rfl⟩
      exact := fun x => by
        constructor
        · intro hx
          refine ⟨x.1, ?_⟩
          exact Prod.ext rfl hx.symm
        · rintro ⟨n, rfl⟩; rfl }
  let s₀ : Bool →* P :=
    { toFun := fun b => (nOne, b)
      map_one' := rfl
      map_mul' := fun b₁ b₂ => by
        apply Prod.ext
        · change nOne = nAdd nOne (tauN b₁ nOne)
          rw [htauN_one]
          exact (nGroup.one_mul nOne).symm
        · rfl }
  -- Non-trivial 1-cocycle `t₀ = (0, 1 mod ℓ^k) ∈ N` satisfying `t₀ + τ(t₀) = 0`.
  let t₀ : N :=
    ⟨fun k => ⟨0, 1 % ℓ ^ k, Nat.pow_pos hℓ, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩, fun k => by
      apply modPair_ext
      · simp [modProj]
      · simp [modProj, modProj_mod]⟩
  have ht₀_cancel : nAdd t₀ (tauN true t₀) = nOne := by
    apply Subtype.ext; funext k
    apply modPair_ext
    · simp [nAdd, tauN, t₀, nOne, modAdd, modConj, modZero]
    · simp only [nAdd, tauN, t₀, nOne, modAdd, modConj, modZero, ↓reduceIte]
      rw [Nat.add_comm]
      exact nat_neg_add_mod (ℓ ^ k) (1 % ℓ ^ k) (Nat.mod_lt _ (Nat.pow_pos hℓ))
  let s₁ : Bool →* P :=
    { toFun := fun b => if b then (t₀, true) else (nOne, false)
      map_one' := rfl
      map_mul' := fun b₁ b₂ => by
        cases b₁ <;> cases b₂
        · apply Prod.ext
          · exact (nGroup.one_mul nOne).symm
          · rfl
        · apply Prod.ext
          · exact (nGroup.one_mul t₀).symm
          · rfl
        · apply Prod.ext
          · change t₀ = nAdd t₀ (tauN true nOne)
            rw [htauN_one]
            exact (nGroup.mul_one t₀).symm
          · rfl
        · apply Prod.ext
          · exact ht₀_cancel.symm
          · rfl }
  let T : TateSystem E s₀ :=
    { A := fun k => ModPair (ℓ ^ k)
      instAdd := fun k => mkAddComm (ℓ ^ k) (Nat.pow_pos hℓ)
      fiber := fun k =>
        let _ := mkAddComm (ℓ ^ k) (Nat.pow_pos hℓ)
        { alpha :=
            { act := modConj (ℓ ^ k) (Nat.pow_pos hℓ)
              map_add := modConj_add (ℓ ^ k) (Nat.pow_pos hℓ)
              map_one := fun _ => rfl
              map_mul := fun b₁ b₂ x => by
                cases b₁ <;> cases b₂
                · rfl
                · rfl
                · rfl
                · exact (modConj_invol (ℓ ^ k) (Nat.pow_pos hℓ) true x).symm }
          pi := fun n => n.val k
          pi_mul := fun _ _ => rfl
          pi_one := rfl
          piAct := fun p x =>
            modAdd (ℓ ^ k) (Nat.pow_pos hℓ) (modConj (ℓ ^ k) (Nat.pow_pos hℓ) p.2 x) (p.1.val k)
          piAct_one := fun x =>
            modAdd_zero_right (ℓ ^ k) (Nat.pow_pos hℓ) x
          piAct_mul := fun p₁ p₂ x => by
            show modAdd (ℓ ^ k) (Nat.pow_pos hℓ)
                (modConj (ℓ ^ k) (Nat.pow_pos hℓ) (xor p₁.2 p₂.2) x)
                (modAdd (ℓ ^ k) (Nat.pow_pos hℓ) (p₁.1.val k)
                  (modConj (ℓ ^ k) (Nat.pow_pos hℓ) p₁.2 (p₂.1.val k))) =
              modAdd (ℓ ^ k) (Nat.pow_pos hℓ)
                (modConj (ℓ ^ k) (Nat.pow_pos hℓ) p₁.2
                  (modAdd (ℓ ^ k) (Nat.pow_pos hℓ)
                    (modConj (ℓ ^ k) (Nat.pow_pos hℓ) p₂.2 x) (p₂.1.val k)))
                (p₁.1.val k)
            have hcomp : modConj (ℓ ^ k) (Nat.pow_pos hℓ) (xor p₁.2 p₂.2) x =
                modConj (ℓ ^ k) (Nat.pow_pos hℓ) p₁.2 (modConj (ℓ ^ k) (Nat.pow_pos hℓ) p₂.2 x) := by
              cases p₁.2 <;> cases p₂.2
              · rfl
              · rfl
              · rfl
              · exact (modConj_invol (ℓ ^ k) (Nat.pow_pos hℓ) true x).symm
            rw [hcomp, modConj_add, modAdd_comm (ℓ ^ k) (Nat.pow_pos hℓ) (p₁.1.val k),
              ← modAdd_assoc]
          piAct_geom := fun _ _ => rfl
          piAct_sec := fun g x =>
            modAdd_zero_right (ℓ ^ k) (Nat.pow_pos hℓ)
              (modConj (ℓ ^ k) (Nat.pow_pos hℓ) g x) }
      proj := fun k => modProj ℓ k hℓ
      proj_add := fun k x y => by
        change modProj ℓ k hℓ (modAdd (ℓ ^ (k + 1)) (Nat.pow_pos hℓ) x y) =
          modAdd (ℓ ^ k) (Nat.pow_pos hℓ) (modProj ℓ k hℓ x) (modProj ℓ k hℓ y)
        apply modPair_ext <;> simp [modProj, modAdd, modProj_mod, Nat.add_mod]
      proj_alpha := fun k b x => modProj_conj ℓ k hℓ b x
      proj_pi := fun k n => n.property k }
  have hsurj : Function.Surjective (tatePi T) := by
    intro t
    refine ⟨⟨t.val, t.compat⟩, ?_⟩
    apply tateLimit_ext
    intro k
    rfl
  have hs₀_sec : ∀ b : Bool, E.q (s₀ b) = b := fun _ => rfl
  have hs₁_sec : ∀ b : Bool, E.q (s₁ b) = b := fun b => by cases b <;> rfl
  have ht₀_ne : tatePi T t₀ ≠ tatePi T 1 := by
    intro h
    have hk1 := congrArg (fun u : TateLimit T => (u.val 1).y) h
    have h1lt : 1 < ℓ ^ 1 := by simp; omega
    simp only [tatePi, T, t₀, Nat.mod_eq_of_lt h1lt] at hk1
    change 1 = 0 at hk1
    omega
  refine ⟨N, P, Bool, nGroup, pGroup, boolGroup, E, s₀, s₁, T,
    hs₀_sec, hs₁_sec, fun _ => rfl, hsurj, ?_, ?_, ?_⟩
  · -- Distinct sections `s₀ true ≠ s₁ true` with non-trivial 1-cocycle `t₀`
    refine ⟨true, ?_, t₀, ?_, ht₀_ne⟩
    · intro h
      have hfst : nOne = t₀ := congrArg Prod.fst h
      apply ht₀_ne
      rw [← hfst]
      rfl
    · unfold IsSectionDiff
      apply Prod.ext
      · change t₀ = nAdd t₀ (tauN true (tauN true (nInv nOne)))
        have hinv1 : nInv nOne = nOne := by
          apply Subtype.ext; funext k
          apply modPair_ext <;> simp [nInv, nOne, modNeg, modZero]
        rw [hinv1, htauN_one, htauN_one]
        exact (nGroup.mul_one t₀).symm
      · rfl
  · -- Non-trivial Galois action on `T_ℓ` at `ℓ ≥ 3`
    refine ⟨true, tatePi T t₀, ?_⟩
    intro h
    have hk1 := congrArg (fun u : TateLimit T => (u.val 1).y) h
    have h1lt : 1 < ℓ ^ 1 := by simp; omega
    have hsublt : ℓ ^ 1 - 1 < ℓ ^ 1 := by simp; omega
    simp only [tateAlpha, tatePi, T, t₀, modConj, ↓reduceIte,
      Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hsublt] at hk1
    simp only [Nat.pow_one] at hk1
    omega
  · -- Both sections induce the exact same Galois action `tateAlpha T`
    intro g n n₀ n₁ h0 h1
    constructor
    · apply tateLimit_ext; intro k
      let _ := T.instAdd k
      exact fiber_conj_eq E s₀ hs₀_sec (T.fiber k) g (s₀ g) n n₀ (hs₀_sec g) h0
    · apply tateLimit_ext; intro k
      let _ := T.instAdd k
      exact fiber_conj_eq E s₀ hs₀_sec (T.fiber k) g (s₁ g) n n₁ (hs₁_sec g) h1

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_141021.main :=
  ⟨OMA.prove_part1, OMA.prove_part2, OMA.prove_part3⟩
