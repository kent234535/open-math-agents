import OMAStatements.S_mo_314423

open OMA.S_mo_314423

/-! ### Constructive Fin pigeonhole and inverse -/

private def finRemove {k : ℕ} (a : Fin (k + 1)) : {x : Fin (k + 1) // x ≠ a} ≃ Fin k where
  toFun x :=
    if h : x.1.1 < a.1 then ⟨x.1.1, by omega⟩
    else ⟨x.1.1 - 1, by have hne : x.1.1 ≠ a.1 := fun heq => x.2 (Fin.ext heq); omega⟩
  invFun j :=
    if h : j.1 < a.1 then
      ⟨⟨j.1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
    else
      ⟨⟨j.1 + 1, by omega⟩, fun heq => by have := congrArg Fin.val heq; dsimp at this; omega⟩
  left_inv x := by
    apply Subtype.ext; apply Fin.ext; dsimp
    by_cases h : x.1.1 < a.1
    · simp [h]
    · have hne : x.1.1 ≠ a.1 := fun heq => x.2 (Fin.ext heq)
      have h' : ¬(x.1.1 - 1 < a.1) := by omega
      simp [h, h']; omega
  right_inv j := by
    apply Fin.ext; dsimp
    by_cases h : j.1 < a.1
    · simp [h]
    · have h' : ¬(j.1 + 1 < a.1) := by omega
      simp [h, h']

private lemma no_surj_lt : ∀ (N M : ℕ), N < M → ¬ ∃ f : Fin N → Fin M, Function.Surjective f := by
  intro N
  induction N with
  | zero =>
    intro M hM ⟨f, hf⟩
    obtain ⟨x, _⟩ := hf ⟨0, hM⟩
    exact Fin.elim0 x
  | succ N ih =>
    intro M hM ⟨f, hf⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hM' : 0 < M' := by omega
    let y₀ : Fin (M' + 1) := f (Fin.last N)
    let g : Fin N → Fin M' := fun x =>
      if h : f x.castSucc = y₀ then ⟨0, hM'⟩ else finRemove y₀ ⟨f x.castSucc, h⟩
    refine ih M' (by omega) ⟨g, ?_⟩
    intro z
    obtain ⟨x, hx⟩ := hf ((finRemove y₀).symm z).1
    have hx_ne : x ≠ Fin.last N := by
      intro heq
      subst heq
      exact ((finRemove y₀).symm z).2 hx.symm
    let x' : Fin N := ⟨x.1, by have := x.2; have : x.1 ≠ N := fun h => hx_ne (Fin.ext h); omega⟩
    refine ⟨x', ?_⟩
    have hcast : x'.castSucc = x := Fin.ext rfl
    have hne : f x'.castSucc ≠ y₀ := by rw [hcast, hx]; exact ((finRemove y₀).symm z).2
    dsimp [g]
    rw [dif_neg hne]
    have hsub : (⟨f x'.castSucc, hne⟩ : {y : Fin (M' + 1) // y ≠ y₀}) = (finRemove y₀).symm z :=
      Subtype.ext (show f x'.castSucc = ((finRemove y₀).symm z).1 by rw [hcast, hx])
    rw [hsub, Equiv.apply_symm_apply]

private lemma fin_surj_implies_inj {N : ℕ} (f : Fin N → Fin N) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro a b hab
  by_contra hne
  obtain ⟨N', hN⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by have := a.2; omega⟩
  subst hN
  refine no_surj_lt N' (N' + 1) (Nat.lt_succ_self N') ⟨fun j => f ((finRemove b).symm j).1, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hf y
  by_cases hxb : x = b
  · refine ⟨finRemove b ⟨a, hne⟩, ?_⟩
    dsimp
    rw [Equiv.symm_apply_apply]
    exact hab.trans (hxb ▸ hx)
  · refine ⟨finRemove b ⟨x, hxb⟩, ?_⟩

    dsimp
    rw [Equiv.symm_apply_apply]
    exact hx

private def finFindPreAux {n : ℕ} (f : Fin n → Fin n) (y : Fin n) :
    (k : ℕ) → k ≤ n → Fin n → Fin n
  | 0, _, d => d
  | k + 1, hk, d =>
    if f ⟨k, by omega⟩ = y then ⟨k, by omega⟩ else finFindPreAux f y k (by omega) d

private lemma finFindPreAux_spec {n : ℕ} (f : Fin n → Fin n) (y : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (d : Fin n),
      (∃ x : Fin n, x.1 < k ∧ f x = y) → f (finFindPreAux f y k hk d) = y := by
  intro k
  induction k with
  | zero =>
    intro _ _ ⟨x, hx, _⟩
    omega
  | succ k ih =>
    intro hk d ⟨x, hx, hfx⟩
    dsimp [finFindPreAux]
    by_cases h : f ⟨k, by omega⟩ = y
    · rw [if_pos h]; exact h
    · rw [if_neg h]
      refine ih (by omega) d ⟨x, ?_, hfx⟩
      have hxk : x.1 ≠ k := fun heq => h (by
        have : (⟨k, by omega⟩ : Fin n) = x := Fin.ext heq.symm
        rw [this]; exact hfx)
      omega

private def permOfBijective {n : ℕ} (f : Fin n → Fin n)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Equiv.Perm (Fin n) where
  toFun := f
  invFun y :=
    match n with
    | 0 => Fin.elim0 y
    | _ + 1 => finFindPreAux f y _ (le_refl _) y
  left_inv x := by
    cases n with
    | zero => exact Fin.elim0 x
    | succ m =>
      apply hinj
      exact finFindPreAux_spec f (f x) (m + 1) (le_refl _) (f x) ⟨x, x.2, rfl⟩
  right_inv y := by
    cases n with
    | zero => exact Fin.elim0 y
    | succ m =>
      obtain ⟨x, hx⟩ := hsurj y
      exact finFindPreAux_spec f y (m + 1) (le_refl _) y ⟨x, x.2, hx⟩

private lemma fin_succ_inj {n : ℕ} {a b : Fin n} (h : a.succ = b.succ) : a = b := by
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp [Fin.succ] at this
  omega

/-! ### Basic lemmas on `rot`, `stdCycle`, `extendPerm`, `conjAct` -/

private lemma rot_apply_val {n : ℕ} (x : Fin (n + 1)) :
    (rot n x).1 = if x.1 = 0 then n else x.1 - 1 := by
  change (if h : x.1 = 0 then (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) else ⟨x.1 - 1, by omega⟩).1 = _
  split_ifs <;> rfl

private lemma rot_symm_apply_val {n : ℕ} (x : Fin (n + 1)) :
    ((rot n).symm x).1 = if x.1 = n then 0 else x.1 + 1 := by
  change (if h : x.1 = n then (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) else ⟨x.1 + 1, by omega⟩).1 = _
  split_ifs <;> rfl

private lemma stdCycle_val {n : ℕ} (x : Fin (n + 1)) :
    (stdCycle n x).1 = (x.1 + 1) % (n + 1) := by
  change ((rot n).symm x).1 = _
  rw [rot_symm_apply_val]
  by_cases h : x.1 = n
  · rw [if_pos h, h]; simp
  · rw [if_neg h]
    have hlt : x.1 + 1 < n + 1 := by omega
    exact (Nat.mod_eq_of_lt hlt).symm

private lemma stdCycle_pow_val (n k : ℕ) (x : Fin (n + 1)) :
    ((stdCycle n ^ k) x).1 = (x.1 + k) % (n + 1) := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, stdCycle_val, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma stdCycle_pow_self (n : ℕ) : stdCycle n ^ (n + 1) = 1 := by
  ext x
  rw [stdCycle_pow_val]
  simp [Nat.mod_eq_of_lt x.2]

private lemma rot_pow_self (n : ℕ) : rot n ^ (n + 1) = 1 := by
  have h : rot n = (stdCycle n)⁻¹ := rfl
  rw [h, inv_pow, stdCycle_pow_self, inv_one]

private lemma extendPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPerm σ 0 = 0 := by
  apply Fin.ext
  change (if h : (0 : Fin (n + 1)).1 = 0 then (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    else (σ ⟨(0 : Fin (n + 1)).1 - 1, by omega⟩).succ).1 = 0
  simp

private lemma extendPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    extendPerm σ k.succ = (σ k).succ := by
  apply Fin.ext
  change (if h : k.succ.1 = 0 then (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
    else (σ ⟨k.succ.1 - 1, by omega⟩).succ).1 = (σ k).succ.1
  have h : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
  rw [dif_neg h]
  have hk : (⟨k.succ.1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [Fin.succ])
  rw [hk]

private lemma extendPerm_mul {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    extendPerm (π * σ) = extendPerm π * extendPerm σ := by
  ext x
  rw [Equiv.Perm.mul_apply]
  by_cases h : x.1 = 0
  · have hx : x = 0 := Fin.ext h
    subst hx
    simp [extendPerm_zero]
  · have hx : x = (⟨x.1 - 1, by omega⟩ : Fin n).succ := Fin.ext (by dsimp [Fin.succ]; omega)
    rw [hx, extendPerm_succ, extendPerm_succ, extendPerm_succ, Equiv.Perm.mul_apply]

private lemma conj_pow {α : Type*} (π c : Equiv.Perm α) (k : ℕ) :
    (π * c * π⁻¹) ^ k = π * c ^ k * π⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc, inv_mul_cancel_left]

private lemma permToCycle_pow_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (permToCycle σ ^ (k.1 + 1)) 0 = (σ k).succ := by
  unfold permToCycle
  rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have h0 : (extendPerm σ)⁻¹ 0 = 0 := by
    have : (extendPerm σ) 0 = 0 := extendPerm_zero σ
    exact (extendPerm σ).symm_apply_eq.mpr this.symm
  rw [h0]
  have hs : (stdCycle n ^ (k.1 + 1)) 0 = k.succ := by
    apply Fin.ext
    rw [stdCycle_pow_val]
    dsimp [Fin.succ]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [hs, extendPerm_succ]

/-! ### Full cycle properties -/

private lemma fullCycle_orb_inj {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c) :
    Function.Injective (fun k : Fin (n + 1) => (c ^ k.1) 0) :=
  fin_surj_implies_inj _ hc

private lemma fullCycle_pow_eq_one {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c) :
    c ^ (n + 1) = 1 := by
  have hinj := fullCycle_orb_inj hc
  obtain ⟨r, hr⟩ := hc ((c ^ (n + 1)) 0)
  have hr0 : r.1 = 0 := by
    by_contra hne
    have h1 : (c ^ (n + 1 - r.1)) 0 = 0 := by
      apply (c ^ r.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hadd : r.1 + (n + 1 - r.1) = n + 1 := by omega
      rw [hadd]
      exact hr.symm
    have hlt : n + 1 - r.1 < n + 1 := by omega
    have heq := hinj (a₁ := ⟨n + 1 - r.1, hlt⟩) (a₂ := ⟨0, Nat.zero_lt_succ n⟩)
      (by change (c ^ (n + 1 - r.1)) 0 = (c ^ 0) 0; simpa using h1)
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega
  have h0 : (c ^ (n + 1)) 0 = 0 := by
    rw [← hr, hr0, pow_zero]; rfl
  ext y
  obtain ⟨k, rfl⟩ := hc y
  have hcomm : c ^ (n + 1) * c ^ k.1 = c ^ k.1 * c ^ (n + 1) := by
    rw [← pow_add, ← pow_add]
    exact congrArg (fun m => c ^ m) (Nat.add_comm _ _)
  rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, h0]

private lemma fullCycle_pow_mod {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c)
    (k : ℕ) : c ^ k = c ^ (k % (n + 1)) := by
  have h1 := fullCycle_pow_eq_one hc
  have hdiv : k = (n + 1) * (k / (n + 1)) + k % (n + 1) := (Nat.div_add_mod k (n + 1)).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, h1, one_pow, one_mul]

private lemma fullCycle_conj {n : ℕ} (π c : Equiv.Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    IsFullCycle (conjAct π c) := by
  intro y
  obtain ⟨a, ha⟩ := hc (π⁻¹ 0)
  obtain ⟨b, hb⟩ := hc (π⁻¹ y)
  let k : ℕ := (b.1 + (n + 1) - a.1) % (n + 1)
  refine ⟨⟨k, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩, ?_⟩
  unfold conjAct
  rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ha]
  have hpow : (c ^ k) ((c ^ a.1) 0) = (c ^ ((k + a.1) % (n + 1))) 0 := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, fullCycle_pow_mod hc]
  change π ((c ^ k) ((c ^ a.1) 0)) = y
  rw [hpow]
  have hmod : (k + a.1) % (n + 1) = b.1 := by
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : b.1 + (n + 1) - a.1 + a.1 = b.1 + (n + 1) := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  rw [hmod, hb]
  exact π.apply_symm_apply y

private lemma permToCycle_full {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsFullCycle (permToCycle σ) := by
  have hstd : IsFullCycle (stdCycle n) := by
    intro y
    refine ⟨y, ?_⟩
    apply Fin.ext
    rw [stdCycle_pow_val]
    simp [Nat.mod_eq_of_lt y.2]
  exact fullCycle_conj (extendPerm σ) (stdCycle n) hstd

private lemma permToCycle_inj (n : ℕ) : Function.Injective (@permToCycle n) := by
  intro σ₁ σ₂ heq
  ext k
  have h1 := permToCycle_pow_zero σ₁ k
  have h2 := permToCycle_pow_zero σ₂ k
  rw [heq] at h1
  have hsucc : (σ₁ k).succ = (σ₂ k).succ := h1.symm.trans h2
  exact congrArg Fin.val (fin_succ_inj hsucc)

private lemma permToCycle_surj (n : ℕ) (c : Equiv.Perm (Fin (n + 1))) (hc : IsFullCycle c) :
    ∃ σ : Equiv.Perm (Fin n), permToCycle σ = c := by
  have hinj := fullCycle_orb_inj hc
  have hne0 : ∀ k : Fin n, ((c ^ (k.1 + 1)) 0).1 ≠ 0 := by
    intro k h0
    have heq : (c ^ k.succ.1) 0 = (c ^ (0 : Fin (n + 1)).1) 0 := Fin.ext (by simpa using h0)
    have hk := hinj (a₁ := k.succ) (a₂ := 0) heq
    have hval := congrArg Fin.val hk
    dsimp [Fin.succ] at hval
    omega
  let f : Fin n → Fin n := fun k => ⟨((c ^ (k.1 + 1)) 0).1 - 1, by
    have hlt := ((c ^ (k.1 + 1)) 0).2
    have hnz := hne0 k
    omega⟩
  have hf_succ : ∀ k : Fin n, (f k).succ = (c ^ (k.1 + 1)) 0 := by
    intro k
    apply Fin.ext
    dsimp [f, Fin.succ]
    have hnz := hne0 k
    omega
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hs : (c ^ k₁.succ.1) 0 = (c ^ k₂.succ.1) 0 := by
      change (c ^ (k₁.1 + 1)) 0 = (c ^ (k₂.1 + 1)) 0
      rw [← hf_succ k₁, ← hf_succ k₂, h]
    have hk := hinj (a₁ := k₁.succ) (a₂ := k₂.succ) hs
    exact fin_succ_inj hk
  have hf_surj : Function.Surjective f := by
    intro j
    obtain ⟨k, hk⟩ := hc j.succ
    have hk0 : k.1 ≠ 0 := by
      intro h0
      rw [h0, pow_zero, Equiv.Perm.one_apply] at hk
      have := congrArg Fin.val hk
      dsimp [Fin.succ] at this
      omega
    refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
    apply fin_succ_inj
    rw [hf_succ]
    have hsub : k.1 - 1 + 1 = k.1 := by omega
    rw [hsub, hk]
  let σ : Equiv.Perm (Fin n) := permOfBijective f hf_inj hf_surj
  refine ⟨σ, ?_⟩
  ext y
  obtain ⟨k, rfl⟩ := hc y
  have hstep : ∀ m : Fin (n + 1), (permToCycle σ) ((c ^ m.1) 0) = (c ^ (m.1 + 1)) 0 := by
    intro m
    have hprev : (permToCycle σ ^ m.1) 0 = (c ^ m.1) 0 := by
      by_cases hm : m.1 = 0
      · simp [hm]
      · have hm' : m.1 - 1 < n := by omega
        have h1 := permToCycle_pow_zero σ ⟨m.1 - 1, hm'⟩
        have hsub : m.1 - 1 + 1 = m.1 := by omega
        rw [hsub] at h1
        rw [h1]
        change (f ⟨m.1 - 1, hm'⟩).succ = (c ^ m.1) 0
        rw [hf_succ, hsub]
    rw [← hprev, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlast : m.1 = n
    · have h1 : permToCycle σ ^ (n + 1) = 1 := fullCycle_pow_eq_one (permToCycle_full σ)
      have h2 : c ^ (n + 1) = 1 := fullCycle_pow_eq_one hc
      rw [hlast, h1, h2]
    · have hm' : m.1 < n := by omega
      rw [permToCycle_pow_zero σ ⟨m.1, hm'⟩]
      change (f ⟨m.1, hm'⟩).succ = (c ^ (m.1 + 1)) 0
      rw [hf_succ]
  have := hstep k
  rw [pow_succ', Equiv.Perm.mul_apply] at this
  exact congrArg Fin.val this

/-! ### Cycle splicing preserves full cycles -/

private lemma fullCycle_orb_from {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c)
    (a : Fin (n + 1)) : ∀ y : Fin (n + 1), ∃ k : Fin (n + 1), (c ^ k.1) a = y := by
  intro y
  obtain ⟨p, hp⟩ := hc a
  obtain ⟨q, hq⟩ := hc y
  let k : ℕ := (q.1 + (n + 1) - p.1) % (n + 1)
  refine ⟨⟨k, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩, ?_⟩
  rw [← hp, ← Equiv.Perm.mul_apply, ← pow_add, fullCycle_pow_mod hc]
  have hmod : (k + p.1) % (n + 1) = q.1 := by
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : q.1 + (n + 1) - p.1 + p.1 = q.1 + (n + 1) := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
  rw [hmod, hq]

private lemma fullCycle_ne_self_of_lt {n : ℕ} {c : Equiv.Perm (Fin (n + 1))} (hc : IsFullCycle c)
    (a : Fin (n + 1)) (k : ℕ) (hk0 : 0 < k) (hkn : k < n + 1) : (c ^ k) a ≠ a := by
  intro heq
  obtain ⟨p, hp⟩ := hc a
  have hcomm : c ^ p.1 * c ^ k = c ^ k * c ^ p.1 := by
    rw [← pow_add, ← pow_add]
    exact congrArg (fun m => c ^ m) (Nat.add_comm _ _)
  have h0 : (c ^ k) 0 = 0 := by
    apply (c ^ p.1).injective
    rw [← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hp, heq]
  have hinj := fullCycle_orb_inj hc
  have h := hinj (a₁ := ⟨k, hkn⟩) (a₂ := ⟨0, Nat.zero_lt_succ n⟩)
    (by change (c ^ k) 0 = (c ^ 0) 0; simpa using h0)
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

private lemma cycleComp_full {n m : ℕ}
    (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0)
    (hc₁ : IsFullCycle c₁) (hc₂ : IsFullCycle c₂) :
    IsFullCycle (cycleComp c₁ c₂ i h₁ h₂) := by
  let P := splicePerm c₁ c₂ i h₁ h₂
  let E := spliceEquiv n m i
  let C := cycleComp c₁ c₂ i h₁ h₂
  have hCE : ∀ u, C (E u) = E (P u) := by
    intro u
    change E (P (E.symm (E u))) = E (P u)
    rw [Equiv.symm_apply_apply]
  have hC_pow : ∀ k : ℕ, ∀ u, (C ^ k) (E u) = E ((P ^ k) u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply, hCE]
  let a₀ : {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0} :=
    Sum.inl ⟨c₁ i.succ, h₁⟩
  have hwalk1 : ∀ k : ℕ, (hk : k ≤ n) →
      (P ^ k) a₀ = Sum.inl ⟨(c₁ ^ (k + 1)) i.succ,
        fullCycle_ne_self_of_lt hc₁ i.succ (k + 1) (by omega) (by omega)⟩ := by
    intro k
    induction k with
    | zero =>
      intro _; simp [a₀]
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      dsimp [P, splicePerm]
      have hne : c₁ ((c₁ ^ (k + 1)) i.succ) ≠ i.succ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact fullCycle_ne_self_of_lt hc₁ i.succ (k + 2) (by omega) (by omega)
      rw [dif_neg hne]
      congr 1; apply Subtype.ext
      change c₁ ((c₁ ^ (k + 1)) i.succ) = (c₁ ^ (k + 1 + 1)) i.succ
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hjump : (P ^ (n + 1)) a₀ = Sum.inr ⟨c₂ 0, h₂⟩ := by
    rw [pow_succ', Equiv.Perm.mul_apply, hwalk1 n (le_refl n)]
    dsimp [P, splicePerm]
    have heq : c₁ ((c₁ ^ (n + 1)) i.succ) = i.succ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', fullCycle_pow_eq_one hc₁]; rfl
    rw [dif_pos heq]
  have hwalk2 : ∀ r : ℕ, (hr : r ≤ m) →
      (P ^ (n + 1 + r)) a₀ = Sum.inr ⟨(c₂ ^ (r + 1)) 0,
        fullCycle_ne_self_of_lt hc₂ 0 (r + 1) (by omega) (by omega)⟩ := by
    intro r
    induction r with
    | zero =>
      intro _; simpa using hjump
    | succ r ih =>
      intro hr
      have hadd : n + 1 + (r + 1) = (n + 1 + r) + 1 := by omega
      rw [hadd, pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      dsimp [P, splicePerm]
      have hne : c₂ ((c₂ ^ (r + 1)) 0) ≠ 0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact fullCycle_ne_self_of_lt hc₂ 0 (r + 2) (by omega) (by omega)
      rw [dif_neg hne]
      congr 1; apply Subtype.ext
      change c₂ ((c₂ ^ (r + 1)) 0) = (c₂ ^ (r + 1 + 1)) 0
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have horb : ∀ z : Fin (n + m + 2), ∃ k : Fin (n + m + 2), (C ^ k.1) (E a₀) = z := by
    intro z
    cases h : E.symm z with
    | inl x =>
      obtain ⟨k, hk⟩ := fullCycle_orb_from hc₁ i.succ x.1
      have hk0 : k.1 ≠ 0 := by
        intro h0
        rw [h0, pow_zero, Equiv.Perm.one_apply] at hk
        exact x.2 hk.symm
      refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
      rw [hC_pow, hwalk1 (k.1 - 1) (by omega)]
      have hsub : k.1 - 1 + 1 = k.1 := by omega
      have hsum : (Sum.inl ⟨(c₁ ^ (k.1 - 1 + 1)) i.succ,
          fullCycle_ne_self_of_lt hc₁ i.succ (k.1 - 1 + 1) (by omega) (by omega)⟩ :
          {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) = Sum.inl x := by
        congr 1; apply Subtype.ext
        change (c₁ ^ (k.1 - 1 + 1)) i.succ = x.1
        rw [hsub, hk]
      rw [hsum, ← h, Equiv.apply_symm_apply]
    | inr y =>
      obtain ⟨r, hr⟩ := hc₂ y.1
      have hr0 : r.1 ≠ 0 := by
        intro h0
        rw [h0, pow_zero, Equiv.Perm.one_apply] at hr
        exact y.2 hr.symm
      refine ⟨⟨n + 1 + (r.1 - 1), by omega⟩, ?_⟩
      rw [hC_pow, hwalk2 (r.1 - 1) (by omega)]
      have hsub : r.1 - 1 + 1 = r.1 := by omega
      have hsum : (Sum.inr ⟨(c₂ ^ (r.1 - 1 + 1)) 0,
          fullCycle_ne_self_of_lt hc₂ 0 (r.1 - 1 + 1) (by omega) (by omega)⟩ :
          {x : Fin (n + 2) // x ≠ i.succ} ⊕ {y : Fin (m + 2) // y ≠ 0}) = Sum.inr y := by
        congr 1; apply Subtype.ext
        change (c₂ ^ (r.1 - 1 + 1)) 0 = y.1
        rw [hsub, hr]
      rw [hsum, ← h, Equiv.apply_symm_apply]
  have hinj := fin_surj_implies_inj (fun k : Fin (n + m + 2) => (C ^ k.1) (E a₀)) horb
  obtain ⟨r, hr⟩ := horb ((C ^ (n + m + 2)) (E a₀))
  have hr0 : r.1 = 0 := by
    by_contra hne
    have h1 : (C ^ (n + m + 2 - r.1)) (E a₀) = E a₀ := by
      apply (C ^ r.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hadd : r.1 + (n + m + 2 - r.1) = n + m + 2 := by omega
      rw [hadd]; exact hr.symm
    have hlt : n + m + 2 - r.1 < n + m + 2 := by omega
    have heq := hinj (a₁ := ⟨n + m + 2 - r.1, hlt⟩) (a₂ := ⟨0, by omega⟩)
      (by change (C ^ (n + m + 2 - r.1)) (E a₀) = (C ^ 0) (E a₀); simpa using h1)
    have hv := congrArg Fin.val heq
    dsimp at hv; omega
  have hpow0 : (C ^ (n + m + 2)) (E a₀) = E a₀ := by rw [← hr, hr0, pow_zero]; rfl
  have hC1 : C ^ (n + m + 2) = 1 := by
    ext z
    obtain ⟨k, rfl⟩ := horb z
    have hcomm : C ^ (n + m + 2) * C ^ k.1 = C ^ k.1 * C ^ (n + m + 2) := by
      rw [← pow_add, ← pow_add]
      exact congrArg (fun t => C ^ t) (Nat.add_comm _ _)
    rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hcomm, Equiv.Perm.mul_apply, hpow0]
  intro y
  obtain ⟨p, hp⟩ := horb 0
  obtain ⟨q, hq⟩ := horb y
  let k : ℕ := (q.1 + (n + m + 2) - p.1) % (n + m + 2)
  refine ⟨⟨k, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rw [← hp, ← Equiv.Perm.mul_apply, ← pow_add]
  have hdiv : k + p.1 = (n + m + 2) * ((k + p.1) / (n + m + 2)) + (k + p.1) % (n + m + 2) :=
    (Nat.div_add_mod _ _).symm
  have hmod : (k + p.1) % (n + m + 2) = q.1 := by
    dsimp [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hadd : q.1 + (n + m + 2) - p.1 + p.1 = q.1 + (n + m + 2) := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt q.2]
  rw [hdiv, pow_add, pow_mul, hC1, one_pow, one_mul, hmod, hq]

/-! ### Helper for computing `cycleComp` explicitly -/

private lemma cycleComp_apply_val {n m : ℕ}
    (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (i : Fin (n + 1)) (h₁ : c₁ i.succ ≠ i.succ) (h₂ : c₂ 0 ≠ 0) (z : Fin (n + m + 2)) :
    (cycleComp c₁ c₂ i h₁ h₂ z).1 =
      if hle : z.1 ≤ i.1 then
        if c₁ ⟨z.1, by omega⟩ = i.succ then i.1 + (c₂ 0).1
        else if (c₁ ⟨z.1, by omega⟩).1 ≤ i.1 then (c₁ ⟨z.1, by omega⟩).1
        else (c₁ ⟨z.1, by omega⟩).1 + m
      else if hmid : z.1 ≤ i.1 + m + 1 then
        if c₂ ⟨z.1 - i.1, by omega⟩ = 0 then
          if (c₁ i.succ).1 ≤ i.1 then (c₁ i.succ).1 else (c₁ i.succ).1 + m
        else i.1 + (c₂ ⟨z.1 - i.1, by omega⟩).1
      else
        if c₁ ⟨z.1 - m, by omega⟩ = i.succ then i.1 + (c₂ 0).1
        else if (c₁ ⟨z.1 - m, by omega⟩).1 ≤ i.1 then (c₁ ⟨z.1 - m, by omega⟩).1
        else (c₁ ⟨z.1 - m, by omega⟩).1 + m := by
  dsimp [cycleComp, spliceEquiv, splicePerm]
  by_cases h1 : z.1 ≤ i.1
  · rw [dif_pos h1, dif_pos h1]
    dsimp
    by_cases hc : c₁ ⟨z.1, by omega⟩ = i.succ
    · rw [dif_pos hc, if_pos hc]
    · rw [dif_neg hc, if_neg hc]
      dsimp
      split_ifs <;> rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : z.1 ≤ i.1 + m + 1
    · rw [dif_pos h2, dif_pos h2]
      dsimp
      by_cases hc : c₂ ⟨z.1 - i.1, by omega⟩ = 0
      · rw [dif_pos hc, if_pos hc]
        dsimp
        split_ifs <;> rfl
      · rw [dif_neg hc, if_neg hc]
    · rw [dif_neg h2, dif_neg h2]
      dsimp
      by_cases hc : c₁ ⟨z.1 - m, by omega⟩ = i.succ
      · rw [dif_pos hc, if_pos hc]
      · rw [dif_neg hc, if_neg hc]
        dsimp
        split_ifs <;> rfl

/-! ### Unitality & Getzler-Kapranov cyclic axioms for `cycleComp` -/

private lemma cycleComp_unit_right (n : ℕ) (c : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (h₁ : c i.succ ≠ i.succ) (h₂ : stdCycle 1 0 ≠ 0) :
    cycleComp c (stdCycle 1) i h₁ h₂ = c := by
  ext z
  rw [cycleComp_apply_val]
  have hs0 : (stdCycle 1 0).1 = 1 := by simp [stdCycle_val]
  have hs1 : stdCycle 1 ⟨1, by omega⟩ = 0 := by apply Fin.ext; simp [stdCycle_val]
  by_cases h1 : z.1 ≤ i.1
  · rw [dif_pos h1]
    have hz : (⟨z.1, by omega⟩ : Fin (n + 2)) = z := Fin.ext rfl
    rw [hz]
    by_cases hc : c z = i.succ
    · rw [if_pos hc, hs0, hc]; rfl
    · rw [if_neg hc]; split_ifs <;> omega
  · by_cases h2 : z.1 ≤ i.1 + 0 + 1
    · rw [dif_neg h1, dif_pos h2]
      have hzi : z = i.succ := Fin.ext (by dsimp [Fin.succ]; omega)
      have hsub : (⟨z.1 - i.1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hsub, hs1, if_pos rfl, hzi]
      split_ifs <;> omega
    · rw [dif_neg h1, dif_neg h2]
      have hz : (⟨z.1 - 0, by omega⟩ : Fin (n + 2)) = z := Fin.ext (by simp)
      rw [hz]
      by_cases hc : c z = i.succ
      · rw [if_pos hc, hs0, hc]; rfl
      · rw [if_neg hc]; split_ifs <;> omega

private lemma cycleComp_unit_left (m : ℕ) (c : Equiv.Perm (Fin (m + 2)))
    (h₁ : stdCycle 1 (0 : Fin 1).succ ≠ (0 : Fin 1).succ) (h₂ : c 0 ≠ 0) (z : Fin (m + 2)) :
    (cycleComp (stdCycle 1) c 0 h₁ h₂ (z.cast (by omega))).1 = (c z).1 := by
  rw [cycleComp_apply_val]
  have hs0 : stdCycle 1 ⟨0, by omega⟩ = (0 : Fin 1).succ := by
    apply Fin.ext; simp [stdCycle_val, Fin.succ]
  have hs1 : (stdCycle 1 (0 : Fin 1).succ).1 = 0 := by simp [stdCycle_val, Fin.succ]
  by_cases h1 : z.1 ≤ 0
  · rw [dif_pos (by simpa using h1)]
    have hz0 : z = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hz0
    have h0 : (⟨(Fin.cast (by omega : m + 2 = 0 + m + 2) (0 : Fin (m + 2))).1, by simp⟩ : Fin 2) = ⟨0, by omega⟩ :=
      Fin.ext rfl
    rw [h0, if_pos hs0]; simp
  · have h2 : (z.cast (by omega) : Fin (0 + m + 2)).1 ≤ (0 : Fin 1).1 + m + 1 := by
      simp; omega
    rw [dif_neg (by simpa using h1), dif_pos h2]
    have hsub : (⟨(z.cast (by omega) : Fin (0 + m + 2)).1 - (0 : Fin 1).1, by omega⟩ : Fin (m + 2)) = z :=
      Fin.ext (by simp)
    rw [hsub]
    by_cases hc : c z = 0
    · rw [if_pos hc, hs1, hc]; simp
    · rw [if_neg hc]; simp

private lemma conj_rot_apply_val {k : ℕ} (c : Equiv.Perm (Fin (k + 1))) (z : Fin (k + 1)) :
    (conjAct (rot k) c z).1 =
      if (c ((rot k).symm z)).1 = 0 then k else (c ((rot k).symm z)).1 - 1 := by
  unfold conjAct
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, rot_apply_val]
  rfl

private lemma cycleComp_cyclic_zero (n m : ℕ)
    (c₁ : Equiv.Perm (Fin (n + 2))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (h₁ : c₁ (0 : Fin (n + 1)).succ ≠ (0 : Fin (n + 1)).succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (m + 1)) c₂ (Fin.last m).succ ≠ (Fin.last m).succ)
    (h₂' : conjAct (rot (n + 1)) c₁ 0 ≠ 0) (z : Fin (n + m + 2)) :
    (conjAct (rot (n + m + 1)) (cycleComp c₁ c₂ 0 h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (m + 1)) c₂) (conjAct (rot (n + 1)) c₁)
        (Fin.last m) h₁' h₂' (z.cast (by omega))).1 := by
  rw [conj_rot_apply_val, cycleComp_apply_val, cycleComp_apply_val]
  have hrot_z := rot_symm_apply_val z
  have hne0_c2 : (c₂ 0).1 ≠ 0 := fun h => h₂ (Fin.ext h)
  have h0succ : (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ := Fin.ext rfl
  have hne1_c1 : (c₁ ⟨1, by omega⟩).1 ≠ 1 := fun h => h₁ (Fin.ext (by rw [h0succ]; exact h))
  have hrot_c1_0 : (conjAct (rot (n + 1)) c₁ 0).1 =
      if (c₁ ⟨1, by omega⟩).1 = 0 then n + 1 else (c₁ ⟨1, by omega⟩).1 - 1 := by
    rw [conj_rot_apply_val]
    have : (rot (n + 1)).symm 0 = ⟨1, by omega⟩ := Fin.ext (by rw [rot_symm_apply_val]; simp)
    rw [this]
  have hrot_c2_last : (conjAct (rot (m + 1)) c₂ (Fin.last m).succ).1 = (c₂ 0).1 - 1 := by
    rw [conj_rot_apply_val]
    have : (rot (m + 1)).symm (Fin.last m).succ = 0 := Fin.ext (by rw [rot_symm_apply_val]; simp)
    rw [this, if_neg hne0_c2]
  by_cases hz_lt : z.1 ≤ m
  · have hrz : ((rot (n + m + 1)).symm z).1 = z.1 + 1 := by rw [hrot_z, if_neg (by omega)]
    have hL1 : ¬(((rot (n + m + 1)).symm z).1 ≤ (0 : Fin (n + 1)).1) := by simp [hrz]
    have hL2 : ((rot (n + m + 1)).symm z).1 ≤ (0 : Fin (n + 1)).1 + m + 1 := by simp [hrz]; omega
    have hR1 : (z.cast (by omega) : Fin (m + n + 2)).1 ≤ (Fin.last m).1 := by simp; omega
    rw [dif_neg hL1, dif_pos hL2, dif_pos hR1]
    have hsubL : (⟨((rot (n + m + 1)).symm z).1 - (0 : Fin (n + 1)).1, by omega⟩ : Fin (m + 2)) =
        ⟨z.1 + 1, by omega⟩ := Fin.ext (by simp [hrz])
    rw [hsubL]
    have hR_arg : (rot (m + 1)).symm ⟨(z.cast (by omega) : Fin (m + n + 2)).1, by omega⟩ =
        ⟨z.1 + 1, by omega⟩ := Fin.ext (by rw [rot_symm_apply_val]; simp [Nat.ne_of_lt (by omega : z.1 < m + 1)])
    have hR_val : (conjAct (rot (m + 1)) c₂ ⟨(z.cast (by omega) : Fin (m + n + 2)).1, by omega⟩).1 =
        if (c₂ ⟨z.1 + 1, by omega⟩).1 = 0 then m + 1 else (c₂ ⟨z.1 + 1, by omega⟩).1 - 1 := by
      rw [conj_rot_apply_val, hR_arg]
    by_cases hc2 : c₂ ⟨z.1 + 1, by omega⟩ = 0
    · rw [if_pos hc2]
      have hR_hit : conjAct (rot (m + 1)) c₂ ⟨(z.cast (by omega) : Fin (m + n + 2)).1, by omega⟩ =
          (Fin.last m).succ := by
        apply Fin.ext; rw [hR_val, hc2]; simp
      rw [if_pos hR_hit, hrot_c1_0, h0succ]
      simp only [Fin.val_zero, Fin.val_last]
      have h1eq : (⟨1, by omega⟩ : Fin (n + 2)) = 1 := Fin.ext rfl
      rw [h1eq] at hne1_c1 ⊢
      by_cases h0 : (c₁ 1).1 = 0
      · have hc0 : c₁ 1 = 0 := Fin.ext h0
        simp [hc0]; omega
      · have hc0 : c₁ 1 ≠ 0 := fun h => h0 (congrArg Fin.val h)
        have hgt1 : 1 < (c₁ 1).1 := by omega
        have h1 : ¬((c₁ 1).1 ≤ 0) := by omega
        have h2 : ¬((c₁ 1).1 + m = 0) := by omega
        simp only [h0, h1, h2, ↓reduceIte]
        omega
    · rw [if_neg hc2]
      have hc2_nz : (c₂ ⟨z.1 + 1, by omega⟩).1 ≠ 0 := fun h => hc2 (Fin.ext h)
      have hR_nhit : conjAct (rot (m + 1)) c₂ ⟨(z.cast (by omega) : Fin (m + n + 2)).1, by omega⟩ ≠
          (Fin.last m).succ := by
        intro heq
        have hv := congrArg Fin.val heq
        rw [hR_val, if_neg hc2_nz] at hv
        simp only [Fin.val_succ, Fin.val_last] at hv
        have := (c₂ ⟨z.1 + 1, by omega⟩).2
        omega
      rw [if_neg hR_nhit, hR_val, if_neg hc2_nz]
      have hle_m : (c₂ ⟨z.1 + 1, by omega⟩).1 - 1 ≤ (Fin.last m).1 := by
        simp only [Fin.val_last]; have := (c₂ ⟨z.1 + 1, by omega⟩).2; omega
      rw [if_pos hle_m]
      simp [hc2_nz]
  · by_cases hz_last : z.1 = n + m + 1
    · have hrz : ((rot (n + m + 1)).symm z).1 = 0 := by rw [hrot_z, if_pos hz_last]
      have hL1 : ((rot (n + m + 1)).symm z).1 ≤ (0 : Fin (n + 1)).1 := by simp [hrz]
      have hR1 : ¬((z.cast (by omega) : Fin (m + n + 2)).1 ≤ (Fin.last m).1) := by simp; omega
      have hR2 : (z.cast (by omega) : Fin (m + n + 2)).1 ≤ (Fin.last m).1 + n + 1 := by simp; omega
      rw [dif_pos hL1, dif_neg hR1, dif_pos hR2]
      have hL_arg : (⟨((rot (n + m + 1)).symm z).1, by omega⟩ : Fin (n + 2)) = 0 :=
        Fin.ext (by simp [hrz])
      rw [hL_arg]
      have hR_arg : (rot (n + 1)).symm
          ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ = 0 := by
        apply Fin.ext; rw [rot_symm_apply_val]; simp only [Fin.val_cast, Fin.val_last, Fin.val_zero]
        rw [if_pos (by omega)]
      have hR_val : (conjAct (rot (n + 1)) c₁
          ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩).1 =
          if (c₁ 0).1 = 0 then n + 1 else (c₁ 0).1 - 1 := by
        rw [conj_rot_apply_val, hR_arg]
      by_cases hc1 : c₁ 0 = (0 : Fin (n + 1)).succ
      · rw [if_pos hc1]
        have hR_hit : conjAct (rot (n + 1)) c₁
            ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ = 0 := by
          apply Fin.ext; rw [hR_val, hc1]; simp
        rw [if_pos hR_hit, hrot_c2_last]
        have hle_m : (c₂ 0).1 - 1 ≤ (Fin.last m).1 := by
          simp only [Fin.val_last]; have := (c₂ 0).2; omega
        rw [if_pos hle_m]
        simp [hne0_c2]
      · rw [if_neg hc1]
        have hc1_ne1 : (c₁ 0).1 ≠ 1 := fun h => hc1 (Fin.ext (by simp [h]))
        have hR_nhit : conjAct (rot (n + 1)) c₁
            ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ ≠ 0 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [hR_val] at hv
          simp only [Fin.val_zero] at hv
          split_ifs at hv ; omega
        rw [if_neg hR_nhit, hR_val]
        simp only [Fin.val_zero, Fin.val_last]
        by_cases h0 : (c₁ 0).1 = 0
        · simp [h0]; omega
        · simp only [h0, ↓reduceIte]
          have hgt1 : 1 < (c₁ 0).1 := by omega
          have h1 : ¬((c₁ 0).1 ≤ 0) := by omega
          have h2 : ¬((c₁ 0).1 + m = 0) := by omega
          simp only [h1, h2, ↓reduceIte]
          omega
    · have hrz : ((rot (n + m + 1)).symm z).1 = z.1 + 1 := by rw [hrot_z, if_neg hz_last]
      have hL1 : ¬(((rot (n + m + 1)).symm z).1 ≤ (0 : Fin (n + 1)).1) := by simp [hrz]
      have hL2 : ¬(((rot (n + m + 1)).symm z).1 ≤ (0 : Fin (n + 1)).1 + m + 1) := by simp [hrz]; omega
      have hR1 : ¬((z.cast (by omega) : Fin (m + n + 2)).1 ≤ (Fin.last m).1) := by simp; omega
      have hR2 : (z.cast (by omega) : Fin (m + n + 2)).1 ≤ (Fin.last m).1 + n + 1 := by simp; omega
      rw [dif_neg hL1, dif_neg hL2, dif_neg hR1, dif_pos hR2]
      have hL_arg : (⟨((rot (n + m + 1)).symm z).1 - m, by omega⟩ : Fin (n + 2)) =
          ⟨z.1 + 1 - m, by omega⟩ := Fin.ext (by simp [hrz])
      rw [hL_arg]
      have hR_arg : (rot (n + 1)).symm
          ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ =
          ⟨z.1 + 1 - m, by omega⟩ := by
        apply Fin.ext; rw [rot_symm_apply_val]; simp only [Fin.val_cast, Fin.val_last]
        rw [if_neg (by omega)]; omega
      have hR_val : (conjAct (rot (n + 1)) c₁
          ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩).1 =
          if (c₁ ⟨z.1 + 1 - m, by omega⟩).1 = 0 then n + 1
          else (c₁ ⟨z.1 + 1 - m, by omega⟩).1 - 1 := by
        rw [conj_rot_apply_val, hR_arg]
      by_cases hc1 : c₁ ⟨z.1 + 1 - m, by omega⟩ = (0 : Fin (n + 1)).succ
      · rw [if_pos hc1]
        have hR_hit : conjAct (rot (n + 1)) c₁
            ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ = 0 := by
          apply Fin.ext; rw [hR_val, hc1]; simp
        rw [if_pos hR_hit, hrot_c2_last]
        have hle_m : (c₂ 0).1 - 1 ≤ (Fin.last m).1 := by
          simp only [Fin.val_last]; have := (c₂ 0).2; omega
        rw [if_pos hle_m]
        simp [hne0_c2]
      · rw [if_neg hc1]
        have hc1_ne1 : (c₁ ⟨z.1 + 1 - m, by omega⟩).1 ≠ 1 := fun h => hc1 (Fin.ext (by simp [h]))
        have hR_nhit : conjAct (rot (n + 1)) c₁
            ⟨(z.cast (by omega) : Fin (m + n + 2)).1 - (Fin.last m).1, by omega⟩ ≠ 0 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [hR_val] at hv
          simp only [Fin.val_zero] at hv
          split_ifs at hv ; omega
        rw [if_neg hR_nhit, hR_val]
        simp only [Fin.val_zero, Fin.val_last]
        by_cases h0 : (c₁ ⟨z.1 + 1 - m, by omega⟩).1 = 0
        · simp [h0]; omega
        · simp only [h0, ↓reduceIte]
          have hgt1 : 1 < (c₁ ⟨z.1 + 1 - m, by omega⟩).1 := by omega
          have h1 : ¬((c₁ ⟨z.1 + 1 - m, by omega⟩).1 ≤ 0) := by omega
          have h2 : ¬((c₁ ⟨z.1 + 1 - m, by omega⟩).1 + m = 0) := by omega
          simp only [h1, h2, ↓reduceIte]
          omega

private lemma cycleComp_cyclic_succ (n m : ℕ)
    (c₁ : Equiv.Perm (Fin (n + 3))) (c₂ : Equiv.Perm (Fin (m + 2)))
    (j : Fin (n + 1))
    (h₁ : c₁ j.succ.succ ≠ j.succ.succ) (h₂ : c₂ 0 ≠ 0)
    (h₁' : conjAct (rot (n + 2)) c₁ j.castSucc.succ ≠ j.castSucc.succ)
    (z : Fin ((n + 1) + m + 2)) :
    (conjAct (rot ((n + 1) + m + 1)) (cycleComp c₁ c₂ j.succ h₁ h₂) z).1 =
      (cycleComp (conjAct (rot (n + 2)) c₁) c₂ j.castSucc h₁' h₂ z).1 := by
  rw [conj_rot_apply_val, cycleComp_apply_val, cycleComp_apply_val]
  have hrot_z := rot_symm_apply_val z
  have hne0_c2 : (c₂ 0).1 ≠ 0 := fun h => h₂ (Fin.ext h)
  have hrot_c1_j : (conjAct (rot (n + 2)) c₁ j.castSucc.succ).1 =
      if (c₁ j.succ.succ).1 = 0 then n + 2 else (c₁ j.succ.succ).1 - 1 := by
    rw [conj_rot_apply_val]
    have : (rot (n + 2)).symm j.castSucc.succ = j.succ.succ := by
      apply Fin.ext; rw [rot_symm_apply_val]; simp only [Fin.val_succ, Fin.val_castSucc]
      rw [if_neg (by omega)]
    rw [this]
  by_cases hz1 : z.1 ≤ j.1
  · have hrz : ((rot ((n + 1) + m + 1)).symm z).1 = z.1 + 1 := by rw [hrot_z, if_neg (by omega)]
    have hL1 : ((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1 := by simp [hrz]; omega
    have hR1 : z.1 ≤ j.castSucc.1 := by simp; omega
    rw [dif_pos hL1, dif_pos hR1]
    have hL_arg : (⟨((rot ((n + 1) + m + 1)).symm z).1, by omega⟩ : Fin (n + 3)) =
        ⟨z.1 + 1, by omega⟩ := Fin.ext (by simp [hrz])
    rw [hL_arg]
    have hR_arg : (rot (n + 2)).symm ⟨z.1, by omega⟩ = ⟨z.1 + 1, by omega⟩ :=
      Fin.ext (by rw [rot_symm_apply_val]; simp [Nat.ne_of_lt (by omega : z.1 < n + 2)])
    have hR_val : (conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩).1 =
        if (c₁ ⟨z.1 + 1, by omega⟩).1 = 0 then n + 2
        else (c₁ ⟨z.1 + 1, by omega⟩).1 - 1 := by
      rw [conj_rot_apply_val, hR_arg]
    by_cases hc1 : c₁ ⟨z.1 + 1, by omega⟩ = j.succ.succ
    · rw [if_pos hc1]
      have hR_hit : conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩ = j.castSucc.succ := by
        apply Fin.ext; rw [hR_val, hc1]; simp only [Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega)]; omega
      rw [if_pos hR_hit]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [if_neg (by omega)]; omega
    · rw [if_neg hc1]
      have hc1_ne : (c₁ ⟨z.1 + 1, by omega⟩).1 ≠ j.1 + 2 := fun h => hc1 (Fin.ext (by simp [h]))
      have hR_nhit : conjAct (rot (n + 2)) c₁ ⟨z.1, by omega⟩ ≠ j.castSucc.succ := by
        intro heq; have hv := congrArg Fin.val heq
        rw [hR_val] at hv; simp only [Fin.val_succ, Fin.val_castSucc] at hv
        split_ifs at hv <;> omega
      rw [if_neg hR_nhit, hR_val]
      simp only [Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  · by_cases hz2 : z.1 ≤ j.1 + m + 1
    · have hrz : ((rot ((n + 1) + m + 1)).symm z).1 = z.1 + 1 := by rw [hrot_z, if_neg (by omega)]
      have hL1 : ¬(((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1) := by simp [hrz]; omega
      have hL2 : ((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1 + m + 1 := by simp [hrz]; omega
      have hR1 : ¬(z.1 ≤ j.castSucc.1) := by simp; omega
      have hR2 : z.1 ≤ j.castSucc.1 + m + 1 := by simp; omega
      rw [dif_neg hL1, dif_pos hL2, dif_neg hR1, dif_pos hR2]
      have hsub : (⟨((rot ((n + 1) + m + 1)).symm z).1 - j.succ.1, by omega⟩ : Fin (m + 2)) =
          ⟨z.1 - j.castSucc.1, by omega⟩ := Fin.ext (by simp [hrz])
      rw [hsub]
      by_cases hc2 : c₂ ⟨z.1 - j.castSucc.1, by omega⟩ = 0
      · rw [if_pos hc2, if_pos hc2, hrot_c1_j]
        simp only [Fin.val_succ, Fin.val_castSucc]
        have hne_c1j : (c₁ j.succ.succ).1 ≠ j.1 + 2 := fun h => h₁ (Fin.ext (by simp [h]))
        split_ifs <;> omega
      · rw [if_neg hc2, if_neg hc2]
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [if_neg (by omega)]; omega
    · by_cases hz_last : z.1 = (n + 1) + m + 1
      · have hrz : ((rot ((n + 1) + m + 1)).symm z).1 = 0 := by rw [hrot_z, if_pos hz_last]
        have hL1 : ((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1 := by simp [hrz]
        have hR1 : ¬(z.1 ≤ j.castSucc.1) := by simp; omega
        have hR2 : ¬(z.1 ≤ j.castSucc.1 + m + 1) := by simp; omega
        rw [dif_pos hL1, dif_neg hR1, dif_neg hR2]
        have hL_arg : (⟨((rot ((n + 1) + m + 1)).symm z).1, by omega⟩ : Fin (n + 3)) = 0 :=
          Fin.ext (by simp [hrz])
        rw [hL_arg]
        have hR_arg : (rot (n + 2)).symm ⟨z.1 - m, by omega⟩ = 0 :=
          Fin.ext (by rw [rot_symm_apply_val]; simp only [Fin.val_zero]; rw [if_pos (by omega)])
        have hR_val : (conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩).1 =
            if (c₁ 0).1 = 0 then n + 2 else (c₁ 0).1 - 1 := by
          rw [conj_rot_apply_val, hR_arg]
        by_cases hc1 : c₁ 0 = j.succ.succ
        · rw [if_pos hc1]
          have hR_hit : conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩ = j.castSucc.succ := by
            apply Fin.ext; rw [hR_val, hc1]; simp only [Fin.val_succ, Fin.val_castSucc]
            rw [if_neg (by omega)]; omega
          rw [if_pos hR_hit]
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [if_neg (by omega)]; omega
        · rw [if_neg hc1]
          have hc1_ne : (c₁ 0).1 ≠ j.1 + 2 := fun h => hc1 (Fin.ext (by simp [h]))
          have hR_nhit : conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩ ≠ j.castSucc.succ := by
            intro heq; have hv := congrArg Fin.val heq
            rw [hR_val] at hv; simp only [Fin.val_succ, Fin.val_castSucc] at hv
            split_ifs at hv <;> omega
          rw [if_neg hR_nhit, hR_val]
          simp only [Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega
      · have hrz : ((rot ((n + 1) + m + 1)).symm z).1 = z.1 + 1 := by rw [hrot_z, if_neg hz_last]
        have hL1 : ¬(((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1) := by simp [hrz]; omega
        have hL2 : ¬(((rot ((n + 1) + m + 1)).symm z).1 ≤ j.succ.1 + m + 1) := by simp [hrz]; omega
        have hR1 : ¬(z.1 ≤ j.castSucc.1) := by simp; omega
        have hR2 : ¬(z.1 ≤ j.castSucc.1 + m + 1) := by simp; omega
        rw [dif_neg hL1, dif_neg hL2, dif_neg hR1, dif_neg hR2]
        have hL_arg : (⟨((rot ((n + 1) + m + 1)).symm z).1 - m, by omega⟩ : Fin (n + 3)) =
            ⟨z.1 + 1 - m, by omega⟩ := Fin.ext (by simp [hrz])
        rw [hL_arg]
        have hR_arg : (rot (n + 2)).symm ⟨z.1 - m, by omega⟩ = ⟨z.1 + 1 - m, by omega⟩ :=
          Fin.ext (by rw [rot_symm_apply_val]; simp only []; rw [if_neg (by omega)]; omega)
        have hR_val : (conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩).1 =
            if (c₁ ⟨z.1 + 1 - m, by omega⟩).1 = 0 then n + 2
            else (c₁ ⟨z.1 + 1 - m, by omega⟩).1 - 1 := by
          rw [conj_rot_apply_val, hR_arg]
        by_cases hc1 : c₁ ⟨z.1 + 1 - m, by omega⟩ = j.succ.succ
        · rw [if_pos hc1]
          have hR_hit : conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩ = j.castSucc.succ := by
            apply Fin.ext; rw [hR_val, hc1]; simp only [Fin.val_succ, Fin.val_castSucc]
            rw [if_neg (by omega)]; omega
          rw [if_pos hR_hit]
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [if_neg (by omega)]; omega
        · rw [if_neg hc1]
          have hc1_ne : (c₁ ⟨z.1 + 1 - m, by omega⟩).1 ≠ j.1 + 2 := fun h => hc1 (Fin.ext (by simp [h]))
          have hR_nhit : conjAct (rot (n + 2)) c₁ ⟨z.1 - m, by omega⟩ ≠ j.castSucc.succ := by
            intro heq; have hv := congrArg Fin.val heq
            rw [hR_val] at hv; simp only [Fin.val_succ, Fin.val_castSucc] at hv
            split_ifs at hv <;> omega
          rw [if_neg hR_nhit, hR_val]
          simp only [Fin.val_succ, Fin.val_castSucc]
          split_ifs <;> omega

/-! ### Framing cyclic operad proofs -/

private lemma extFrame_zero {n : ℕ} (f : Fin (n + 1) → ℤ) : extFrame f 0 = 0 := by
  dsimp [extFrame]

private lemma extFrame_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    extFrame f j.succ = f j := by
  dsimp [extFrame, Fin.succ]

private lemma extFrame_frameAct {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (f : Fin (n + 1) → ℤ) (x : Fin (n + 2)) :
    extFrame (frameAct π f) x = extFrame f (π.symm x) - extFrame f (π.symm 0) := by
  by_cases h : x.1 = 0
  · have hx : x = 0 := Fin.ext h
    subst hx
    rw [extFrame_zero]
    omega
  · have hx : x = (⟨x.1 - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by dsimp [Fin.succ]; omega)
    rw [hx, extFrame_succ]
    rfl

private lemma frameComp_apply {n m : ℕ} (f : Fin (n + 1) → ℤ) (g : Fin (m + 1) → ℤ)
    (i : Fin (n + 1)) (j : Fin (n + m + 1)) :
    frameComp f g i j =
      if h1 : j.1 + 1 ≤ i.1 then f ⟨j.1, by omega⟩
      else if h2 : j.1 + 1 ≤ i.1 + m + 1 then f i + g ⟨j.1 - i.1, by omega⟩
      else f ⟨j.1 - m, by omega⟩ := by
  dsimp [frameComp, spliceEquiv, Fin.succ]
  by_cases h1 : j.1 + 1 ≤ i.1
  · rw [dif_pos h1, dif_pos h1]
    dsimp [extFrame]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : j.1 + 1 ≤ i.1 + m + 1
    · rw [dif_pos h2, dif_pos h2]
      dsimp [extFrame]
      rw [if_neg (by omega)]
      congr 1; congr 1; apply Fin.ext; dsimp; omega
    · rw [dif_neg h2, dif_neg h2]
      dsimp [extFrame]
      have hnz : j.1 + 1 - m ≠ 0 := by omega
      rw [if_neg hnz]
      congr 1; apply Fin.ext; dsimp; omega

private lemma frameAct_rot_apply {n : ℕ} (f : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    frameAct (rot (n + 1)) f j =
      (if h : j.1 = n then 0 else f ⟨j.1 + 1, by omega⟩) - f 0 := by
  dsimp [frameAct]
  have h0 : (rot (n + 1)).symm 0 = (0 : Fin (n + 1)).succ :=
    Fin.ext (by rw [rot_symm_apply_val]; simp [Fin.succ])
  rw [h0, extFrame_succ]
  congr 1
  by_cases hj : j.1 = n
  · rw [dif_pos hj]
    have hlast : (rot (n + 1)).symm j.succ = 0 :=
      Fin.ext (by rw [rot_symm_apply_val]; simp [Fin.succ, hj])
    rw [hlast, extFrame_zero]
  · rw [dif_neg hj]
    have hstep : (rot (n + 1)).symm j.succ = (⟨j.1 + 1, by omega⟩ : Fin (n + 1)).succ :=
      Fin.ext (by rw [rot_symm_apply_val]; simp only [Fin.val_succ]; rw [if_neg (by omega)])
    rw [hstep, extFrame_succ]

theorem OMA.solution : type_of% @OMA.S_mo_314423.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨permToCycle_full, permToCycle_inj n, permToCycle_surj n, ?_⟩
    intro π σ
    unfold conjAct permToCycle
    rw [extendPerm_mul, mul_inv_rev]
    simp only [mul_assoc]
  · intro n π c hc
    exact fullCycle_conj π c hc
  · exact rot_pow_self
  · intro n m c₁ c₂ i h₁ h₂ hc₁ hc₂
    exact cycleComp_full c₁ c₂ i h₁ h₂ hc₁ hc₂
  · exact cycleComp_unit_right
  · exact cycleComp_unit_left
  · exact cycleComp_cyclic_zero
  · exact cycleComp_cyclic_succ
  · intro n π₁ π₂ f
    refine ⟨?_, ?_⟩
    · funext j
      dsimp [frameAct]
      have h1 : ((1 : Equiv.Perm (Fin (n + 2))).symm j.succ) = j.succ := rfl
      have h0 : ((1 : Equiv.Perm (Fin (n + 2))).symm 0) = 0 := rfl
      rw [h1, h0, extFrame_succ, extFrame_zero]
      omega
    · funext j
      dsimp [frameAct]
      rw [extFrame_frameAct, extFrame_frameAct]
      have h1 : (π₁ * π₂).symm j.succ = π₂.symm (π₁.symm j.succ) := rfl
      have h0 : (π₁ * π₂).symm 0 = π₂.symm (π₁.symm 0) := rfl
      rw [h1, h0]
      omega
  · intro n π f j
    dsimp [frameAct]
    have h0 : (extendPerm π).symm 0 = 0 :=
      (extendPerm π).symm_apply_eq.mpr (extendPerm_zero π).symm
    have hj : (extendPerm π).symm j.succ = (π.symm j).succ :=
      (extendPerm π).symm_apply_eq.mpr (by rw [extendPerm_succ, Equiv.apply_symm_apply])
    rw [h0, hj, extFrame_succ, extFrame_zero]
    omega
  · intro n f i
    funext j
    rw [frameComp_apply]
    by_cases h1 : j.1 + 1 ≤ i.1
    · rw [dif_pos h1]
    · rw [dif_neg h1]
      by_cases h2 : j.1 + 1 ≤ i.1 + 0 + 1
      · rw [dif_pos h2]
        have hji : i = j := Fin.ext (by omega)
        rw [hji]; omega
      · rw [dif_neg h2]
        congr 1
  · intro m g j
    rw [frameComp_apply]
    have h1 : ¬((j.cast (by omega) : Fin (0 + m + 1)).1 + 1 ≤ (0 : Fin 1).1) := by simp
    have h2 : (j.cast (by omega) : Fin (0 + m + 1)).1 + 1 ≤ (0 : Fin 1).1 + m + 1 := by simp; omega
    rw [dif_neg h1, dif_pos h2]
    have heq : g ⟨(j.cast (by omega) : Fin (0 + m + 1)).1 - (0 : Fin 1).1, by omega⟩ = g j := by
      congr 1
    rw [heq]; omega
  · intro n m f g j
    rw [frameAct_rot_apply]
    have h0 : frameComp f g 0 0 = f 0 + g 0 := by
      rw [frameComp_apply]
      have h1 : ¬((0 : Fin (n + m + 1)).1 + 1 ≤ (0 : Fin (n + 1)).1) := by simp
      have h2 : (0 : Fin (n + m + 1)).1 + 1 ≤ (0 : Fin (n + 1)).1 + m + 1 := by simp
      rw [dif_neg h1, dif_pos h2]
      rfl
    rw [h0, frameComp_apply]
    by_cases hj1 : j.1 + 1 ≤ m
    · have hj_ne : j.1 ≠ n + m := by omega
      rw [dif_neg hj_ne, frameComp_apply]
      have hL1 : ¬(j.1 + 1 + 1 ≤ (0 : Fin (n + 1)).1) := by simp
      have hL2 : j.1 + 1 + 1 ≤ (0 : Fin (n + 1)).1 + m + 1 := by simp; omega
      have hR1 : (j.cast (by omega) : Fin (m + n + 1)).1 + 1 ≤ (Fin.last m).1 := by simp; omega
      rw [dif_neg hL1, dif_pos hL2, dif_pos hR1, frameAct_rot_apply]
      rw [dif_neg (by simp; omega)]
      have heq : g ⟨j.1 + 1 - (0 : Fin (n + 1)).1, by omega⟩ =
          g ⟨(⟨(j.cast (by omega) : Fin (m + n + 1)).1, by simp; omega⟩ : Fin (m + 1)).1 + 1, by simp; omega⟩ := by
        congr 1
      rw [heq]; omega
    · by_cases hj_last : j.1 = n + m
      · rw [dif_pos hj_last]
        have hR1 : ¬((j.cast (by omega) : Fin (m + n + 1)).1 + 1 ≤ (Fin.last m).1) := by simp; omega
        have hR2 : (j.cast (by omega) : Fin (m + n + 1)).1 + 1 ≤ (Fin.last m).1 + n + 1 := by
          simp; omega
        rw [dif_neg hR1, dif_pos hR2, frameAct_rot_apply, frameAct_rot_apply]
        rw [dif_pos (by simp), dif_pos (by simp; omega)]
        omega
      · rw [dif_neg hj_last, frameComp_apply]
        have hL1 : ¬(j.1 + 1 + 1 ≤ (0 : Fin (n + 1)).1) := by simp
        have hL2 : ¬(j.1 + 1 + 1 ≤ (0 : Fin (n + 1)).1 + m + 1) := by simp; omega
        have hR1 : ¬((j.cast (by omega) : Fin (m + n + 1)).1 + 1 ≤ (Fin.last m).1) := by simp; omega
        have hR2 : (j.cast (by omega) : Fin (m + n + 1)).1 + 1 ≤ (Fin.last m).1 + n + 1 := by
          simp; omega
        rw [dif_neg hL1, dif_neg hL2, dif_neg hR1, dif_pos hR2, frameAct_rot_apply, frameAct_rot_apply]
        rw [dif_pos (by simp), dif_neg (by simp; omega)]
        have heq : f ⟨j.1 + 1 - m, by omega⟩ =
            f ⟨(⟨(j.cast (by omega) : Fin (m + n + 1)).1 - (Fin.last m).1, by simp; omega⟩ : Fin (n + 1)).1 + 1, by simp; omega⟩ := by
          congr 1; apply Fin.ext; simp; omega
        rw [heq]; omega
  · intro n m f g j k
    rw [frameAct_rot_apply]
    have h0 : frameComp f g j.succ 0 = f 0 := by
      rw [frameComp_apply]
      have h1 : (0 : Fin ((n + 1) + m + 1)).1 + 1 ≤ j.succ.1 := by simp
      rw [dif_pos h1]
      rfl
    rw [h0, frameComp_apply]
    by_cases hk1 : k.1 + 1 ≤ j.1
    · have hk_ne : k.1 ≠ (n + 1) + m := by omega
      rw [dif_neg hk_ne, frameComp_apply]
      have hL1 : k.1 + 1 + 1 ≤ j.succ.1 := by simp; omega
      have hR1 : k.1 + 1 ≤ j.castSucc.1 := by simp; omega
      rw [dif_pos hL1, dif_pos hR1, frameAct_rot_apply, dif_neg (by simp; omega)]
    · by_cases hk2 : k.1 + 1 ≤ j.1 + m + 1
      · have hk_ne : k.1 ≠ (n + 1) + m := by omega
        rw [dif_neg hk_ne, frameComp_apply]
        have hL1 : ¬(k.1 + 1 + 1 ≤ j.succ.1) := by simp; omega
        have hL2 : k.1 + 1 + 1 ≤ j.succ.1 + m + 1 := by simp; omega
        have hR1 : ¬(k.1 + 1 ≤ j.castSucc.1) := by simp; omega
        have hR2 : k.1 + 1 ≤ j.castSucc.1 + m + 1 := by simp; omega
        rw [dif_neg hL1, dif_pos hL2, dif_neg hR1, dif_pos hR2, frameAct_rot_apply]
        rw [dif_neg (by simp; omega)]
        have hf_eq : f j.succ = f ⟨j.castSucc.1 + 1, by simp⟩ := by
          congr 1
        have hg_eq : g ⟨k.1 + 1 - j.succ.1, by omega⟩ = g ⟨k.1 - j.castSucc.1, by omega⟩ := by
          congr 1; apply Fin.ext; simp
        rw [hf_eq, hg_eq]; omega
      · by_cases hk_last : k.1 = (n + 1) + m
        · rw [dif_pos hk_last]
          have hR1 : ¬(k.1 + 1 ≤ j.castSucc.1) := by simp; omega
          have hR2 : ¬(k.1 + 1 ≤ j.castSucc.1 + m + 1) := by simp; omega
          rw [dif_neg hR1, dif_neg hR2, frameAct_rot_apply, dif_pos (by simp; omega)]
        · rw [dif_neg hk_last, frameComp_apply]
          have hL1 : ¬(k.1 + 1 + 1 ≤ j.succ.1) := by simp; omega
          have hL2 : ¬(k.1 + 1 + 1 ≤ j.succ.1 + m + 1) := by simp; omega
          have hR1 : ¬(k.1 + 1 ≤ j.castSucc.1) := by simp; omega
          have hR2 : ¬(k.1 + 1 ≤ j.castSucc.1 + m + 1) := by simp; omega
          rw [dif_neg hL1, dif_neg hL2, dif_neg hR1, dif_neg hR2, frameAct_rot_apply]
          rw [dif_neg (by simp; omega)]
          have hf_eq : f ⟨k.1 + 1 - m, by omega⟩ =
              f ⟨(⟨k.1 - m, by omega⟩ : Fin (n + 2)).1 + 1, by simp; omega⟩ := by
            congr 1; apply Fin.ext; simp; omega
          rw [hf_eq]
