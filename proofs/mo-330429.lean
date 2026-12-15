import OMAStatements.S_mo_330429

/-!
# Complete First-Principles Proof of MathOverflow 330429
(Graeco-Latin Squares and Outer Automorphisms of S_n)

Single-leaf import (`OMAStatements.S_mo_330429`, which imports only `Mathlib.Logic.Basic`).
-/

namespace OMA.P_mo_330429

open OMA.S_mo_330429

/-! ### Section 1: Concrete `Perm n` Group Laws & Transposition Generation -/

private theorem perm_ext {n : Nat} {σ τ : Perm n} (h : ∀ x : Fin n, σ.toFun x = τ.toFun x) :
    σ = τ := by
  have hto : σ.toFun = τ.toFun := funext h
  have hinv : σ.invFun = τ.invFun := by
    funext x
    have h1 := σ.right_inv x
    have h2 : τ.toFun (σ.invFun x) = x := by rw [← hto]; exact h1
    calc
      σ.invFun x = τ.invFun (τ.toFun (σ.invFun x)) := (τ.left_inv (σ.invFun x)).symm
      _ = τ.invFun x := by rw [h2]
  cases σ; cases τ
  cases hto; cases hinv
  rfl

private theorem perm_mul_assoc {n : Nat} (a b c : Perm n) :
    Perm.mul (Perm.mul a b) c = Perm.mul a (Perm.mul b c) :=
  perm_ext (fun _ => rfl)

private theorem perm_one_mul {n : Nat} (a : Perm n) : Perm.mul (Perm.one n) a = a :=
  perm_ext (fun _ => rfl)

private theorem perm_mul_one {n : Nat} (a : Perm n) : Perm.mul a (Perm.one n) = a :=
  perm_ext (fun _ => rfl)

private theorem perm_inv_mul {n : Nat} (a : Perm n) : Perm.mul (Perm.inv a) a = Perm.one n :=
  perm_ext (fun x => a.left_inv x)

private theorem perm_mul_inv {n : Nat} (a : Perm n) : Perm.mul a (Perm.inv a) = Perm.one n :=
  perm_ext (fun x => a.right_inv x)

private theorem perm_toFun_inj {n : Nat} (σ : Perm n) {x y : Fin n}
    (h : σ.toFun x = σ.toFun y) : x = y := by
  have h1 := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

private theorem perm_swap_comm {n : Nat} (i j : Fin n) : Perm.swap i j = Perm.swap j i := by
  apply perm_ext; intro x
  dsimp [Perm.swap]
  by_cases h1 : x = i
  · subst h1
    by_cases h2 : x = j
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : x = j
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem perm_swap_mul_self {n : Nat} (i j : Fin n) :
    Perm.mul (Perm.swap i j) (Perm.swap i j) = Perm.one n := by
  apply perm_ext; intro x
  exact (Perm.swap i j).left_inv x

private theorem perm_conj_swap {n : Nat} (σ : Perm n) (i j : Fin n) :
    Perm.mul (Perm.mul σ (Perm.swap i j)) (Perm.inv σ) = Perm.swap (σ.toFun i) (σ.toFun j) := by
  apply perm_ext; intro x
  dsimp [Perm.mul, Perm.inv, Perm.swap]
  by_cases h1 : σ.invFun x = i
  · have hx : x = σ.toFun i := by rw [← h1, σ.right_inv]
    rw [h1, hx]; simp
  · by_cases h2 : σ.invFun x = j
    · have hx : x = σ.toFun j := by rw [← h2, σ.right_inv]
      have hji : j ≠ i := fun hc => h1 (h2.trans hc)
      have hx1 : σ.toFun j ≠ σ.toFun i := fun hc => hji (perm_toFun_inj σ hc)
      rw [h2, hx]; simp [hji, hx1]
    · have hx1 : x ≠ σ.toFun i := by
        intro hc; apply h1; rw [hc, σ.left_inv]
      have hx2 : x ≠ σ.toFun j := by
        intro hc; apply h2; rw [hc, σ.left_inv]
      simp [h1, h2, hx1, hx2, σ.right_inv]

private theorem perm_aut_map_one {n : Nat} (φ : PermAut n) :
    φ.toFun (Perm.one n) = Perm.one n := by
  have h1 : φ.toFun (Perm.one n) = Perm.mul (φ.toFun (Perm.one n)) (φ.toFun (Perm.one n)) := by
    conv => lhs; rw [← perm_one_mul (Perm.one n)]
    exact φ.map_mul (Perm.one n) (Perm.one n)
  have h2 := congrArg (Perm.mul (Perm.inv (φ.toFun (Perm.one n)))) h1
  rw [perm_inv_mul, ← perm_mul_assoc, perm_inv_mul, perm_one_mul] at h2
  exact h2.symm

private theorem perm_aut_inj {n : Nat} (φ : PermAut n) {σ τ : Perm n}
    (h : φ.toFun σ = φ.toFun τ) : σ = τ := by
  have h1 := congrArg φ.invFun h
  rw [φ.left_inv, φ.left_inv] at h1
  exact h1

/-- Generation of `S_n` by transpositions: induction principle for `Perm n`. -/
private theorem perm_ind_swap {n : Nat} (P : Perm n → Prop)
    (hone : P (Perm.one n))
    (hswap : ∀ (i j : Fin n) (σ : Perm n), i ≠ j → P σ → P (Perm.mul (Perm.swap i j) σ)) :
    ∀ σ : Perm n, P σ := by
  have haux : ∀ k : Nat, k ≤ n →
      ∀ σ : Perm n, (∀ x : Fin n, k ≤ x.val → σ.toFun x = x) → P σ := by
    intro k
    induction k with
    | zero =>
      intro _ σ hfix
      have hσ : σ = Perm.one n := perm_ext (fun x => hfix x (Nat.zero_le _))
      rw [hσ]; exact hone
    | succ k ih =>
      intro hkn σ hfix
      let i : Fin n := ⟨k, hkn⟩
      by_cases hsi : σ.toFun i = i
      · apply ih (Nat.le_of_lt hkn) σ
        intro x hkx
        by_cases hxk : x.val = k
        · have hxi : x = i := Fin.ext hxk
          rw [hxi]; exact hsi
        · exact hfix x (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkx (Ne.symm hxk)))
      · let j : Fin n := σ.toFun i
        have hij : i ≠ j := fun h => hsi h.symm
        have hj_lt : j.val < k + 1 := by
          cases Nat.lt_or_ge j.val (k + 1) with
          | inl hlt => exact hlt
          | inr hge =>
            have hfj : σ.toFun j = j := hfix j hge
            have hji : i = j := perm_toFun_inj σ (hfj.symm)
            exact False.elim (hij hji)
        let σ' : Perm n := Perm.mul (Perm.swap i j) σ
        have hfix' : ∀ x : Fin n, k ≤ x.val → σ'.toFun x = x := by
          intro x hkx
          by_cases hxk : x.val = k
          · have hxi : x = i := Fin.ext hxk
            rw [hxi]
            dsimp [σ', Perm.mul, Perm.swap, j]
            by_cases hj : σ.toFun i = i
            · exact False.elim (hsi hj)
            · simp [hj]
          · have hkx1 : k + 1 ≤ x.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hkx (Ne.symm hxk))
            have hfx : σ.toFun x = x := hfix x hkx1
            have hxi : x ≠ i := fun h => hxk (congrArg Fin.val h)
            have hxj : x ≠ j := fun h => Nat.not_lt_of_ge hkx1 (h ▸ hj_lt)
            dsimp [σ', Perm.mul, Perm.swap]
            rw [hfx]
            simp [hxi, hxj]
        have hP' : P σ' := ih (Nat.le_of_lt hkn) σ' hfix'
        have hσeq : σ = Perm.mul (Perm.swap i j) σ' := by
          dsimp [σ']
          rw [← perm_mul_assoc, perm_swap_mul_self, perm_one_mul]
        rw [hσeq]
        exact hswap i j σ' hij hP'
  intro σ
  exact haux n (Nat.le_refl n) σ (fun x hx => False.elim (Nat.not_lt_of_ge hx x.isLt))

/-- Every injective function `Fin n → Fin n` is surjective. -/
private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y : Fin n, f x = f y → x = y) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  induction n with
  | zero => intro y; exact Fin.elim0 y
  | succ m ih =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let y0 : Fin (m + 1) := f last
    let f' : Fin (m + 1) → Fin (m + 1) := fun x => (Perm.swap y0 last).toFun (f x)
    have hf'_inj : ∀ x y, f' x = f' y → x = y := fun x y h =>
      hinj x y (perm_toFun_inj (Perm.swap y0 last) h)
    have hf'_last : f' last = last := by
      dsimp [f', Perm.swap, y0]; simp
    have hf'_lt : ∀ x : Fin m, (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < m := by
      intro x
      have hne : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ≠ last := by
        intro hc
        have hx : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = last :=
          hf'_inj _ _ (hc.trans hf'_last.symm)
        exact Nat.ne_of_lt x.isLt (congrArg Fin.val hx)
      have hle : (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≤ m :=
        Nat.le_of_lt_succ (f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).isLt
      exact Nat.lt_of_le_of_ne hle (fun hv => hne (Fin.ext hv))
    let g : Fin m → Fin m := fun x => ⟨(f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val, hf'_lt x⟩
    have hg_inj : ∀ x y : Fin m, g x = g y → x = y := by
      intro x y h
      have h1 : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f' ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
        Fin.ext (congrArg (Fin.val (n := m)) h)
      exact Fin.ext (congrArg (Fin.val (n := m + 1)) (hf'_inj _ _ h1))
    have hg_surj := ih g hg_inj
    intro y
    let y' := (Perm.swap y0 last).toFun y
    by_cases hy' : y' = last
    · refine ⟨last, ?_⟩
      have h1 : (Perm.swap y0 last).toFun (f last) = (Perm.swap y0 last).toFun y :=
        hf'_last.trans hy'.symm
      exact perm_toFun_inj (Perm.swap y0 last) h1
    · have hylt : y'.val < m :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ y'.isLt) (fun hv => hy' (Fin.ext hv))
      rcases hg_surj ⟨y'.val, hylt⟩ with ⟨x, hx⟩
      refine ⟨⟨x.val, Nat.lt_succ_of_lt x.isLt⟩, ?_⟩
      have h1 : f' ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = y' := Fin.ext (congrArg (Fin.val (n := m)) hx)
      exact perm_toFun_inj (Perm.swap y0 last) h1

/-- Constructive search for an element in `Fin n` satisfying a decidable predicate. -/
private def findFinAux (n : Nat) (P : Fin n → Prop) [DecidablePred P] :
    (k : Nat) → k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if P ⟨k, hk⟩ then some ⟨k, hk⟩
    else findFinAux n P k (Nat.le_of_lt hk)

private theorem findFinAux_spec (n : Nat) (P : Fin n → Prop) [DecidablePred P] :
    ∀ (k : Nat) (hk : k ≤ n) (x : Fin n), findFinAux n P k hk = some x → P x := by
  intro k
  induction k with
  | zero => intro _ x h; cases h
  | succ k ih =>
    intro hk x h
    dsimp [findFinAux] at h
    split at h
    · cases h; assumption
    · exact ih (Nat.le_of_lt hk) x h

private theorem findFinAux_some (n : Nat) (P : Fin n → Prop) [DecidablePred P] :
    ∀ (k : Nat) (hk : k ≤ n), (∃ x : Fin n, x.val < k ∧ P x) →
      ∃ y : Fin n, findFinAux n P k hk = some y := by
  intro k
  induction k with
  | zero => intro _ ⟨x, hx, _⟩; exact False.elim (Nat.not_lt_zero _ hx)
  | succ k ih =>
    intro hk ⟨x, hx, hPx⟩
    dsimp [findFinAux]
    split
    · exact ⟨⟨k, hk⟩, rfl⟩
    · rename_i hnot
      have hne : x.val ≠ k := by
        intro heq; apply hnot
        have hxeq : x = ⟨k, hk⟩ := Fin.ext heq
        rw [← hxeq]; exact hPx
      exact ih (Nat.le_of_lt hk) ⟨x, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) hne, hPx⟩

/-- Constructive `Perm n` from any injective map `Fin n → Fin n`. -/
private def permOfInj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y : Fin n, f x = f y → x = y) : Perm n where
  toFun := f
  invFun y :=
    match findFinAux n (fun x => f x = y) n (Nat.le_refl n) with
    | some x => x
    | none => y
  left_inv x := by
    have hex : ∃ z : Fin n, z.val < n ∧ f z = f x := ⟨x, x.isLt, rfl⟩
    rcases findFinAux_some n (fun z => f z = f x) n (Nat.le_refl n) hex with ⟨y, hy⟩
    rw [hy]
    exact hinj y x (findFinAux_spec n (fun z => f z = f x) n (Nat.le_refl n) y hy)
  right_inv y := by
    rcases fin_surj_of_inj f hinj y with ⟨x, hx⟩
    have hex : ∃ z : Fin n, z.val < n ∧ f z = y := ⟨x, x.isLt, hx⟩
    rcases findFinAux_some n (fun z => f z = y) n (Nat.le_refl n) hex with ⟨w, hw⟩
    rw [hw]
    exact findFinAux_spec n (fun z => f z = y) n (Nat.le_refl n) w hw

/-! ### Section 2: Part 1 — Holder's Transposition Criterion for All `n` -/

private theorem swap_moves_iff {n : Nat} {a b x : Fin n} (hab : a ≠ b) :
    (Perm.swap a b).toFun x ≠ x ↔ x = a ∨ x = b := by
  dsimp [Perm.swap]
  constructor
  · intro h
    by_cases h1 : x = a
    · exact Or.inl h1
    · by_cases h2 : x = b
      · exact Or.inr h2
      · simp [h1, h2] at h
  · rintro (rfl | rfl)
    · simp [hab.symm]
    · simp [hab.symm, hab]

private theorem swap_eq_of_moves {n : Nat} {a b u v : Fin n} (hab : a ≠ b) (huv : u ≠ v)
    (hu : (Perm.swap a b).toFun u ≠ u) (hv : (Perm.swap a b).toFun v ≠ v) :
    Perm.swap a b = Perm.swap u v := by
  rcases (swap_moves_iff hab).1 hu with rfl | rfl <;>
  rcases (swap_moves_iff hab).1 hv with rfl | rfl
  · exact False.elim (huv rfl)
  · rfl
  · exact perm_swap_comm _ _
  · exact False.elim (huv rfl)

private theorem swap_comm_of_disjoint {n : Nat} {a b c d : Fin n}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Perm.mul (Perm.swap a b) (Perm.swap c d) = Perm.mul (Perm.swap c d) (Perm.swap a b) := by
  apply perm_ext; intro x
  dsimp [Perm.mul, Perm.swap]
  by_cases hxa : x = a
  · subst hxa; simp [hac, had, hbc, hbd]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa, hbc, hbd, hac, had]
    · by_cases hxc : x = c
      · subst hxc; simp [hxa, hxb, had.symm, hbd.symm]
      · by_cases hxd : x = d
        · subst hxd; simp [hxa, hxb, hxc, hac.symm, hbc.symm]
        · simp [hxa, hxb, hxc, hxd]

private theorem swap_noncomm_of_shared {n : Nat} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Perm.mul (Perm.swap a b) (Perm.swap a c) ≠ Perm.mul (Perm.swap a c) (Perm.swap a b) := by
  intro h
  have h1 := congrArg (fun p : Perm n => p.toFun a) h
  dsimp [Perm.mul, Perm.swap] at h1
  simp [hab.symm, hac.symm, hbc.symm, hbc] at h1

private theorem swap_conj_shared {n : Nat} {a b c : Fin n}
    (hac : a ≠ c) (hbc : b ≠ c) :
    Perm.mul (Perm.mul (Perm.swap a b) (Perm.swap a c)) (Perm.swap a b) = Perm.swap b c := by
  have h := perm_conj_swap (Perm.swap a b) a c
  change Perm.mul (Perm.mul (Perm.swap a b) (Perm.swap a c)) (Perm.swap a b) =
         Perm.swap ((Perm.swap a b).toFun a) ((Perm.swap a b).toFun c) at h
  rw [h]; dsimp [Perm.swap]
  simp [hac.symm, hbc.symm]

private theorem part1_holder_criterion :
    ∀ (n : Nat) (φ : PermAut n),
      IsInnerAut φ ↔ ∀ τ : Perm n, IsTransposition τ → IsTransposition (φ.toFun τ) := by
  intro n φ
  constructor
  · rintro ⟨σ, hσ⟩ τ ⟨i, j, hij, rfl⟩
    refine ⟨σ.toFun i, σ.toFun j, fun hc => hij (perm_toFun_inj σ hc), ?_⟩
    rw [hσ, perm_conj_swap]
  · intro hpres
    by_cases hn3 : n < 3
    · refine ⟨Perm.one n, fun τ => ?_⟩
      change φ.toFun τ = Perm.mul (Perm.mul (Perm.one n) τ) (Perm.one n)
      rw [perm_one_mul, perm_mul_one]
      have htriv : ∀ (p : Perm n),
          (∀ i j : Fin n, i ≠ j → φ.toFun (Perm.swap i j) = Perm.swap i j) →
          φ.toFun p = p := by
        intro p hsw
        refine perm_ind_swap (fun q => φ.toFun q = q) (perm_aut_map_one φ) ?_ p
        intro i j σ hij ih
        rw [φ.map_mul, hsw i j hij, ih]
      apply htriv
      intro i j hij
      rcases hpres (Perm.swap i j) ⟨i, j, hij, rfl⟩ with ⟨u, v, huv, hφ⟩
      rw [hφ]
      have hcases : (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
        have hi := i.isLt; have hj := j.isLt; have hu := u.isLt; have hv := v.isLt
        have hne_ij : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hne_uv : u.val ≠ v.val := fun h => huv (Fin.ext h)
        match n, hn3 with
        | 0, _ => exact Fin.elim0 i
        | 1, _ => omega
        | 2, _ =>
          have : (u.val = i.val ∧ v.val = j.val) ∨ (u.val = j.val ∧ v.val = i.val) := by omega
          rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
          · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact perm_swap_comm _ _
    · have hn : 3 ≤ n := Nat.le_of_not_lt hn3
      have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
      let nxt1 : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
      let nxt2 : Fin n → Fin n := fun i => ⟨(i.val + 2) % n, Nat.mod_lt _ hn0⟩
      have h_ne1 : ∀ i : Fin n, i ≠ nxt1 i := by
        intro i h; have hv := congrArg Fin.val h; dsimp [nxt1] at hv
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heq : i.val + 1 = n := by have := i.isLt; omega
          rw [heq, Nat.mod_self] at hv; omega
      have h_ne2 : ∀ i : Fin n, i ≠ nxt2 i := by
        intro i h; have hv := congrArg Fin.val h; dsimp [nxt2] at hv
        by_cases hlt : i.val + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heq : i.val + 2 = n + (i.val + 2 - n) := by have := i.isLt; omega
          have hlt2 : i.val + 2 - n < n := by have := i.isLt; omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2] at hv; omega
      have h_ne12 : ∀ i : Fin n, nxt1 i ≠ nxt2 i := by
        intro i h; have hv := congrArg Fin.val h; dsimp [nxt1, nxt2] at hv
        by_cases hlt2 : i.val + 2 < n
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < n), Nat.mod_eq_of_lt hlt2] at hv; omega
        · by_cases hlt1 : i.val + 1 < n
          · have heq2 : i.val + 2 = n := by omega
            rw [Nat.mod_eq_of_lt hlt1, heq2, Nat.mod_self] at hv; omega
          · have heq1 : i.val + 1 = n := by have := i.isLt; omega
            have heq2 : i.val + 2 = n + 1 := by omega
            rw [heq1, Nat.mod_self, heq2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv; omega
      have hstar : ∀ i : Fin n,
          ∃ p : Fin n, ∀ l : Fin n, l ≠ i → (φ.toFun (Perm.swap i l)).toFun p ≠ p := by
        intro i
        let j := nxt1 i
        let k := nxt2 i
        have hij : i ≠ j := h_ne1 i
        have hik : i ≠ k := h_ne2 i
        have hjk : j ≠ k := h_ne12 i
        rcases hpres (Perm.swap i j) ⟨i, j, hij, rfl⟩ with ⟨a, b, hab, hφj⟩
        rcases hpres (Perm.swap i k) ⟨i, k, hik, rfl⟩ with ⟨c, d, hcd, hφk⟩
        have hnc : Perm.mul (Perm.swap a b) (Perm.swap c d) ≠
                   Perm.mul (Perm.swap c d) (Perm.swap a b) := by
          rw [← hφj, ← hφk, ← φ.map_mul, ← φ.map_mul]
          intro hc
          exact swap_noncomm_of_shared hij hik hjk (perm_aut_inj φ hc)
        have hne_sw : Perm.swap a b ≠ Perm.swap c d := by
          rw [← hφj, ← hφk]
          intro hc
          have h1 := congrArg (fun p : Perm n => p.toFun j) (perm_aut_inj φ hc)
          dsimp [Perm.swap] at h1
          simp [hij.symm, hjk] at h1
          exact hij h1
        have hex_pqr : ∃ p q r : Fin n, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
            φ.toFun (Perm.swap i j) = Perm.swap p q ∧
            φ.toFun (Perm.swap i k) = Perm.swap p r := by
          by_cases hac : a = c
          · subst hac
            have hbd : b ≠ d := fun h => by subst h; exact hne_sw rfl
            exact ⟨a, b, d, hab, hcd, hbd, hφj, hφk⟩
          · by_cases had : a = d
            · subst had
              have hbc : b ≠ c := fun h => by subst h; exact hne_sw (perm_swap_comm _ _)
              exact ⟨a, b, c, hab, hcd.symm, hbc, hφj, hφk.trans (perm_swap_comm _ _)⟩
            · by_cases hbc : b = c
              · subst hbc
                exact ⟨b, a, d, hab.symm, hcd, had, hφj.trans (perm_swap_comm _ _), hφk⟩
              · by_cases hbd : b = d
                · subst hbd
                  exact ⟨b, a, c, hab.symm, hcd.symm, hac,
                         hφj.trans (perm_swap_comm _ _), hφk.trans (perm_swap_comm _ _)⟩
                · exact False.elim (hnc (swap_comm_of_disjoint hac had hbc hbd))
        rcases hex_pqr with ⟨p, q, r, hpq, hpr, hqr, hφ1, hφ2⟩
        refine ⟨p, fun l hli => ?_⟩
        by_cases hlj : l = j
        · subst hlj; rw [hφ1]; exact (swap_moves_iff hpq).2 (Or.inl rfl)
        · by_cases hlk : l = k
          · subst hlk; rw [hφ2]; exact (swap_moves_iff hpr).2 (Or.inl rfl)
          · rcases hpres (Perm.swap i l) ⟨i, l, hli.symm, rfl⟩ with ⟨u, v, huv, hφl⟩
            rw [hφl]
            by_cases hpu : p = u
            · subst hpu; exact (swap_moves_iff huv).2 (Or.inl rfl)
            · by_cases hpv : p = v
              · subst hpv; exact (swap_moves_iff huv).2 (Or.inr rfl)
              · have hnc1 : Perm.mul (Perm.swap p q) (Perm.swap u v) ≠
                            Perm.mul (Perm.swap u v) (Perm.swap p q) := by
                  rw [← hφ1, ← hφl, ← φ.map_mul, ← φ.map_mul]
                  intro hc
                  exact swap_noncomm_of_shared hij hli.symm (Ne.symm hlj) (perm_aut_inj φ hc)
                have hnc2 : Perm.mul (Perm.swap p r) (Perm.swap u v) ≠
                            Perm.mul (Perm.swap u v) (Perm.swap p r) := by
                  rw [← hφ2, ← hφl, ← φ.map_mul, ← φ.map_mul]
                  intro hc
                  exact swap_noncomm_of_shared hik hli.symm (Ne.symm hlk) (perm_aut_inj φ hc)
                have hq_in : q = u ∨ q = v := by
                  by_cases hqu : q = u
                  · exact Or.inl hqu
                  · by_cases hqv : q = v
                    · exact Or.inr hqv
                    · exact False.elim (hnc1 (swap_comm_of_disjoint hpu hpv hqu hqv))
                have hr_in : r = u ∨ r = v := by
                  by_cases hru : r = u
                  · exact Or.inl hru
                  · by_cases hrv : r = v
                    · exact Or.inr hrv
                    · exact False.elim (hnc2 (swap_comm_of_disjoint hpu hpv hru hrv))
                have huv_qr : Perm.swap u v = Perm.swap q r := by
                  rcases hq_in with rfl | rfl <;> rcases hr_in with rfl | rfl
                  · exact False.elim (hqr rfl)
                  · rfl
                  · exact perm_swap_comm _ _
                  · exact False.elim (hqr rfl)
                have hφjk : φ.toFun (Perm.swap j k) = Perm.swap q r := by
                  rw [← swap_conj_shared hik hjk, φ.map_mul, φ.map_mul, hφ1, hφ2]
                  exact swap_conj_shared hpr hqr
                have h_eq : Perm.swap i l = Perm.swap j k :=
                  perm_aut_inj φ (by rw [hφl, huv_qr, hφjk])
                have h_app := congrArg (fun w : Perm n => w.toFun i) h_eq
                dsimp [Perm.swap] at h_app
                simp [hij, hik] at h_app
                exact False.elim (hli h_app)
      let Pstar : Fin n → Fin n → Prop :=
        fun i p => (φ.toFun (Perm.swap i (nxt1 i))).toFun p ≠ p ∧
                   (φ.toFun (Perm.swap i (nxt2 i))).toFun p ≠ p
      have hPstar_ex : ∀ i : Fin n, ∃ p : Fin n, p.val < n ∧ Pstar i p := by
        intro i
        rcases hstar i with ⟨p, hp⟩
        exact ⟨p, p.isLt, hp (nxt1 i) (h_ne1 i).symm, hp (nxt2 i) (h_ne2 i).symm⟩
      let f : Fin n → Fin n := fun i =>
        match findFinAux n (Pstar i) n (Nat.le_refl n) with
        | some p => p
        | none => i
      have hf_moves : ∀ i l : Fin n, l ≠ i → (φ.toFun (Perm.swap i l)).toFun (f i) ≠ f i := by
        intro i l hli
        rcases findFinAux_some n (Pstar i) n (Nat.le_refl n) (hPstar_ex i) with ⟨p, hp_some⟩
        have hfi : f i = p := by dsimp [f]; rw [hp_some]
        rw [hfi]
        have hP : Pstar i p := findFinAux_spec n (Pstar i) n (Nat.le_refl n) p hp_some
        rcases hstar i with ⟨p0, hp0⟩
        have hp_eq : p = p0 := by
          rcases hpres (Perm.swap i (nxt1 i)) ⟨i, nxt1 i, h_ne1 i, rfl⟩ with ⟨a, b, hab, h1⟩
          rcases hpres (Perm.swap i (nxt2 i)) ⟨i, nxt2 i, h_ne2 i, rfl⟩ with ⟨c, d, hcd, h2⟩
          have hp1 : p = a ∨ p = b := (swap_moves_iff hab).1 (h1 ▸ hP.1)
          have hp2 : p = c ∨ p = d := (swap_moves_iff hcd).1 (h2 ▸ hP.2)
          have h01 : p0 = a ∨ p0 = b := (swap_moves_iff hab).1 (h1 ▸ hp0 (nxt1 i) (h_ne1 i).symm)
          have h02 : p0 = c ∨ p0 = d := (swap_moves_iff hcd).1 (h2 ▸ hp0 (nxt2 i) (h_ne2 i).symm)
          by_cases hpp0 : p = p0
          · exact hpp0
          · have heq1 : Perm.swap a b = Perm.swap p p0 :=
              swap_eq_of_moves hab hpp0 ((swap_moves_iff hab).2 hp1) ((swap_moves_iff hab).2 h01)
            have heq2 : Perm.swap c d = Perm.swap p p0 :=
              swap_eq_of_moves hcd hpp0 ((swap_moves_iff hcd).2 hp2) ((swap_moves_iff hcd).2 h02)
            have hsw : Perm.swap i (nxt1 i) = Perm.swap i (nxt2 i) :=
              perm_aut_inj φ (by rw [h1, h2, heq1, heq2])
            have h_app := congrArg (fun w : Perm n => w.toFun i) hsw
            dsimp [Perm.swap] at h_app
            exact False.elim (h_ne12 i (by simpa using h_app))
        rw [hp_eq]
        exact hp0 l hli
      have hf_inj : ∀ i j : Fin n, f i = f j → i = j := by
        intro i j hfij
        by_cases hij : i = j
        · exact hij
        · have hex_k : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
            by_cases h1 : nxt1 i = j
            · exact ⟨nxt2 i, (h_ne2 i).symm, fun hc => h_ne12 i (h1.trans hc.symm)⟩
            · exact ⟨nxt1 i, (h_ne1 i).symm, h1⟩
          rcases hex_k with ⟨k, hki, hkj⟩
          rcases hpres (Perm.swap i j) ⟨i, j, hij, rfl⟩ with ⟨a, b, hab, hφ1⟩
          rcases hpres (Perm.swap i k) ⟨i, k, hki.symm, rfl⟩ with ⟨c, d, hcd, hφ2⟩
          let p := f i
          have hp1 : (Perm.swap a b).toFun p ≠ p := hφ1 ▸ hf_moves i j (Ne.symm hij)
          have hp2 : (Perm.swap c d).toFun p ≠ p := hφ2 ▸ hf_moves i k hki
          have hp3 : (φ.toFun (Perm.swap j k)).toFun p ≠ p := by
            rw [show p = f j from hfij]; exact hf_moves j k hkj
          have h1_pq : ∃ q : Fin n, p ≠ q ∧ Perm.swap a b = Perm.swap p q := by
            rcases (swap_moves_iff hab).1 hp1 with rfl | rfl
            · exact ⟨b, hab, rfl⟩
            · exact ⟨a, hab.symm, perm_swap_comm _ _⟩
          have h2_pr : ∃ r : Fin n, p ≠ r ∧ Perm.swap c d = Perm.swap p r := by
            rcases (swap_moves_iff hcd).1 hp2 with rfl | rfl
            · exact ⟨d, hcd, rfl⟩
            · exact ⟨c, hcd.symm, perm_swap_comm _ _⟩
          rcases h1_pq with ⟨q, hpq, heq1⟩
          rcases h2_pr with ⟨r, hpr, heq2⟩
          have hqr : q ≠ r := by
            intro hc; subst hc
            have hsw : Perm.swap i j = Perm.swap i k :=
              perm_aut_inj φ (by rw [hφ1, hφ2, heq1, heq2])
            have h_app := congrArg (fun w : Perm n => w.toFun i) hsw
            dsimp [Perm.swap] at h_app
            exact hkj (by simpa using h_app.symm)
          have hφjk : φ.toFun (Perm.swap j k) = Perm.swap q r := by
            rw [← swap_conj_shared hki.symm (Ne.symm hkj), φ.map_mul, φ.map_mul,
                hφ1, hφ2, heq1, heq2]
            exact swap_conj_shared hpr hqr
          rw [hφjk] at hp3
          rcases (swap_moves_iff hqr).1 hp3 with h1 | h2
          · exact False.elim (hpq h1)
          · exact False.elim (hpr h2)
      let σ : Perm n := permOfInj f hf_inj
      refine ⟨σ, fun τ => ?_⟩
      refine perm_ind_swap (fun w => φ.toFun w = Perm.mul (Perm.mul σ w) (Perm.inv σ)) ?_ ?_ τ
      · rw [perm_aut_map_one, perm_mul_one, perm_mul_inv]
      · intro i j w hij ih
        rw [φ.map_mul, ih]
        have hsw : φ.toFun (Perm.swap i j) = Perm.swap (σ.toFun i) (σ.toFun j) := by
          rcases hpres (Perm.swap i j) ⟨i, j, hij, rfl⟩ with ⟨a, b, hab, hφ⟩
          rw [hφ]
          exact swap_eq_of_moves hab (fun hc => hij (hf_inj i j hc))
            (hφ ▸ hf_moves i j (Ne.symm hij))
            (hφ ▸ by rw [perm_swap_comm]; exact hf_moves j i hij)
        rw [hsw, ← perm_conj_swap]
        rw [perm_mul_assoc, ← perm_mul_assoc (Perm.inv σ), ← perm_mul_assoc (Perm.inv σ) σ w,
            perm_inv_mul, perm_one_mul, ← perm_mul_assoc, ← perm_mul_assoc]

/-! ### Section 3: Part 2 — Exact Involution Class Divisibility & `n = 6, k = 3` Uniqueness -/

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

private theorem pow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (pow2_pos k) (by decide)

private def invCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ + 1 => 0
  | n + 2, k + 1 => invCount (n + 1) (k + 1) + (n + 1) * invCount n k

private theorem invCount_zero_of_lt : ∀ (N n k : Nat), n ≤ N → n < 2 * k → invCount n k = 0 := by
  intro N
  induction N with
  | zero =>
    intro n k hn hk
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    cases k with | zero => omega | succ _ => rfl
  | succ M ih =>
    intro n k hn hk
    cases k with
    | zero => omega
    | succ j =>
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r =>
          rw [invCount, ih (r + 1) (j + 1) (by omega) (by omega),
              ih r j (by omega) (by omega)]
          simp

private theorem invCount_mul_denom :
    ∀ (n k : Nat), 2 * k ≤ n →
      invCount n k * (2 ^ k * fact k * fact (n - 2 * k)) = fact n := by
  have hstrong : ∀ (N n k : Nat), n ≤ N → 2 * k ≤ n →
      invCount n k * (2 ^ k * fact k * fact (n - 2 * k)) = fact n := by
    intro N
    induction N with
    | zero =>
      intro n k hn hk
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      have hk0 : k = 0 := by omega
      subst hn0; subst hk0; rfl
    | succ M ih =>
      intro n k hn hk
      cases k with
      | zero => simp [invCount, fact]
      | succ j =>
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ r =>
            have h2 : invCount r j * (2 ^ j * fact j * fact (r - 2 * j)) = fact r :=
              ih r j (by omega) (by omega)
            have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
            have hfj : fact (j + 1) = (j + 1) * fact j := rfl
            have hsub : r + 2 - 2 * (j + 1) = r - 2 * j := by omega
            have hterm2 :
                (r + 1) * invCount r j * (2 ^ (j + 1) * fact (j + 1) * fact (r - 2 * j)) =
                (2 * j + 2) * fact (r + 1) := by
              rw [hpow, hfj]
              calc
                (r + 1) * invCount r j *
                    (2 * 2 ^ j * ((j + 1) * fact j) * fact (r - 2 * j))
                  = (2 * j + 2) * ((r + 1) *
                    (invCount r j * (2 ^ j * fact j * fact (r - 2 * j)))) := by
                    have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
                    rw [← h2j]
                    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                _ = (2 * j + 2) * ((r + 1) * fact r) := by rw [h2]
                _ = (2 * j + 2) * fact (r + 1) := rfl
            rw [invCount, Nat.add_mul, hsub, hterm2]
            by_cases hbound : 2 * (j + 1) ≤ r + 1
            · have h1 := ih (r + 1) (j + 1) (by omega) hbound
              have hsub1 : r + 1 - 2 * (j + 1) + 1 = r - 2 * j := by omega
              have hfr : fact (r - 2 * j) = (r - 2 * j) * fact (r + 1 - 2 * (j + 1)) := by
                rw [← hsub1]; rfl
              have hterm1 :
                  invCount (r + 1) (j + 1) * (2 ^ (j + 1) * fact (j + 1) * fact (r - 2 * j)) =
                  (r - 2 * j) * fact (r + 1) := by
                rw [hfr]
                calc
                  invCount (r + 1) (j + 1) *
                      (2 ^ (j + 1) * fact (j + 1) * ((r - 2 * j) * fact (r + 1 - 2 * (j + 1))))
                    = (r - 2 * j) *
                      (invCount (r + 1) (j + 1) *
                        (2 ^ (j + 1) * fact (j + 1) * fact (r + 1 - 2 * (j + 1)))) := by
                      simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  _ = (r - 2 * j) * fact (r + 1) := by rw [h1]
              rw [hterm1, ← Nat.add_mul]
              have hsum : r - 2 * j + (2 * j + 2) = r + 2 := by omega
              rw [hsum]; rfl
            · have hzero : invCount (r + 1) (j + 1) = 0 :=
                invCount_zero_of_lt (r + 1) (r + 1) (j + 1) (Nat.le_refl _) (by omega)
              rw [hzero, Nat.zero_mul, Nat.zero_add]
              have hsum : 2 * j + 2 = r + 2 := by omega
              rw [hsum]; rfl
  intro n k hk
  exact hstrong n n k (Nat.le_refl n) hk

private theorem pow2_fact_lt_double :
    ∀ k : Nat, 4 ≤ k → 2 ^ (k - 1) * fact k < fact (2 * k - 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 3
    · subst hm; decide
    · have hm4 : 4 ≤ m := by omega
      have hih := ih hm4
      have h1 : 2 ^ m * fact (m + 1) = (2 * (m + 1)) * (2 ^ (m - 1) * fact m) := by
        have hpm : 2 ^ m = 2 * 2 ^ (m - 1) := by
          cases m with | zero => omega | succ m' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
        rw [hpm]; change 2 * 2 ^ (m - 1) * ((m + 1) * fact m) = _
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have h2 : fact (2 * (m + 1) - 2) = (2 * m) * (2 * m - 1) * fact (2 * m - 2) := by
        have heq1 : 2 * (m + 1) - 2 = (2 * m - 1) + 1 := by omega
        have heq2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        rw [heq1, fact, heq2, fact]
        have h3 : (2 * m - 2) + 1 + 1 = 2 * m := by omega
        have h4 : (2 * m - 2) + 1 = 2 * m - 1 := by omega
        rw [h3, h4]; simp [Nat.mul_assoc]
      rw [show m + 1 - 1 = m by omega, h1, h2]
      have hcoeff : 2 * (m + 1) ≤ (2 * m) * (2 * m - 1) := by
        have ha : 2 * (m + 1) ≤ 2 * m * 2 := by omega
        have hb : 2 ≤ 2 * m - 1 := by omega
        exact Nat.le_trans ha (Nat.mul_le_mul_left (2 * m) hb)
      have hlt1 : 2 * (m + 1) * (2 ^ (m - 1) * fact m) < 2 * (m + 1) * fact (2 * m - 2) :=
        Nat.mul_lt_mul_of_pos_left hih (by omega)
      have hle2 : 2 * (m + 1) * fact (2 * m - 2) ≤ (2 * m) * (2 * m - 1) * fact (2 * m - 2) :=
        Nat.mul_le_mul_right _ hcoeff
      exact Nat.lt_of_lt_of_le hlt1 hle2

private theorem denom_lt_fact_of_ge4 :
    ∀ (k n : Nat), 4 ≤ k → 2 * k ≤ n →
      2 ^ (k - 1) * fact k * fact (n - 2 * k) < fact (n - 2) := by
  intro k n hk hkn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hbase : m + 1 = 2 * k
    · rw [hbase, Nat.sub_self]
      change 2 ^ (k - 1) * fact k * 1 < fact (2 * k - 2)
      rw [Nat.mul_one]
      exact pow2_fact_lt_double k hk
    · have hm : 2 * k ≤ m := by omega
      have hih := ih hm
      have hsub : m + 1 - 2 * k = (m - 2 * k) + 1 := by omega
      have hsub2 : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [hsub, fact, hsub2, fact]
      have hlt_c : (m - 2 * k) + 1 ≤ (m - 2) + 1 := by omega
      have h1 : 2 ^ (k - 1) * fact k * (((m - 2 * k) + 1) * fact (m - 2 * k)) =
                ((m - 2 * k) + 1) * (2 ^ (k - 1) * fact k * fact (m - 2 * k)) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [h1]
      have hlt1 : ((m - 2 * k) + 1) * (2 ^ (k - 1) * fact k * fact (m - 2 * k)) <
                  ((m - 2 * k) + 1) * fact (m - 2) :=
        Nat.mul_lt_mul_of_pos_left hih (Nat.succ_pos _)
      have hle2 : ((m - 2 * k) + 1) * fact (m - 2) ≤ ((m - 2) + 1) * fact (m - 2) :=
        Nat.mul_le_mul_right _ hlt_c
      exact Nat.lt_of_lt_of_le hlt1 hle2

private theorem part2_involution_uniqueness :
    ∀ (n k : Nat), 2 ≤ k → 2 * k ≤ n →
      (2 ^ k * fact k * fact (n - 2 * k)) ∣ fact n ∧
      (invClassSize n k = choose2 n ↔ n = 6 ∧ k = 3) := by
  intro n k hk hkn
  have hmul := invCount_mul_denom n k hkn
  have hpos : 0 < 2 ^ k * fact k * fact (n - 2 * k) :=
    Nat.mul_pos (Nat.mul_pos (pow2_pos k) (fact_pos k)) (fact_pos _)
  refine ⟨⟨invCount n k, by rw [Nat.mul_comm]; exact hmul.symm⟩, ?_⟩
  constructor
  · intro heq
    have hdiv : invClassSize n k * (2 ^ k * fact k * fact (n - 2 * k)) = fact n := by
      dsimp [invClassSize]
      rw [← hmul, Nat.mul_div_cancel _ hpos, hmul]
    rw [heq] at hdiv
    -- 2 * choose2 n = n * (n - 1)
    have hch2 : 2 * choose2 n = n * (n - 1) := by
      dsimp [choose2]
      have heven : 2 ∣ n * (n - 1) := by
        by_cases hpar : n % 2 = 0
        · refine ⟨(n / 2) * (n - 1), ?_⟩
          rw [← Nat.mul_assoc, show 2 * (n / 2) = n by omega]
        · refine ⟨n * ((n - 1) / 2), ?_⟩
          rw [Nat.mul_left_comm, show 2 * ((n - 1) / 2) = n - 1 by omega]
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
    -- Multiply hdiv by 2 and cancel n * (n - 1) > 0
    have hn4 : 4 ≤ n := by omega
    have hfn : fact n = n * (n - 1) * fact (n - 2) := by
      have e1 : n = (n - 1) + 1 := by omega
      have e2 : n - 1 = (n - 2) + 1 := by omega
      conv => lhs; rw [e1, fact, e2, fact]
      rw [← e2, ← e1, Nat.mul_assoc]
    have h2eq : n * (n - 1) * (2 ^ k * fact k * fact (n - 2 * k)) =
                n * (n - 1) * (2 * fact (n - 2)) := by
      have h1 := congrArg (2 * ·) hdiv
      rw [← Nat.mul_assoc, hch2, hfn] at h1
      rw [h1]
      simp [Nat.mul_assoc, Nat.mul_left_comm]
    have hnn1 : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have hcancel : 2 ^ k * fact k * fact (n - 2 * k) = 2 * fact (n - 2) :=
      Nat.eq_of_mul_eq_mul_left hnn1 h2eq
    have hpowk : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with | zero => omega | succ k' => rw [Nat.pow_succ, Nat.mul_comm]; rfl
    rw [hpowk, Nat.mul_assoc, Nat.mul_assoc] at hcancel
    have hkey : 2 ^ (k - 1) * fact k * fact (n - 2 * k) = fact (n - 2) := by
      have h' : 2 * (2 ^ (k - 1) * fact k * fact (n - 2 * k)) = 2 * fact (n - 2) := by
        simpa [Nat.mul_assoc] using hcancel
      exact Nat.eq_of_mul_eq_mul_left (by decide) h'
    by_cases hk2 : k = 2
    · subst hk2
      have hsub : n - 2 = (n - 4) + 2 := by omega
      have hfn2 : fact (n - 2) = (n - 2) * (n - 3) * fact (n - 4) := by
        have e1 : n - 2 = (n - 3) + 1 := by omega
        have e2 : n - 3 = (n - 4) + 1 := by omega
        conv => lhs; rw [e1, fact, e2, fact]
        rw [← e2, ← e1, Nat.mul_assoc]
      rw [hfn2] at hkey
      have h4 : 4 * fact (n - 4) = (n - 2) * (n - 3) * fact (n - 4) := hkey
      have hprod : 4 = (n - 2) * (n - 3) :=
        Nat.eq_of_mul_eq_mul_right (fact_pos (n - 4)) h4
      have hle5 : n ≤ 5 := by
        by_cases h6 : 6 ≤ n
        · have : 4 * 3 ≤ (n - 2) * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
          omega
        · omega
      have hn45 : n = 4 ∨ n = 5 := by omega
      rcases hn45 with rfl | rfl <;> simp at hprod
    · by_cases hk3 : k = 3
      · subst hk3
        have hn6 : 6 ≤ n := by omega
        have hfn2 : fact (n - 2) = (n - 2) * (n - 3) * (n - 4) * (n - 5) * fact (n - 6) := by
          have e1 : n - 2 = (n - 3) + 1 := by omega
          have e2 : n - 3 = (n - 4) + 1 := by omega
          have e3 : n - 4 = (n - 5) + 1 := by omega
          have e4 : n - 5 = (n - 6) + 1 := by omega
          conv => lhs; rw [e1, fact, e2, fact, e3, fact, e4, fact]
          rw [← e4, ← e3, ← e2, ← e1]
          simp [Nat.mul_assoc]
        rw [hfn2] at hkey
        have h24 : 24 * fact (n - 6) = (n - 2) * (n - 3) * (n - 4) * (n - 5) * fact (n - 6) := hkey
        have hprod : 24 = (n - 2) * (n - 3) * (n - 4) * (n - 5) :=
          Nat.eq_of_mul_eq_mul_right (fact_pos (n - 6)) h24
        by_cases hn6eq : n = 6
        · exact ⟨hn6eq, rfl⟩
        · have hn7 : 7 ≤ n := by omega
          have hbig : 5 * 4 * 3 * 2 ≤ (n - 2) * (n - 3) * (n - 4) * (n - 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
          omega
      · have hk4 : 4 ≤ k := by omega
        exact False.elim (Nat.ne_of_lt (denom_lt_fact_of_ge4 k n hk4 hkn) hkey)
  · rintro ⟨rfl, rfl⟩; decide

/-! ### Section 4: Part 3 — Sylvester's 6 Synthematic Totals & Involutive Outer Automorphism of `S_6` -/

/-- Edge-coloring of `K_6` for each of Sylvester's 6 synthematic totals (in involutive order). -/
private def color6 (t a b : Fin 6) : Nat :=
  match t.val, a.val, b.val with
  -- T0
  | 0, 0, 1 | 0, 1, 0 | 0, 2, 3 | 0, 3, 2 | 0, 4, 5 | 0, 5, 4 => 0
  | 0, 0, 2 | 0, 2, 0 | 0, 1, 4 | 0, 4, 1 | 0, 3, 5 | 0, 5, 3 => 1
  | 0, 0, 3 | 0, 3, 0 | 0, 1, 5 | 0, 5, 1 | 0, 2, 4 | 0, 4, 2 => 2
  | 0, 0, 4 | 0, 4, 0 | 0, 1, 3 | 0, 3, 1 | 0, 2, 5 | 0, 5, 2 => 3
  | 0, 0, 5 | 0, 5, 0 | 0, 1, 2 | 0, 2, 1 | 0, 3, 4 | 0, 4, 3 => 4
  -- T1
  | 1, 0, 1 | 1, 1, 0 | 1, 2, 3 | 1, 3, 2 | 1, 4, 5 | 1, 5, 4 => 0
  | 1, 0, 2 | 1, 2, 0 | 1, 1, 5 | 1, 5, 1 | 1, 3, 4 | 1, 4, 3 => 1
  | 1, 0, 3 | 1, 3, 0 | 1, 1, 4 | 1, 4, 1 | 1, 2, 5 | 1, 5, 2 => 2
  | 1, 0, 4 | 1, 4, 0 | 1, 1, 2 | 1, 2, 1 | 1, 3, 5 | 1, 5, 3 => 3
  | 1, 0, 5 | 1, 5, 0 | 1, 1, 3 | 1, 3, 1 | 1, 2, 4 | 1, 4, 2 => 4
  -- T2
  | 2, 0, 1 | 2, 1, 0 | 2, 2, 5 | 2, 5, 2 | 2, 3, 4 | 2, 4, 3 => 0
  | 2, 0, 2 | 2, 2, 0 | 2, 1, 3 | 2, 3, 1 | 2, 4, 5 | 2, 5, 4 => 1
  | 2, 0, 3 | 2, 3, 0 | 2, 1, 5 | 2, 5, 1 | 2, 2, 4 | 2, 4, 2 => 2
  | 2, 0, 4 | 2, 4, 0 | 2, 1, 2 | 2, 2, 1 | 2, 3, 5 | 2, 5, 3 => 3
  | 2, 0, 5 | 2, 5, 0 | 2, 1, 4 | 2, 4, 1 | 2, 2, 3 | 2, 3, 2 => 4
  -- T3
  | 3, 0, 1 | 3, 1, 0 | 3, 2, 5 | 3, 5, 2 | 3, 3, 4 | 3, 4, 3 => 0
  | 3, 0, 2 | 3, 2, 0 | 3, 1, 4 | 3, 4, 1 | 3, 3, 5 | 3, 5, 3 => 1
  | 3, 0, 3 | 3, 3, 0 | 3, 1, 2 | 3, 2, 1 | 3, 4, 5 | 3, 5, 4 => 2
  | 3, 0, 4 | 3, 4, 0 | 3, 1, 5 | 3, 5, 1 | 3, 2, 3 | 3, 3, 2 => 3
  | 3, 0, 5 | 3, 5, 0 | 3, 1, 3 | 3, 3, 1 | 3, 2, 4 | 3, 4, 2 => 4
  -- T4
  | 4, 0, 1 | 4, 1, 0 | 4, 2, 4 | 4, 4, 2 | 4, 3, 5 | 4, 5, 3 => 0
  | 4, 0, 2 | 4, 2, 0 | 4, 1, 3 | 4, 3, 1 | 4, 4, 5 | 4, 5, 4 => 1
  | 4, 0, 3 | 4, 3, 0 | 4, 1, 4 | 4, 4, 1 | 4, 2, 5 | 4, 5, 2 => 2
  | 4, 0, 4 | 4, 4, 0 | 4, 1, 5 | 4, 5, 1 | 4, 2, 3 | 4, 3, 2 => 3
  | 4, 0, 5 | 4, 5, 0 | 4, 1, 2 | 4, 2, 1 | 4, 3, 4 | 4, 4, 3 => 4
  -- T5
  | 5, 0, 1 | 5, 1, 0 | 5, 2, 4 | 5, 4, 2 | 5, 3, 5 | 5, 5, 3 => 0
  | 5, 0, 2 | 5, 2, 0 | 5, 1, 5 | 5, 5, 1 | 5, 3, 4 | 5, 4, 3 => 1
  | 5, 0, 3 | 5, 3, 0 | 5, 1, 2 | 5, 2, 1 | 5, 4, 5 | 5, 5, 4 => 2
  | 5, 0, 4 | 5, 4, 0 | 5, 1, 3 | 5, 3, 1 | 5, 2, 5 | 5, 5, 2 => 3
  | 5, 0, 5 | 5, 5, 0 | 5, 1, 4 | 5, 4, 1 | 5, 2, 3 | 5, 3, 2 => 4
  | _, _, _ => 5

private def total6 (t : Fin 6) : OneFactorization6 :=
  fun a b c d => decide (a ≠ b ∧ c ≠ d ∧ color6 t a b = color6 t c d)

private theorem color6_symm : ∀ t a b : Fin 6, color6 t a b = color6 t b a := by
  decide

private theorem total6_isOneFact : ∀ t : Fin 6, IsOneFactorization6 (total6 t) := by
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d h
    dsimp [total6] at h
    have h' := of_decide_eq_true h
    exact ⟨h'.1, h'.2.1⟩
  · intro a b hab
    dsimp [total6]
    exact decide_eq_true ⟨hab, hab, rfl⟩
  · intro a b c d
    dsimp [total6]
    rw [color6_symm t a b]
    by_cases h : a = b
    · subst h; simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  · intro a b c d
    dsimp [total6]
    by_cases h1 : a = b <;> by_cases h2 : c = d
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, eq_comm]
  · intro a b c d e f h1 h2
    dsimp [total6] at h1 h2 ⊢
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    exact decide_eq_true ⟨h1'.1, h2'.2.1, h1'.2.2.trans h2'.2.2⟩
  · have hmatch : ∀ (t a b x : Fin 6), a ≠ b →
        ∃ y : Fin 6, y ≠ x ∧ color6 t a b = color6 t x y ∧
          ∀ z : Fin 6, z ≠ x → color6 t a b = color6 t x z → z = y := by
      decide
    intro a b x hab
    rcases hmatch t a b x hab with ⟨y, hyx, hcol, huniq⟩
    refine ⟨y, hyx, ?_, ?_⟩
    · dsimp [total6]
      exact decide_eq_true ⟨hab, hyx.symm, hcol⟩
    · intro z hz
      dsimp [total6] at hz
      have hz' := of_decide_eq_true hz
      exact huniq z (Ne.symm hz'.2.1) hz'.2.2

private theorem total6_inj : ∀ i j : Fin 6, total6 i = total6 j → i = j := by
  have hsep : ∀ i j : Fin 6, i ≠ j →
      ∃ a b c d : Fin 6, total6 i a b c d ≠ total6 j a b c d := by
    decide
  intro i j hij
  by_cases h : i = j
  · exact h
  · rcases hsep i j h with ⟨a, b, c, d, hne⟩
    exact False.elim (hne (by rw [hij]))

/-- Helper to build an involutive `Perm 6` from a self-inverse map `f : Fin 6 → Fin 6`. -/
private def perm6OfInvol (f : Fin 6 → Fin 6) (hinv : ∀ x : Fin 6, f (f x) = x) : Perm 6 where
  toFun := f
  invFun := f
  left_inv := hinv
  right_inv := hinv

/-- The 5 adjacent transpositions generating `S_6`. -/
private def s6Gen (k : Fin 5) : Perm 6 :=
  Perm.swap ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩

/-- Their images under Sylvester's involutive outer automorphism of `S_6`. -/
private def t6GenFun (k : Fin 5) (i : Fin 6) : Fin 6 :=
  match k.val, i.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨3, by decide⟩
  | 0, 3 => ⟨2, by decide⟩ | 0, 4 => ⟨5, by decide⟩ | 0, 5 => ⟨4, by decide⟩
  | 1, 0 => ⟨4, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨1, by decide⟩
  | 1, 3 => ⟨5, by decide⟩ | 1, 4 => ⟨0, by decide⟩ | 1, 5 => ⟨3, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨5, by decide⟩
  | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨3, by decide⟩ | 2, 5 => ⟨2, by decide⟩
  | 3, 0 => ⟨4, by decide⟩ | 3, 1 => ⟨5, by decide⟩ | 3, 2 => ⟨3, by decide⟩
  | 3, 3 => ⟨2, by decide⟩ | 3, 4 => ⟨0, by decide⟩ | 3, 5 => ⟨1, by decide⟩
  | 4, 0 => ⟨1, by decide⟩ | 4, 1 => ⟨0, by decide⟩ | 4, 2 => ⟨4, by decide⟩
  | 4, 3 => ⟨5, by decide⟩ | 4, 4 => ⟨2, by decide⟩ | 4, 5 => ⟨3, by decide⟩
  | _, _ => i

private def t6Gen (k : Fin 5) : Perm 6 :=
  perm6OfInvol (t6GenFun k) (by revert k; decide)

/-- Fast verification that each adjacent transposition acts on `total6` via `t6Gen`. -/
private theorem actOneFact6_s6Gen :
    ∀ (k : Fin 5) (i : Fin 6), actOneFact6 (s6Gen k) (total6 i) = total6 (t6GenFun k i) := by
  have hcol_equiv : ∀ (k : Fin 5) (i : Fin 6),
      ∀ (a b : Fin 6) (hab : a ≠ b),
        color6 i ((s6Gen k).invFun a) ((s6Gen k).invFun b) =
        color6 i ((s6Gen k).invFun ⟨0, by decide⟩)
          ((s6Gen k).invFun
            ⟨color6 (t6GenFun k i) a b + 1,
             by
               have hlt : ∀ t x y : Fin 6, x ≠ y → color6 t x y < 5 := by decide
               have := hlt (t6GenFun k i) a b hab
               omega⟩) := by
    decide
  have hcol_inj : ∀ (k : Fin 5) (i : Fin 6) (c1 c2 : Fin 5),
      color6 i ((s6Gen k).invFun ⟨0, by decide⟩) ((s6Gen k).invFun ⟨c1.val + 1, by omega⟩) =
      color6 i ((s6Gen k).invFun ⟨0, by decide⟩) ((s6Gen k).invFun ⟨c2.val + 1, by omega⟩) →
      c1 = c2 := by
    decide
  have hcol_lt5 : ∀ (t x y : Fin 6), x ≠ y → color6 t x y < 5 := by decide
  intro k i
  funext a b c d
  dsimp [actOneFact6, total6]
  have hab_iff : (s6Gen k).invFun a ≠ (s6Gen k).invFun b ↔ a ≠ b :=
    ⟨fun h hc => h (by rw [hc]), fun h hc => h (perm_toFun_inj (Perm.inv (s6Gen k)) hc)⟩
  have hcd_iff : (s6Gen k).invFun c ≠ (s6Gen k).invFun d ↔ c ≠ d :=
    ⟨fun h hc => h (by rw [hc]), fun h hc => h (perm_toFun_inj (Perm.inv (s6Gen k)) hc)⟩
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hcd : c = d
    · subst hcd; simp
    · have hab' : (s6Gen k).invFun a ≠ (s6Gen k).invFun b := hab_iff.2 hab
      have hcd' : (s6Gen k).invFun c ≠ (s6Gen k).invFun d := hcd_iff.2 hcd
      have h1 := hcol_equiv k i a b hab
      have h2 := hcol_equiv k i c d hcd
      have hiff : color6 i ((s6Gen k).invFun a) ((s6Gen k).invFun b) =
                  color6 i ((s6Gen k).invFun c) ((s6Gen k).invFun d) ↔
                  color6 (t6GenFun k i) a b = color6 (t6GenFun k i) c d := by
        constructor
        · intro heq
          rw [h1, h2] at heq
          have hfin := hcol_inj k i
            ⟨color6 (t6GenFun k i) a b, hcol_lt5 _ _ _ hab⟩
            ⟨color6 (t6GenFun k i) c d, hcol_lt5 _ _ _ hcd⟩ heq
          exact congrArg Fin.val hfin
        · intro heq
          rw [h1, h2]
          simp [heq]
      by_cases hc : color6 (t6GenFun k i) a b = color6 (t6GenFun k i) c d
      · simp [hab, hcd, hab', hcd', hc, hiff.2 hc]
      · have hc' : color6 i ((s6Gen k).invFun a) ((s6Gen k).invFun b) ≠
                   color6 i ((s6Gen k).invFun c) ((s6Gen k).invFun d) := fun h => hc (hiff.1 h)
        simp [hab, hcd, hab', hcd', hc, hc']

/-- `S_6` is generated by the 5 adjacent transpositions `s6Gen`. -/
private theorem perm6_ind_adj (P : Perm 6 → Prop)
    (hone : P (Perm.one 6))
    (hmul : ∀ σ τ : Perm 6, P σ → P τ → P (Perm.mul σ τ))
    (hgen : ∀ k : Fin 5, P (s6Gen k)) :
    ∀ σ : Perm 6, P σ := by
  have hswap_lt : ∀ d : Nat, ∀ i j : Fin 6, i.val < j.val → j.val - i.val = d →
      P (Perm.swap i j) := by
    intro d
    induction d with
    | zero => intro i j hij hd; omega
    | succ d' ih =>
      intro i j hij hd
      cases d' with
      | zero =>
        have hji : j.val = i.val + 1 := by omega
        have hi5 : i.val < 5 := by omega
        have hjeq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hji
        have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [hjeq]
        exact hgen ⟨i.val, hi5⟩
      | succ d'' =>
        let m : Fin 6 := ⟨j.val - 1, by omega⟩
        have him : i.val < m.val := by dsimp [m]; omega
        have hmj : m.val < j.val := by dsimp [m]; omega
        have h1 : P (Perm.swap i m) := ih i m him (by dsimp [m]; omega)
        have h2 : P (Perm.swap m j) := by
          have hm5 : m.val < 5 := by dsimp [m]; omega
          have hjeq : j = ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
          rw [hjeq]
          exact hgen ⟨m.val, hm5⟩
        have hconj : Perm.swap i j =
            Perm.mul (Perm.mul (Perm.swap m j) (Perm.swap i m)) (Perm.swap m j) := by
          have hmi : m ≠ i := fun h => Nat.ne_of_lt him (congrArg Fin.val h).symm
          have hmj_ne : m ≠ j := fun h => Nat.ne_of_lt hmj (congrArg Fin.val h)
          have hij_ne : i ≠ j := fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
          rw [perm_swap_comm i m]
          exact (perm_swap_comm i j).trans (swap_conj_shared hmi hij_ne.symm).symm
        rw [hconj]
        exact hmul _ _ (hmul _ _ h2 h1) h2
  refine perm_ind_swap P hone ?_
  intro i j σ hij hσ
  apply hmul _ σ _ hσ
  cases Nat.lt_or_gt_of_ne (fun hv => hij (Fin.ext hv)) with
  | inl hlt => exact hswap_lt (j.val - i.val) i j hlt rfl
  | inr hgt => rw [perm_swap_comm]; exact hswap_lt (i.val - j.val) j i hgt rfl

private theorem actOneFact6_one (T : OneFactorization6) : actOneFact6 (Perm.one 6) T = T := rfl

private theorem actOneFact6_mul (σ τ : Perm 6) (T : OneFactorization6) :
    actOneFact6 (Perm.mul σ τ) T = actOneFact6 σ (actOneFact6 τ T) := rfl

private theorem actOneFact6_closed :
    ∀ σ : Perm 6, ∃ τ : Perm 6, ∀ i : Fin 6, actOneFact6 σ (total6 i) = total6 (τ.toFun i) := by
  refine perm6_ind_adj
    (fun σ => ∃ τ : Perm 6, ∀ i : Fin 6, actOneFact6 σ (total6 i) = total6 (τ.toFun i))
    ⟨Perm.one 6, fun _ => rfl⟩
    (fun σ₁ σ₂ ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ =>
      ⟨Perm.mul τ₁ τ₂, fun i => by rw [actOneFact6_mul, h₂, h₁]; rfl⟩)
    (fun k => ⟨t6Gen k, fun i => actOneFact6_s6Gen k i⟩)

private theorem actOneFact6_t6Gen :
    ∀ (k : Fin 5) (i : Fin 6), actOneFact6 (t6Gen k) (total6 i) = total6 ((s6Gen k).toFun i) := by
  have hcol_equiv : ∀ (k : Fin 5) (i : Fin 6),
      ∀ (a b : Fin 6) (hab : a ≠ b),
        color6 i ((t6Gen k).invFun a) ((t6Gen k).invFun b) =
        color6 i ((t6Gen k).invFun ⟨0, by decide⟩)
          ((t6Gen k).invFun
            ⟨color6 ((s6Gen k).toFun i) a b + 1,
             by
               have hlt : ∀ t x y : Fin 6, x ≠ y → color6 t x y < 5 := by decide
               have := hlt ((s6Gen k).toFun i) a b hab
               omega⟩) := by
    decide
  have hcol_inj : ∀ (k : Fin 5) (i : Fin 6) (c1 c2 : Fin 5),
      color6 i ((t6Gen k).invFun ⟨0, by decide⟩) ((t6Gen k).invFun ⟨c1.val + 1, by omega⟩) =
      color6 i ((t6Gen k).invFun ⟨0, by decide⟩) ((t6Gen k).invFun ⟨c2.val + 1, by omega⟩) →
      c1 = c2 := by
    decide
  have hcol_lt5 : ∀ (t x y : Fin 6), x ≠ y → color6 t x y < 5 := by decide
  intro k i
  funext a b c d
  dsimp [actOneFact6, total6]
  have hab_iff : (t6Gen k).invFun a ≠ (t6Gen k).invFun b ↔ a ≠ b :=
    ⟨fun h hc => h (by rw [hc]), fun h hc => h (perm_toFun_inj (Perm.inv (t6Gen k)) hc)⟩
  have hcd_iff : (t6Gen k).invFun c ≠ (t6Gen k).invFun d ↔ c ≠ d :=
    ⟨fun h hc => h (by rw [hc]), fun h hc => h (perm_toFun_inj (Perm.inv (t6Gen k)) hc)⟩
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hcd : c = d
    · subst hcd; simp
    · have hab' : (t6Gen k).invFun a ≠ (t6Gen k).invFun b := hab_iff.2 hab
      have hcd' : (t6Gen k).invFun c ≠ (t6Gen k).invFun d := hcd_iff.2 hcd
      have h1 := hcol_equiv k i a b hab
      have h2 := hcol_equiv k i c d hcd
      have hiff : color6 i ((t6Gen k).invFun a) ((t6Gen k).invFun b) =
                  color6 i ((t6Gen k).invFun c) ((t6Gen k).invFun d) ↔
                  color6 ((s6Gen k).toFun i) a b = color6 ((s6Gen k).toFun i) c d := by
        constructor
        · intro heq
          rw [h1, h2] at heq
          have hfin := hcol_inj k i
            ⟨color6 ((s6Gen k).toFun i) a b, hcol_lt5 _ _ _ hab⟩
            ⟨color6 ((s6Gen k).toFun i) c d, hcol_lt5 _ _ _ hcd⟩ heq
          exact congrArg Fin.val hfin
        · intro heq
          rw [h1, h2]
          simp [heq]
      by_cases hc : color6 ((s6Gen k).toFun i) a b = color6 ((s6Gen k).toFun i) c d
      · simp [hab, hcd, hab', hcd', hc, hiff.2 hc]
      · have hc' : color6 i ((t6Gen k).invFun a) ((t6Gen k).invFun b) ≠
                   color6 i ((t6Gen k).invFun c) ((t6Gen k).invFun d) := fun h => hc (hiff.1 h)
        simp [hab, hcd, hab', hcd', hc, hc']

private def eqOneFact6 (A B : OneFactorization6) : Bool :=
  (List.finRange 6).all fun a =>
    (List.finRange 6).all fun b =>
      (List.finRange 6).all fun c =>
        (List.finRange 6).all fun d => A a b c d == B a b c d

private theorem eqOneFact6_iff (A B : OneFactorization6) : eqOneFact6 A B = true ↔ A = B := by
  dsimp [eqOneFact6]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  constructor
  · intro h; funext a b c d; exact h a b c d
  · intro h a b c d; rw [h]

private def phi6Fun (σ : Perm 6) (i : Fin 6) : Fin 6 :=
  match findFinAux 6 (fun j => eqOneFact6 (actOneFact6 σ (total6 i)) (total6 j) = true) 6 (Nat.le_refl 6) with
  | some j => j
  | none => i

private theorem phi6Fun_spec (σ : Perm 6) (i : Fin 6) :
    actOneFact6 σ (total6 i) = total6 (phi6Fun σ i) := by
  rcases actOneFact6_closed σ with ⟨τ, hτ⟩
  have hex : ∃ j : Fin 6, j.val < 6 ∧
      eqOneFact6 (actOneFact6 σ (total6 i)) (total6 j) = true :=
    ⟨τ.toFun i, (τ.toFun i).isLt, (eqOneFact6_iff _ _).2 (hτ i)⟩
  rcases findFinAux_some 6 _ 6 (Nat.le_refl 6) hex with ⟨j, hj⟩
  dsimp [phi6Fun]
  rw [hj]
  exact (eqOneFact6_iff _ _).1 (findFinAux_spec 6 _ 6 (Nat.le_refl 6) j hj)

private theorem phi6Fun_inj (σ : Perm 6) (i j : Fin 6) (h : phi6Fun σ i = phi6Fun σ j) : i = j := by
  have h1 : actOneFact6 σ (total6 i) = actOneFact6 σ (total6 j) := by
    rw [phi6Fun_spec, phi6Fun_spec, h]
  have h2 := congrArg (actOneFact6 (Perm.inv σ)) h1
  rw [← actOneFact6_mul, ← actOneFact6_mul, perm_inv_mul, actOneFact6_one, actOneFact6_one] at h2
  exact total6_inj i j h2

private def phi6Perm (σ : Perm 6) : Perm 6 :=
  permOfInj (phi6Fun σ) (phi6Fun_inj σ)

private theorem phi6Perm_spec (σ : Perm 6) (i : Fin 6) :
    actOneFact6 σ (total6 i) = total6 ((phi6Perm σ).toFun i) :=
  phi6Fun_spec σ i

private theorem phi6Perm_map_mul (σ τ : Perm 6) :
    phi6Perm (Perm.mul σ τ) = Perm.mul (phi6Perm σ) (phi6Perm τ) := by
  apply perm_ext; intro i
  apply total6_inj
  rw [← phi6Perm_spec, actOneFact6_mul, phi6Perm_spec τ i, phi6Perm_spec σ]
  rfl

private theorem phi6Perm_s6Gen (k : Fin 5) : phi6Perm (s6Gen k) = t6Gen k := by
  apply perm_ext; intro i
  apply total6_inj
  rw [← phi6Perm_spec, actOneFact6_s6Gen]
  rfl

private theorem phi6Perm_t6Gen (k : Fin 5) : phi6Perm (t6Gen k) = s6Gen k := by
  apply perm_ext; intro i
  apply total6_inj
  rw [← phi6Perm_spec, actOneFact6_t6Gen]

private theorem phi6Perm_invol (σ : Perm 6) : phi6Perm (phi6Perm σ) = σ := by
  refine perm6_ind_adj (fun w => phi6Perm (phi6Perm w) = w) ?_ ?_ ?_ σ
  · have h1 : phi6Perm (Perm.one 6) = Perm.one 6 := by
      apply perm_ext; intro i; apply total6_inj
      rw [← phi6Perm_spec, actOneFact6_one]; rfl
    rw [h1, h1]
  · intro a b ha hb
    rw [phi6Perm_map_mul, phi6Perm_map_mul, ha, hb]
  · intro k
    rw [phi6Perm_s6Gen, phi6Perm_t6Gen]

private def phi6Aut : PermAut 6 where
  toFun := phi6Perm
  invFun := phi6Perm
  left_inv := phi6Perm_invol
  right_inv := phi6Perm_invol
  map_mul := phi6Perm_map_mul

private theorem part3_sylvester_s6_outer :
    ∃ (T : Fin 6 → OneFactorization6) (Φ : PermAut 6),
      (∀ i : Fin 6, IsOneFactorization6 (T i)) ∧
      (∀ i j : Fin 6, T i = T j → i = j) ∧
      (∀ (σ : Perm 6) (i : Fin 6), actOneFact6 σ (T i) = T ((Φ.toFun σ).toFun i)) ∧
      (∀ σ : Perm 6, Φ.toFun (Φ.toFun σ) = σ) ∧
      IsFixedPointFreeInvolution (Φ.toFun (Perm.swap ⟨0, by decide⟩ ⟨1, by decide⟩)) ∧
      ¬ IsInnerAut Φ := by
  refine ⟨total6, phi6Aut, total6_isOneFact, total6_inj, phi6Perm_spec, phi6Perm_invol, ?_, ?_⟩
  · have heq : phi6Aut.toFun (Perm.swap ⟨0, by decide⟩ ⟨1, by decide⟩) = t6Gen ⟨0, by decide⟩ :=
      phi6Perm_s6Gen ⟨0, by decide⟩
    rw [heq]
    refine ⟨perm_ext (by decide), by decide⟩
  · intro hinner
    have hpres := (part1_holder_criterion 6 phi6Aut).1 hinner
    have htr := hpres (Perm.swap ⟨0, by decide⟩ ⟨1, by decide⟩)
      ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, rfl⟩
    rcases htr with ⟨a, b, hab, hsw⟩
    have heq : t6Gen ⟨0, by decide⟩ = Perm.swap a b :=
      (phi6Perm_s6Gen ⟨0, by decide⟩).symm.trans hsw
    have hnofix : ∀ x : Fin 6, (t6Gen ⟨0, by decide⟩).toFun x ≠ x := by decide
    -- Any transposition on Fin 6 fixes at least one point
    have hex_fix : ∃ x : Fin 6, x ≠ a ∧ x ≠ b := by
      have h : ∀ u v : Fin 6, ∃ x : Fin 6, x ≠ u ∧ x ≠ v := by decide
      exact h a b
    rcases hex_fix with ⟨x, hxa, hxb⟩
    have hfx : (Perm.swap a b).toFun x = x := by dsimp [Perm.swap]; simp [hxa, hxb]
    exact hnofix x (by rw [heq]; exact hfx)

/-! ### Section 5: Part 4 — Graeco-Latin Squares (`n = 2`, MacNeish, `n % 4 ≠ 2`, BSP `n = 10`) -/

private theorem not_hasGraecoLatin_2 : ¬ HasGraecoLatin 2 := by
  rintro ⟨L₁, L₂, hL1, hL2, horth, _⟩
  let z0 : Fin 2 := ⟨0, by decide⟩
  let z1 : Fin 2 := ⟨1, by decide⟩
  have hdiag : ∀ (L : Fin 2 → Fin 2 → Fin 2), IsLatinSquare 2 L → L z1 z1 = L z0 z0 := by
    intro L ⟨hrow, hcol⟩
    have h1 : L z0 z1 ≠ L z0 z0 := fun h => by
      have := (hrow z0).1 z1 z0 h; exact absurd this (by decide)
    have h2 : L z1 z1 ≠ L z0 z1 := fun h => by
      have := (hcol z1).1 z1 z0 h; exact absurd this (by decide)
    have hv1 := (L z0 z0).isLt; have hv2 := (L z0 z1).isLt; have hv3 := (L z1 z1).isLt
    have hne1 : (L z0 z1).val ≠ (L z0 z0).val := fun h => h1 (Fin.ext h)
    have hne2 : (L z1 z1).val ≠ (L z0 z1).val := fun h => h2 (Fin.ext h)
    exact Fin.ext (by omega)
  have h1 := hdiag L₁ hL1
  have h2 := hdiag L₂ hL2
  have heq := (horth z1 z1 z0 z0 h1 h2).1
  exact absurd heq (by decide)

private theorem hasGraecoLatin_zero : HasGraecoLatin 0 := by
  refine ⟨fun i _ => Fin.elim0 i, fun i _ => Fin.elim0 i, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  · exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  · intro i; exact Fin.elim0 i
  · intro u; exact Fin.elim0 u

/-- MacNeish / Kronecker product of Graeco-Latin squares. -/
private theorem hasGraecoLatin_mul (m n : Nat) (hm : HasGraecoLatin m) (hn : HasGraecoLatin n) :
    HasGraecoLatin (m * n) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [Nat.zero_mul]; exact hasGraecoLatin_zero
  · by_cases hn0 : n = 0
    · subst hn0; rw [Nat.mul_zero]; exact hasGraecoLatin_zero
    · have hmp : 0 < m := Nat.pos_of_ne_zero hm0
      have hnp : 0 < n := Nat.pos_of_ne_zero hn0
      rcases hm with ⟨A₁, A₂, hA1, hA2, hAorth, hAsurj⟩
      rcases hn with ⟨B₁, B₂, hB1, hB2, hBorth, hBsurj⟩
      let qF : Fin (m * n) → Fin m := fun x => ⟨x.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m n))⟩
      let rF : Fin (m * n) → Fin n := fun x => ⟨x.val % n, Nat.mod_lt _ hnp⟩
      let pairF : Fin m → Fin n → Fin (m * n) := fun a b =>
        ⟨a.val * n + b.val, by
          have ha : a.val + 1 ≤ m := a.isLt
          have h1 : a.val * n + b.val < a.val * n + n := Nat.add_lt_add_left b.isLt _
          have h2 : a.val * n + n = (a.val + 1) * n := by rw [Nat.succ_mul]
          exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right n ha)⟩
      have hq_pair : ∀ a b, qF (pairF a b) = a := by
        intro a b; apply Fin.ext; dsimp [qF, pairF]
        rw [Nat.mul_comm a.val n, Nat.mul_add_div hnp, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
      have hr_pair : ∀ a b, rF (pairF a b) = b := by
        intro a b; apply Fin.ext; dsimp [rF, pairF]
        rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      have hpair_qr : ∀ x : Fin (m * n), pairF (qF x) (rF x) = x := by
        intro x; apply Fin.ext; dsimp [pairF, qF, rF]
        rw [Nat.mul_comm (x.val / n) n, Nat.div_add_mod]
      have hpair_inj : ∀ a₁ a₂ b₁ b₂, pairF a₁ b₁ = pairF a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
        intro a₁ a₂ b₁ b₂ h
        exact ⟨by rw [← hq_pair a₁ b₁, ← hq_pair a₂ b₂, h],
               by rw [← hr_pair a₁ b₁, ← hr_pair a₂ b₂, h]⟩
      let L₁ : Fin (m * n) → Fin (m * n) → Fin (m * n) :=
        fun i j => pairF (A₁ (qF i) (qF j)) (B₁ (rF i) (rF j))
      let L₂ : Fin (m * n) → Fin (m * n) → Fin (m * n) :=
        fun i j => pairF (A₂ (qF i) (qF j)) (B₂ (rF i) (rF j))
      have hlat : ∀ (A : Fin m → Fin m → Fin m) (B : Fin n → Fin n → Fin n),
          IsLatinSquare m A → IsLatinSquare n B →
          IsLatinSquare (m * n) (fun i j => pairF (A (qF i) (qF j)) (B (rF i) (rF j))) := by
        intro A B ⟨hAr, hAc⟩ ⟨hBr, hBc⟩
        refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
        · intro j₁ j₂ h
          rcases hpair_inj _ _ _ _ h with ⟨h1, h2⟩
          have hq := (hAr (qF i)).1 _ _ h1
          have hr := (hBr (rF i)).1 _ _ h2
          rw [← hpair_qr j₁, ← hpair_qr j₂, hq, hr]
        · intro v
          rcases (hAr (qF i)).2 (qF v) with ⟨ja, hja⟩
          rcases (hBr (rF i)).2 (rF v) with ⟨jb, hjb⟩
          refine ⟨pairF ja jb, ?_⟩
          dsimp; rw [hq_pair, hr_pair, hja, hjb, hpair_qr]
        · intro i₁ i₂ h
          rcases hpair_inj _ _ _ _ h with ⟨h1, h2⟩
          have hq := (hAc (qF j)).1 _ _ h1
          have hr := (hBc (rF j)).1 _ _ h2
          rw [← hpair_qr i₁, ← hpair_qr i₂, hq, hr]
        · intro v
          rcases (hAc (qF j)).2 (qF v) with ⟨ia, hia⟩
          rcases (hBc (rF j)).2 (rF v) with ⟨ib, hib⟩
          refine ⟨pairF ia ib, ?_⟩
          dsimp; rw [hq_pair, hr_pair, hia, hib, hpair_qr]
      refine ⟨L₁, L₂, hlat A₁ B₁ hA1 hB1, hlat A₂ B₂ hA2 hB2, ?_, ?_⟩
      · intro i₁ j₁ i₂ j₂ h1 h2
        rcases hpair_inj _ _ _ _ h1 with ⟨ha1, hb1⟩
        rcases hpair_inj _ _ _ _ h2 with ⟨ha2, hb2⟩
        rcases hAorth _ _ _ _ ha1 ha2 with ⟨hiq, hjq⟩
        rcases hBorth _ _ _ _ hb1 hb2 with ⟨hir, hjr⟩
        exact ⟨by rw [← hpair_qr i₁, ← hpair_qr i₂, hiq, hir],
               by rw [← hpair_qr j₁, ← hpair_qr j₂, hjq, hjr]⟩
      · intro u v
        rcases hAsurj (qF u) (qF v) with ⟨ia, ja, ha1, ha2⟩
        rcases hBsurj (rF u) (rF v) with ⟨ib, jb, hb1, hb2⟩
        refine ⟨pairF ia ib, pairF ja jb, ?_, ?_⟩
        · dsimp [L₁]; rw [hq_pair, hq_pair, hr_pair, hr_pair, ha1, hb1, hpair_qr]
        · dsimp [L₂]; rw [hq_pair, hq_pair, hr_pair, hr_pair, ha2, hb2, hpair_qr]

/-- Universal odd-order Graeco-Latin square construction `(i + j, i + 2j) mod (2k + 1)`. -/
private theorem hasGraecoLatin_odd (k : Nat) : HasGraecoLatin (2 * k + 1) := by
  let n := 2 * k + 1
  have hn : 0 < n := Nat.succ_pos _
  let L₁ : Fin n → Fin n → Fin n := fun i j => ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
  let L₂ : Fin n → Fin n → Fin n := fun i j => ⟨(i.val + 2 * j.val) % n, Nat.mod_lt _ hn⟩
  have hmod_cancel : ∀ a b c : Nat, a < n → b < n → (c + a) % n = (c + b) % n → a = b := by
    intro a b c ha hb h
    have h1 : (c + a + (n - c % n)) % n = (c + b + (n - c % n)) % n := by
      rw [Nat.add_mod (c + a), Nat.add_mod (c + b), h]
    have hc : (c + (n - c % n)) % n = 0 := by
      have hle : c % n ≤ n := Nat.le_of_lt (Nat.mod_lt c hn)
      have hdiv := Nat.div_add_mod c n
      have h2 : c + (n - c % n) = n * (c / n + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    have hL : (c + a + (n - c % n)) % n = a := by
      rw [show c + a + (n - c % n) = (c + (n - c % n)) + a by omega,
          Nat.add_mod, hc, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
    have hR : (c + b + (n - c % n)) % n = b := by
      rw [show c + b + (n - c % n) = (c + (n - c % n)) + b by omega,
          Nat.add_mod, hc, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
    rw [hL, hR] at h1; exact h1
  have hmul2_cancel : ∀ a b : Nat, a < n → b < n → (2 * a) % n = (2 * b) % n → a = b := by
    intro a b ha hb h
    have h1 : ((k + 1) * (2 * a)) % n = ((k + 1) * (2 * b)) % n := by
      rw [Nat.mul_mod (k + 1) (2 * a), Nat.mul_mod (k + 1) (2 * b), h]
    have hinv : ∀ x : Nat, x < n → ((k + 1) * (2 * x)) % n = x := by
      intro x hx
      have heq : (k + 1) * (2 * x) = n * x + x := by
        dsimp [n]
        have : (k + 1) * 2 = 2 * k + 2 := by omega
        rw [← Nat.mul_assoc, this, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    rw [hinv a ha, hinv b hb] at h1; exact h1
  have hL1_row_inj : ∀ i j₁ j₂ : Fin n, L₁ i j₁ = L₁ i j₂ → j₁ = j₂ := fun i j₁ j₂ h =>
    Fin.ext (hmod_cancel j₁.val j₂.val i.val j₁.isLt j₂.isLt (congrArg Fin.val h))
  have hL1_col_inj : ∀ j i₁ i₂ : Fin n, L₁ i₁ j = L₁ i₂ j → i₁ = i₂ := fun j i₁ i₂ h => by
    have hv := congrArg Fin.val h; dsimp [L₁] at hv
    rw [Nat.add_comm i₁.val, Nat.add_comm i₂.val] at hv
    exact Fin.ext (hmod_cancel i₁.val i₂.val j.val i₁.isLt i₂.isLt hv)
  have hL2_row_inj : ∀ i j₁ j₂ : Fin n, L₂ i j₁ = L₂ i j₂ → j₁ = j₂ := fun i j₁ j₂ h => by
    have hv := congrArg Fin.val h; dsimp [L₂] at hv
    have h2 : (i.val + (2 * j₁.val) % n) % n = (i.val + (2 * j₂.val) % n) % n := by
      calc (i.val + (2 * j₁.val) % n) % n
          = (i.val % n + (2 * j₁.val) % n % n) % n := Nat.add_mod _ _ _
        _ = (i.val % n + (2 * j₁.val) % n) % n := by rw [Nat.mod_mod]
        _ = (i.val + 2 * j₁.val) % n := (Nat.add_mod _ _ _).symm
        _ = (i.val + 2 * j₂.val) % n := hv
        _ = (i.val % n + (2 * j₂.val) % n) % n := Nat.add_mod _ _ _
        _ = (i.val % n + (2 * j₂.val) % n % n) % n := by rw [Nat.mod_mod]
        _ = (i.val + (2 * j₂.val) % n) % n := (Nat.add_mod _ _ _).symm
    have h3 := hmod_cancel ((2 * j₁.val) % n) ((2 * j₂.val) % n) i.val (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h2
    exact Fin.ext (hmul2_cancel j₁.val j₂.val j₁.isLt j₂.isLt h3)
  have hL2_col_inj : ∀ j i₁ i₂ : Fin n, L₂ i₁ j = L₂ i₂ j → i₁ = i₂ := fun j i₁ i₂ h => by
    have hv := congrArg Fin.val h; dsimp [L₂] at hv
    rw [Nat.add_comm i₁.val, Nat.add_comm i₂.val] at hv
    exact Fin.ext (hmod_cancel i₁.val i₂.val (2 * j.val) i₁.isLt i₂.isLt hv)
  refine ⟨L₁, L₂,
    ⟨fun i => ⟨hL1_row_inj i, fin_surj_of_inj (L₁ i) (hL1_row_inj i)⟩,
     fun j => ⟨hL1_col_inj j, fin_surj_of_inj (fun i => L₁ i j) (hL1_col_inj j)⟩⟩,
    ⟨fun i => ⟨hL2_row_inj i, fin_surj_of_inj (L₂ i) (hL2_row_inj i)⟩,
     fun j => ⟨hL2_col_inj j, fin_surj_of_inj (fun i => L₂ i j) (hL2_col_inj j)⟩⟩, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2
    have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    dsimp [L₁] at hv1; dsimp [L₂] at hv2
    have hstep : ((i₁.val + j₁.val) + j₁.val) % n = ((i₂.val + j₂.val) + j₂.val) % n := by
      rw [show (i₁.val + j₁.val) + j₁.val = i₁.val + 2 * j₁.val by omega,
          show (i₂.val + j₂.val) + j₂.val = i₂.val + 2 * j₂.val by omega]
      exact hv2
    have hstep2 : ((i₁.val + j₁.val) % n + j₁.val) % n = ((i₁.val + j₁.val) % n + j₂.val) % n := by
      calc ((i₁.val + j₁.val) % n + j₁.val) % n
          = ((i₁.val + j₁.val) + j₁.val) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = ((i₂.val + j₂.val) + j₂.val) % n := hstep
        _ = ((i₂.val + j₂.val) % n + j₂.val % n) % n := Nat.add_mod _ _ _
        _ = ((i₁.val + j₁.val) % n + j₂.val % n) % n := by rw [hv1]
        _ = ((i₁.val + j₁.val) % n % n + j₂.val % n) % n := by rw [Nat.mod_mod]
        _ = ((i₁.val + j₁.val) % n + j₂.val) % n := (Nat.add_mod _ _ _).symm
    have hj : j₁ = j₂ := Fin.ext (hmod_cancel j₁.val j₂.val ((i₁.val + j₁.val) % n) j₁.isLt j₂.isLt hstep2)
    subst hj
    exact ⟨hL1_col_inj j₁ i₁ i₂ h1, rfl⟩
  · intro u v
    let j : Fin n := ⟨(v.val + n - u.val) % n, Nat.mod_lt _ hn⟩
    let i : Fin n := ⟨(u.val + n - j.val) % n, Nat.mod_lt _ hn⟩
    refine ⟨i, j, ?_, ?_⟩
    · apply Fin.ext; dsimp [L₁, i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show u.val + n - j.val + j.val = u.val + n by have := j.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    · apply Fin.ext; dsimp [L₂, i]
      have h1 : (i.val + j.val) % n = u.val := by
        dsimp [i]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show u.val + n - j.val + j.val = u.val + n by have := j.isLt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      calc ((u.val + n - j.val) % n + 2 * j.val) % n
          = (((u.val + n - j.val) % n + j.val) % n + j.val % n) % n := by
              rw [show (u.val + n - j.val) % n + 2 * j.val = ((u.val + n - j.val) % n + j.val) + j.val by omega,
                  Nat.add_mod]
        _ = (u.val + (v.val + n - u.val) % n) % n := by
              rw [h1]; dsimp [j]; rw [Nat.mod_mod]
        _ = (u.val % n + (v.val + n - u.val) % n % n) % n := Nat.add_mod _ _ _
        _ = (u.val % n + (v.val + n - u.val) % n) % n := by rw [Nat.mod_mod]
        _ = (u.val + (v.val + n - u.val)) % n := (Nat.add_mod _ _ _).symm
        _ = (v.val + n) % n := by
              rw [show u.val + (v.val + n - u.val) = v.val + n by have := u.isLt; omega]
        _ = v.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

/-- Explicit `F_4` Graeco-Latin square of order 4. -/
private def mul2F4 (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | _ => ⟨1, by decide⟩

private def L1F4 (i j : Fin 4) : Fin 4 := ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
private def L2F4 (i j : Fin 4) : Fin 4 := ⟨((mul2F4 i).val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

private theorem hasGraecoLatin_4 : HasGraecoLatin 4 :=
  ⟨L1F4, L2F4, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩

/-- Explicit `F_8` Graeco-Latin square of order 8. -/
private def mul2F8 (x : Fin 8) : Fin 8 :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨4, by decide⟩ | 3 => ⟨6, by decide⟩
  | 4 => ⟨3, by decide⟩ | 5 => ⟨1, by decide⟩ | 6 => ⟨7, by decide⟩ | _ => ⟨5, by decide⟩

private def L1F8 (i j : Fin 8) : Fin 8 := ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩
private def L2F8 (i j : Fin 8) : Fin 8 := ⟨((mul2F8 i).val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩

private theorem hasGraecoLatin_8 : HasGraecoLatin 8 := by
  have h1r : ∀ i j₁ j₂ : Fin 8, L1F8 i j₁ = L1F8 i j₂ → j₁ = j₂ := by decide
  have h1c : ∀ j i₁ i₂ : Fin 8, L1F8 i₁ j = L1F8 i₂ j → i₁ = i₂ := by decide
  have h2r : ∀ i j₁ j₂ : Fin 8, L2F8 i j₁ = L2F8 i j₂ → j₁ = j₂ := by decide
  have h2c : ∀ j i₁ i₂ : Fin 8, L2F8 i₁ j = L2F8 i₂ j → i₁ = i₂ := by decide
  -- Explicit inverse of (i, j) ↦ (L1F8 i j, L2F8 i j):
  -- L1F8 i j ^^^ L2F8 i j = i ^^^ mul2F8 i (which is a bijection on Fin 8!)
  let invI : Fin 8 → Fin 8 := fun d =>
    match d.val with
    | 0 => ⟨0, by decide⟩ | 3 => ⟨1, by decide⟩ | 6 => ⟨2, by decide⟩ | 5 => ⟨3, by decide⟩
    | 7 => ⟨4, by decide⟩ | 4 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | _ => ⟨7, by decide⟩
  have hinv_left : ∀ i j : Fin 8,
      invI ⟨((L1F8 i j).val ^^^ (L2F8 i j).val) % 8, Nat.mod_lt _ (by decide)⟩ = i := by
    decide
  have hinv_right : ∀ u v : Fin 8,
      let i := invI ⟨(u.val ^^^ v.val) % 8, Nat.mod_lt _ (by decide)⟩
      let j : Fin 8 := ⟨(i.val ^^^ u.val) % 8, Nat.mod_lt _ (by decide)⟩
      L1F8 i j = u ∧ L2F8 i j = v := by
    decide
  refine ⟨L1F8, L2F8,
    ⟨fun i => ⟨h1r i, fin_surj_of_inj (L1F8 i) (h1r i)⟩,
     fun j => ⟨h1c j, fin_surj_of_inj (fun i => L1F8 i j) (h1c j)⟩⟩,
    ⟨fun i => ⟨h2r i, fin_surj_of_inj (L2F8 i) (h2r i)⟩,
     fun j => ⟨h2c j, fin_surj_of_inj (fun i => L2F8 i j) (h2c j)⟩⟩, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2
    have hi : i₁ = i₂ := by
      rw [← hinv_left i₁ j₁, ← hinv_left i₂ j₂, h1, h2]
    subst hi
    exact ⟨rfl, h1r i₁ j₁ j₂ h1⟩
  · intro u v
    let i := invI ⟨(u.val ^^^ v.val) % 8, Nat.mod_lt _ (by decide)⟩
    let j : Fin 8 := ⟨(i.val ^^^ u.val) % 8, Nat.mod_lt _ (by decide)⟩
    exact ⟨i, j, hinv_right u v⟩

/-- Euler's positive theorem: every order `n` with `n % 4 ≠ 2` admits a Graeco-Latin square. -/
private theorem hasGraecoLatin_of_mod4_ne_2 : ∀ n : Nat, n % 4 ≠ 2 → HasGraecoLatin n := by
  have hstrong : ∀ N n : Nat, n ≤ N → n % 4 ≠ 2 → HasGraecoLatin n := by
    intro N
    induction N with
    | zero =>
      intro n hn _
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0; exact hasGraecoLatin_zero
    | succ M ih =>
      intro n hn hmod
      by_cases hn0 : n = 0
      · subst hn0; exact hasGraecoLatin_zero
      · by_cases hodd : n % 2 = 1
        · have heq : n = 2 * (n / 2) + 1 := by omega
          rw [heq]; exact hasGraecoLatin_odd (n / 2)
        · have hdiv4 : n = 4 * (n / 4) := by omega
          let q := n / 4
          have hq_lt : q ≤ M := by omega
          by_cases hqmod : q % 4 = 2
          · have hq2 : q = 2 * (q / 2) := by omega
            have hr_odd : (q / 2) = 2 * (q / 4) + 1 := by omega
            have hn8 : n = 8 * (2 * (q / 4) + 1) := by omega
            rw [hn8]
            exact hasGraecoLatin_mul 8 (2 * (q / 4) + 1) hasGraecoLatin_8 (hasGraecoLatin_odd (q / 4))
          · rw [hdiv4]
            exact hasGraecoLatin_mul 4 q hasGraecoLatin_4 (ih q hq_lt hqmod)
  intro n hmod
  exact hstrong n n (Nat.le_refl n) hmod

/-- Bose-Shrikhande-Parker explicit Graeco-Latin square of order 10. -/
private def arr10 (rows : Array (Array Nat)) (i j : Fin 10) : Fin 10 :=
  ⟨(rows.getD i.val #[]).getD j.val 0 % 10, Nat.mod_lt _ (by decide)⟩

private def L1_10 : Fin 10 → Fin 10 → Fin 10 :=
  arr10 #[
    #[0, 7, 8, 9, 1, 3, 2, 4, 5, 6],
    #[3, 1, 7, 8, 9, 2, 4, 5, 6, 0],
    #[5, 4, 2, 7, 8, 9, 3, 6, 0, 1],
    #[4, 6, 5, 3, 7, 8, 9, 0, 1, 2],
    #[9, 5, 0, 6, 4, 7, 8, 1, 2, 3],
    #[8, 9, 6, 1, 0, 5, 7, 2, 3, 4],
    #[7, 8, 9, 0, 2, 1, 6, 3, 4, 5],
    #[1, 2, 3, 4, 5, 6, 0, 7, 8, 9],
    #[2, 3, 4, 5, 6, 0, 1, 8, 9, 7],
    #[6, 0, 1, 2, 3, 4, 5, 9, 7, 8]
  ]

private def L2_10 : Fin 10 → Fin 10 → Fin 10 :=
  arr10 #[
    #[0, 2, 4, 6, 7, 8, 9, 5, 1, 3],
    #[9, 1, 3, 5, 0, 7, 8, 6, 2, 4],
    #[8, 9, 2, 4, 6, 1, 7, 0, 3, 5],
    #[7, 8, 9, 3, 5, 0, 2, 1, 4, 6],
    #[3, 7, 8, 9, 4, 6, 1, 2, 5, 0],
    #[2, 4, 7, 8, 9, 5, 0, 3, 6, 1],
    #[1, 3, 5, 7, 8, 9, 6, 4, 0, 2],
    #[6, 0, 1, 2, 3, 4, 5, 7, 9, 8],
    #[4, 5, 6, 0, 1, 2, 3, 8, 7, 9],
    #[5, 6, 0, 1, 2, 3, 4, 9, 8, 7]
  ]

private def invR10 : Fin 10 → Fin 10 → Fin 10 :=
  arr10 #[
    #[0, 3, 8, 2, 1, 7, 9, 6, 4, 5],
    #[9, 1, 4, 8, 3, 2, 7, 0, 5, 6],
    #[7, 9, 2, 5, 8, 4, 3, 1, 6, 0],
    #[4, 7, 9, 3, 6, 8, 5, 2, 0, 1],
    #[6, 5, 7, 9, 4, 0, 8, 3, 1, 2],
    #[8, 0, 6, 7, 9, 5, 1, 4, 2, 3],
    #[2, 8, 1, 0, 7, 9, 6, 5, 3, 4],
    #[5, 6, 0, 1, 2, 3, 4, 7, 9, 8],
    #[3, 4, 5, 6, 0, 1, 2, 9, 8, 7],
    #[1, 2, 3, 4, 5, 6, 0, 8, 7, 9]
  ]

private def invC10 : Fin 10 → Fin 10 → Fin 10 :=
  arr10 #[
    #[0, 7, 5, 8, 9, 6, 1, 3, 2, 4],
    #[2, 1, 7, 6, 8, 9, 0, 4, 3, 5],
    #[1, 3, 2, 7, 0, 8, 9, 5, 4, 6],
    #[9, 2, 4, 3, 7, 1, 8, 6, 5, 0],
    #[8, 9, 3, 5, 4, 7, 2, 0, 6, 1],
    #[3, 8, 9, 4, 6, 5, 7, 1, 0, 2],
    #[7, 4, 8, 9, 5, 0, 6, 2, 1, 3],
    #[6, 0, 1, 2, 3, 4, 5, 7, 8, 9],
    #[5, 6, 0, 1, 2, 3, 4, 9, 7, 8],
    #[4, 5, 6, 0, 1, 2, 3, 8, 9, 7]
  ]

private theorem hasGraecoLatin_10 : HasGraecoLatin 10 := by
  have h1r : ∀ i j₁ j₂ : Fin 10, L1_10 i j₁ = L1_10 i j₂ → j₁ = j₂ := by decide
  have h1c : ∀ j i₁ i₂ : Fin 10, L1_10 i₁ j = L1_10 i₂ j → i₁ = i₂ := by decide
  have h2r : ∀ i j₁ j₂ : Fin 10, L2_10 i j₁ = L2_10 i j₂ → j₁ = j₂ := by decide
  have h2c : ∀ j i₁ i₂ : Fin 10, L2_10 i₁ j = L2_10 i₂ j → i₁ = i₂ := by decide
  have hleft : ∀ i j : Fin 10,
      invR10 (L1_10 i j) (L2_10 i j) = i ∧ invC10 (L1_10 i j) (L2_10 i j) = j := by
    decide
  have hright : ∀ u v : Fin 10,
      L1_10 (invR10 u v) (invC10 u v) = u ∧ L2_10 (invR10 u v) (invC10 u v) = v := by
    decide
  refine ⟨L1_10, L2_10,
    ⟨fun i => ⟨h1r i, fin_surj_of_inj (L1_10 i) (h1r i)⟩,
     fun j => ⟨h1c j, fin_surj_of_inj (fun i => L1_10 i j) (h1c j)⟩⟩,
    ⟨fun i => ⟨h2r i, fin_surj_of_inj (L2_10 i) (h2r i)⟩,
     fun j => ⟨h2c j, fin_surj_of_inj (fun i => L2_10 i j) (h2c j)⟩⟩, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ h1 h2
    have hL1 := hleft i₁ j₁; have hL2 := hleft i₂ j₂
    exact ⟨by rw [← hL1.1, ← hL2.1, h1, h2], by rw [← hL1.2, ← hL2.2, h1, h2]⟩
  · intro u v
    exact ⟨invR10 u v, invC10 u v, hright u v⟩

/-! ### Section 6: Part 5 — Universal Cyclic Orthomorphism Parity Dichotomy -/

private def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ x : Fin n, f x = g x) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [ih (fun x => h _), h]

private theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun x => f x + g x) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [ih]
    omega

private theorem sumFin_mod_congr {n M : Nat} {f g : Fin n → Nat}
    (h : ∀ x : Fin n, f x % M = g x % M) :
    sumFin n f % M = sumFin n g % M := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [Nat.add_mod, Nat.add_mod (sumFin m _), ih (fun x => h _), h]

private theorem sumFin_zero {k : Nat} (g : Fin k → Nat) (hg : ∀ x, g x = 0) : sumFin k g = 0 := by
  induction k with
  | zero => rfl
  | succ r ihr => dsimp [sumFin]; rw [ihr _ (fun x => hg _), hg]

private theorem sumFin_indicator : ∀ {n : Nat} (a : Fin n) (c : Nat),
    sumFin n (fun x => if x = a then c else 0) = c := by
  intro n
  induction n with
  | zero => intro a _; exact Fin.elim0 a
  | succ m ih =>
    intro a c
    dsimp [sumFin]
    by_cases ham : a.val = m
    · have haeq : a = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext ham
      have h0 : sumFin m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = a then c else 0) = 0 := by
        apply sumFin_zero; intro x
        have hne : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ a :=
          fun h => Nat.ne_of_lt x.isLt ((congrArg Fin.val h).trans ham)
        simp [hne]
      rw [h0, haeq]; simp
    · have halt : a.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) ham
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ a :=
        fun h => ham (congrArg Fin.val h).symm
      have hsub : sumFin m (fun x => if (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) = a then c else 0) =
                  sumFin m (fun x => if x = ⟨a.val, halt⟩ then c else 0) := by
        apply sumFin_congr; intro x
        by_cases hxa : x = ⟨a.val, halt⟩
        · subst hxa; simp
        · have hne' : (⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ : Fin (m + 1)) ≠ a :=
            fun h => hxa (Fin.ext (congrArg (Fin.val (n := m + 1)) h))
          simp [hxa, hne']
      rw [hsub, ih ⟨a.val, halt⟩ c]; simp [hne]

private theorem sumFin_swap_invariant {n : Nat} (i j : Fin n) (f : Fin n → Nat) :
    sumFin n (fun x => f ((Perm.swap i j).toFun x)) = sumFin n f := by
  by_cases hij : i = j
  · subst hij
    apply sumFin_congr; intro x; dsimp [Perm.swap]; split <;> simp [*]
  · have hpt : ∀ x : Fin n,
        f ((Perm.swap i j).toFun x) + (if x = i then f i else 0) + (if x = j then f j else 0) =
        f x + (if x = i then f j else 0) + (if x = j then f i else 0) := by
      intro x
      dsimp [Perm.swap]
      by_cases h1 : x = i
      · subst h1; simp [hij]; omega
      · by_cases h2 : x = j
        · subst h2; simp [h1]; omega
        · simp [h1, h2]
    have hsum_eq := sumFin_congr hpt
    rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add,
        sumFin_indicator i (f i), sumFin_indicator j (f j),
        sumFin_indicator i (f j), sumFin_indicator j (f i)] at hsum_eq
    omega

private theorem sumFin_perm_invariant {n : Nat} (σ : Perm n) (f : Fin n → Nat) :
    sumFin n (fun x => f (σ.toFun x)) = sumFin n f := by
  refine perm_ind_swap (fun p => ∀ g : Fin n → Nat, sumFin n (fun x => g (p.toFun x)) = sumFin n g)
    (fun g => rfl)
    (fun i j p _ ih g => (ih (fun y => g ((Perm.swap i j).toFun y))).trans (sumFin_swap_invariant i j g))
    σ f

private theorem two_mul_sumFin_id : ∀ n : Nat, 2 * sumFin n (fun x => x.val) = n * (n - 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [sumFin]
    rw [Nat.mul_add, ih]
    cases m with
    | zero => rfl
    | succ r =>
      have : (r + 1) * r + 2 * (r + 1) = (r + 2) * (r + 1) := by
        rw [Nat.mul_comm (r + 1) r, ← Nat.add_mul]
      exact this

private theorem part5_cyclic_orthomorphism_dichotomy :
    (∀ k : Nat, HasCyclicOrthomorphism (2 * k + 1)) ∧
    (∀ m : Nat, 1 ≤ m → ¬ HasCyclicOrthomorphism (2 * m)) := by
  constructor
  · intro k
    let n := 2 * k + 1
    have hn : 0 < n := Nat.succ_pos _
    let θ : Fin n → Fin n := fun x => ⟨(2 * x.val) % n, Nat.mod_lt _ hn⟩
    have hθ_inj : ∀ x y : Fin n, θ x = θ y → x = y := by
      intro x y h
      have hv := congrArg Fin.val h; dsimp [θ] at hv
      have h1 : ((k + 1) * (2 * x.val)) % n = ((k + 1) * (2 * y.val)) % n := by
        rw [Nat.mul_mod (k + 1) (2 * x.val), Nat.mul_mod (k + 1) (2 * y.val), hv]
      have hinv : ∀ a : Nat, a < n → ((k + 1) * (2 * a)) % n = a := by
        intro a ha
        have heq : (k + 1) * (2 * a) = n * a + a := by
          dsimp [n]
          have : (k + 1) * 2 = 2 * k + 2 := by omega
          rw [← Nat.mul_assoc, this, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      exact Fin.ext (by rw [hinv x.val x.isLt, hinv y.val y.isLt] at h1; exact h1)
    have hdiff : ∀ x : Fin n, ((θ x).val + n - x.val) % n = x.val := by
      intro x
      dsimp [θ]
      have h1 : (2 * x.val) % n + n - x.val = (2 * x.val) % n + (n - x.val) := by
        have := x.isLt; omega
      rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show 2 * x.val + (n - x.val) = x.val + n by have := x.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    refine ⟨θ, hθ_inj, fin_surj_of_inj θ hθ_inj, ?_, ?_⟩
    · intro x y h; rw [hdiff x, hdiff y] at h; exact Fin.ext h
    · intro v; exact ⟨v, hdiff v⟩
  · intro m hm ⟨θ, hθ_inj, _, hd_inj, _⟩
    let n := 2 * m
    have hn : 0 < n := by omega
    let d : Fin n → Fin n := fun x => ⟨((θ x).val + n - x.val) % n, Nat.mod_lt _ hn⟩
    have hd_inj' : ∀ x y : Fin n, d x = d y → x = y := fun x y h =>
      hd_inj x y (congrArg Fin.val h)
    let pθ : Perm n := permOfInj θ hθ_inj
    let pd : Perm n := permOfInj d hd_inj'
    let S := sumFin n (fun x => x.val)
    have hSθ : sumFin n (fun x => (θ x).val) = S := sumFin_perm_invariant pθ (fun x => x.val)
    have hSd : sumFin n (fun x => (d x).val) = S := sumFin_perm_invariant pd (fun x => x.val)
    have hpt_mod : ∀ x : Fin n, (θ x).val % n = (x.val + (d x).val) % n := by
      intro x
      dsimp [d]
      rw [Nat.add_mod x.val, Nat.mod_mod, ← Nat.add_mod,
          show x.val + ((θ x).val + n - x.val) = (θ x).val + n by have := x.isLt; omega,
          Nat.add_mod_right]
    have hsum_mod : sumFin n (fun x => (θ x).val) % n =
                    sumFin n (fun x => x.val + (d x).val) % n :=
      sumFin_mod_congr hpt_mod
    rw [sumFin_add, hSθ, hSd] at hsum_mod
    have hS_val : S = m * (2 * m - 1) := by
      have h2S := two_mul_sumFin_id (2 * m)
      have h2S' : 2 * S = 2 * (m * (2 * m - 1)) := by
        rw [h2S, Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left (by decide) h2S'
    have hS_mod : S % (2 * m) = m := by
      rw [hS_val]
      have heq : m * (2 * m - 1) = (2 * m) * (m - 1) + m := by
        have h1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [h1, Nat.mul_add, Nat.mul_one]
        have h2 : m * (2 * (m - 1)) = 2 * m * (m - 1) := by
          simp [Nat.mul_left_comm, Nat.mul_comm]
        rw [h2]
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2S_mod : (S + S) % (2 * m) = 0 := by
      rw [Nat.add_mod, hS_mod, show m + m = 2 * m by omega, Nat.mod_self]
    rw [hS_mod, h2S_mod] at hsum_mod
    omega

end OMA.P_mo_330429

theorem OMA.solution : type_of% @OMA.S_mo_330429.main :=
  ⟨OMA.P_mo_330429.part1_holder_criterion,
   OMA.P_mo_330429.part2_involution_uniqueness,
   OMA.P_mo_330429.part3_sylvester_s6_outer,
   ⟨OMA.P_mo_330429.not_hasGraecoLatin_2,
    OMA.P_mo_330429.hasGraecoLatin_mul,
    OMA.P_mo_330429.hasGraecoLatin_of_mod4_ne_2,
    OMA.P_mo_330429.hasGraecoLatin_10⟩,
   OMA.P_mo_330429.part5_cyclic_orthomorphism_dichotomy⟩
