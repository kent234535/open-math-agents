import OMAStatements.S_mo_279800

/-!
# Proof for `mo-279800`: Equations Satisfied by Finite Modular Lattices
-/

namespace OMA.P_mo_279800

open OMA.S_mo_279800

/-! ## Section 1: Constructive DNF proof that `Satisfies Bool e → DistEq e` (all arities `n`) -/

private inductive NEList (α : Type) : Type
  | single : α → NEList α
  | cons : α → NEList α → NEList α

private def NEList.append {α : Type} : NEList α → NEList α → NEList α
  | .single a, ys => .cons a ys
  | .cons a xs, ys => .cons a (xs.append ys)

private def NEList.map {α β : Type} (f : α → β) : NEList α → NEList β
  | .single a => .single (f a)
  | .cons a xs => .cons (f a) (xs.map f)

private def NEList.bind {α β : Type} (f : α → NEList β) : NEList α → NEList β
  | .single a => f a
  | .cons a xs => (f a).append (xs.bind f)

private def NEList.Mem {α : Type} (x : α) : NEList α → Prop
  | .single a => x = a
  | .cons a xs => x = a ∨ xs.Mem x

private def evalClause {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L) : NEList (Fin n) → L
  | .single i => v i
  | .cons i is => v i ⊓ evalClause v is

private def evalDNF {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L) :
    NEList (NEList (Fin n)) → L
  | .single c => evalClause v c
  | .cons c cs => evalClause v c ⊔ evalDNF v cs

private def toDNF {n : ℕ} : LTerm n → NEList (NEList (Fin n))
  | .var i => .single (.single i)
  | .sup t₁ t₂ => (toDNF t₁).append (toDNF t₂)
  | .inf t₁ t₂ => (toDNF t₁).bind fun c₁ => (toDNF t₂).map fun c₂ => c₁.append c₂

private lemma evalClause_append {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (c₁ c₂ : NEList (Fin n)) :
    evalClause v (c₁.append c₂) = evalClause v c₁ ⊓ evalClause v c₂ := by
  induction c₁ with
  | single i => rfl
  | cons i is ih =>
    change v i ⊓ evalClause v (is.append c₂) = (v i ⊓ evalClause v is) ⊓ evalClause v c₂
    rw [ih, inf_assoc]

private lemma evalDNF_append {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (d₁ d₂ : NEList (NEList (Fin n))) :
    evalDNF v (d₁.append d₂) = evalDNF v d₁ ⊔ evalDNF v d₂ := by
  induction d₁ with
  | single c => rfl
  | cons c cs ih =>
    change evalClause v c ⊔ evalDNF v (cs.append d₂) =
      (evalClause v c ⊔ evalDNF v cs) ⊔ evalDNF v d₂
    rw [ih, sup_assoc]

private lemma evalDNF_map_append {L : Type} [DistribLattice L] {n : ℕ} (v : Fin n → L)
    (c₁ : NEList (Fin n)) (d₂ : NEList (NEList (Fin n))) :
    evalDNF v (d₂.map fun c₂ => c₁.append c₂) = evalClause v c₁ ⊓ evalDNF v d₂ := by
  induction d₂ with
  | single c₂ => exact evalClause_append v c₁ c₂
  | cons c₂ cs ih =>
    change evalClause v (c₁.append c₂) ⊔ evalDNF v (cs.map fun c => c₁.append c) =
      evalClause v c₁ ⊓ (evalClause v c₂ ⊔ evalDNF v cs)
    rw [evalClause_append, ih, inf_sup_left]

private lemma evalDNF_bind_inf {L : Type} [DistribLattice L] {n : ℕ} (v : Fin n → L)
    (d₁ d₂ : NEList (NEList (Fin n))) :
    evalDNF v (d₁.bind fun c₁ => d₂.map fun c₂ => c₁.append c₂) =
      evalDNF v d₁ ⊓ evalDNF v d₂ := by
  induction d₁ with
  | single c₁ => exact evalDNF_map_append v c₁ d₂
  | cons c₁ cs ih =>
    change evalDNF v ((d₂.map fun c₂ => c₁.append c₂).append
      (cs.bind fun c => d₂.map fun c₂ => c.append c₂)) =
      (evalClause v c₁ ⊔ evalDNF v cs) ⊓ evalDNF v d₂
    rw [evalDNF_append, evalDNF_map_append, ih, inf_sup_right]

private lemma eval_eq_evalDNF {L : Type} [DistribLattice L] {n : ℕ} (v : Fin n → L) (t : LTerm n) :
    t.eval v = evalDNF v (toDNF t) := by
  induction t with
  | var i => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊔ t₂.eval v = evalDNF v ((toDNF t₁).append (toDNF t₂))
    rw [evalDNF_append, ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊓ t₂.eval v =
      evalDNF v ((toDNF t₁).bind fun c₁ => (toDNF t₂).map fun c₂ => c₁.append c₂)
    rw [evalDNF_bind_inf, ih₁, ih₂]

private lemma evalClause_le_var {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (c : NEList (Fin n)) {i : Fin n} (hi : c.Mem i) : evalClause v c ≤ v i := by
  induction c with
  | single j =>
    change i = j at hi
    rw [hi]
    exact le_rfl
  | cons j js ih =>
    cases hi with
    | inl h =>
      rw [h]
      exact inf_le_left
    | inr h =>
      exact inf_le_right.trans (ih h)

private lemma evalClause_le_of_subset {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (c₁ c₂ : NEList (Fin n)) (hsub : ∀ i : Fin n, c₂.Mem i → c₁.Mem i) :
    evalClause v c₁ ≤ evalClause v c₂ := by
  induction c₂ with
  | single j => exact evalClause_le_var v c₁ (hsub j rfl)
  | cons j js ih =>
    exact le_inf (evalClause_le_var v c₁ (hsub j (Or.inl rfl)))
      (ih fun k hk => hsub k (Or.inr hk))

private lemma evalClause_le_evalDNF {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (d : NEList (NEList (Fin n))) {c : NEList (Fin n)} (hc : d.Mem c) :
    evalClause v c ≤ evalDNF v d := by
  induction d with
  | single c' =>
    change c = c' at hc
    rw [hc]
    exact le_rfl
  | cons c' cs ih =>
    cases hc with
    | inl h =>
      rw [h]
      exact le_sup_left
    | inr h =>
      exact (ih h).trans le_sup_right

private lemma evalClause_bool_eq_true_iff {n : ℕ} (w : Fin n → Bool) (c : NEList (Fin n)) :
    evalClause w c = true ↔ ∀ i : Fin n, c.Mem i → w i = true := by
  induction c with
  | single j =>
    constructor
    · intro h i hi
      change i = j at hi
      rw [hi]
      exact h
    · intro h
      exact h j rfl
  | cons j js ih =>
    change (w j && evalClause w js) = true ↔ ∀ i, (i = j ∨ js.Mem i) → w i = true
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hj, hjs⟩ i (rfl | hi)
      · exact hj
      · exact hjs i hi
    · intro h
      exact ⟨h j (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩

private lemma evalDNF_bool_eq_true_iff {n : ℕ} (w : Fin n → Bool) (d : NEList (NEList (Fin n))) :
    evalDNF w d = true ↔ ∃ c : NEList (Fin n), d.Mem c ∧ ∀ i : Fin n, c.Mem i → w i = true := by
  induction d with
  | single c =>
    rw [evalDNF, evalClause_bool_eq_true_iff]
    constructor
    · intro h
      exact ⟨c, rfl, h⟩
    · rintro ⟨c', hc', h⟩
      change c' = c at hc'
      rw [← hc']
      exact h
  | cons c cs ih =>
    change (evalClause w c || evalDNF w cs) = true ↔
      ∃ c', (c' = c ∨ cs.Mem c') ∧ ∀ i, c'.Mem i → w i = true
    rw [Bool.or_eq_true, evalClause_bool_eq_true_iff, ih]
    constructor
    · rintro (hc | ⟨c', hc', h⟩)
      · exact ⟨c, Or.inl rfl, hc⟩
      · exact ⟨c', Or.inr hc', h⟩
    · rintro ⟨c', rfl | hc', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', hc', h⟩

private def memBool {n : ℕ} (i : Fin n) : NEList (Fin n) → Bool
  | .single j => i == j
  | .cons j js => (i == j) || memBool i js

private lemma memBool_eq_true_iff {n : ℕ} (i : Fin n) (c : NEList (Fin n)) :
    memBool i c = true ↔ c.Mem i := by
  induction c with
  | single j =>
    change (i == j) = true ↔ i = j
    exact beq_iff_eq
  | cons j js ih =>
    change ((i == j) || memBool i js) = true ↔ i = j ∨ js.Mem i
    rw [Bool.or_eq_true, beq_iff_eq, ih]

private lemma evalDNF_le_of_bool {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L)
    (d₁ d₂ : NEList (NEList (Fin n)))
    (hbool : ∀ w : Fin n → Bool, evalDNF w d₁ = true → evalDNF w d₂ = true) :
    evalDNF v d₁ ≤ evalDNF v d₂ := by
  induction d₁ with
  | single c₁ =>
    have hc₁ : evalDNF (fun i => memBool i c₁) (.single c₁) = true := by
      rw [evalDNF_bool_eq_true_iff]
      exact ⟨c₁, rfl, fun i hi => (memBool_eq_true_iff i c₁).mpr hi⟩
    have hc₂ := hbool (fun i => memBool i c₁) hc₁
    rw [evalDNF_bool_eq_true_iff] at hc₂
    rcases hc₂ with ⟨c₂, hc₂_mem, hc₂_sub⟩
    have hsub : ∀ i, c₂.Mem i → c₁.Mem i := fun i hi =>
      (memBool_eq_true_iff i c₁).mp (hc₂_sub i hi)
    exact (evalClause_le_of_subset v c₁ c₂ hsub).trans (evalClause_le_evalDNF v d₂ hc₂_mem)
  | cons c₁ cs ih =>
    refine sup_le ?_ ?_
    · have hc₁ : evalDNF (fun i => memBool i c₁) (.cons c₁ cs) = true := by
        rw [evalDNF_bool_eq_true_iff]
        exact ⟨c₁, Or.inl rfl, fun i hi => (memBool_eq_true_iff i c₁).mpr hi⟩
      have hc₂ := hbool (fun i => memBool i c₁) hc₁
      rw [evalDNF_bool_eq_true_iff] at hc₂
      rcases hc₂ with ⟨c₂, hc₂_mem, hc₂_sub⟩
      have hsub : ∀ i, c₂.Mem i → c₁.Mem i := fun i hi =>
        (memBool_eq_true_iff i c₁).mp (hc₂_sub i hi)
      exact (evalClause_le_of_subset v c₁ c₂ hsub).trans (evalClause_le_evalDNF v d₂ hc₂_mem)
    · refine ih fun w hw => hbool w ?_
      change (evalClause w c₁ || evalDNF w cs) = true
      rw [hw, Bool.or_true]

private lemma satisfies_bool_imp_distEq {n : ℕ} (e : LTerm n × LTerm n)
    (hbool : Satisfies Bool e) : DistEq e := by
  intro L _ v
  rw [eval_eq_evalDNF v e.1, eval_eq_evalDNF v e.2]
  have hiff : ∀ w : Fin n → Bool, evalDNF w (toDNF e.1) = evalDNF w (toDNF e.2) := fun w => by
    rw [← eval_eq_evalDNF w e.1, ← eval_eq_evalDNF w e.2]
    exact hbool w
  exact le_antisymm
    (evalDNF_le_of_bool v _ _ fun w hw => by rw [← hiff w]; exact hw)
    (evalDNF_le_of_bool v _ _ fun w hw => by rw [hiff w]; exact hw)

/-! ## Section 2: Part 1 & Part 2 — Equational inclusions, closure, and Birkhoff HSP -/

private lemma eval_dual {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L) (t : LTerm n) :
    t.dual.eval v = OrderDual.ofDual (t.eval (fun i => OrderDual.toDual (v i))) := by
  induction t with
  | var i => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change t₁.dual.eval v ⊓ t₂.dual.eval v = _
    rw [ih₁, ih₂]
    rfl
  | inf t₁ t₂ ih₁ ih₂ =>
    change t₁.dual.eval v ⊔ t₂.dual.eval v = _
    rw [ih₁, ih₂]
    rfl

private lemma eval_subst {L : Type} [Lattice L] {n m : ℕ} (σ : Fin n → LTerm m)
    (v : Fin m → L) (t : LTerm n) :
    (t.subst σ).eval v = t.eval (fun i => (σ i).eval v) := by
  induction t with
  | var i => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change (t₁.subst σ).eval v ⊔ (t₂.subst σ).eval v = _
    rw [ih₁, ih₂]
    rfl
  | inf t₁ t₂ ih₁ ih₂ =>
    change (t₁.subst σ).eval v ⊓ (t₂.subst σ).eval v = _
    rw [ih₁, ih₂]
    rfl

private lemma part1_inclusions_and_closure :
    (∀ {n : ℕ} (e : LTerm n × LTerm n), LatEq e → ModEq e) ∧
    (∀ {n : ℕ} (e : LTerm n × LTerm n), ModEq e → FinModEq e) ∧
    (∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e → DistEq e) ∧
    (∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e → FinModEq (e.1.dual, e.2.dual)) ∧
    (∀ {n m : ℕ} (e : LTerm n × LTerm n) (σ : Fin n → LTerm m),
      FinModEq e → FinModEq (e.1.subst σ, e.2.subst σ)) := by
  refine ⟨fun e h L _ _ => h L, fun e h L _ _ _ => h L, ?_, ?_, ?_⟩
  · intro n e he
    exact satisfies_bool_imp_distEq e (he Bool)
  · intro n e he L _ _ _ v
    change e.1.dual.eval v = e.2.dual.eval v
    rw [eval_dual, eval_dual]
    exact congrArg OrderDual.ofDual (he (OrderDual L) (fun i => OrderDual.toDual (v i)))
  · intro n m e σ he L _ _ _ v
    change (e.1.subst σ).eval v = (e.2.subst σ).eval v
    rw [eval_subst, eval_subst]
    exact he L (fun i => (σ i).eval v)

private lemma eval_map {A B : Type} [Lattice A] [Lattice B] (f : LatticeHom A B)
    {n : ℕ} (v : Fin n → A) (t : LTerm n) :
    f (t.eval v) = t.eval (fun i => f (v i)) := by
  induction t with
  | var i => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change f (t₁.eval v ⊔ t₂.eval v) = t₁.eval (fun i => f (v i)) ⊔ t₂.eval (fun i => f (v i))
    rw [map_sup, ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ =>
    change f (t₁.eval v ⊓ t₂.eval v) = t₁.eval (fun i => f (v i)) ⊓ t₂.eval (fun i => f (v i))
    rw [map_inf, ih₁, ih₂]

private lemma eval_pi {ι : Type} {F : ι → Type} [∀ i, Lattice (F i)]
    {n : ℕ} (v : Fin n → ∀ i, F i) (t : LTerm n) (i : ι) :
    t.eval v i = t.eval (fun k => v k i) := by
  induction t with
  | var k => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change (t₁.eval v ⊔ t₂.eval v) i = _
    rw [Pi.sup_apply, ih₁, ih₂]
    rfl
  | inf t₁ t₂ ih₁ ih₂ =>
    change (t₁.eval v ⊓ t₂.eval v) i = _
    rw [Pi.inf_apply, ih₁, ih₂]
    rfl

private lemma part2_hsp_invariance :
    ∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e →
      ∀ (ι : Type) (F : ι → Type) [∀ i, Lattice (F i)] [∀ i, IsModularLattice (F i)]
        [∀ i, Fintype (F i)]
        (Q : Type) [Lattice Q] (f : LatticeHom (∀ i, F i) Q), Function.Surjective f →
        ∀ (S : Type) [Lattice S] (g : LatticeHom S Q), Function.Injective g →
        Satisfies S e := by
  intro n e he ι F _ _ _ Q _ f hf S _ g hg v
  have hP : Satisfies (∀ i, F i) e := fun u => by
    funext i
    rw [eval_pi, eval_pi]
    exact he (F i) (fun k => u k i)
  have hQ : Satisfies Q e := fun w => by
    let u : Fin n → ∀ i, F i := fun k => Classical.choose (hf (w k))
    have hu : ∀ k, f (u k) = w k := fun k => Classical.choose_spec (hf (w k))
    have h1 : f (e.1.eval u) = e.1.eval w := by
      rw [eval_map]
      congr 1
      funext k
      exact hu k
    have h2 : f (e.2.eval u) = e.2.eval w := by
      rw [eval_map]
      congr 1
      funext k
      exact hu k
    rw [← h1, ← h2, hP u]
  apply hg
  rw [eval_map, eval_map]
  exact hQ (fun k => g (v k))

/-! ## Section 3: Part 3 — Strict hierarchy `LatEq ⊊ ModEq ⊆ FinModEq ⊊ DistEq` -/

private inductive PentagonN5 : Type
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

private instance : Lattice PentagonN5 where
  le x y := x = .bot ∨ y = .top ∨ x = y ∨ (x = .a ∧ y = .c)
  le_refl _ := Or.inr (Or.inr (Or.inl rfl))
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .a, .c => .c
    | .c, .a => .c
    | .c, .c => .c
    | .b, .b => .b
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp
  le_sup_right x y := by cases x <;> cases y <;> simp
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .a, .c => .a
    | .c, .a => .a
    | .c, .c => .c
    | .b, .b => .b
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp
  inf_le_right x y := by cases x <;> cases y <;> simp
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all

private lemma part3_strict_hierarchy :
    ModEq modId ∧ ¬ LatEq modId ∧ DistEq distId ∧ ¬ FinModEq distId := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ v
    change (v 0 ⊓ v 2) ⊔ (v 1 ⊓ v 2) = ((v 0 ⊓ v 2) ⊔ v 1) ⊓ v 2
    exact (sup_inf_assoc_of_le (v 1) inf_le_right).symm
  · intro hlat
    let v : Fin 3 → PentagonN5
      | ⟨0, _⟩ => .a
      | ⟨1, _⟩ => .b
      | ⟨2, _⟩ => .c
    have h := hlat PentagonN5 v
    change (PentagonN5.a ⊓ .c) ⊔ (.b ⊓ .c) = ((PentagonN5.a ⊓ .c) ⊔ .b) ⊓ .c at h
    have hne : PentagonN5.a ≠ .c := by decide
    exact hne h
  · intro L _ v
    exact inf_sup_left (v 0) (v 1) (v 2)
  · intro hfm
    let v : Fin 3 → DiamondM3
      | ⟨0, _⟩ => .a
      | ⟨1, _⟩ => .b
      | ⟨2, _⟩ => .c
    have h := hfm DiamondM3 v
    change DiamondM3.a ⊓ (.b ⊔ .c) = (DiamondM3.a ⊓ .b) ⊔ (.a ⊓ .c) at h
    have hne : DiamondM3.a ≠ .bot := by decide
    exact hne h

/-! ## Section 4: Part 4 — Dedekind's 3-variable collapse (`FM(3)`, 28 elements) -/

private def m3Sup : DiamondM3 → DiamondM3 → DiamondM3 := (· ⊔ ·)

/-- Canonical 28-element code in `Bool⁸ × M₃` (bitmask `0..255` + `DiamondM3`). -/
private def fm3Code : Fin 28 → Nat × DiamondM3
  | ⟨0, _⟩  => (128, .bot)
  | ⟨1, _⟩  => (136, .bot)
  | ⟨2, _⟩  => (160, .bot)
  | ⟨3, _⟩  => (192, .bot)
  | ⟨4, _⟩  => (168, .bot)
  | ⟨5, _⟩  => (200, .bot)
  | ⟨6, _⟩  => (224, .bot)
  | ⟨7, _⟩  => (168, .a)
  | ⟨8, _⟩  => (200, .b)
  | ⟨9, _⟩  => (224, .c)
  | ⟨10, _⟩ => (232, .bot)
  | ⟨11, _⟩ => (170, .a)
  | ⟨12, _⟩ => (204, .b)
  | ⟨13, _⟩ => (240, .c)
  | ⟨14, _⟩ => (232, .a)
  | ⟨15, _⟩ => (232, .b)
  | ⟨16, _⟩ => (232, .c)
  | ⟨17, _⟩ => (232, .top)
  | ⟨18, _⟩ => (248, .c)
  | ⟨19, _⟩ => (236, .b)
  | ⟨20, _⟩ => (234, .a)
  | ⟨21, _⟩ => (248, .top)
  | ⟨22, _⟩ => (236, .top)
  | ⟨23, _⟩ => (234, .top)
  | ⟨24, _⟩ => (252, .top)
  | ⟨25, _⟩ => (250, .top)
  | ⟨26, _⟩ => (238, .top)
  | _ => (254, .top)

private def fm3Dual : Fin 28 → Fin 28
  | ⟨0, _⟩  => ⟨27, by decide⟩
  | ⟨1, _⟩  => ⟨26, by decide⟩
  | ⟨2, _⟩  => ⟨25, by decide⟩
  | ⟨3, _⟩  => ⟨24, by decide⟩
  | ⟨4, _⟩  => ⟨23, by decide⟩
  | ⟨5, _⟩  => ⟨22, by decide⟩
  | ⟨6, _⟩  => ⟨21, by decide⟩
  | ⟨7, _⟩  => ⟨20, by decide⟩
  | ⟨8, _⟩  => ⟨19, by decide⟩
  | ⟨9, _⟩  => ⟨18, by decide⟩
  | ⟨10, _⟩ => ⟨17, by decide⟩
  | ⟨11, _⟩ => ⟨11, by decide⟩
  | ⟨12, _⟩ => ⟨12, by decide⟩
  | ⟨13, _⟩ => ⟨13, by decide⟩
  | ⟨14, _⟩ => ⟨14, by decide⟩
  | ⟨15, _⟩ => ⟨15, by decide⟩
  | ⟨16, _⟩ => ⟨16, by decide⟩
  | ⟨17, _⟩ => ⟨10, by decide⟩
  | ⟨18, _⟩ => ⟨9, by decide⟩
  | ⟨19, _⟩ => ⟨8, by decide⟩
  | ⟨20, _⟩ => ⟨7, by decide⟩
  | ⟨21, _⟩ => ⟨6, by decide⟩
  | ⟨22, _⟩ => ⟨5, by decide⟩
  | ⟨23, _⟩ => ⟨4, by decide⟩
  | ⟨24, _⟩ => ⟨3, by decide⟩
  | ⟨25, _⟩ => ⟨2, by decide⟩
  | ⟨26, _⟩ => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

private def fm3Rank : Fin 28 → Nat
  | ⟨0, _⟩  => 0
  | ⟨1, _⟩  => 1 | ⟨2, _⟩  => 1 | ⟨3, _⟩  => 1
  | ⟨4, _⟩  => 2 | ⟨5, _⟩  => 2 | ⟨6, _⟩  => 2
  | ⟨7, _⟩  => 3 | ⟨8, _⟩  => 3 | ⟨9, _⟩  => 3 | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 4 | ⟨12, _⟩ => 4 | ⟨13, _⟩ => 4
  | ⟨14, _⟩ => 4 | ⟨15, _⟩ => 4 | ⟨16, _⟩ => 4
  | ⟨17, _⟩ => 5 | ⟨18, _⟩ => 5 | ⟨19, _⟩ => 5 | ⟨20, _⟩ => 5
  | ⟨21, _⟩ => 6 | ⟨22, _⟩ => 6 | ⟨23, _⟩ => 6
  | ⟨24, _⟩ => 7 | ⟨25, _⟩ => 7 | ⟨26, _⟩ => 7
  | _ => 8

private def fm3Le (i j : Fin 28) : Bool :=
  let ci := fm3Code i
  let cj := fm3Code j
  ((ci.1 ||| cj.1) == cj.1) && (m3Sup ci.2 cj.2 == cj.2)

private def fm3Find (target : Nat × DiamondM3) : Fin 28 :=
  match (List.finRange 28).find? (fun k => fm3Code k == target) with
  | some k => k
  | none => ⟨0, by decide⟩

private def fm3Sup (i j : Fin 28) : Fin 28 :=
  let ci := fm3Code i
  let cj := fm3Code j
  fm3Find (ci.1 ||| cj.1, m3Sup ci.2 cj.2)

private def fm3Inf (i j : Fin 28) : Fin 28 :=
  fm3Dual (fm3Sup (fm3Dual i) (fm3Dual j))

private def fm3Covers : List (Fin 28 × Fin 28) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6),
   (4, 7), (4, 10), (5, 8), (5, 10), (6, 9), (6, 10), (7, 11), (7, 14),
   (8, 12), (8, 15), (9, 13), (9, 16), (10, 14), (10, 15), (10, 16),
   (11, 20), (12, 19), (13, 18), (14, 17), (14, 20), (15, 17), (15, 19),
   (16, 17), (16, 18), (17, 21), (17, 22), (17, 23), (18, 21), (19, 22),
   (20, 23), (21, 24), (21, 25), (22, 24), (22, 26), (23, 25), (23, 26),
   (24, 27), (25, 27), (26, 27)]

private def fm3MinJoins : List (Fin 28 × Fin 28 × Fin 28) :=
  [(1, 2, 4), (1, 3, 5), (1, 6, 10), (1, 9, 16), (1, 13, 18), (2, 3, 6),
   (2, 5, 10), (2, 8, 15), (2, 12, 19), (3, 4, 10), (3, 7, 14), (3, 11, 20),
   (7, 8, 17), (7, 9, 17), (7, 12, 22), (7, 13, 21), (8, 9, 17), (8, 11, 23),
   (8, 13, 21), (9, 11, 23), (9, 12, 22), (11, 12, 26), (11, 13, 25),
   (11, 24, 27), (12, 13, 24), (12, 25, 27), (13, 26, 27)]

private def fm3IsCover (i j : Fin 28) : Bool :=
  fm3Covers.any (fun p => p.1 == i && p.2 == j)

private def fm3Next (i j : Fin 28) : Fin 28 :=
  match (List.finRange 28).find? (fun m => fm3IsCover i m && fm3Le m j) with
  | some m => m
  | none => i

/-- The 28 explicit Dedekind expressions in an arbitrary lattice `L` generated by `(x, y, z)`. -/
private def fm3Eval {L : Type} [Lattice L] (x y z : L) : Fin 28 → L
  | ⟨0, _⟩  => x ⊓ (y ⊓ z)
  | ⟨1, _⟩  => x ⊓ y
  | ⟨2, _⟩  => x ⊓ z
  | ⟨3, _⟩  => y ⊓ z
  | ⟨4, _⟩  => (x ⊓ y) ⊔ (x ⊓ z)
  | ⟨5, _⟩  => (x ⊓ y) ⊔ (y ⊓ z)
  | ⟨6, _⟩  => (x ⊓ z) ⊔ (y ⊓ z)
  | ⟨7, _⟩  => x ⊓ (y ⊔ z)
  | ⟨8, _⟩  => y ⊓ (x ⊔ z)
  | ⟨9, _⟩  => z ⊓ (x ⊔ y)
  | ⟨10, _⟩ => (x ⊓ y) ⊔ ((x ⊓ z) ⊔ (y ⊓ z))
  | ⟨11, _⟩ => x
  | ⟨12, _⟩ => y
  | ⟨13, _⟩ => z
  | ⟨14, _⟩ => (y ⊔ z) ⊓ (x ⊔ (y ⊓ z))
  | ⟨15, _⟩ => (x ⊔ z) ⊓ (y ⊔ (x ⊓ z))
  | ⟨16, _⟩ => (x ⊔ y) ⊓ (z ⊔ (x ⊓ y))
  | ⟨17, _⟩ => (x ⊔ y) ⊓ ((x ⊔ z) ⊓ (y ⊔ z))
  | ⟨18, _⟩ => z ⊔ (x ⊓ y)
  | ⟨19, _⟩ => y ⊔ (x ⊓ z)
  | ⟨20, _⟩ => x ⊔ (y ⊓ z)
  | ⟨21, _⟩ => (x ⊔ z) ⊓ (y ⊔ z)
  | ⟨22, _⟩ => (x ⊔ y) ⊓ (y ⊔ z)
  | ⟨23, _⟩ => (x ⊔ y) ⊓ (x ⊔ z)
  | ⟨24, _⟩ => y ⊔ z
  | ⟨25, _⟩ => x ⊔ z
  | ⟨26, _⟩ => x ⊔ y
  | _ => x ⊔ (y ⊔ z)

private lemma fm3Eval_cover {L : Type} [Lattice L] (x y z : L) {i j : Fin 28}
    (h : fm3IsCover i j = true) : fm3Eval x y z i ≤ fm3Eval x y z j := by
  have hmem : (i, j) ∈ fm3Covers := by
    simp only [fm3IsCover, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨a, b⟩, hab, rfl, rfl⟩
    exact hab
  simp only [fm3Covers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals dsimp [fm3Eval]
  · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
  · exact inf_le_right
  · exact le_sup_left
  · exact le_sup_left
  · exact le_sup_right
  · exact le_sup_left
  · exact le_sup_right
  · exact le_sup_right
  · exact sup_le (le_inf inf_le_left (inf_le_right.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  · exact sup_le le_sup_left (le_sup_left.trans le_sup_right)
  · exact sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
  · exact sup_le (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_right))
  · exact le_sup_right
  · exact inf_le_left
  · exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  · exact inf_le_left
  · exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  · exact inf_le_left
  · exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  · exact sup_le (le_inf (inf_le_right.trans le_sup_left) (inf_le_left.trans le_sup_left))
      (sup_le (le_inf (inf_le_right.trans le_sup_right) (inf_le_left.trans le_sup_left))
        (le_inf (inf_le_left.trans le_sup_left) le_sup_right))
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (sup_le (le_inf (inf_le_left.trans le_sup_left) le_sup_right)
        (le_inf (inf_le_right.trans le_sup_right) (inf_le_left.trans le_sup_left)))
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) le_sup_right)
      (sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
        (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left)))
  · exact le_sup_left
  · exact le_sup_left
  · exact le_sup_left
  · exact le_inf (inf_le_right.trans (sup_le le_sup_left (inf_le_left.trans le_sup_right)))
      (le_inf (inf_le_right.trans (sup_le le_sup_left (inf_le_right.trans le_sup_right))) inf_le_left)
  · exact inf_le_right
  · exact le_inf (inf_le_right.trans (sup_le le_sup_right (inf_le_left.trans le_sup_left)))
      (le_inf inf_le_left (inf_le_right.trans (sup_le le_sup_left (inf_le_right.trans le_sup_right))))
  · exact inf_le_right
  · exact le_inf inf_le_left
      (le_inf (inf_le_right.trans (sup_le le_sup_right (inf_le_left.trans le_sup_left)))
        (inf_le_right.trans (sup_le le_sup_right (inf_le_right.trans le_sup_left))))
  · exact inf_le_right
  · exact inf_le_right
  · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
  · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  · exact le_inf (sup_le le_sup_right (inf_le_left.trans le_sup_left))
      (sup_le le_sup_right (inf_le_right.trans le_sup_left))
  · exact le_inf (sup_le le_sup_right (inf_le_left.trans le_sup_left))
      (sup_le le_sup_left (inf_le_right.trans le_sup_right))
  · exact le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right))
      (sup_le le_sup_left (inf_le_right.trans le_sup_right))
  · exact inf_le_right
  · exact inf_le_left
  · exact inf_le_right
  · exact inf_le_left
  · exact inf_le_right
  · exact inf_le_left
  · exact le_sup_right
  · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
  · exact sup_le le_sup_left (le_sup_left.trans le_sup_right)

private lemma fm3Next_spec :
    ∀ i j : Fin 28, fm3Le i j = true → i ≠ j →
      fm3IsCover i (fm3Next i j) = true ∧ fm3Le (fm3Next i j) j = true ∧
      fm3Rank i < fm3Rank (fm3Next i j) := by
  decide

private lemma fm3Eval_mono_aux {L : Type} [Lattice L] (x y z : L) :
    ∀ (k : ℕ) (i j : Fin 28), 8 - fm3Rank i ≤ k → fm3Le i j = true →
      fm3Eval x y z i ≤ fm3Eval x y z j := by
  intro k
  induction k with
  | zero =>
    intro i j hk hle
    by_cases hij : i = j
    · rw [hij]
    · exfalso
      have hspec := fm3Next_spec i j hle hij
      have hmax : ∀ m : Fin 28, fm3Rank m ≤ 8 := by decide
      have hm := hmax (fm3Next i j)
      omega
  | succ k ih =>
    intro i j hk hle
    by_cases hij : i = j
    · rw [hij]
    · rcases fm3Next_spec i j hle hij with ⟨hcov, hle', hlt⟩
      have h1 := fm3Eval_cover x y z hcov
      have h2 := ih (fm3Next i j) j (by omega) hle'
      exact h1.trans h2

private lemma fm3Eval_mono {L : Type} [Lattice L] (x y z : L) {i j : Fin 28}
    (hle : fm3Le i j = true) : fm3Eval x y z i ≤ fm3Eval x y z j :=
  fm3Eval_mono_aux x y z 8 i j (by omega) hle

private lemma fm3Eval_minJoin {L : Type} [Lattice L] [IsModularLattice L] (x y z : L)
    {i j k : Fin 28} (h : (i, j, k) ∈ fm3MinJoins) :
    fm3Eval x y z k ≤ fm3Eval x y z i ⊔ fm3Eval x y z j := by
  simp only [fm3MinJoins, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals dsimp [fm3Eval]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · -- (x ⊓ y) ⊔ (z ⊓ (x ⊔ y)) ≥ (x ⊔ y) ⊓ (z ⊔ (x ⊓ y))
    have hmod := sup_inf_assoc_of_le z (inf_le_left.trans le_sup_left : x ⊓ y ≤ x ⊔ y)
    rw [sup_comm (x ⊓ y) z, inf_comm (z ⊔ (x ⊓ y)) (x ⊔ y)] at hmod
    exact hmod.le
  · exact (sup_comm z (x ⊓ y)).le
  · exact le_rfl
  · exact sup_le (le_sup_left.trans le_sup_right)
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  · have hmod := sup_inf_assoc_of_le y (inf_le_left.trans le_sup_left : x ⊓ z ≤ x ⊔ z)
    rw [sup_comm (x ⊓ z) y, inf_comm (y ⊔ (x ⊓ z)) (x ⊔ z)] at hmod
    exact hmod.le
  · exact (sup_comm y (x ⊓ z)).le
  · exact sup_le (le_sup_left.trans le_sup_right)
      (sup_le (le_sup_right.trans le_sup_right) le_sup_left)
  · have hmod := sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left : y ⊓ z ≤ y ⊔ z)
    rw [sup_comm (y ⊓ z) x, inf_comm (x ⊔ (y ⊓ z)) (y ⊔ z)] at hmod
    exact hmod.le
  · exact (sup_comm x (y ⊓ z)).le
  · change (x ⊔ y) ⊓ ((x ⊔ z) ⊓ (y ⊔ z)) ≤ (x ⊓ (y ⊔ z)) ⊔ (y ⊓ (x ⊔ z))
    have h1 : (x ⊓ (y ⊔ z)) ⊔ (y ⊓ (x ⊔ z)) = ((x ⊓ (y ⊔ z)) ⊔ y) ⊓ (x ⊔ z) :=
      (sup_inf_assoc_of_le y (inf_le_left.trans le_sup_left)).symm
    have h2 : (x ⊓ (y ⊔ z)) ⊔ y = (x ⊔ y) ⊓ (y ⊔ z) := by
      rw [sup_comm, ← sup_inf_assoc_of_le x le_sup_left, sup_comm y x]
    rw [h1, h2, inf_assoc, inf_comm (y ⊔ z) (x ⊔ z)]
  · change (x ⊔ y) ⊓ ((x ⊔ z) ⊓ (y ⊔ z)) ≤ (x ⊓ (y ⊔ z)) ⊔ (z ⊓ (x ⊔ y))
    have h1 : (x ⊓ (y ⊔ z)) ⊔ (z ⊓ (x ⊔ y)) = ((x ⊓ (y ⊔ z)) ⊔ z) ⊓ (x ⊔ y) :=
      (sup_inf_assoc_of_le z (inf_le_left.trans le_sup_left)).symm
    have h2 : (x ⊓ (y ⊔ z)) ⊔ z = (x ⊔ z) ⊓ (y ⊔ z) := by
      rw [sup_comm, ← sup_inf_assoc_of_le x le_sup_right, sup_comm z x]
    rw [h1, h2, inf_comm]
  · change (x ⊔ y) ⊓ (y ⊔ z) ≤ (x ⊓ (y ⊔ z)) ⊔ y
    rw [sup_comm (x ⊓ (y ⊔ z)) y, ← sup_inf_assoc_of_le x le_sup_left, sup_comm y x]
  · change (x ⊔ z) ⊓ (y ⊔ z) ≤ (x ⊓ (y ⊔ z)) ⊔ z
    rw [sup_comm (x ⊓ (y ⊔ z)) z, ← sup_inf_assoc_of_le x le_sup_right, sup_comm z x]
  · change (x ⊔ y) ⊓ ((x ⊔ z) ⊓ (y ⊔ z)) ≤ (y ⊓ (x ⊔ z)) ⊔ (z ⊓ (x ⊔ y))
    have h1 : (y ⊓ (x ⊔ z)) ⊔ (z ⊓ (x ⊔ y)) = ((y ⊓ (x ⊔ z)) ⊔ z) ⊓ (x ⊔ y) :=
      (sup_inf_assoc_of_le z (inf_le_left.trans le_sup_right)).symm
    have h2 : (y ⊓ (x ⊔ z)) ⊔ z = (y ⊔ z) ⊓ (x ⊔ z) := by
      rw [sup_comm, ← sup_inf_assoc_of_le y le_sup_right, sup_comm z y]
    rw [h1, h2, inf_comm ((y ⊔ z) ⊓ (x ⊔ z)) (x ⊔ y), inf_comm (y ⊔ z) (x ⊔ z)]
  · change (x ⊔ y) ⊓ (x ⊔ z) ≤ (y ⊓ (x ⊔ z)) ⊔ x
    rw [sup_comm (y ⊓ (x ⊔ z)) x, ← sup_inf_assoc_of_le y le_sup_left]
  · change (x ⊔ z) ⊓ (y ⊔ z) ≤ (y ⊓ (x ⊔ z)) ⊔ z
    rw [sup_comm (y ⊓ (x ⊔ z)) z, ← sup_inf_assoc_of_le y le_sup_right, sup_comm z y, inf_comm]
  · change (x ⊔ y) ⊓ (x ⊔ z) ≤ (z ⊓ (x ⊔ y)) ⊔ x
    rw [sup_comm (z ⊓ (x ⊔ y)) x, ← sup_inf_assoc_of_le z le_sup_left, inf_comm]
  · change (x ⊔ y) ⊓ (y ⊔ z) ≤ (z ⊓ (x ⊔ y)) ⊔ y
    rw [sup_comm (z ⊓ (x ⊔ y)) y, ← sup_inf_assoc_of_le z le_sup_right, inf_comm]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact sup_le (le_sup_left.trans le_sup_right)
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))
  · exact sup_le (le_sup_left.trans le_sup_right)
      (sup_le (le_sup_right.trans le_sup_right) le_sup_left)

private lemma fm3Sup_spec :
    ∀ i j : Fin 28,
      fm3Le i (fm3Sup i j) = true ∧ fm3Le j (fm3Sup i j) = true ∧
      (fm3Sup i j = i ∨ fm3Sup i j = j ∨
        fm3MinJoins.any (fun t =>
          t.2.2 == fm3Sup i j &&
          ((fm3Le t.1 i && fm3Le t.2.1 j) || (fm3Le t.1 j && fm3Le t.2.1 i))) = true) := by
  decide

private lemma fm3Eval_sup {L : Type} [Lattice L] [IsModularLattice L] (x y z : L)
    (i j : Fin 28) : fm3Eval x y z (fm3Sup i j) = fm3Eval x y z i ⊔ fm3Eval x y z j := by
  rcases fm3Sup_spec i j with ⟨hle1, hle2, hcov⟩
  refine le_antisymm ?_ (sup_le (fm3Eval_mono x y z hle1) (fm3Eval_mono x y z hle2))
  rcases hcov with h1 | h2 | h3
  · rw [h1]; exact le_sup_left
  · rw [h2]; exact le_sup_right
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h3
    rcases h3 with ⟨⟨a, b, k⟩, hmem, hk, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · rw [← hk]
      exact (fm3Eval_minJoin x y z hmem).trans
        (sup_le_sup (fm3Eval_mono x y z ha) (fm3Eval_mono x y z hb))
    · rw [← hk, sup_comm]
      exact (fm3Eval_minJoin x y z hmem).trans
        (sup_le_sup (fm3Eval_mono x y z ha) (fm3Eval_mono x y z hb))

private lemma fm3Eval_dual {L : Type} [Lattice L] [IsModularLattice L] (x y z : L)
    (i : Fin 28) :
    fm3Eval (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z) i =
      OrderDual.toDual (fm3Eval x y z (fm3Dual i)) := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ =>
    rfl
  | 14, _ =>
    apply OrderDual.ofDual.injective
    change (y ⊓ z) ⊔ (x ⊓ (y ⊔ z)) = (y ⊔ z) ⊓ (x ⊔ (y ⊓ z))
    rw [← sup_inf_assoc_of_le x (inf_le_left.trans le_sup_left), sup_comm (y ⊓ z) x, inf_comm]
  | 15, _ =>
    apply OrderDual.ofDual.injective
    change (x ⊓ z) ⊔ (y ⊓ (x ⊔ z)) = (x ⊔ z) ⊓ (y ⊔ (x ⊓ z))
    rw [← sup_inf_assoc_of_le y (inf_le_left.trans le_sup_left), sup_comm (x ⊓ z) y, inf_comm]
  | 16, _ =>
    apply OrderDual.ofDual.injective
    change (x ⊓ y) ⊔ (z ⊓ (x ⊔ y)) = (x ⊔ y) ⊓ (z ⊔ (x ⊓ y))
    rw [← sup_inf_assoc_of_le z (inf_le_left.trans le_sup_left), sup_comm (x ⊓ y) z, inf_comm]
  | _ + 28, h => exact (Nat.not_lt.mpr (Nat.le_add_left 28 _) h).elim

private lemma fm3Dual_invol : ∀ i : Fin 28, fm3Dual (fm3Dual i) = i := by
  decide

private lemma fm3Eval_inf {L : Type} [Lattice L] [IsModularLattice L] (x y z : L)
    (i j : Fin 28) : fm3Eval x y z (fm3Inf i j) = fm3Eval x y z i ⊓ fm3Eval x y z j := by
  have h := fm3Eval_sup (OrderDual.toDual x) (OrderDual.toDual y) (OrderDual.toDual z)
    (fm3Dual i) (fm3Dual j)
  rw [fm3Eval_dual, fm3Eval_dual, fm3Eval_dual, fm3Dual_invol, fm3Dual_invol] at h
  exact OrderDual.toDual.injective h

private def nf3 : LTerm 3 → Fin 28
  | .var ⟨0, _⟩ => ⟨11, by decide⟩
  | .var ⟨1, _⟩ => ⟨12, by decide⟩
  | .var ⟨2, _⟩ => ⟨13, by decide⟩
  | .sup t₁ t₂ => fm3Sup (nf3 t₁) (nf3 t₂)
  | .inf t₁ t₂ => fm3Inf (nf3 t₁) (nf3 t₂)

private lemma eval_eq_fm3Eval {L : Type} [Lattice L] [IsModularLattice L]
    (v : Fin 3 → L) (t : LTerm 3) :
    t.eval v = fm3Eval (v 0) (v 1) (v 2) (nf3 t) := by
  induction t with
  | var i =>
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ | 2, _ => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊔ t₂.eval v = fm3Eval (v 0) (v 1) (v 2) (fm3Sup (nf3 t₁) (nf3 t₂))
    rw [fm3Eval_sup, ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊓ t₂.eval v = fm3Eval (v 0) (v 1) (v 2) (fm3Inf (nf3 t₁) (nf3 t₂))
    rw [fm3Eval_inf, ih₁, ih₂]

private lemma fm3Eval_sep :
    ∀ i j : Fin 28,
      (∀ b0 b1 b2 : Bool, fm3Eval b0 b1 b2 i = fm3Eval b0 b1 b2 j) →
      fm3Eval DiamondM3.a .b .c i = fm3Eval DiamondM3.a .b .c j →
      i = j := by
  decide

private lemma part4_dedekind_3var :
    ∀ e : LTerm 3 × LTerm 3,
      (FinModEq e ↔ ModEq e) ∧ (ModEq e ↔ Satisfies Bool e ∧ Satisfies DiamondM3 e) := by
  intro e
  have h1 : ModEq e → FinModEq e := fun h L _ _ _ => h L
  have h2 : FinModEq e → Satisfies Bool e ∧ Satisfies DiamondM3 e := fun h =>
    ⟨h Bool, h DiamondM3⟩
  have h3 : Satisfies Bool e ∧ Satisfies DiamondM3 e → ModEq e := by
    rintro ⟨hB, hM⟩
    have hnf : nf3 e.1 = nf3 e.2 := by
      apply fm3Eval_sep
      · intro b0 b1 b2
        let v : Fin 3 → Bool
          | ⟨0, _⟩ => b0
          | ⟨1, _⟩ => b1
          | ⟨2, _⟩ => b2
        have hv := hB v
        rw [eval_eq_fm3Eval v e.1, eval_eq_fm3Eval v e.2] at hv
        exact hv
      · let v : Fin 3 → DiamondM3
          | ⟨0, _⟩ => .a
          | ⟨1, _⟩ => .b
          | ⟨2, _⟩ => .c
        have hv := hM v
        rw [eval_eq_fm3Eval v e.1, eval_eq_fm3Eval v e.2] at hv
        exact hv
    intro L _ _ v
    rw [eval_eq_fm3Eval v e.1, eval_eq_fm3Eval v e.2, hnf]
  exact ⟨⟨fun h => h3 (h2 h), h1⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

/-! ## Section 5: Part 5 — 2-variable collapse (`FL(2) = FM(2) = FD(2)`, 4 elements) -/

private def fl2Eval {L : Type} [Lattice L] (x y : L) : Fin 4 → L
  | ⟨0, _⟩ => x ⊓ y
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => y
  | ⟨3, _⟩ => x ⊔ y

private def fl2Sup : Fin 4 → Fin 4 → Fin 4
  | ⟨0, _⟩, j => j
  | i, ⟨0, _⟩ => i
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | _, _ => ⟨3, by decide⟩

private def fl2Inf : Fin 4 → Fin 4 → Fin 4
  | ⟨3, _⟩, j => j
  | i, ⟨3, _⟩ => i
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

private lemma fl2Eval_sup {L : Type} [Lattice L] (x y : L) (i j : Fin 4) :
    fl2Eval x y (fl2Sup i j) = fl2Eval x y i ⊔ fl2Eval x y j := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ => exact (sup_idem _).symm
  | 0, _, 1, _ => exact (sup_eq_right.mpr inf_le_left).symm
  | 0, _, 2, _ => exact (sup_eq_right.mpr inf_le_right).symm
  | 0, _, 3, _ => exact (sup_eq_right.mpr (inf_le_left.trans le_sup_left)).symm
  | 1, _, 0, _ => exact (sup_eq_left.mpr inf_le_left).symm
  | 1, _, 1, _ => exact (sup_idem _).symm
  | 1, _, 2, _ => rfl
  | 1, _, 3, _ => exact (sup_eq_right.mpr le_sup_left).symm
  | 2, _, 0, _ => exact (sup_eq_left.mpr inf_le_right).symm
  | 2, _, 1, _ => exact sup_comm x y
  | 2, _, 2, _ => exact (sup_idem _).symm
  | 2, _, 3, _ => exact (sup_eq_right.mpr le_sup_right).symm
  | 3, _, 0, _ => exact (sup_eq_left.mpr (inf_le_left.trans le_sup_left)).symm
  | 3, _, 1, _ => exact (sup_eq_left.mpr le_sup_left).symm
  | 3, _, 2, _ => exact (sup_eq_left.mpr le_sup_right).symm
  | 3, _, 3, _ => exact (sup_idem _).symm

private lemma fl2Eval_inf {L : Type} [Lattice L] (x y : L) (i j : Fin 4) :
    fl2Eval x y (fl2Inf i j) = fl2Eval x y i ⊓ fl2Eval x y j := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ => exact (inf_idem _).symm
  | 0, _, 1, _ => exact (inf_eq_left.mpr inf_le_left).symm
  | 0, _, 2, _ => exact (inf_eq_left.mpr inf_le_right).symm
  | 0, _, 3, _ => exact (inf_eq_left.mpr (inf_le_left.trans le_sup_left)).symm
  | 1, _, 0, _ => exact (inf_eq_right.mpr inf_le_left).symm
  | 1, _, 1, _ => exact (inf_idem _).symm
  | 1, _, 2, _ => rfl
  | 1, _, 3, _ => exact (inf_eq_left.mpr le_sup_left).symm
  | 2, _, 0, _ => exact (inf_eq_right.mpr inf_le_right).symm
  | 2, _, 1, _ => exact inf_comm x y
  | 2, _, 2, _ => exact (inf_idem _).symm
  | 2, _, 3, _ => exact (inf_eq_left.mpr le_sup_right).symm
  | 3, _, 0, _ => exact (inf_eq_right.mpr (inf_le_left.trans le_sup_left)).symm
  | 3, _, 1, _ => exact (inf_eq_right.mpr le_sup_left).symm
  | 3, _, 2, _ => exact (inf_eq_right.mpr le_sup_right).symm
  | 3, _, 3, _ => exact (inf_idem _).symm

private def nf2 : LTerm 2 → Fin 4
  | .var ⟨0, _⟩ => ⟨1, by decide⟩
  | .var ⟨1, _⟩ => ⟨2, by decide⟩
  | .sup t₁ t₂ => fl2Sup (nf2 t₁) (nf2 t₂)
  | .inf t₁ t₂ => fl2Inf (nf2 t₁) (nf2 t₂)

private lemma eval_eq_fl2Eval {L : Type} [Lattice L] (v : Fin 2 → L) (t : LTerm 2) :
    t.eval v = fl2Eval (v 0) (v 1) (nf2 t) := by
  induction t with
  | var i =>
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ | 1, _ => rfl
  | sup t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊔ t₂.eval v = fl2Eval (v 0) (v 1) (fl2Sup (nf2 t₁) (nf2 t₂))
    rw [fl2Eval_sup, ih₁, ih₂]
  | inf t₁ t₂ ih₁ ih₂ =>
    change t₁.eval v ⊓ t₂.eval v = fl2Eval (v 0) (v 1) (fl2Inf (nf2 t₁) (nf2 t₂))
    rw [fl2Eval_inf, ih₁, ih₂]

private lemma fl2Eval_sep :
    ∀ i j : Fin 4, (∀ b0 b1 : Bool, fl2Eval b0 b1 i = fl2Eval b0 b1 j) → i = j := by
  decide

private lemma part5_2var_collapse :
    ∀ e : LTerm 2 × LTerm 2,
      (LatEq e ↔ ModEq e) ∧ (ModEq e ↔ FinModEq e) ∧
      (FinModEq e ↔ DistEq e) ∧ (DistEq e ↔ Satisfies Bool e) := by
  intro e
  have hB2L : Satisfies Bool e → LatEq e := by
    intro hB
    have hnf : nf2 e.1 = nf2 e.2 := by
      apply fl2Eval_sep
      intro b0 b1
      let v : Fin 2 → Bool
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
      have hv := hB v
      rw [eval_eq_fl2Eval v e.1, eval_eq_fl2Eval v e.2] at hv
      exact hv
    intro L _ v
    rw [eval_eq_fl2Eval v e.1, eval_eq_fl2Eval v e.2, hnf]
  have hL2M : LatEq e → ModEq e := fun h L _ _ => h L
  have hM2FM : ModEq e → FinModEq e := fun h L _ _ _ => h L
  have hFM2D : FinModEq e → DistEq e := fun h => satisfies_bool_imp_distEq e (h Bool)
  have hD2B : DistEq e → Satisfies Bool e := fun h => h Bool
  exact ⟨⟨hL2M, fun h => hB2L (hD2B (hFM2D (hM2FM h)))⟩,
    ⟨hM2FM, fun h => hL2M (hB2L (hD2B (hFM2D h)))⟩,
    ⟨hFM2D, fun h => hM2FM (hL2M (hB2L (hD2B h)))⟩,
    ⟨hD2B, fun h => hFM2D (hM2FM (hL2M (hB2L h)))⟩⟩

end OMA.P_mo_279800

theorem OMA.solution : type_of% @OMA.S_mo_279800.main :=
  ⟨OMA.P_mo_279800.part1_inclusions_and_closure,
   OMA.P_mo_279800.part2_hsp_invariance,
   OMA.P_mo_279800.part3_strict_hierarchy,
   OMA.P_mo_279800.part4_dedekind_3var,
   OMA.P_mo_279800.part5_2var_collapse⟩
