import OMAStatements.S_mo_389132

/-!
# Proof of MO-389132: McCarty's Constructive Proof of Tennenbaum's Theorem

All steps of McCarty's proof are formalized constructively from first principles:
- First-order HA arithmetic and order lemmas (`ha_zero_add`, `ha_succ_add`, `ha_zero_or_succ`,
  `ha_eq_dec`, `ha_lt_not_zero`, `ha_lt_succ_iff`, `ha_lt_succ_of_lt`) proved via `HAModel.ind`.
- Nonstandard elements exceed all standard numerals (`nonstd_gt_numeral`).
- Double-negation bounded excluded middle (`dn_bounded_em`) proved by `HAModel.ind` on an
  explicit first-order formula with fresh bound variables.
- Disjointness and computable inseparability of `insepA` and `insepB` via diagonalization on
  `Nat.Partrec.Code`.
- `Δ₀`-absoluteness and `Σ₁`-upward persistence (`delta0_iff`, `sigma1_upward`).
- McCarty's `CT₀` theorem (`∀ a, ¬¬ isStd a`) and `CT₀ + MP` categoricity of HA.
-/

open OMA.S_mo_389132

private lemma updateEnv_self {α : Type} (ρ : ℕ → α) (v : ℕ) (x : α) :
    updateEnv ρ v x v = x := by
  simp [updateEnv]

private lemma updateEnv_ne {α : Type} (ρ : ℕ → α) {v k : ℕ} (h : k ≠ v) (x : α) :
    updateEnv ρ v x k = ρ k := by
  simp [updateEnv, h]

private lemma updateEnv_comm {α : Type} (ρ : ℕ → α) {v w : ℕ} (h : v ≠ w) (x y : α) :
    updateEnv (updateEnv ρ v x) w y = updateEnv (updateEnv ρ w y) v x := by
  funext k
  unfold updateEnv
  by_cases hkw : k = w
  · subst hkw
    simp [h.symm]
  · simp [hkw]

private lemma updateEnv_comp_numeral (S : ArithStruct) (ρ : ℕ → ℕ) (v : ℕ) (m : ℕ) :
    updateEnv (fun k => S.numeral (ρ k)) v (S.numeral m) =
      fun k => S.numeral (updateEnv ρ v m k) := by
  funext k
  unfold updateEnv
  by_cases hkv : k = v
  · simp [hkv]
  · simp [hkv]

private def termMaxVar : ArithTerm → ℕ
  | .var k => k
  | .zero => 0
  | .succ t => termMaxVar t
  | .add t₁ t₂ => max (termMaxVar t₁) (termMaxVar t₂)
  | .mul t₁ t₂ => max (termMaxVar t₁) (termMaxVar t₂)

private def formulaMaxVar : ArithFormula → ℕ
  | .eq t₁ t₂ => max (termMaxVar t₁) (termMaxVar t₂)
  | .bot => 0
  | .imp φ ψ => max (formulaMaxVar φ) (formulaMaxVar ψ)
  | .and φ ψ => max (formulaMaxVar φ) (formulaMaxVar ψ)
  | .or φ ψ => max (formulaMaxVar φ) (formulaMaxVar ψ)
  | .all v φ => max v (formulaMaxVar φ)
  | .ex v φ => max v (formulaMaxVar φ)

private lemma evalTerm_update_of_gt (S : ArithStruct) (ρ : ℕ → S.carrier)
    (t : ArithTerm) (v : ℕ) (x : S.carrier) (hv : termMaxVar t < v) :
    S.evalTerm (updateEnv ρ v x) t = S.evalTerm ρ t := by
  induction t with
  | var k =>
      simp only [ArithStruct.evalTerm]
      exact updateEnv_ne ρ (Nat.ne_of_lt hv) x
  | zero => rfl
  | succ t ih =>
      simp only [ArithStruct.evalTerm]
      rw [ih hv]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁ (lt_of_le_of_lt (le_max_left _ _) hv),
          ih₂ (lt_of_le_of_lt (le_max_right _ _) hv)]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁ (lt_of_le_of_lt (le_max_left _ _) hv),
          ih₂ (lt_of_le_of_lt (le_max_right _ _) hv)]

private lemma sat_update_of_gt (S : ArithStruct) (φ : ArithFormula) :
    ∀ (ρ : ℕ → S.carrier) (v : ℕ) (x : S.carrier), formulaMaxVar φ < v →
      (S.Sat (updateEnv ρ v x) φ ↔ S.Sat ρ φ) := by
  induction φ with
  | eq t₁ t₂ =>
      intro ρ v x hv
      simp only [ArithStruct.Sat]
      rw [evalTerm_update_of_gt S ρ t₁ v x (lt_of_le_of_lt (le_max_left _ _) hv),
          evalTerm_update_of_gt S ρ t₂ v x (lt_of_le_of_lt (le_max_right _ _) hv)]
  | bot =>
      intro _ _ _ _
      exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
      intro ρ v x hv
      simp only [ArithStruct.Sat]
      rw [ihφ ρ v x (lt_of_le_of_lt (le_max_left _ _) hv),
          ihψ ρ v x (lt_of_le_of_lt (le_max_right _ _) hv)]
  | and φ ψ ihφ ihψ =>
      intro ρ v x hv
      simp only [ArithStruct.Sat]
      rw [ihφ ρ v x (lt_of_le_of_lt (le_max_left _ _) hv),
          ihψ ρ v x (lt_of_le_of_lt (le_max_right _ _) hv)]
  | or φ ψ ihφ ihψ =>
      intro ρ v x hv
      simp only [ArithStruct.Sat]
      rw [ihφ ρ v x (lt_of_le_of_lt (le_max_left _ _) hv),
          ihψ ρ v x (lt_of_le_of_lt (le_max_right _ _) hv)]
  | all w φ ih =>
      intro ρ v x hv
      have hvw : v ≠ w := Nat.ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hv)
      have hφv : formulaMaxVar φ < v := lt_of_le_of_lt (le_max_right _ _) hv
      simp only [ArithStruct.Sat]
      constructor
      · intro h y
        have hy := h y
        rw [updateEnv_comm ρ hvw x y] at hy
        exact (ih (updateEnv ρ w y) v x hφv).mp hy
      · intro h y
        rw [updateEnv_comm ρ hvw x y]
        exact (ih (updateEnv ρ w y) v x hφv).mpr (h y)
  | ex w φ ih =>
      intro ρ v x hv
      have hvw : v ≠ w := Nat.ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hv)
      have hφv : formulaMaxVar φ < v := lt_of_le_of_lt (le_max_right _ _) hv
      simp only [ArithStruct.Sat]
      constructor
      · rintro ⟨y, hy⟩
        rw [updateEnv_comm ρ hvw x y] at hy
        exact ⟨y, (ih (updateEnv ρ w y) v x hφv).mp hy⟩
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        rw [updateEnv_comm ρ hvw x y]
        exact (ih (updateEnv ρ w y) v x hφv).mpr hy

private lemma evalTerm_update_of_avoids (S : ArithStruct) (ρ : ℕ → S.carrier)
    (t : ArithTerm) (v : ℕ) (x : S.carrier) (hv : termAvoids v t) :
    S.evalTerm (updateEnv ρ v x) t = S.evalTerm ρ t := by
  induction t with
  | var k =>
      simp only [ArithStruct.evalTerm]
      exact updateEnv_ne ρ hv x
  | zero => rfl
  | succ t ih =>
      simp only [ArithStruct.evalTerm]
      rw [ih hv]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁ hv.1, ih₂ hv.2]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁ hv.1, ih₂ hv.2]

private lemma evalTerm_std_update2 (ρ : ℕ → stdStruct.carrier)
    (t : ArithTerm) (v z : ℕ) (m u : stdStruct.carrier)
    (hzt : termAvoids z t) (hvt : termAvoids v t) :
    stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t = stdStruct.evalTerm ρ t :=
  (evalTerm_update_of_avoids stdStruct (updateEnv ρ v m) t z u hzt).trans
    (evalTerm_update_of_avoids stdStruct ρ t v m hvt)

private lemma ha_zero_add (M : HAModel) (x : M.carrier) : M.add M.zero x = x := by
  let φ : ArithFormula := .eq (.add .zero (.var 0)) (.var 0)
  have h := M.ind φ 0 (fun _ => M.zero)
    (by
      change M.add M.zero (updateEnv (fun _ => M.zero) 0 M.zero 0) =
        updateEnv (fun _ => M.zero) 0 M.zero 0
      rw [updateEnv_self]
      exact M.add_zero M.zero)
    (by
      intro y ih
      change M.add M.zero (updateEnv (fun _ => M.zero) 0 y 0) =
        updateEnv (fun _ => M.zero) 0 y 0 at ih
      rw [updateEnv_self] at ih
      change M.add M.zero (updateEnv (fun _ => M.zero) 0 (M.succ y) 0) =
        updateEnv (fun _ => M.zero) 0 (M.succ y) 0
      rw [updateEnv_self, M.add_succ, ih])
    x
  change M.add M.zero (updateEnv (fun _ => M.zero) 0 x 0) =
    updateEnv (fun _ => M.zero) 0 x 0 at h
  rw [updateEnv_self] at h
  exact h

private lemma ha_succ_add (M : HAModel) (x y : M.carrier) :
    M.add (M.succ x) y = M.succ (M.add x y) := by
  let φ : ArithFormula :=
    .eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0)))
  let ρ : ℕ → M.carrier := fun _ => x
  have h := M.ind φ 0 ρ
    (by
      change M.add (M.succ (updateEnv ρ 0 M.zero 1)) (updateEnv ρ 0 M.zero 0) =
        M.succ (M.add (updateEnv ρ 0 M.zero 1) (updateEnv ρ 0 M.zero 0))
      rw [updateEnv_self, updateEnv_ne ρ (by decide : (1 : ℕ) ≠ 0)]
      change M.add (M.succ x) M.zero = M.succ (M.add x M.zero)
      rw [M.add_zero, M.add_zero])
    (by
      intro z ih
      change M.add (M.succ (updateEnv ρ 0 z 1)) (updateEnv ρ 0 z 0) =
        M.succ (M.add (updateEnv ρ 0 z 1) (updateEnv ρ 0 z 0)) at ih
      rw [updateEnv_self, updateEnv_ne ρ (by decide : (1 : ℕ) ≠ 0)] at ih
      change M.add (M.succ (updateEnv ρ 0 (M.succ z) 1)) (updateEnv ρ 0 (M.succ z) 0) =
        M.succ (M.add (updateEnv ρ 0 (M.succ z) 1) (updateEnv ρ 0 (M.succ z) 0))
      rw [updateEnv_self, updateEnv_ne ρ (by decide : (1 : ℕ) ≠ 0)]
      change M.add (M.succ x) (M.succ z) = M.succ (M.add x (M.succ z))
      rw [M.add_succ, M.add_succ, ih])
    y
  change M.add (M.succ (updateEnv ρ 0 y 1)) (updateEnv ρ 0 y 0) =
    M.succ (M.add (updateEnv ρ 0 y 1) (updateEnv ρ 0 y 0)) at h
  rw [updateEnv_self, updateEnv_ne ρ (by decide : (1 : ℕ) ≠ 0)] at h
  exact h

private lemma ha_zero_or_succ (M : HAModel) (x : M.carrier) :
    x = M.zero ∨ ∃ y : M.carrier, x = M.succ y := by
  let φ : ArithFormula :=
    .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))
  have h := M.ind φ 0 (fun _ => M.zero)
    (by
      left
      change updateEnv (fun _ => M.zero) 0 M.zero 0 = M.zero
      exact updateEnv_self _ 0 M.zero)
    (by
      intro y _
      right
      refine ⟨y, ?_⟩
      change updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ y)) 1 y 0 =
        M.succ (updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ y)) 1 y 1)
      rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self])
    x
  rcases h with h0 | ⟨y, hy⟩
  · left
    change updateEnv (fun _ => M.zero) 0 x 0 = M.zero at h0
    rw [updateEnv_self] at h0
    exact h0
  · right
    refine ⟨y, ?_⟩
    change updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 0 =
      M.succ (updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 1) at hy
    rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self] at hy
    exact hy

private lemma ha_eq_dec (M : HAModel) (x y : M.carrier) : x = y ∨ x ≠ y := by
  let φ : ArithFormula :=
    .all 1 (.or (.eq (.var 0) (.var 1)) (.imp (.eq (.var 0) (.var 1)) .bot))
  have h := M.ind φ 0 (fun _ => M.zero)
    (by
      intro z
      change updateEnv (updateEnv (fun _ => M.zero) 0 M.zero) 1 z 0 =
          updateEnv (updateEnv (fun _ => M.zero) 0 M.zero) 1 z 1 ∨
        (updateEnv (updateEnv (fun _ => M.zero) 0 M.zero) 1 z 0 =
          updateEnv (updateEnv (fun _ => M.zero) 0 M.zero) 1 z 1 → False)
      rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self]
      rcases ha_zero_or_succ M z with rfl | ⟨w, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (fun h0 => M.succ_ne_zero w h0.symm))
    (by
      intro u ih z
      change updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ u)) 1 z 0 =
          updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ u)) 1 z 1 ∨
        (updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ u)) 1 z 0 =
          updateEnv (updateEnv (fun _ => M.zero) 0 (M.succ u)) 1 z 1 → False)
      rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self]
      rcases ha_zero_or_succ M z with rfl | ⟨w, rfl⟩
      · exact Or.inr (M.succ_ne_zero u)
      · have ihw := ih w
        change updateEnv (updateEnv (fun _ => M.zero) 0 u) 1 w 0 =
            updateEnv (updateEnv (fun _ => M.zero) 0 u) 1 w 1 ∨
          (updateEnv (updateEnv (fun _ => M.zero) 0 u) 1 w 0 =
            updateEnv (updateEnv (fun _ => M.zero) 0 u) 1 w 1 → False) at ihw
        rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self] at ihw
        rcases ihw with rfl | hne
        · exact Or.inl rfl
        · exact Or.inr (fun hs => hne (M.succ_inj u w hs)))
    x y
  change updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 0 =
      updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 1 ∨
    (updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 0 =
      updateEnv (updateEnv (fun _ => M.zero) 0 x) 1 y 1 → False) at h
  rw [updateEnv_self, updateEnv_ne _ (by decide : (0 : ℕ) ≠ 1), updateEnv_self] at h
  exact h

private lemma ha_zero_or_pos (M : HAModel) (x : M.carrier) :
    x = M.zero ∨ M.toArithStruct.lt M.zero x := by
  rcases ha_zero_or_succ M x with rfl | ⟨y, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨y, ha_zero_add M (M.succ y)⟩

private lemma ha_lt_not_zero (M : HAModel) (y : M.carrier) :
    ¬ M.toArithStruct.lt y M.zero := by
  rintro ⟨z, hz⟩
  rw [M.add_succ] at hz
  exact M.succ_ne_zero (M.add y z) hz

private lemma ha_lt_succ_iff (M : HAModel) (y x : M.carrier) :
    M.toArithStruct.lt y (M.succ x) ↔ M.toArithStruct.lt y x ∨ y = x := by
  constructor
  · rintro ⟨z, hz⟩
    rcases ha_zero_or_succ M z with rfl | ⟨z', rfl⟩
    · right
      rw [M.add_succ, M.add_zero] at hz
      exact M.succ_inj y x hz
    · left
      rw [M.add_succ] at hz
      exact ⟨z', M.succ_inj (M.add y (M.succ z')) x hz⟩
  · rintro (⟨z, hz⟩ | rfl)
    · exact ⟨M.succ z, by rw [M.add_succ, hz]⟩
    · exact ⟨M.zero, by rw [M.add_succ, M.add_zero]⟩

private lemma ha_lt_succ_of_lt (M : HAModel) (x y : M.carrier)
    (h : M.toArithStruct.lt x y) :
    y = M.succ x ∨ M.toArithStruct.lt (M.succ x) y := by
  rcases h with ⟨z, hz⟩
  rcases ha_zero_or_succ M z with rfl | ⟨z', rfl⟩
  · left
    rw [← hz, M.add_succ, M.add_zero]
  · right
    refine ⟨z', ?_⟩
    rw [ha_succ_add, ← M.add_succ, hz]

private lemma nonstd_gt_numeral (M : HAModel) (a : M.carrier)
    (hnonstd : ¬ M.toArithStruct.isStd a) :
    ∀ n : ℕ, M.toArithStruct.lt (M.toArithStruct.numeral n) a := by
  intro n
  induction n with
  | zero =>
      rcases ha_zero_or_pos M a with h0 | hpos
      · exact False.elim (hnonstd ⟨0, h0.symm⟩)
      · exact hpos
  | succ n ih =>
      rcases ha_lt_succ_of_lt M (M.toArithStruct.numeral n) a ih with heq | hlt
      · exact False.elim (hnonstd ⟨n + 1, heq.symm⟩)
      · exact hlt

private lemma dn_bounded_em (M : HAModel) (φ : ArithFormula) (v : ℕ)
    (ρ : ℕ → M.carrier) (x : M.carrier) :
    ¬¬ (∀ y : M.carrier, M.toArithStruct.lt y x →
      M.toArithStruct.Sat (updateEnv ρ v y) φ ∨
      ¬ M.toArithStruct.Sat (updateEnv ρ v y) φ) := by
  let xv : ℕ := max (formulaMaxVar φ) v + 1
  let zv : ℕ := xv + 1
  have hφ_lt_xv : formulaMaxVar φ < xv := Nat.lt_succ_of_le (le_max_left _ _)
  have hv_lt_xv : v < xv := Nat.lt_succ_of_le (le_max_right _ _)
  have hxv_lt_zv : xv < zv := Nat.lt_succ_self xv
  have hφ_lt_zv : formulaMaxVar φ < zv := Nat.lt_trans hφ_lt_xv hxv_lt_zv
  have hv_ne_xv : v ≠ xv := Nat.ne_of_lt hv_lt_xv
  have hv_ne_zv : v ≠ zv := Nat.ne_of_lt (Nat.lt_trans hv_lt_xv hxv_lt_zv)
  have hxv_ne_zv : xv ≠ zv := Nat.ne_of_lt hxv_lt_zv
  let ltF : ArithFormula :=
    .ex zv (.eq (.add (.var v) (.succ (.var zv))) (.var xv))
  let innerF : ArithFormula :=
    .all v (.imp ltF (.or φ (.imp φ .bot)))
  let indF : ArithFormula :=
    .imp (.imp innerF .bot) .bot
  have hsat_iff : ∀ (u : M.carrier),
      M.toArithStruct.Sat (updateEnv ρ xv u) indF ↔
        ¬¬ (∀ y : M.carrier, M.toArithStruct.lt y u →
          M.toArithStruct.Sat (updateEnv ρ v y) φ ∨
          ¬ M.toArithStruct.Sat (updateEnv ρ v y) φ) := by
    intro u
    have hinner :
        M.toArithStruct.Sat (updateEnv ρ xv u) innerF ↔
          ∀ y : M.carrier, M.toArithStruct.lt y u →
            M.toArithStruct.Sat (updateEnv ρ v y) φ ∨
            ¬ M.toArithStruct.Sat (updateEnv ρ v y) φ := by
      constructor
      · intro h y hy
        have h' := h y
        have hlt : M.toArithStruct.Sat (updateEnv (updateEnv ρ xv u) v y) ltF := by
          rcases hy with ⟨z, hz⟩
          refine ⟨z, ?_⟩
          change M.add (updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z v)
              (M.succ (updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z zv)) =
            updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z xv
          rw [updateEnv_self, updateEnv_ne _ hv_ne_zv, updateEnv_self,
              updateEnv_ne _ hxv_ne_zv, updateEnv_ne _ hv_ne_xv.symm, updateEnv_self]
          exact hz
        have hor := h' hlt
        have hφ_eq : M.toArithStruct.Sat (updateEnv (updateEnv ρ xv u) v y) φ ↔
            M.toArithStruct.Sat (updateEnv ρ v y) φ := by
          rw [updateEnv_comm ρ hv_ne_xv.symm u y]
          exact sat_update_of_gt M.toArithStruct φ (updateEnv ρ v y) xv u hφ_lt_xv
        rcases hor with hpos | hneg
        · exact Or.inl (hφ_eq.mp hpos)
        · exact Or.inr (fun hp => hneg (hφ_eq.mpr hp))
      · intro h y hlt
        have hy : M.toArithStruct.lt y u := by
          rcases hlt with ⟨z, hz⟩
          change M.add (updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z v)
              (M.succ (updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z zv)) =
            updateEnv (updateEnv (updateEnv ρ xv u) v y) zv z xv at hz
          rw [updateEnv_self, updateEnv_ne _ hv_ne_zv, updateEnv_self,
              updateEnv_ne _ hxv_ne_zv, updateEnv_ne _ hv_ne_xv.symm, updateEnv_self] at hz
          exact ⟨z, hz⟩
        have hφ_eq : M.toArithStruct.Sat (updateEnv (updateEnv ρ xv u) v y) φ ↔
            M.toArithStruct.Sat (updateEnv ρ v y) φ := by
          rw [updateEnv_comm ρ hv_ne_xv.symm u y]
          exact sat_update_of_gt M.toArithStruct φ (updateEnv ρ v y) xv u hφ_lt_xv
        rcases h y hy with hpos | hneg
        · exact Or.inl (hφ_eq.mpr hpos)
        · exact Or.inr (fun hp => hneg (hφ_eq.mp hp))
    have _ := hφ_lt_zv
    constructor
    · intro h hnot
      exact h (fun hi => hnot (hinner.mp hi))
    · intro h hnot
      exact h (fun hi => hnot (hinner.mpr hi))
  have hbase : M.toArithStruct.Sat (updateEnv ρ xv M.zero) indF := by
    rw [hsat_iff M.zero]
    intro hnot
    exact hnot (fun y hy => False.elim (ha_lt_not_zero M y hy))
  have hstep : ∀ u : M.carrier,
      M.toArithStruct.Sat (updateEnv ρ xv u) indF →
      M.toArithStruct.Sat (updateEnv ρ xv (M.succ u)) indF := by
    intro u ih
    rw [hsat_iff u] at ih
    rw [hsat_iff (M.succ u)]
    intro hnot
    apply ih
    intro hlt_u
    have hdn_u : ¬¬ (M.toArithStruct.Sat (updateEnv ρ v u) φ ∨
        ¬ M.toArithStruct.Sat (updateEnv ρ v u) φ) :=
      fun k => k (Or.inr fun hp => k (Or.inl hp))
    apply hdn_u
    intro hu
    apply hnot
    intro y hy
    rcases (ha_lt_succ_iff M y u).mp hy with hlt | rfl
    · exact hlt_u y hlt
    · exact hu
  exact (hsat_iff x).mp (M.ind indF xv ρ hbase hstep x)

private lemma insepA_insepB_disjoint : ∀ n : ℕ, ¬ (insepA n ∧ insepB n) := by
  intro n h
  have h01 : (Part.some 0 : Part ℕ) = Part.some 1 := h.1.symm.trans h.2
  have h01' : (0 : ℕ) = 1 := Part.some_inj.mp h01
  exact Nat.zero_ne_one h01'

private lemma insepA_insepB_inseparable :
    ¬ ∃ f : ℕ → Bool, Computable f ∧
      (∀ n : ℕ, insepA n → f n = true) ∧ (∀ n : ℕ, insepB n → f n = false) := by
  rintro ⟨f, hf, hA, hB⟩
  let g : ℕ → ℕ := fun n => bif f n then 1 else 0
  have hg : Computable g :=
    Computable.cond hf (Computable.const 1) (Computable.const 0)
  have hpart : Nat.Partrec (fun n : ℕ => (Part.some (g n) : Part ℕ)) := by
    simpa [Partrec, Computable] using hg.partrec
  rcases Nat.Partrec.Code.exists_code.mp hpart with ⟨c, hc⟩
  let e : ℕ := c.encodeCode
  have hof : Nat.Partrec.Code.ofNatCode e = c := by
    change Nat.Partrec.Code.ofNatCode c.encodeCode = c
    rw [← Nat.Partrec.Code.ofNatCode_eq, ← Nat.Partrec.Code.encodeCode_eq]
    exact Denumerable.ofNat_encode c
  have heval : (Nat.Partrec.Code.ofNatCode e).eval e = Part.some (g e) := by
    rw [hof, hc]
  cases hfe : f e with
  | false =>
      have hAe : insepA e := by
        unfold insepA
        rw [heval]
        simp [g, hfe]
      have htrue := hA e hAe
      rw [hfe] at htrue
      exact Bool.false_ne_true htrue
  | true =>
      have hBe : insepB e := by
        unfold insepB
        rw [heval]
        simp [g, hfe]
      have hfalse := hB e hBe
      rw [hfe] at hfalse
      exact Bool.false_ne_true hfalse.symm

private lemma numeral_inj (M : HAModel) : Function.Injective M.toArithStruct.numeral := by
  intro m n h
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ n' =>
          exact False.elim (M.succ_ne_zero (M.toArithStruct.numeral n') h.symm)
  | succ m' ih =>
      cases n with
      | zero =>
          exact False.elim (M.succ_ne_zero (M.toArithStruct.numeral m') h)
      | succ n' =>
          exact congrArg Nat.succ (ih (M.succ_inj _ _ h))

private lemma numeral_add (M : HAModel) (m n : ℕ) :
    M.toArithStruct.numeral (m + n) =
      M.add (M.toArithStruct.numeral m) (M.toArithStruct.numeral n) := by
  induction n with
  | zero =>
      change M.toArithStruct.numeral m = M.add (M.toArithStruct.numeral m) M.zero
      exact (M.add_zero _).symm
  | succ n ih =>
      change M.succ (M.toArithStruct.numeral (m + n)) =
        M.add (M.toArithStruct.numeral m) (M.succ (M.toArithStruct.numeral n))
      rw [M.add_succ, ih]

private lemma numeral_mul (M : HAModel) (m n : ℕ) :
    M.toArithStruct.numeral (m * n) =
      M.mul (M.toArithStruct.numeral m) (M.toArithStruct.numeral n) := by
  induction n with
  | zero =>
      change M.zero = M.mul (M.toArithStruct.numeral m) M.zero
      exact (M.mul_zero _).symm
  | succ n ih =>
      change M.toArithStruct.numeral (m * n + m) =
        M.mul (M.toArithStruct.numeral m) (M.succ (M.toArithStruct.numeral n))
      rw [M.mul_succ, numeral_add, ih]

private lemma evalTerm_numeral (M : HAModel) (ρ : ℕ → ℕ) (t : ArithTerm) :
    M.toArithStruct.evalTerm (fun k => M.toArithStruct.numeral (ρ k)) t =
      M.toArithStruct.numeral (stdStruct.evalTerm ρ t) := by
  induction t with
  | var k => rfl
  | zero => rfl
  | succ t ih =>
      simp only [ArithStruct.evalTerm]
      rw [ih]
      rfl
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁, ih₂]
      exact (numeral_add M (stdStruct.evalTerm ρ t₁) (stdStruct.evalTerm ρ t₂)).symm
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [ArithStruct.evalTerm]
      rw [ih₁, ih₂]
      exact (numeral_mul M (stdStruct.evalTerm ρ t₁) (stdStruct.evalTerm ρ t₂)).symm

private lemma lt_numeral_iff (M : HAModel) (y : M.carrier) (k : ℕ) :
    M.toArithStruct.lt y (M.toArithStruct.numeral k) ↔
      ∃ m : ℕ, m < k ∧ y = M.toArithStruct.numeral m := by
  induction k with
  | zero =>
      constructor
      · intro h
        exact False.elim (ha_lt_not_zero M y h)
      · rintro ⟨m, hm, _⟩
        exact False.elim (Nat.not_lt_zero m hm)
  | succ k ih =>
      change M.toArithStruct.lt y (M.succ (M.toArithStruct.numeral k)) ↔ _
      rw [ha_lt_succ_iff, ih]
      constructor
      · rintro (⟨m, hm, rfl⟩ | rfl)
        · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · exact Or.inl ⟨m, hlt, rfl⟩
        · exact Or.inr rfl

private lemma std_lt_iff (m k : ℕ) :
    (∃ z : ℕ, m + (z + 1) = k) ↔ m < k := by
  constructor
  · rintro ⟨z, rfl⟩
    exact Nat.lt_add_of_pos_right (Nat.succ_pos z)
  · intro h
    refine ⟨k - m - 1, ?_⟩
    omega

private lemma delta0_iff (M : HAModel) {φ : ArithFormula} (h : IsDelta0 φ) :
    ∀ (ρ : ℕ → ℕ),
      stdStruct.Sat ρ φ ↔
        M.toArithStruct.Sat (fun k => M.toArithStruct.numeral (ρ k)) φ := by
  induction h with
  | eq t₁ t₂ =>
      intro ρ
      simp only [ArithStruct.Sat, evalTerm_numeral]
      exact ⟨fun heq => congrArg M.toArithStruct.numeral heq, fun heq => numeral_inj M heq⟩
  | bot =>
      intro _
      exact Iff.rfl
  | imp _ _ ihφ ihψ =>
      intro ρ
      simp only [ArithStruct.Sat]
      rw [ihφ ρ, ihψ ρ]
  | and _ _ ihφ ihψ =>
      intro ρ
      simp only [ArithStruct.Sat]
      rw [ihφ ρ, ihψ ρ]
  | or _ _ ihφ ihψ =>
      intro ρ
      simp only [ArithStruct.Sat]
      rw [ihφ ρ, ihψ ρ]
  | @ball v z t ψ hvz hzt hvt _ ih =>
      intro ρ
      simp only [ArithStruct.Sat]
      constructor
      · intro h y hy
        rcases hy with ⟨w, hw⟩
        change M.add (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w v)
            (M.succ (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w z)) =
          M.toArithStruct.evalTerm
            (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w) t at hw
        rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self,
            evalTerm_update_of_avoids M.toArithStruct _ t z w hzt,
            evalTerm_update_of_avoids M.toArithStruct _ t v y hvt,
            evalTerm_numeral] at hw
        have hlt : M.toArithStruct.lt y (M.toArithStruct.numeral (stdStruct.evalTerm ρ t)) :=
          ⟨w, hw⟩
        rcases (lt_numeral_iff M y (stdStruct.evalTerm ρ t)).mp hlt with ⟨m, hm, rfl⟩
        have hstd_lt : ∃ u : ℕ,
            stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) (.add (.var v) (.succ (.var z))) =
              stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t := by
          rcases (std_lt_iff m (stdStruct.evalTerm ρ t)).mpr hm with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          change updateEnv (updateEnv ρ v m) z u v + (updateEnv (updateEnv ρ v m) z u z + 1) =
            stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t
          rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self]
          exact hu.trans (evalTerm_std_update2 ρ t v z m u hzt hvt).symm
        rw [updateEnv_comp_numeral]
        exact (ih (updateEnv ρ v m)).mp (h m hstd_lt)
      · intro h (m : ℕ) hm
        rcases hm with ⟨(u : ℕ), hu⟩
        change updateEnv (updateEnv ρ v m) z u v + (updateEnv (updateEnv ρ v m) z u z + 1) =
          stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t at hu
        rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self] at hu
        have hu : m + (u + 1) = stdStruct.evalTerm ρ t :=
          hu.trans (evalTerm_std_update2 ρ t v z m u hzt hvt)
        have hM_lt : ∃ w : M.carrier,
            M.toArithStruct.evalTerm
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z w)
              (.add (.var v) (.succ (.var z))) =
            M.toArithStruct.evalTerm
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z w) t := by
          refine ⟨M.toArithStruct.numeral u, ?_⟩
          change M.add
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u) v)
              (M.succ (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u) z)) =
            M.toArithStruct.evalTerm
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u)) t
          rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self,
              evalTerm_update_of_avoids M.toArithStruct _ t z _ hzt,
              evalTerm_update_of_avoids M.toArithStruct _ t v _ hvt,
              evalTerm_numeral]
          change M.add (M.toArithStruct.numeral m) (M.toArithStruct.numeral (u + 1)) =
            M.toArithStruct.numeral (stdStruct.evalTerm ρ t)
          rw [← numeral_add M, hu]
        have hM := h (M.toArithStruct.numeral m) hM_lt
        rw [updateEnv_comp_numeral] at hM
        exact (ih (updateEnv ρ v m)).mpr hM
  | @bex v z t ψ hvz hzt hvt _ ih =>
      intro ρ
      simp only [ArithStruct.Sat]
      constructor
      · rintro ⟨(m : ℕ), ⟨(u : ℕ), hu⟩, hψ⟩
        change updateEnv (updateEnv ρ v m) z u v + (updateEnv (updateEnv ρ v m) z u z + 1) =
          stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t at hu
        rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self] at hu
        have hu : m + (u + 1) = stdStruct.evalTerm ρ t :=
          hu.trans (evalTerm_std_update2 ρ t v z m u hzt hvt)
        refine ⟨M.toArithStruct.numeral m, ⟨M.toArithStruct.numeral u, ?_⟩, ?_⟩
        · change M.add
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u) v)
              (M.succ (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u) z)) =
            M.toArithStruct.evalTerm
              (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v
                (M.toArithStruct.numeral m)) z (M.toArithStruct.numeral u)) t
          rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self,
              evalTerm_update_of_avoids M.toArithStruct _ t z _ hzt,
              evalTerm_update_of_avoids M.toArithStruct _ t v _ hvt,
              evalTerm_numeral]
          change M.add (M.toArithStruct.numeral m) (M.toArithStruct.numeral (u + 1)) =
            M.toArithStruct.numeral (stdStruct.evalTerm ρ t)
          rw [← numeral_add M, hu]
        · rw [updateEnv_comp_numeral]
          exact (ih (updateEnv ρ v m)).mp hψ
      · rintro ⟨y, ⟨w, hw⟩, hψ⟩
        change M.add (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w v)
            (M.succ (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w z)) =
          M.toArithStruct.evalTerm
            (updateEnv (updateEnv (fun k => M.toArithStruct.numeral (ρ k)) v y) z w) t at hw
        rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self,
            evalTerm_update_of_avoids M.toArithStruct _ t z w hzt,
            evalTerm_update_of_avoids M.toArithStruct _ t v y hvt,
            evalTerm_numeral] at hw
        rcases (lt_numeral_iff M y (stdStruct.evalTerm ρ t)).mp ⟨w, hw⟩ with ⟨m, hm, rfl⟩
        rcases (std_lt_iff m (stdStruct.evalTerm ρ t)).mpr hm with ⟨u, hu⟩
        refine ⟨m, ⟨u, ?_⟩, ?_⟩
        · change updateEnv (updateEnv ρ v m) z u v + (updateEnv (updateEnv ρ v m) z u z + 1) =
            stdStruct.evalTerm (updateEnv (updateEnv ρ v m) z u) t
          rw [updateEnv_self, updateEnv_ne _ hvz, updateEnv_self]
          exact hu.trans (evalTerm_std_update2 ρ t v z m u hzt hvt).symm
        · rw [updateEnv_comp_numeral] at hψ
          exact (ih (updateEnv ρ v m)).mpr hψ

private lemma sigma1_upward (M : HAModel) {φ : ArithFormula} (h : IsSigma1 φ) :
    ∀ (ρ : ℕ → ℕ),
      stdStruct.Sat ρ φ →
        M.toArithStruct.Sat (fun k => M.toArithStruct.numeral (ρ k)) φ := by
  induction h with
  | delta0 hd =>
      intro ρ hsat
      exact (delta0_iff M hd ρ).mp hsat
  | and _ _ ihφ ihψ =>
      intro ρ hsat
      exact ⟨ihφ ρ hsat.1, ihψ ρ hsat.2⟩
  | or _ _ ihφ ihψ =>
      intro ρ hsat
      rcases hsat with h1 | h2
      · exact Or.inl (ihφ ρ h1)
      · exact Or.inr (ihψ ρ h2)
  | ex v _ ih =>
      intro ρ hsat
      rcases hsat with ⟨(m : ℕ), hm⟩
      refine ⟨M.toArithStruct.numeral m, ?_⟩
      rw [updateEnv_comp_numeral]
      exact ih (updateEnv ρ v m) hm

private lemma mccarty_not_not_std (hCT : ChurchThesis0) (M : HAModel)
    (α β : ArithFormula) (hα : IsSigma1 α) (hβ : IsSigma1 β)
    (hrepA : ∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) α ↔ insepA n)
    (hrepB : ∀ n : ℕ, stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) β ↔ insepB n)
    (hdisj : ∀ x : M.carrier,
      ¬ (M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) α ∧
         M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 x) β))
    (a : M.carrier) : ¬¬ M.toArithStruct.isStd a := by
  intro hnonstd
  apply dn_bounded_em M α 0 (fun _ => M.zero) a
  intro hdec
  let R : ℕ → Bool → Prop := fun n b =>
    (b = true ∧ M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n)) α) ∨
    (b = false ∧ ¬ M.toArithStruct.Sat (updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n)) α)
  have htot : ∀ n : ℕ, ∃ b : Bool, R n b := by
    intro n
    rcases hdec (M.toArithStruct.numeral n) (nonstd_gt_numeral M a hnonstd n) with hpos | hneg
    · exact ⟨true, Or.inl ⟨rfl, hpos⟩⟩
    · exact ⟨false, Or.inr ⟨rfl, hneg⟩⟩
  rcases hCT R htot with ⟨f, hf_comp, hf_R⟩
  apply insepA_insepB_inseparable
  refine ⟨f, hf_comp, ?_, ?_⟩
  · intro n hA
    have hsat_std : stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) α :=
      (hrepA n).mpr hA
    have hsat_M : M.toArithStruct.Sat
        (updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n)) α := by
      have hup := sigma1_upward M hα (updateEnv (fun _ => stdStruct.zero) 0 n) hsat_std
      have henv : (fun k => M.toArithStruct.numeral (updateEnv (fun _ => stdStruct.zero) 0 n k)) =
          updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n) := by
        funext k
        unfold updateEnv
        by_cases hk : k = 0 <;> simp [hk, stdStruct, ArithStruct.numeral]
      rw [henv] at hup
      exact hup
    rcases hf_R n with ⟨htrue, _⟩ | ⟨_, hneg⟩
    · exact htrue
    · exact False.elim (hneg hsat_M)
  · intro n hB
    have hsat_std : stdStruct.Sat (updateEnv (fun _ => stdStruct.zero) 0 n) β :=
      (hrepB n).mpr hB
    have hsat_M_β : M.toArithStruct.Sat
        (updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n)) β := by
      have hup := sigma1_upward M hβ (updateEnv (fun _ => stdStruct.zero) 0 n) hsat_std
      have henv : (fun k => M.toArithStruct.numeral (updateEnv (fun _ => stdStruct.zero) 0 n k)) =
          updateEnv (fun _ => M.zero) 0 (M.toArithStruct.numeral n) := by
        funext k
        unfold updateEnv
        by_cases hk : k = 0 <;> simp [hk, stdStruct, ArithStruct.numeral]
      rw [henv] at hup
      exact hup
    rcases hf_R n with ⟨_, hsat_M_α⟩ | ⟨hfalse, _⟩
    · exact False.elim (hdisj (M.toArithStruct.numeral n) ⟨hsat_M_α, hsat_M_β⟩)
    · exact hfalse

theorem OMA.solution : type_of% @OMA.S_mo_389132.main := by
  refine ⟨nonstd_gt_numeral, dn_bounded_em, ⟨insepA_insepB_disjoint, insepA_insepB_inseparable⟩,
    fun M φ ρ hφ => sigma1_upward M hφ ρ,
    fun hCT M α β hα hβ hrepA hrepB hdisj =>
      mccarty_not_not_std hCT M α β hα hβ hrepA hrepB hdisj, ?_⟩
  intro hCT hMP M α β hα hβ hrepA hrepB hdisj
  have hsurj : Function.Surjective M.toArithStruct.numeral := by
    intro a
    exact hMP (fun n => M.toArithStruct.numeral n = a)
      (fun n => ha_eq_dec M (M.toArithStruct.numeral n) a)
      (mccarty_not_not_std hCT M α β hα hβ hrepA hrepB hdisj a)
  exact ⟨⟨numeral_inj M, hsurj⟩, rfl, fun _ => rfl, numeral_add M, numeral_mul M⟩

