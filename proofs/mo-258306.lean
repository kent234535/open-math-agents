import OMAStatements.S_mo_258306

open OMA.S_mo_258306

namespace OMA.P_mo_258306

/-! ## Section 1: Basic Satisfaction & Quantifier Wrappers -/

private theorem sat_env_congr {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    {n : Nat} → {env1 env2 : Fin n → A} → (∀ i, env1 i = env2 i) →
    (φ : Formula sig n) → (Sat M env1 φ ↔ Sat M env2 φ)
  | _, _, _, h, Formula.eq i j => by simp [Sat, h i, h j]
  | _, env1, env2, h, Formula.rel r args => by
      have heq : (fun k => env1 (args k)) = (fun k => env2 (args k)) := funext (fun k => h (args k))
      simp only [Sat]
      rw [heq]
  | _, _, _, _, Formula.bot => Iff.rfl
  | _, _, _, h, Formula.neg φ => not_congr (sat_env_congr M h φ)
  | _, _, _, h, Formula.and φ ψ => and_congr (sat_env_congr M h φ) (sat_env_congr M h ψ)
  | _, _, _, h, Formula.or φ ψ => or_congr (sat_env_congr M h φ) (sat_env_congr M h ψ)
  | _, _, _, h, Formula.imp φ ψ => imp_congr (sat_env_congr M h φ) (sat_env_congr M h ψ)
  | _, env1, env2, h, Formula.all φ =>
      forall_congr' (fun a => sat_env_congr M (env1 := extEnv env1 a) (env2 := extEnv env2 a) (fun
        | ⟨0, _⟩ => rfl
        | ⟨k + 1, hk⟩ => h ⟨k, Nat.lt_of_succ_lt_succ hk⟩) φ)
  | _, env1, env2, h, Formula.ex φ =>
      exists_congr (fun a => sat_env_congr M (env1 := extEnv env1 a) (env2 := extEnv env2 a) (fun
        | ⟨0, _⟩ => rfl
        | ⟨k + 1, hk⟩ => h ⟨k, Nat.lt_of_succ_lt_succ hk⟩) φ)

private theorem sat_wrapEx_aux {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    {k : Nat} → (φ : Formula sig k) →
    (Models M (wrapEx φ) ↔ ∃ env : Fin k → A, Sat M env φ)
  | 0, φ =>
      ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨env, h⟩ =>
        (sat_env_congr M (fun i => Fin.elim0 i) φ).mpr h⟩
  | k + 1, φ => by
      simp only [wrapEx]
      rw [sat_wrapEx_aux M (Formula.ex φ)]
      constructor
      · rintro ⟨env, a, ha⟩
        exact ⟨extEnv env a, ha⟩
      · rintro ⟨env, h⟩
        refine ⟨fun i => env i.succ, env ⟨0, Nat.zero_lt_succ k⟩, ?_⟩
        exact (sat_env_congr M (fun
          | ⟨0, _⟩ => rfl
          | ⟨j + 1, _⟩ => rfl) φ).mpr h

private theorem sat_wrapAll_aux {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    {k : Nat} → (φ : Formula sig k) →
    (Models M (wrapAll φ) ↔ ∀ env : Fin k → A, Sat M env φ)
  | 0, φ =>
      ⟨fun h env => (sat_env_congr M (fun i => Fin.elim0 i) φ).mp h,
       fun h => h Fin.elim0⟩
  | k + 1, φ => by
      simp only [wrapAll]
      rw [sat_wrapAll_aux M (Formula.all φ)]
      constructor
      · intro h env
        have h1 := h (fun i => env i.succ) (env ⟨0, Nat.zero_lt_succ k⟩)
        exact (sat_env_congr M (fun
          | ⟨0, _⟩ => rfl
          | ⟨j + 1, _⟩ => rfl) φ).mp h1
      · intro h env a
        exact h (extEnv env a)

private theorem sat_distinctFrom {sig : RelSig} {A : Type} (M : RelStruct sig A)
    {n : Nat} (env : Fin n → A) (i : Fin n) :
    (m : Nat) → (hm : m ≤ n) →
    (Sat M env (distinctFrom sig i m hm) ↔ ∀ j : Fin n, j.val < m → env i ≠ env j)
  | 0, _ => by
      simp only [distinctFrom, Sat]
      exact ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [distinctFrom, Sat]
      rw [sat_distinctFrom M env i m (Nat.le_of_lt hm)]
      constructor
      · rintro ⟨hne, hrest⟩ j hj
        by_cases hjm : j.val = m
        · have hjEq : j = ⟨m, hm⟩ := Fin.ext hjm
          rw [hjEq]
          exact hne
        · exact hrest j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m), fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m))⟩

private theorem sat_distinctAll {sig : RelSig} {A : Type} (M : RelStruct sig A)
    {n : Nat} (env : Fin n → A) :
    (m : Nat) → (hm : m ≤ n) →
    (Sat M env (distinctAll sig m hm) ↔
      ∀ i j : Fin n, i.val < m → j.val < m → i ≠ j → env i ≠ env j)
  | 0, _ => by
      simp only [distinctAll, Sat]
      exact ⟨fun _ i _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [distinctAll, Sat]
      rw [sat_distinctFrom M env ⟨m, hm⟩ m (Nat.le_of_lt hm)]
      rw [sat_distinctAll M env m (Nat.le_of_lt hm)]
      constructor
      · rintro ⟨hnew, hold⟩ i j hi hj hij
        by_cases him : i.val = m
        · by_cases hjm : j.val = m
          · exact absurd (Fin.ext (him.trans hjm.symm)) hij
          · have hiEq : i = ⟨m, hm⟩ := Fin.ext him
            rw [hiEq]
            exact hnew j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm)
        · by_cases hjm : j.val = m
          · have hjEq : j = ⟨m, hm⟩ := Fin.ext hjm
            rw [hjEq]
            exact Ne.symm (hnew i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him))
          · exact hold i j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm) hij
      · intro h
        refine ⟨fun j hj => h ⟨m, hm⟩ j (Nat.lt_succ_self m) (Nat.lt_trans hj (Nat.lt_succ_self m))
                  (fun heq => Nat.ne_of_lt hj (congrArg Fin.val heq).symm),
                fun i j hi hj hij => h i j (Nat.lt_trans hi (Nat.lt_succ_self m))
                  (Nat.lt_trans hj (Nat.lt_succ_self m)) hij⟩

private theorem models_infAxiom_iff {sig : RelSig} {A : Type} (M : RelStruct sig A) (n : Nat) :
    Models M (infAxiom sig n) ↔ ∃ f : Fin n → A, ∀ i j : Fin n, i ≠ j → f i ≠ f j := by
  simp only [infAxiom]
  rw [sat_wrapEx_aux]
  constructor
  · rintro ⟨env, h⟩
    have h' := (sat_distinctAll M env n (Nat.le_refl n)).mp h
    exact ⟨env, fun i j hij => h' i j i.isLt j.isLt hij⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (sat_distinctAll M f n (Nat.le_refl n)).mpr (fun i j _ _ hij => hf i j hij)⟩

private theorem models_infAxiom_nat {sig : RelSig} (M : RelStruct sig Nat) (n : Nat) :
    Models M (infAxiom sig n) :=
  (models_infAxiom_iff M n).mpr ⟨fun i => i.val, fun _ _ hij heq => hij (Fin.ext heq)⟩

private theorem models_infAxiom_sumNat {sig : RelSig} {A : Type}
    (M : RelStruct sig (Sum A Nat)) (n : Nat) :
    Models M (infAxiom sig n) :=
  (models_infAxiom_iff M n).mpr
    ⟨fun i => Sum.inr i.val, fun _ _ hij heq => hij (Fin.ext (Sum.inr.inj heq))⟩

/-! ## Section 2: Pillar 1 — Unsatisfiability Reduction `tcReduction` -/

private theorem models_conjOverRels {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A)
    (f : Fin sig.length → Sentence (1 :: sig)) :
    (m : Nat) → (hm : m ≤ sig.length) →
    (Models M (conjOverRels f m hm) ↔ ∀ r : Fin sig.length, r.val < m → Models M (f r))
  | 0, _ => by
      simp only [conjOverRels, Models, Sat]
      exact ⟨fun _ r hr => absurd hr (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [conjOverRels, Models, Sat]
      have ih := models_conjOverRels M f m (Nat.le_of_lt hm)
      simp only [Models] at ih
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩ r hr
        by_cases hrm : r.val = m
        · have hrEq : r = ⟨m, hm⟩ := Fin.ext hrm
          rw [hrEq]
          exact h1
        · exact h2 r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self m))⟩

private theorem models_emptyAll_iff {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) :
    Models M (emptyAll sig) ↔
      (∀ (r : Fin (1 :: sig).length) (v : Fin ((1 :: sig).get r) → A), ¬ M.interp r v) := by
  simp only [emptyAll, Models, Sat]
  have hc := models_conjOverRels M (emptyRel sig) sig.length (Nat.le_refl sig.length)
  simp only [Models] at hc
  rw [hc]
  constructor
  · rintro ⟨hu, hrels⟩ r v
    cases r with
    | mk idx hidx =>
      cases idx with
      | zero =>
          have h0 := hu (v ⟨0, Nat.zero_lt_one⟩)
          simp only [uAtom, Sat, extEnv] at h0
          have hv : (fun (_ : Fin ((1 :: sig).get ⟨0, hidx⟩)) => v ⟨0, Nat.zero_lt_one⟩) = v :=
            funext (fun ⟨k, hk⟩ => by
              cases k with
              | zero => rfl
              | succ m => exact absurd hk (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m))))
          rw [← hv]
          exact h0
      | succ idx' =>
          have hidx' : idx' < sig.length := Nat.lt_of_succ_lt_succ hidx
          have hr := hrels ⟨idx', hidx'⟩ hidx'
          have hr' := (sat_wrapAll_aux M _).mp hr v
          simp only [Sat] at hr'
          exact hr'
  · intro h
    refine ⟨fun a => ?_, fun r _ => ?_⟩
    · simp only [uAtom, Sat, extEnv]
      exact h ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a)
    · exact (sat_wrapAll_aux M _).mpr (fun env => h r.succ env)

private theorem sat_uAllConj {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A)
    {n : Nat} (env : Fin n → A) :
    (m : Nat) → (hm : m ≤ n) →
    (Sat M env (uAllConj sig m hm) ↔
      ∀ k : Fin n, k.val < m → M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => env k))
  | 0, _ => by
      simp only [uAllConj, Sat]
      exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [uAllConj, Sat]
      rw [sat_uAllConj M env m (Nat.le_of_lt hm)]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        by_cases hkm : k.val = m
        · have hkEq : k = ⟨m, hm⟩ := Fin.ext hkm
          rw [hkEq]
          exact h1
        · exact h2 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self m))⟩

private theorem sat_relativizeU_sub {sig : RelSig} {A : Type} (M : RelStruct (1 :: sig) A) :
    let U := { a : A // M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => a) }
    let MU : RelStruct sig U := { interp := fun r v => M.interp r.succ (fun k => (v k).val) }
    {n : Nat} → (env : Fin n → U) → (φ : Formula sig n) →
    (Sat MU env φ ↔ Sat M (fun i => (env i).val) (relativizeU φ))
  | _, _, Formula.eq i j =>
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | _, _, Formula.rel _ _ => Iff.rfl
  | _, _, Formula.bot => Iff.rfl
  | _, env, Formula.neg φ => not_congr (sat_relativizeU_sub M env φ)
  | _, env, Formula.and φ ψ =>
      and_congr (sat_relativizeU_sub M env φ) (sat_relativizeU_sub M env ψ)
  | _, env, Formula.or φ ψ =>
      or_congr (sat_relativizeU_sub M env φ) (sat_relativizeU_sub M env ψ)
  | _, env, Formula.imp φ ψ =>
      imp_congr (sat_relativizeU_sub M env φ) (sat_relativizeU_sub M env ψ)
  | _, env, Formula.all φ => by
      simp only [relativizeU, Sat, uAtom]
      constructor
      · intro h a ha
        have hsub := (sat_relativizeU_sub M (extEnv env ⟨a, ha⟩) φ).mp (h ⟨a, ha⟩)
        exact (sat_env_congr M (fun
          | ⟨0, _⟩ => rfl
          | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mp hsub
      · intro h ⟨a, ha⟩
        have hm := h a ha
        have hm' := (sat_env_congr M
          (env1 := fun i => (extEnv env ⟨a, ha⟩ i).val)
          (env2 := extEnv (fun i => (env i).val) a)
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mpr hm
        exact (sat_relativizeU_sub M (extEnv env ⟨a, ha⟩) φ).mpr hm'
  | _, env, Formula.ex φ => by
      simp only [relativizeU, Sat, uAtom]
      constructor
      · rintro ⟨⟨a, ha⟩, h⟩
        refine ⟨a, ha, ?_⟩
        have hsub := (sat_relativizeU_sub M (extEnv env ⟨a, ha⟩) φ).mp h
        exact (sat_env_congr M
          (env1 := fun i => (extEnv env ⟨a, ha⟩ i).val)
          (env2 := extEnv (fun i => (env i).val) a)
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mp hsub
      · rintro ⟨a, ha, h⟩
        refine ⟨⟨a, ha⟩, ?_⟩
        have hm' := (sat_env_congr M
          (env1 := fun i => (extEnv env ⟨a, ha⟩ i).val)
          (env2 := extEnv (fun i => (env i).val) a)
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mpr h
        exact (sat_relativizeU_sub M (extEnv env ⟨a, ha⟩) φ).mpr hm'

private theorem sat_relativizeU_sum {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    let M2 : RelStruct (1 :: sig) (Sum A Nat) :=
      { interp := fun r v =>
          match r with
          | ⟨0, _⟩ => match v ⟨0, Nat.zero_lt_one⟩ with
              | Sum.inl _ => True
              | Sum.inr _ => False
          | ⟨idx + 1, hidx⟩ =>
              let r' : Fin sig.length := ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩
              ∃ w : Fin (sig.get r') → A, (∀ k, v k = Sum.inl (w k)) ∧ M.interp r' w }
    {n : Nat} → (env : Fin n → A) → (φ : Formula sig n) →
    (Sat M env φ ↔ Sat M2 (fun i => Sum.inl (env i)) (relativizeU φ))
  | _, _, Formula.eq _ _ =>
      ⟨fun h => congrArg Sum.inl h, fun h => Sum.inl.inj h⟩
  | _, env, Formula.rel r args => by
      simp only [relativizeU, Sat]
      constructor
      · intro h
        exact ⟨fun k => env (args k), fun _ => rfl, h⟩
      · rintro ⟨w, hw, hm⟩
        have heq : w = fun k => env (args k) := funext (fun k => (Sum.inl.inj (hw k)).symm)
        rw [← heq]
        exact hm
  | _, _, Formula.bot => Iff.rfl
  | _, env, Formula.neg φ => not_congr (sat_relativizeU_sum M env φ)
  | _, env, Formula.and φ ψ =>
      and_congr (sat_relativizeU_sum M env φ) (sat_relativizeU_sum M env ψ)
  | _, env, Formula.or φ ψ =>
      or_congr (sat_relativizeU_sum M env φ) (sat_relativizeU_sum M env ψ)
  | _, env, Formula.imp φ ψ =>
      imp_congr (sat_relativizeU_sum M env φ) (sat_relativizeU_sum M env ψ)
  | _, env, Formula.all φ => by
      simp only [relativizeU, Sat, uAtom]
      constructor
      · intro h x hx
        cases x with
        | inl a =>
            have h1 := (sat_relativizeU_sum M (extEnv env a) φ).mp (h a)
            exact (sat_env_congr _ (fun
              | ⟨0, _⟩ => rfl
              | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mp h1
        | inr _ => exact False.elim hx
      · intro h a
        have h1 := h (Sum.inl a) trivial
        have h2 := (sat_env_congr _
          (env1 := fun i => Sum.inl (extEnv env a i))
          (env2 := extEnv (fun i => Sum.inl (env i)) (Sum.inl a))
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mpr h1
        exact (sat_relativizeU_sum M (extEnv env a) φ).mpr h2
  | _, env, Formula.ex φ => by
      simp only [relativizeU, Sat, uAtom]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨Sum.inl a, trivial, ?_⟩
        have h1 := (sat_relativizeU_sum M (extEnv env a) φ).mp ha
        exact (sat_env_congr _
          (env1 := fun i => Sum.inl (extEnv env a i))
          (env2 := extEnv (fun i => Sum.inl (env i)) (Sum.inl a))
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mp h1
      · rintro ⟨x, hx, h⟩
        cases x with
        | inl a =>
            have h2 := (sat_env_congr _
              (env1 := fun i => Sum.inl (extEnv env a i))
              (env2 := extEnv (fun i => Sum.inl (env i)) (Sum.inl a))
              (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) (relativizeU φ)).mpr h
            exact ⟨a, (sat_relativizeU_sum M (extEnv env a) φ).mpr h2⟩
        | inr _ => exact False.elim hx

private theorem theorem1_tcReduction (sig : RelSig) (φ : Sentence sig) :
    (∀ (A : Type), Nonempty A → ∀ (M : RelStruct sig A), ¬ Models M φ) ↔
      IsTotallyCategoricalQF (tcReduction sig φ) := by
  constructor
  · intro hunsat
    refine ⟨?_, ?_⟩
    · let M0 : RelStruct (1 :: sig) Nat := { interp := fun _ _ => False }
      refine ⟨Nat, M0, ?_, fun n => models_infAxiom_nat M0 n⟩
      exact Or.inl ((models_emptyAll_iff M0).mpr (fun _ _ h => h))
    · intro A B M N ⟨hM, _⟩ ⟨hN, _⟩ ⟨bij⟩
      have hM_empty : Models M (emptyAll sig) := by
        cases hM with
        | inl he => exact he
        | inr hne =>
            rcases hne with ⟨⟨a, ha⟩, _, hrel⟩
            let U := { x : A // M.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => x) }
            let MU : RelStruct sig U := { interp := fun r v => M.interp r.succ (fun k => (v k).val) }
            have hmod : Models MU φ := by
              have hsub := (sat_relativizeU_sub M Fin.elim0 φ).mpr
              exact hsub ((sat_env_congr M (fun i => Fin.elim0 i) (relativizeU φ)).mp hrel)
            exact False.elim (hunsat U ⟨⟨a, ha⟩⟩ MU hmod)
      have hN_empty : Models N (emptyAll sig) := by
        cases hN with
        | inl he => exact he
        | inr hne =>
            rcases hne with ⟨⟨b, hb⟩, _, hrel⟩
            let U := { x : B // N.interp ⟨0, Nat.zero_lt_succ sig.length⟩ (fun _ => x) }
            let NU : RelStruct sig U := { interp := fun r v => N.interp r.succ (fun k => (v k).val) }
            have hmod : Models NU φ := by
              have hsub := (sat_relativizeU_sub N Fin.elim0 φ).mpr
              exact hsub ((sat_env_congr N (fun i => Fin.elim0 i) (relativizeU φ)).mp hrel)
            exact False.elim (hunsat U ⟨⟨b, hb⟩⟩ NU hmod)
      have hMe := (models_emptyAll_iff M).mp hM_empty
      have hNe := (models_emptyAll_iff N).mp hN_empty
      exact ⟨{ toBijection := bij,
               map_rel := fun r v => ⟨fun h => False.elim (hMe r v h),
                                      fun h => False.elim (hNe r _ h)⟩ }⟩
  · rintro ⟨_, hcat⟩ A ⟨a0⟩ M hM
    let M1 : RelStruct (1 :: sig) (Sum A Nat) := { interp := fun _ _ => False }
    let M2 : RelStruct (1 :: sig) (Sum A Nat) :=
      { interp := fun r v =>
          match r with
          | ⟨0, _⟩ => match v ⟨0, Nat.zero_lt_one⟩ with
              | Sum.inl _ => True
              | Sum.inr _ => False
          | ⟨idx + 1, hidx⟩ =>
              let r' : Fin sig.length := ⟨idx, Nat.lt_of_succ_lt_succ hidx⟩
              ∃ w : Fin (sig.get r') → A, (∀ k, v k = Sum.inl (w k)) ∧ M.interp r' w }
    have hM1 : SatisfiesQF M1 (tcReduction sig φ) :=
      ⟨Or.inl ((models_emptyAll_iff M1).mpr (fun _ _ h => h)),
       fun n => models_infAxiom_sumNat M1 n⟩
    have hM2_onU : Models M2 (onUOnly sig) := by
      refine (models_conjOverRels M2 _ sig.length (Nat.le_refl sig.length)).mpr (fun r _ => ?_)
      refine (sat_wrapAll_aux M2 _).mpr (fun env hrel => ?_)
      refine (sat_uAllConj M2 env (sig.get r) (Nat.le_refl _)).mpr (fun k _ => ?_)
      rcases hrel with ⟨w, hw, _⟩
      have hk := hw k
      simp only [M2, hk]
    have hM2_rel : Models M2 (relativizeU φ) := by
      have h1 := (sat_relativizeU_sum M Fin.elim0 φ).mp hM
      exact (sat_env_congr M2 (fun i => Fin.elim0 i) (relativizeU φ)).mp h1
    have hM2 : SatisfiesQF M2 (tcReduction sig φ) :=
      ⟨Or.inr ⟨⟨Sum.inl a0, trivial⟩, hM2_onU, hM2_rel⟩,
       fun n => models_infAxiom_sumNat M2 n⟩
    have hbij : Bijection (Sum A Nat) (Sum A Nat) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rcases hcat (Sum A Nat) (Sum A Nat) M1 M2 hM1 hM2 ⟨hbij⟩ with ⟨iso⟩
    have hcontra := (iso.map_rel ⟨0, Nat.zero_lt_succ sig.length⟩
      (fun _ => iso.invFun (Sum.inl a0))).mpr (by
        have heq : iso.toFun (iso.invFun (Sum.inl a0)) = Sum.inl a0 := iso.right_inv (Sum.inl a0)
        simp only [M2, heq])
    exact hcontra

/-! ## Section 3: Pillar 2 — Quantifier Elimination & Decidability of `(ℕ, =)` -/

private def IsQF : {n : Nat} → Formula [] n → Prop
  | _, Formula.eq _ _ => True
  | _, Formula.rel r _ => Fin.elim0 r
  | _, Formula.bot => True
  | _, Formula.neg φ => IsQF φ
  | _, Formula.and φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.or φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.imp φ ψ => IsQF φ ∧ IsQF ψ
  | _, Formula.all _ => False
  | _, Formula.ex _ => False

private theorem isQF_substZero {n : Nat} (target : Fin n) :
    (φ : Formula [] (n + 1)) → IsQF φ → IsQF (substZero target φ)
  | Formula.eq _ _, _ => by simp only [substZero, IsQF]
  | Formula.rel r _, _ => Fin.elim0 r
  | Formula.bot, _ => by simp only [substZero, IsQF]
  | Formula.neg φ, h => by simp only [substZero, IsQF]; exact isQF_substZero target φ h
  | Formula.and φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, IsQF]
      exact ⟨isQF_substZero target φ h1, isQF_substZero target ψ h2⟩
  | Formula.or φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, IsQF]
      exact ⟨isQF_substZero target φ h1, isQF_substZero target ψ h2⟩
  | Formula.imp φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, IsQF]
      exact ⟨isQF_substZero target φ h1, isQF_substZero target ψ h2⟩
  | Formula.all _, h => False.elim h
  | Formula.ex _, h => False.elim h

private theorem isQF_substFresh {n : Nat} :
    (φ : Formula [] (n + 1)) → IsQF φ → IsQF (substFresh φ)
  | Formula.eq ⟨0, _⟩ ⟨0, _⟩, _ => by simp only [substFresh, IsQF]
  | Formula.eq ⟨0, _⟩ ⟨_ + 1, _⟩, _ => by simp only [substFresh, IsQF]
  | Formula.eq ⟨_ + 1, _⟩ ⟨0, _⟩, _ => by simp only [substFresh, IsQF]
  | Formula.eq ⟨_ + 1, _⟩ ⟨_ + 1, _⟩, _ => by simp only [substFresh, IsQF]
  | Formula.rel r _, _ => Fin.elim0 r
  | Formula.bot, _ => by simp only [substFresh, IsQF]
  | Formula.neg φ, h => by simp only [substFresh, IsQF]; exact isQF_substFresh φ h
  | Formula.and φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, IsQF]
      exact ⟨isQF_substFresh φ h1, isQF_substFresh ψ h2⟩
  | Formula.or φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, IsQF]
      exact ⟨isQF_substFresh φ h1, isQF_substFresh ψ h2⟩
  | Formula.imp φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, IsQF]
      exact ⟨isQF_substFresh φ h1, isQF_substFresh ψ h2⟩
  | Formula.all _, h => False.elim h
  | Formula.ex _, h => False.elim h

private theorem isQF_orSubsts {n : Nat} (φ : Formula [] (n + 1)) (hφ : IsQF φ) :
    (m : Nat) → (hm : m ≤ n) → IsQF (orSubsts φ m hm)
  | 0, _ => trivial
  | m + 1, hm => ⟨isQF_substZero ⟨m, hm⟩ φ hφ, isQF_orSubsts φ hφ m (Nat.le_of_lt hm)⟩

private theorem isQF_andSubsts {n : Nat} (φ : Formula [] (n + 1)) (hφ : IsQF φ) :
    (m : Nat) → (hm : m ≤ n) → IsQF (andSubsts φ m hm)
  | 0, _ => trivial
  | m + 1, hm => ⟨isQF_substZero ⟨m, hm⟩ φ hφ, isQF_andSubsts φ hφ m (Nat.le_of_lt hm)⟩

private theorem isQF_qePure : {n : Nat} → (φ : Formula [] n) → IsQF (qePure φ)
  | _, Formula.eq _ _ => trivial
  | _, Formula.rel r _ => Fin.elim0 r
  | _, Formula.bot => trivial
  | _, Formula.neg φ => isQF_qePure φ
  | _, Formula.and φ ψ => ⟨isQF_qePure φ, isQF_qePure ψ⟩
  | _, Formula.or φ ψ => ⟨isQF_qePure φ, isQF_qePure ψ⟩
  | _, Formula.imp φ ψ => ⟨isQF_qePure φ, isQF_qePure ψ⟩
  | n, Formula.all φ =>
      ⟨isQF_substFresh (qePure φ) (isQF_qePure φ),
       isQF_andSubsts (qePure φ) (isQF_qePure φ) n (Nat.le_refl n)⟩
  | n, Formula.ex φ =>
      ⟨isQF_substFresh (qePure φ) (isQF_qePure φ),
       isQF_orSubsts (qePure φ) (isQF_qePure φ) n (Nat.le_refl n)⟩

private theorem sat_substZero {A : Type} {n : Nat} (env : Fin n → A) (target : Fin n) :
    (φ : Formula [] (n + 1)) → IsQF φ →
    (Sat (pureStruct A) env (substZero target φ) ↔
      Sat (pureStruct A) (extEnv env (env target)) φ)
  | Formula.eq ⟨0, _⟩ ⟨0, _⟩, _ => by simp only [substZero, Sat, extEnv]
  | Formula.eq ⟨0, _⟩ ⟨_ + 1, _⟩, _ => by simp only [substZero, Sat, extEnv]
  | Formula.eq ⟨_ + 1, _⟩ ⟨0, _⟩, _ => by simp only [substZero, Sat, extEnv]
  | Formula.eq ⟨_ + 1, _⟩ ⟨_ + 1, _⟩, _ => by simp only [substZero, Sat, extEnv]
  | Formula.rel r _, _ => Fin.elim0 r
  | Formula.bot, _ => by simp only [substZero, Sat]
  | Formula.neg φ, h => by
      simp only [substZero, Sat]
      exact not_congr (sat_substZero env target φ h)
  | Formula.and φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, Sat]
      exact and_congr (sat_substZero env target φ h1) (sat_substZero env target ψ h2)
  | Formula.or φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, Sat]
      exact or_congr (sat_substZero env target φ h1) (sat_substZero env target ψ h2)
  | Formula.imp φ ψ, ⟨h1, h2⟩ => by
      simp only [substZero, Sat]
      exact imp_congr (sat_substZero env target φ h1) (sat_substZero env target ψ h2)
  | Formula.all _, h => False.elim h
  | Formula.ex _, h => False.elim h

private theorem sat_substFresh {A : Type} {n : Nat} (env : Fin n → A) (a : A)
    (hfresh : ∀ k : Fin n, a ≠ env k) :
    (φ : Formula [] (n + 1)) → IsQF φ →
    (Sat (pureStruct A) env (substFresh φ) ↔ Sat (pureStruct A) (extEnv env a) φ)
  | Formula.eq ⟨0, _⟩ ⟨0, _⟩, _ => by
      simp only [substFresh, Sat, extEnv]
      exact ⟨fun _ => trivial, fun _ h => h⟩
  | Formula.eq ⟨0, _⟩ ⟨k + 1, hk⟩, _ => by
      simp only [substFresh, Sat, extEnv]
      exact ⟨False.elim, fun heq => hfresh ⟨k, Nat.lt_of_succ_lt_succ hk⟩ heq⟩
  | Formula.eq ⟨k + 1, hk⟩ ⟨0, _⟩, _ => by
      simp only [substFresh, Sat, extEnv]
      exact ⟨False.elim, fun heq => hfresh ⟨k, Nat.lt_of_succ_lt_succ hk⟩ heq.symm⟩
  | Formula.eq ⟨i + 1, hi⟩ ⟨j + 1, hj⟩, _ => by
      simp only [substFresh, Sat, extEnv]
  | Formula.rel r _, _ => Fin.elim0 r
  | Formula.bot, _ => by simp only [substFresh, Sat]
  | Formula.neg φ, h => by
      simp only [substFresh, Sat]
      exact not_congr (sat_substFresh env a hfresh φ h)
  | Formula.and φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, Sat]
      exact and_congr (sat_substFresh env a hfresh φ h1) (sat_substFresh env a hfresh ψ h2)
  | Formula.or φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, Sat]
      exact or_congr (sat_substFresh env a hfresh φ h1) (sat_substFresh env a hfresh ψ h2)
  | Formula.imp φ ψ, ⟨h1, h2⟩ => by
      simp only [substFresh, Sat]
      exact imp_congr (sat_substFresh env a hfresh φ h1) (sat_substFresh env a hfresh ψ h2)
  | Formula.all _, h => False.elim h
  | Formula.ex _, h => False.elim h

private theorem sat_orSubsts {A : Type} {n : Nat} (env : Fin n → A)
    (φ : Formula [] (n + 1)) (hφ : IsQF φ) :
    (m : Nat) → (hm : m ≤ n) →
    (Sat (pureStruct A) env (orSubsts φ m hm) ↔
      ∃ k : Fin n, k.val < m ∧ Sat (pureStruct A) (extEnv env (env k)) φ)
  | 0, _ => by
      simp only [orSubsts, Sat]
      exact ⟨False.elim, fun ⟨_, hk, _⟩ => Nat.not_lt_zero _ hk⟩
  | m + 1, hm => by
      simp only [orSubsts, Sat]
      rw [sat_substZero env ⟨m, hm⟩ φ hφ, sat_orSubsts env φ hφ m (Nat.le_of_lt hm)]
      constructor
      · rintro (h1 | ⟨k, hk, h2⟩)
        · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, h1⟩
        · exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m), h2⟩
      · rintro ⟨k, hk, h⟩
        by_cases hkm : k.val = m
        · have hkEq : k = ⟨m, hm⟩ := Fin.ext hkm
          rw [hkEq] at h
          exact Or.inl h
        · exact Or.inr ⟨k, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm, h⟩

private theorem sat_andSubsts {A : Type} {n : Nat} (env : Fin n → A)
    (φ : Formula [] (n + 1)) (hφ : IsQF φ) :
    (m : Nat) → (hm : m ≤ n) →
    (Sat (pureStruct A) env (andSubsts φ m hm) ↔
      ∀ k : Fin n, k.val < m → Sat (pureStruct A) (extEnv env (env k)) φ)
  | 0, _ => by
      simp only [andSubsts, Sat]
      exact ⟨fun _ _ hk => absurd hk (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [andSubsts, Sat]
      rw [sat_substZero env ⟨m, hm⟩ φ hφ, sat_andSubsts env φ hφ m (Nat.le_of_lt hm)]
      constructor
      · rintro ⟨h1, h2⟩ k hk
        by_cases hkm : k.val = m
        · have hkEq : k = ⟨m, hm⟩ := Fin.ext hkm
          rw [hkEq]
          exact h1
        · exact h2 k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self m))⟩

private theorem pigeonhole_fin :
    {N : Nat} → (g : Fin (N + 1) → Fin N) → ∃ i j : Fin (N + 1), i ≠ j ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.zero_lt_one⟩)
  | N + 1, g => by
      by_cases hlast : ∃ i : Fin (N + 1), g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ = g ⟨N + 1, Nat.lt_succ_self _⟩
      · rcases hlast with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩, ⟨N + 1, Nat.lt_succ_self _⟩,
          fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq), hi⟩
      · let lastVal := g ⟨N + 1, Nat.lt_succ_self _⟩
        let g' : Fin (N + 1) → Fin N := fun i =>
          let v := g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
          if hlt : v.val < lastVal.val then
            ⟨v.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ lastVal.isLt)⟩
          else
            ⟨v.val - 1, by
              have hne : v ≠ lastVal := fun heq => hlast ⟨i, heq⟩
              have hgt : lastVal.val < v.val :=
                Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun heq => hne (Fin.ext heq.symm))
              have hpos : 0 < v.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
              exact Nat.sub_lt_left_of_lt_add hpos (Nat.lt_of_lt_of_eq v.isLt (Nat.add_comm _ _))⟩
        rcases pigeonhole_fin g' with ⟨i, j, hij, hEq⟩
        refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,
                ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩,
                fun heq => hij (Fin.ext (congrArg (Fin.val (n := N + 2)) heq)), ?_⟩
        have hEqVal : (g' i).val = (g' j).val := congrArg Fin.val hEq
        let vi := g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
        let vj := g ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩
        have hvi_ne : vi ≠ lastVal := fun heq => hlast ⟨i, heq⟩
        have hvj_ne : vj ≠ lastVal := fun heq => hlast ⟨j, heq⟩
        by_cases hi : vi.val < lastVal.val <;> by_cases hj : vj.val < lastVal.val
        · simp only [g', vi, vj, dif_pos hi, dif_pos hj] at hEqVal
          exact Fin.ext hEqVal
        · simp only [g', vi, vj, dif_pos hi, dif_neg hj] at hEqVal
          have hgt : lastVal.val < vj.val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj) (fun heq => hvj_ne (Fin.ext heq.symm))
          have hle : lastVal.val ≤ vj.val - 1 := Nat.le_sub_of_add_le hgt
          exact absurd (Nat.lt_of_lt_of_le hi hle) (by rw [hEqVal]; exact Nat.lt_irrefl _)
        · simp only [g', vi, vj, dif_neg hi, dif_pos hj] at hEqVal
          have hgt : lastVal.val < vi.val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi) (fun heq => hvi_ne (Fin.ext heq.symm))
          have hle : lastVal.val ≤ vi.val - 1 := Nat.le_sub_of_add_le hgt
          exact absurd (Nat.lt_of_lt_of_le hj hle) (by rw [← hEqVal]; exact Nat.lt_irrefl _)
        · simp only [g', vi, vj, dif_neg hi, dif_neg hj] at hEqVal
          have hgti : 0 < vi.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hi) (fun heq => hvi_ne (Fin.ext heq.symm)))
          have hgtj : 0 < vj.val := Nat.lt_of_le_of_lt (Nat.zero_le _)
            (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hj) (fun heq => hvj_ne (Fin.ext heq.symm)))
          have hval : vi.val = vj.val := by
            have h1 : vi.val - 1 + 1 = vj.val - 1 + 1 := congrArg (· + 1) hEqVal
            rw [Nat.sub_add_cancel hgti, Nat.sub_add_cancel hgtj] at h1
            exact h1
          exact Fin.ext hval

private theorem exists_fresh_of_inf {A : Type}
    (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n))
    {n : Nat} (env : Fin n → A) :
    ∃ a : A, ∀ k : Fin n, a ≠ env k := by
  rcases (models_infAxiom_iff (pureStruct A) (n + 1)).mp (hinf (n + 1)) with ⟨f, hf⟩
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i : Fin (n + 1), ∃ k : Fin n, f i = env k := fun i => by
    apply Classical.byContradiction
    intro hne
    exact hno ⟨f i, fun k heq => hne ⟨k, heq⟩⟩
  let g : Fin (n + 1) → Fin n := fun i => Classical.choose (hall i)
  rcases pigeonhole_fin g with ⟨i, j, hij, hEq⟩
  have hfi : f i = env (g i) := Classical.choose_spec (hall i)
  have hfj : f j = env (g j) := Classical.choose_spec (hall j)
  exact hf i j hij (hfi.trans (by rw [hEq]; exact hfj.symm))

private theorem sat_qePure {A : Type}
    (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) :
    {n : Nat} → (env : Fin n → A) → (φ : Formula [] n) →
    (Sat (pureStruct A) env (qePure φ) ↔ Sat (pureStruct A) env φ)
  | _, _, Formula.eq _ _ => Iff.rfl
  | _, _, Formula.rel r _ => Fin.elim0 r
  | _, _, Formula.bot => Iff.rfl
  | _, env, Formula.neg φ => not_congr (sat_qePure hinf env φ)
  | _, env, Formula.and φ ψ => and_congr (sat_qePure hinf env φ) (sat_qePure hinf env ψ)
  | _, env, Formula.or φ ψ => or_congr (sat_qePure hinf env φ) (sat_qePure hinf env ψ)
  | _, env, Formula.imp φ ψ => imp_congr (sat_qePure hinf env φ) (sat_qePure hinf env ψ)
  | n, env, Formula.all φ => by
      simp only [qePure, Sat]
      have hqf := isQF_qePure φ
      rw [sat_andSubsts env (qePure φ) hqf n (Nat.le_refl n)]
      constructor
      · rintro ⟨hfr, hsub⟩ a
        by_cases hex : ∃ k : Fin n, a = env k
        · rcases hex with ⟨k, rfl⟩
          exact (sat_qePure hinf (extEnv env (env k)) φ).mp (hsub k k.isLt)
        · have hne : ∀ k : Fin n, a ≠ env k := fun k heq => hex ⟨k, heq⟩
          have h1 := (sat_substFresh env a hne (qePure φ) hqf).mp hfr
          exact (sat_qePure hinf (extEnv env a) φ).mp h1
      · intro hall
        refine ⟨?_, fun k _ => (sat_qePure hinf (extEnv env (env k)) φ).mpr (hall (env k))⟩
        rcases exists_fresh_of_inf hinf env with ⟨a, ha⟩
        exact (sat_substFresh env a ha (qePure φ) hqf).mpr
          ((sat_qePure hinf (extEnv env a) φ).mpr (hall a))
  | n, env, Formula.ex φ => by
      simp only [qePure, Sat]
      have hqf := isQF_qePure φ
      rw [sat_orSubsts env (qePure φ) hqf n (Nat.le_refl n)]
      constructor
      · rintro (hfr | ⟨k, _, hk⟩)
        · rcases exists_fresh_of_inf hinf env with ⟨a, ha⟩
          exact ⟨a, (sat_qePure hinf (extEnv env a) φ).mp
            ((sat_substFresh env a ha (qePure φ) hqf).mp hfr)⟩
        · exact ⟨env k, (sat_qePure hinf (extEnv env (env k)) φ).mp hk⟩
      · rintro ⟨a, ha⟩
        by_cases hex : ∃ k : Fin n, a = env k
        · rcases hex with ⟨k, rfl⟩
          exact Or.inr ⟨k, k.isLt, (sat_qePure hinf (extEnv env (env k)) φ).mpr ha⟩
        · have hne : ∀ k : Fin n, a ≠ env k := fun k heq => hex ⟨k, heq⟩
          exact Or.inl ((sat_substFresh env a hne (qePure φ) hqf).mpr
            ((sat_qePure hinf (extEnv env a) φ).mpr ha))

private theorem evalClosedQF_iff {A : Type} :
    (φ : Formula [] 0) → IsQF φ →
    (evalClosedQF φ = true ↔ Models (pureStruct A) φ)
  | Formula.eq i _, _ => Fin.elim0 i
  | Formula.rel r _, _ => Fin.elim0 r
  | Formula.bot, _ => by simp [evalClosedQF, Models, Sat]
  | Formula.neg φ, h => by
      simp only [evalClosedQF, Models, Sat]
      have ih := evalClosedQF_iff (A := A) φ h
      simp only [Models] at ih
      cases hval : evalClosedQF φ <;> simp [hval] at ih ⊢ <;> exact ih
  | Formula.and φ ψ, ⟨h1, h2⟩ => by
      simp only [evalClosedQF, Models, Sat, Bool.and_eq_true]
      exact and_congr (evalClosedQF_iff φ h1) (evalClosedQF_iff ψ h2)
  | Formula.or φ ψ, ⟨h1, h2⟩ => by
      simp only [evalClosedQF, Models, Sat, Bool.or_eq_true]
      exact or_congr (evalClosedQF_iff φ h1) (evalClosedQF_iff ψ h2)
  | Formula.imp φ ψ, ⟨h1, h2⟩ => by
      simp only [evalClosedQF, Models, Sat]
      have ih1 := evalClosedQF_iff (A := A) φ h1
      have ih2 := evalClosedQF_iff (A := A) ψ h2
      simp only [Models] at ih1 ih2
      cases hv1 : evalClosedQF φ <;> cases hv2 : evalClosedQF ψ <;> simp [hv1, hv2] at ih1 ih2 ⊢
      · exact fun h => False.elim (ih1 h)
      · exact fun _ => ih2
      · exact ⟨ih1, ih2⟩
      · exact fun _ => ih2
  | Formula.all _, h => False.elim h
  | Formula.ex _, h => False.elim h

private theorem theorem2_decidePureSet (A : Type)
    (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) (φ : Sentence []) :
    decidePureSet φ = true ↔ Models (pureStruct A) φ := by
  simp only [decidePureSet]
  rw [evalClosedQF_iff (A := A) (qePure φ) (isQF_qePure φ)]
  exact sat_qePure hinf Fin.elim0 φ

/-! ## Section 4: Pillar 3 — Decidable Validity & Infinite-Quotient Theorem -/

private theorem sat_mapVarsPure {A : Type} :
    {m n : Nat} → (f : Fin m → Fin n) → (env : Fin n → A) → (φ : Formula [] m) →
    (Sat (pureStruct A) env (mapVarsPure f φ) ↔ Sat (pureStruct A) (fun i => env (f i)) φ)
  | _, _, _, _, Formula.eq _ _ => Iff.rfl
  | _, _, _, _, Formula.rel r _ => Fin.elim0 r
  | _, _, _, _, Formula.bot => Iff.rfl
  | _, _, f, env, Formula.neg φ => not_congr (sat_mapVarsPure f env φ)
  | _, _, f, env, Formula.and φ ψ =>
      and_congr (sat_mapVarsPure f env φ) (sat_mapVarsPure f env ψ)
  | _, _, f, env, Formula.or φ ψ =>
      or_congr (sat_mapVarsPure f env φ) (sat_mapVarsPure f env ψ)
  | _, _, f, env, Formula.imp φ ψ =>
      imp_congr (sat_mapVarsPure f env φ) (sat_mapVarsPure f env ψ)
  | _, _, f, env, Formula.all φ =>
      forall_congr' (fun a => by
        rw [sat_mapVarsPure _ (extEnv env a) φ]
        exact sat_env_congr (pureStruct A) (fun
          | ⟨0, _⟩ => rfl
          | ⟨j + 1, _⟩ => rfl) φ)
  | _, _, f, env, Formula.ex φ =>
      exists_congr (fun a => by
        rw [sat_mapVarsPure _ (extEnv env a) φ]
        exact sat_env_congr (pureStruct A) (fun
          | ⟨0, _⟩ => rfl
          | ⟨j + 1, _⟩ => rfl) φ)

private theorem sat_pure_qf_congr {n : Nat} {A B : Type}
    {env1 : Fin n → A} {env2 : Fin n → B} :
    (ψ : Formula [] n) → IsQF ψ →
    (∀ i j : Fin n, env1 i = env1 j ↔ env2 i = env2 j) →
    (Sat (pureStruct A) env1 ψ ↔ Sat (pureStruct B) env2 ψ)
  | Formula.eq i j, _, hpat => hpat i j
  | Formula.rel r _, _, _ => Fin.elim0 r
  | Formula.bot, _, _ => Iff.rfl
  | Formula.neg φ, h, hpat => not_congr (sat_pure_qf_congr φ h hpat)
  | Formula.and φ ψ, ⟨h1, h2⟩, hpat =>
      and_congr (sat_pure_qf_congr φ h1 hpat) (sat_pure_qf_congr ψ h2 hpat)
  | Formula.or φ ψ, ⟨h1, h2⟩, hpat =>
      or_congr (sat_pure_qf_congr φ h1 hpat) (sat_pure_qf_congr ψ h2 hpat)
  | Formula.imp φ ψ, ⟨h1, h2⟩, hpat =>
      imp_congr (sat_pure_qf_congr φ h1 hpat) (sat_pure_qf_congr ψ h2 hpat)
  | Formula.all _, h, _ => False.elim h
  | Formula.ex _, h, _ => False.elim h

private theorem sat_pure_pattern_congr {n : Nat} {env1 env2 : Fin n → Nat}
    (φ : Formula [] n) (hpat : ∀ i j : Fin n, env1 i = env1 j ↔ env2 i = env2 j) :
    Sat (pureStruct Nat) env1 φ ↔ Sat (pureStruct Nat) env2 φ := by
  have hinf := fun m => models_infAxiom_nat (pureStruct Nat) m
  rw [← sat_qePure hinf env1 φ, ← sat_qePure hinf env2 φ]
  exact sat_pure_qf_congr (qePure φ) (isQF_qePure φ) hpat

private theorem sat_disjointBlocks {k : Nat} (env : Fin (2 * k) → Nat) :
    (i : Nat) → (hi : i ≤ k) → (j : Nat) → (hj : j ≤ k) →
    (Sat (pureStruct Nat) env (disjointBlocks k i hi j hj) ↔
      (∀ (a b : Fin k), (a.val + 1 < i ∨ (a.val + 1 = i ∧ b.val < j)) →
        env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) ≠
        env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b)))
  | 0, _, _, _ => by
      simp only [disjointBlocks, Sat]
      exact ⟨fun _ a _ h => by
        rcases h with h1 | ⟨h2, _⟩
        · exact absurd h1 (Nat.not_lt_zero _)
        · exact absurd h2 (Nat.succ_ne_zero _), fun _ h => h⟩
  | i + 1, hi, 0, _ => by
      simp only [disjointBlocks]
      rw [sat_disjointBlocks env i (Nat.le_of_lt hi) k (Nat.le_refl k)]
      constructor
      · intro h a b hab
        rcases hab with h1 | ⟨_, h2⟩
        · have hle : a.val + 1 ≤ i := Nat.lt_succ_iff.mp h1
          by_cases heq : a.val + 1 = i
          · exact h a b (Or.inr ⟨heq, b.isLt⟩)
          · exact h a b (Or.inl (Nat.lt_of_le_of_ne hle heq))
        · exact absurd h2 (Nat.not_lt_zero _)
      · intro h a b hab
        rcases hab with h1 | ⟨h2, _⟩
        · exact h a b (Or.inl (Nat.lt_trans h1 (Nat.lt_succ_self i)))
        · exact h a b (Or.inl (by rw [h2]; exact Nat.lt_succ_self i))
  | i + 1, hi, j + 1, hj => by
      simp only [disjointBlocks, Sat]
      rw [sat_disjointBlocks env (i + 1) hi j (Nat.le_of_lt hj)]
      constructor
      · rintro ⟨h1, h2⟩ a b hab
        rcases hab with hlt | ⟨heq, hblt⟩
        · exact h2 a b (Or.inl hlt)
        · have ha : a = ⟨i, hi⟩ := Fin.ext (Nat.succ.inj heq)
          by_cases hbj : b.val = j
          · have hb : b = ⟨j, hj⟩ := Fin.ext hbj
            rw [ha, hb]
            exact h1
          · exact h2 a b (Or.inr ⟨heq, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hblt) hbj⟩)
      · intro h
        exact ⟨h ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr ⟨rfl, Nat.lt_succ_self j⟩),
               fun a b hab => by
                 rcases hab with hlt | ⟨heq, hblt⟩
                 · exact h a b (Or.inl hlt)
                 · exact h a b (Or.inr ⟨heq, Nat.lt_trans hblt (Nat.lt_succ_self j)⟩)⟩

private theorem sat_samePatternBlocks {k : Nat} (env : Fin (2 * k) → Nat) :
    (i : Nat) → (hi : i ≤ k) → (j : Nat) → (hj : j ≤ k) →
    (Sat (pureStruct Nat) env (samePatternBlocks k i hi j hj) ↔
      (∀ (a b : Fin k), (a.val + 1 < i ∨ (a.val + 1 = i ∧ b.val < j)) →
        (env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ a) =
         env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ b) ↔
         env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ a) =
         env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ b))))
  | 0, _, _, _ => by
      simp only [samePatternBlocks, Sat]
      exact ⟨fun _ a _ h => by
        rcases h with h1 | ⟨h2, _⟩
        · exact absurd h1 (Nat.not_lt_zero _)
        · exact absurd h2 (Nat.succ_ne_zero _), fun _ h => h⟩
  | i + 1, hi, 0, _ => by
      simp only [samePatternBlocks]
      rw [sat_samePatternBlocks env i (Nat.le_of_lt hi) k (Nat.le_refl k)]
      constructor
      · intro h a b hab
        rcases hab with h1 | ⟨_, h2⟩
        · have hle : a.val + 1 ≤ i := Nat.lt_succ_iff.mp h1
          by_cases heq : a.val + 1 = i
          · exact h a b (Or.inr ⟨heq, b.isLt⟩)
          · exact h a b (Or.inl (Nat.lt_of_le_of_ne hle heq))
        · exact absurd h2 (Nat.not_lt_zero _)
      · intro h a b hab
        rcases hab with h1 | ⟨h2, _⟩
        · exact h a b (Or.inl (Nat.lt_trans h1 (Nat.lt_succ_self i)))
        · exact h a b (Or.inl (by rw [h2]; exact Nat.lt_succ_self i))
  | i + 1, hi, j + 1, hj => by
      simp only [samePatternBlocks, Sat]
      rw [sat_samePatternBlocks env (i + 1) hi j (Nat.le_of_lt hj)]
      constructor
      · rintro ⟨⟨h1a, h1b⟩, h2⟩ a b hab
        rcases hab with hlt | ⟨heq, hblt⟩
        · exact h2 a b (Or.inl hlt)
        · have ha : a = ⟨i, hi⟩ := Fin.ext (Nat.succ.inj heq)
          by_cases hbj : b.val = j
          · have hb : b = ⟨j, hj⟩ := Fin.ext hbj
            rw [ha, hb]
            exact ⟨h1a, h1b⟩
          · exact h2 a b (Or.inr ⟨heq, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hblt) hbj⟩)
      · intro h
        have hcur := h ⟨i, hi⟩ ⟨j, hj⟩ (Or.inr ⟨rfl, Nat.lt_succ_self j⟩)
        exact ⟨⟨hcur.mp, hcur.mpr⟩,
               fun a b hab => by
                 rcases hab with hlt | ⟨heq, hblt⟩
                 · exact h a b (Or.inl hlt)
                 · exact h a b (Or.inr ⟨heq, Nat.lt_trans hblt (Nat.lt_succ_self j)⟩)⟩

private def packBlocks {m k : Nat} (bs : Fin m → Fin k → Nat) : Fin (m * k) → Nat :=
  fun j =>
    bs ⟨j.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))⟩
       ⟨j.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by
         subst hk; exact Nat.not_lt_zero _ j.isLt))⟩

private theorem packBlocks_blockIdx {m k : Nat} (bs : Fin m → Fin k → Nat)
    (b : Fin m) (i : Fin k) :
    packBlocks bs (blockIdx b i) = bs b i := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [packBlocks, blockIdx]
  have hdiv : (b.val * k + i.val) / k = b.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod : (b.val * k + i.val) % k = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)

private theorem packBlocks_pairBlockIdx {m k : Nat} (bs : Fin m → Fin k → Nat)
    (b1 b2 : Fin m) (j : Fin (k + k)) :
    packBlocks bs (pairBlockIdx b1 b2 j) =
      if h : j.val < k then bs b1 ⟨j.val, h⟩
      else bs b2 ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩ := by
  simp only [pairBlockIdx]
  split
  · exact packBlocks_blockIdx bs b1 _
  · exact packBlocks_blockIdx bs b2 _

private def maxFinAux {k : Nat} (u : Fin k → Nat) : (m : Nat) → m ≤ k → Nat
  | 0, _ => 0
  | m + 1, hm => Nat.max (u ⟨m, hm⟩) (maxFinAux u m (Nat.le_of_lt hm))

private theorem le_maxFinAux {k : Nat} (u : Fin k → Nat) :
    (m : Nat) → (hm : m ≤ k) → ∀ i : Fin k, i.val < m → u i ≤ maxFinAux u m hm
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
      simp only [maxFinAux]
      by_cases him : i.val = m
      · have hiEq : i = ⟨m, hm⟩ := Fin.ext him
        rw [hiEq]
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxFinAux u m (Nat.le_of_lt hm) i
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him)) (Nat.le_max_right _ _)

private def patBit {k : Nat} (u : Fin k → Nat) (idx : Nat) : Nat :=
  if h : idx < k * k then
    let i : Fin k := ⟨idx / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (Nat.mul_comm _ _))⟩
    let j : Fin k := ⟨idx % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hk => by
      subst hk; exact Nat.not_lt_zero _ h))⟩
    if u i = u j then 1 else 0
  else 0

private def patCodeAux {k : Nat} (u : Fin k → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * patCodeAux u n + patBit u n

private theorem patCodeAux_lt {k : Nat} (u : Fin k → Nat) :
    (n : Nat) → patCodeAux u n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
      have ih := patCodeAux_lt u n
      have hbit : patBit u n ≤ 1 := by
        simp only [patBit]
        split
        · split <;> decide
        · exact Nat.zero_le 1
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [patCodeAux, hpow]
      have h1 : 2 * patCodeAux u n + 2 ≤ 2 * 2 ^ n := by
        have := Nat.mul_le_mul_left 2 ih
        rw [Nat.mul_succ] at this
        exact this
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hbit (Nat.lt_succ_self 1)) _) h1

private theorem patCodeAux_inj_bit {k : Nat} (u v : Fin k → Nat) :
    (n : Nat) → patCodeAux u n = patCodeAux v n → ∀ idx < n, patBit u idx = patBit v idx
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, heq, idx, hlt => by
      simp only [patCodeAux] at heq
      have hbu : patBit u n < 2 := by
        simp only [patBit]; split
        · split <;> decide
        · decide
      have hbv : patBit v n < 2 := by
        simp only [patBit]; split
        · split <;> decide
        · decide
      have hmod := congrArg (· % 2) heq
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hbu, Nat.mod_eq_of_lt hbv] at hmod
      have hdiv := congrArg (· / 2) heq
      rw [Nat.mul_add_div (by decide : 0 < 2), Nat.mul_add_div (by decide : 0 < 2),
          Nat.div_eq_of_lt hbu, Nat.div_eq_of_lt hbv, Nat.add_zero, Nat.add_zero] at hdiv
      by_cases hidx : idx = n
      · rw [hidx]; exact hmod
      · exact patCodeAux_inj_bit u v n hdiv idx (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hidx)

private theorem patCode_same_pattern {k : Nat} (u v : Fin k → Nat)
    (heq : patCodeAux u (k * k) = patCodeAux v (k * k)) :
    ∀ i j : Fin k, u i = u j ↔ v i = v j := by
  intro i j
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let idx := i.val * k + j.val
  have hidx : idx < k * k := by
    have h1 : i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
    have h2 : i.val * k + k = (i.val + 1) * k := (Nat.succ_mul i.val k).symm
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right k i.isLt)
  have hbit := patCodeAux_inj_bit u v (k * k) heq idx hidx
  have hdiv : idx / k = i.val := by
    simp only [idx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : idx % k = j.val := by
    simp only [idx]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [patBit, hidx, dif_pos] at hbit
  have hiEq : (⟨idx / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hidx (Nat.mul_comm _ _))⟩ : Fin k) = i :=
    Fin.ext hdiv
  have hjEq : (⟨idx % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Nat.not_lt_zero _ hidx))⟩ : Fin k) = j :=
    Fin.ext hmod
  rw [hiEq, hjEq] at hbit
  by_cases hu : u i = u j <;> by_cases hv : v i = v j <;> simp [hu, hv] at hbit ⊢

private theorem sat_invPremise {sig : RelSig} {k : Nat} (I : PureInterp sig k) (a : Nat)
    (env : Fin ((a + a) * k) → Nat) :
    (m : Nat) → (hm : m ≤ a) →
    (Sat (pureStruct Nat) env (invPremise I a m hm) ↔
      ∀ t : Fin a, t.val < m →
        let b1 : Fin (a + a) := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
        let b2 : Fin (a + a) := ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩
        Sat (pureStruct Nat) (fun i => env (blockIdx b1 i)) I.dom ∧
        Sat (pureStruct Nat) (fun i => env (blockIdx b2 i)) I.dom ∧
        Sat (pureStruct Nat) (fun j => env (pairBlockIdx b1 b2 j)) I.equiv)
  | 0, _ => by
      simp only [invPremise, Sat]
      exact ⟨fun _ t ht => absurd ht (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [invPremise, Sat]
      rw [sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure,
          sat_invPremise I a env m (Nat.le_of_lt hm)]
      constructor
      · rintro ⟨h1, h2⟩ t ht
        by_cases htm : t.val = m
        · have htEq : t = ⟨m, hm⟩ := Fin.ext htm
          rw [htEq]
          exact h1
        · exact h2 t (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) htm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self m))⟩

private theorem models_allInvSent_iff {sig : RelSig} {k : Nat} (I : PureInterp sig k) :
    (m : Nat) → (hm : m ≤ sig.length) →
    (Models (pureStruct Nat) (allInvSent I m hm) ↔
      ∀ r : Fin sig.length, r.val < m → Models (pureStruct Nat) (invRelSent I r))
  | 0, _ => by
      simp only [allInvSent, Models, Sat]
      exact ⟨fun _ r hr => absurd hr (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [allInvSent, Models, Sat]
      have ih := models_allInvSent_iff I m (Nat.le_of_lt hm)
      simp only [Models] at ih
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩ r hr
        by_cases hrm : r.val = m
        · have hrEq : r = ⟨m, hm⟩ := Fin.ext hrm
          rw [hrEq]
          exact h1
        · exact h2 r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self m))⟩

private theorem theorem3_isValidPureInterp (sig : RelSig) (k : Nat) (I : PureInterp sig k) :
    isValidPureInterp I = true ↔ IsValidInfiniteInterp I := by
  let P := pureStruct Nat
  let D (u : Fin k → Nat) : Prop := Sat P u I.dom
  let E (u v : Fin k → Nat) : Prop :=
    Sat P (fun j => if h : j.val < k then u ⟨j.val, h⟩
      else v ⟨j.val - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) j.isLt⟩) I.equiv
  have hinfNat : ∀ n, Models P (infAxiom [] n) := fun n => models_infAxiom_nat P n
  rw [isValidPureInterp, theorem2_decidePureSet Nat hinfNat (validInterpSent I)]
  simp only [validInterpSent, Models, Sat]
  have hrefl : Sat P Fin.elim0 (reflSent I) ↔ ∀ u, D u → E u u := by
    change Models P (reflSent I) ↔ _
    simp only [reflSent]
    rw [sat_wrapAll_aux]
    refine forall_congr' (fun u => ?_)
    simp only [Sat]
    rw [sat_mapVarsPure]
    exact imp_congr Iff.rfl (sat_env_congr P (fun j => by split <;> rfl) I.equiv)
  have hsymm : Sat P Fin.elim0 (symmSent I) ↔ ∀ u v, D u → D v → E u v → E v u := by
    change Models P (symmSent I) ↔ _
    simp only [symmSent]
    rw [sat_wrapAll_aux]
    constructor
    · intro h u v hdu hdv huv
      let bs : Fin 2 → Fin k → Nat := fun | ⟨0, _⟩ => u | ⟨1, _⟩ => v
      have h1 := h (packBlocks bs)
      simp only [Sat] at h1
      rw [sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure] at h1
      have hd0 : Sat P (fun i => packBlocks bs (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)) I.dom :=
        (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨0, Nat.zero_lt_two⟩ i) I.dom).mpr hdu
      have hd1 : Sat P (fun i => packBlocks bs (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)) I.dom :=
        (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨1, Nat.lt_succ_self 1⟩ i) I.dom).mpr hdv
      have he01 : Sat P (fun j => packBlocks bs (pairBlockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j)) I.equiv :=
        (sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j) I.equiv).mpr huv
      have he10 := h1 ⟨hd0, hd1⟩ he01
      exact (sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨1, Nat.lt_succ_self 1⟩ ⟨0, Nat.zero_lt_two⟩ j) I.equiv).mp he10
    · intro h env
      simp only [Sat]
      rw [sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure]
      rintro ⟨hd0, hd1⟩ he01
      have he01' : E (fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i))
                     (fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)) :=
        (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mp he01
      have hres := h _ _ hd0 hd1 he01'
      exact (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mpr hres
  have htrans : Sat P Fin.elim0 (transSent I) ↔
      ∀ u v w, D u → D v → D w → E u v → E v w → E u w := by
    change Models P (transSent I) ↔ _
    simp only [transSent]
    rw [sat_wrapAll_aux]
    constructor
    · intro h u v w hdu hdv hdw huv hvw
      let bs : Fin 3 → Fin k → Nat := fun | ⟨0, _⟩ => u | ⟨1, _⟩ => v | ⟨2, _⟩ => w
      have h1 := h (packBlocks bs)
      simp only [Sat] at h1
      rw [sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure,
          sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure] at h1
      have hd0 := (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨0, by decide⟩ i) I.dom).mpr hdu
      have hd1 := (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨1, by decide⟩ i) I.dom).mpr hdv
      have hd2 := (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨2, by decide⟩ i) I.dom).mpr hdw
      have he01 := (sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨0, by decide⟩ ⟨1, by decide⟩ j) I.equiv).mpr huv
      have he12 := (sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨1, by decide⟩ ⟨2, by decide⟩ j) I.equiv).mpr hvw
      have he02 := h1 ⟨hd0, hd1, hd2⟩ ⟨he01, he12⟩
      exact (sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨0, by decide⟩ ⟨2, by decide⟩ j) I.equiv).mp he02
    · intro h env
      simp only [Sat]
      rw [sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure,
          sat_mapVarsPure, sat_mapVarsPure, sat_mapVarsPure]
      rintro ⟨hd0, hd1, hd2⟩ ⟨he01, he12⟩
      have he01' : E (fun i => env (blockIdx (m := 3) ⟨0, by decide⟩ i))
                     (fun i => env (blockIdx (m := 3) ⟨1, by decide⟩ i)) :=
        (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mp he01
      have he12' : E (fun i => env (blockIdx (m := 3) ⟨1, by decide⟩ i))
                     (fun i => env (blockIdx (m := 3) ⟨2, by decide⟩ i)) :=
        (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mp he12
      have hres := h _ _ _ hd0 hd1 hd2 he01' he12'
      exact (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mpr hres
  have hinv : Sat P Fin.elim0 (allInvSent I sig.length (Nat.le_refl sig.length)) ↔
      (∀ (r : Fin sig.length) (us vs : Fin (sig.get r) → Fin k → Nat),
        (∀ t, D (us t) ∧ D (vs t) ∧ E (us t) (vs t)) →
        Sat P (packBlocks us) (I.rels r) → Sat P (packBlocks vs) (I.rels r)) := by
    change Models P (allInvSent I sig.length (Nat.le_refl sig.length)) ↔ _
    rw [models_allInvSent_iff]
    constructor
    · intro h r us vs hpair hrel
      let a := sig.get r
      have hr := (sat_wrapAll_aux P _).mp (h r r.isLt)
      let bs : Fin (a + a) → Fin k → Nat := fun b =>
        if hb : b.val < a then us ⟨b.val, hb⟩
        else vs ⟨b.val - a, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hb) b.isLt⟩
      have h1 := hr (packBlocks bs)
      simp only [Sat] at h1
      rw [sat_invPremise I a (packBlocks bs) a (Nat.le_refl a),
          sat_mapVarsPure, sat_mapVarsPure] at h1
      have hprem : ∀ t : Fin a, t.val < a →
          let b1 : Fin (a + a) := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
          let b2 : Fin (a + a) := ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩
          Sat P (fun i => packBlocks bs (blockIdx b1 i)) I.dom ∧
          Sat P (fun i => packBlocks bs (blockIdx b2 i)) I.dom ∧
          Sat P (fun j => packBlocks bs (pairBlockIdx b1 b2 j)) I.equiv := by
        intro t _
        rcases hpair t with ⟨hdu, hdv, heuv⟩
        let b1 : Fin (a + a) := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩
        let b2 : Fin (a + a) := ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩
        have hb1 : bs b1 = us t := by
          simp only [bs, b1, dif_pos t.isLt]
          rfl
        have hb2 : bs b2 = vs t := by
          have hnot : ¬ (a + t.val < a) := Nat.not_lt.mpr (Nat.le_add_right a t.val)
          simp only [bs, b2, dif_neg hnot]
          congr 1; exact Fin.ext (Nat.add_sub_cancel_left a t.val)
        refine ⟨(sat_env_congr P (fun i => by rw [packBlocks_blockIdx, hb1]) I.dom).mpr hdu,
                (sat_env_congr P (fun i => by rw [packBlocks_blockIdx, hb2]) I.dom).mpr hdv,
                (sat_env_congr P (fun j => by
                  rw [packBlocks_pairBlockIdx]
                  split
                  · rw [hb1]
                  · rw [hb2]) I.equiv).mpr heuv⟩
      have hlhs : Sat P (fun j : Fin (a * k) => packBlocks bs ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.mul_le_mul_right k (Nat.le_add_right a a))⟩) (I.rels r) := by
        refine (sat_env_congr P (fun j => ?_) (I.rels r)).mpr hrel
        simp only [packBlocks, bs]
        have hdiv : j.val / k < a := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq j.isLt (Nat.mul_comm _ _))
        simp only [hdiv, dif_pos]
      have hrhs := h1 hprem hlhs
      refine (sat_env_congr P (fun j => ?_) (I.rels r)).mp hrhs
      have hk : 0 < k := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Nat.not_lt_zero _ j.isLt)
      have hdiv : (a * k + j.val) / k = a + j.val / k := by
        have h : ∀ jv : Nat, (a * k + jv) / k = a + jv / k := fun jv => by
          rw [Nat.add_comm, Nat.mul_comm a k, Nat.add_mul_div_left _ _ hk, Nat.add_comm]
        exact h j.val
      have hmod : (a * k + j.val) % k = j.val % k := by
        have h : ∀ jv : Nat, (a * k + jv) % k = jv % k := fun jv => by
          rw [Nat.add_comm, Nat.mul_comm a k, Nat.add_mul_mod_self_left]
        exact h j.val
      have hnot : ¬ ((a * k + j.val) / k < a) := by
        rw [hdiv]; exact Nat.not_lt.mpr (Nat.le_add_right a _)
      simp only [packBlocks, bs]
      rw [dif_neg hnot]
      congr 1
      · exact Fin.ext (by dsimp only; rw [hdiv, Nat.add_sub_cancel_left])
      · exact Fin.ext hmod
    · intro h r _
      let a := sig.get r
      refine (sat_wrapAll_aux P _).mpr (fun env => ?_)
      simp only [Sat]
      rw [sat_invPremise I a env a (Nat.le_refl a), sat_mapVarsPure, sat_mapVarsPure]
      intro hprem hlhs
      let us : Fin a → Fin k → Nat := fun t i =>
        env (blockIdx (m := a + a) ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right a a)⟩ i)
      let vs : Fin a → Fin k → Nat := fun t i =>
        env (blockIdx (m := a + a) ⟨a + t.val, Nat.add_lt_add_left t.isLt a⟩ i)
      have hpair : ∀ t, D (us t) ∧ D (vs t) ∧ E (us t) (vs t) := fun t => by
        rcases hprem t t.isLt with ⟨hd1, hd2, he12⟩
        refine ⟨hd1, hd2, (sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mp he12⟩
      have hlhs' : Sat P (packBlocks us) (I.rels r) := by
        refine (sat_env_congr P (fun j => ?_) (I.rels r)).mp hlhs
        simp only [packBlocks, us, blockIdx]
        congr 1
        exact Fin.ext (by dsimp only; rw [Nat.mul_comm (j.val / k) k, Nat.div_add_mod])
      have hres := h r us vs hpair hlhs'
      refine (sat_env_congr P (fun j => ?_) (I.rels r)).mpr hres
      simp only [packBlocks, vs, blockIdx]
      congr 1
      exact Fin.ext (by
        dsimp only
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (j.val / k) k, Nat.div_add_mod])
  have hquot_iff :
      (∀ u, D u → E u u) → (∀ u v, D u → D v → E u v → E v u) →
      (∀ u v w, D u → D v → D w → E u v → E v w → E u w) →
      (Sat P Fin.elim0 (infQuotSent I) ↔
        ∀ n : Nat, ∃ f : Fin n → Fin k → Nat,
          (∀ i, D (f i)) ∧ (∀ i j, i ≠ j → ¬ E (f i) (f j))) := by
    intro _ _ htr
    change Models P (infQuotSent I) ↔ _
    simp only [infQuotSent]
    rw [sat_wrapEx_aux]
    constructor
    · rintro ⟨env, hd0, hd1, hdisj, hsame, hneq⟩ n
      rw [sat_mapVarsPure] at hd0 hd1
      simp only [Sat] at hneq
      rw [sat_mapVarsPure] at hneq
      have hdisj' := (sat_disjointBlocks env k (Nat.le_refl k) k (Nat.le_refl k)).mp hdisj
      have hsame' := (sat_samePatternBlocks env k (Nat.le_refl k) k (Nat.le_refl k)).mp hsame
      let u : Fin k → Nat := fun i => env (blockIdx (m := 2) ⟨0, Nat.zero_lt_two⟩ i)
      let v : Fin k → Nat := fun i => env (blockIdx (m := 2) ⟨1, Nat.lt_succ_self 1⟩ i)
      have hdu : D u := hd0
      have hneuv : ¬ E u v := fun he =>
        hneq ((sat_env_congr P (fun j => by simp only [pairBlockIdx]; split <;> rfl) I.equiv).mpr he)
      have hpat_uv : ∀ a b : Fin k, u a = u b ↔ v a = v b := fun a b => by
        by_cases ha : a.val + 1 = k
        · exact hsame' a b (Or.inr ⟨ha, b.isLt⟩)
        · exact hsame' a b (Or.inl (Nat.lt_of_le_of_ne a.isLt ha))
      have hdisj_uv : ∀ a b : Fin k, u a ≠ v b := fun a b => by
        by_cases ha : a.val + 1 = k
        · exact hdisj' a b (Or.inr ⟨ha, b.isLt⟩)
        · exact hdisj' a b (Or.inl (Nat.lt_of_le_of_ne a.isLt ha))
      let M := maxFinAux u k (Nat.le_refl k) + 1
      have hM_pos : 0 < M := Nat.zero_lt_succ _
      have hu_lt : ∀ i : Fin k, u i < M := fun i =>
        Nat.lt_succ_of_le (le_maxFinAux u k (Nat.le_refl k) i i.isLt)
      let f : Fin n → Fin k → Nat := fun m i => m.val * M + u i
      refine ⟨f, fun m => ?_, fun m1 m2 hm heq => hneuv ?_⟩
      · refine (sat_pure_pattern_congr I.dom (env1 := u) (env2 := f m) (fun a b => ?_)).mp hdu
        simp only [f]
        exact ⟨fun h => by rw [h], fun h => Nat.add_left_cancel h⟩
      · refine (sat_pure_pattern_congr I.equiv (env1 := fun j => if h : j.val < k then u ⟨j.val, h⟩ else v ⟨j.val - k, _⟩)
          (env2 := fun j => if h : j.val < k then f m1 ⟨j.val, h⟩ else f m2 ⟨j.val - k, _⟩) (fun a b => ?_)).mpr heq
        have hdisj_f : ∀ i j : Fin k, f m1 i ≠ f m2 j := fun i j heqF => by
          have hdiv := congrArg (· / M) heqF
          simp only [f] at hdiv
          rw [Nat.add_comm, Nat.mul_comm m1.val M, Nat.add_mul_div_left _ _ hM_pos,
              Nat.div_eq_of_lt (hu_lt i), Nat.zero_add,
              Nat.add_comm, Nat.mul_comm m2.val M, Nat.add_mul_div_left _ _ hM_pos,
              Nat.div_eq_of_lt (hu_lt j), Nat.zero_add] at hdiv
          exact hm (Fin.ext hdiv)
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [dif_pos ha, dif_pos hb, f]
          exact ⟨fun h => by rw [h], fun h => Nat.add_left_cancel h⟩
        · simp only [dif_pos ha, dif_neg hb]
          exact ⟨fun h => False.elim (hdisj_uv _ _ h), fun h => False.elim (hdisj_f _ _ h)⟩
        · simp only [dif_neg ha, dif_pos hb]
          exact ⟨fun h => False.elim (hdisj_uv _ _ h.symm), fun h => False.elim (hdisj_f _ _ h.symm)⟩
        · simp only [dif_neg ha, dif_neg hb, f]
          exact ⟨fun h => by rw [(hpat_uv _ _).mpr h],
                 fun h => (hpat_uv _ _).mp (Nat.add_left_cancel h)⟩
    · intro hinf
      apply Classical.byContradiction
      intro hno
      have hcollapse : ∀ a b : Fin k → Nat, D a → D b →
          (∀ i j : Fin k, a i = a j ↔ b i = b j) → E a b := by
        intro a b hda hdb hpat
        let M := Nat.max (maxFinAux a k (Nat.le_refl k)) (maxFinAux b k (Nat.le_refl k)) + 1
        let c : Fin k → Nat := fun i => M + a i
        have ha_lt : ∀ i : Fin k, a i < M := fun i =>
          Nat.lt_succ_of_le (Nat.le_trans (le_maxFinAux a k (Nat.le_refl k) i i.isLt) (Nat.le_max_left _ _))
        have hb_lt : ∀ i : Fin k, b i < M := fun i =>
          Nat.lt_succ_of_le (Nat.le_trans (le_maxFinAux b k (Nat.le_refl k) i i.isLt) (Nat.le_max_right _ _))
        have hdc : D c := (sat_pure_pattern_congr I.dom (env1 := a) (env2 := c) (fun i j => by
          simp only [c]; exact ⟨fun h => by rw [h], fun h => Nat.add_left_cancel h⟩)).mp hda
        have hdisj_eq : ∀ x y : Fin k → Nat, D x → D y →
            (∀ i j, x i ≠ y j) → (∀ i j, x i = x j ↔ y i = y j) → E x y := by
          intro x y hdx hdy hxy hpxy
          apply Classical.byContradiction
          intro hne
          let bs : Fin 2 → Fin k → Nat := fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y
          refine hno ⟨packBlocks bs, ?_, ?_, ?_, ?_, ?_⟩
          · rw [sat_mapVarsPure]
            exact (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨0, Nat.zero_lt_two⟩ i) I.dom).mpr hdx
          · rw [sat_mapVarsPure]
            exact (sat_env_congr P (fun i => packBlocks_blockIdx bs ⟨1, Nat.lt_succ_self 1⟩ i) I.dom).mpr hdy
          · refine (sat_disjointBlocks (packBlocks bs) k (Nat.le_refl k) k (Nat.le_refl k)).mpr (fun i j _ => ?_)
            rw [packBlocks_blockIdx, packBlocks_blockIdx]
            exact hxy i j
          · refine (sat_samePatternBlocks (packBlocks bs) k (Nat.le_refl k) k (Nat.le_refl k)).mpr (fun i j _ => ?_)
            rw [packBlocks_blockIdx, packBlocks_blockIdx, packBlocks_blockIdx, packBlocks_blockIdx]
            exact hpxy i j
          · simp only [Sat]
            rw [sat_mapVarsPure]
            intro he
            exact hne ((sat_env_congr P (fun j => packBlocks_pairBlockIdx bs ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.lt_succ_self 1⟩ j) I.equiv).mp he)
        have heac : E a c := hdisj_eq a c hda hdc
          (fun i j => Nat.ne_of_lt (Nat.lt_of_lt_of_le (ha_lt i) (Nat.le_add_right M (a j))))
          (fun i j => ⟨fun h => by simp only [c, h], fun h => Nat.add_left_cancel h⟩)
        have hecb : E c b := hdisj_eq c b hdc hdb
          (fun i j => Nat.ne_of_gt (Nat.lt_of_lt_of_le (hb_lt j) (Nat.le_add_right M (a i))))
          (fun i j => ⟨fun h => (hpat i j).mp (Nat.add_left_cancel h),
                       fun h => by simp only [c, (hpat i j).mpr h]⟩)
        exact htr a c b hda hdc hdb heac hecb
      let N := 2 ^ (k * k)
      rcases hinf (N + 1) with ⟨f, hfd, hfne⟩
      let g : Fin (N + 1) → Fin N := fun i => ⟨patCodeAux (f i) (k * k), patCodeAux_lt (f i) (k * k)⟩
      rcases pigeonhole_fin g with ⟨i, j, hij, hEq⟩
      have hcode : patCodeAux (f i) (k * k) = patCodeAux (f j) (k * k) := congrArg Fin.val hEq
      exact hfne i j hij (hcollapse (f i) (f j) (hfd i) (hfd j) (patCode_same_pattern (f i) (f j) hcode))
  constructor
  · rintro ⟨hr, hs, ht, hi, hq⟩
    have hr' := hrefl.mp hr
    have hs' := hsymm.mp hs
    have ht' := htrans.mp ht
    exact ⟨hr', hs', ht', hinv.mp hi, (hquot_iff hr' hs' ht').mp hq⟩
  · rintro ⟨hr', hs', ht', hi', hq'⟩
    exact ⟨hrefl.mpr hr', hsymm.mpr hs', htrans.mpr ht', hinv.mpr hi', (hquot_iff hr' hs' ht').mpr hq'⟩

/-! ## Section 5: Pillar 4 — Computable Quasi-Finite Axiomatization `qfAxiom1D` -/

private theorem sat_embedPure {sig : RelSig} {A : Type} (M : RelStruct sig A) :
    {n : Nat} → (env : Fin n → A) → (φ : Formula [] n) →
    (Sat M env (embedPure sig φ) ↔ Sat (pureStruct A) env φ)
  | _, _, Formula.eq _ _ => Iff.rfl
  | _, _, Formula.rel r _ => Fin.elim0 r
  | _, _, Formula.bot => Iff.rfl
  | _, env, Formula.neg φ => not_congr (sat_embedPure M env φ)
  | _, env, Formula.and φ ψ => and_congr (sat_embedPure M env φ) (sat_embedPure M env ψ)
  | _, env, Formula.or φ ψ => or_congr (sat_embedPure M env φ) (sat_embedPure M env ψ)
  | _, env, Formula.imp φ ψ => imp_congr (sat_embedPure M env φ) (sat_embedPure M env ψ)
  | _, env, Formula.all φ => forall_congr' (fun a => sat_embedPure M (extEnv env a) φ)
  | _, env, Formula.ex φ => exists_congr (fun a => sat_embedPure M (extEnv env a) φ)

private theorem sat_pure_bij {A B : Type} (bij : Bijection A B) :
    {n : Nat} → (env : Fin n → A) → (φ : Formula [] n) →
    (Sat (pureStruct A) env φ ↔ Sat (pureStruct B) (fun i => bij.toFun (env i)) φ)
  | _, env, Formula.eq i j => by
      simp only [Sat]
      exact ⟨fun h => congrArg bij.toFun h,
             fun h => by rw [← bij.left_inv (env i), ← bij.left_inv (env j), h]⟩
  | _, _, Formula.rel r _ => Fin.elim0 r
  | _, _, Formula.bot => Iff.rfl
  | _, env, Formula.neg φ => not_congr (sat_pure_bij bij env φ)
  | _, env, Formula.and φ ψ => and_congr (sat_pure_bij bij env φ) (sat_pure_bij bij env ψ)
  | _, env, Formula.or φ ψ => or_congr (sat_pure_bij bij env φ) (sat_pure_bij bij env ψ)
  | _, env, Formula.imp φ ψ => imp_congr (sat_pure_bij bij env φ) (sat_pure_bij bij env ψ)
  | _, env, Formula.all φ => by
      simp only [Sat]
      constructor
      · intro h b
        have h1 := (sat_pure_bij bij (extEnv env (bij.invFun b)) φ).mp (h (bij.invFun b))
        exact (sat_env_congr (pureStruct B) (fun
          | ⟨0, _⟩ => bij.right_inv b
          | ⟨k + 1, _⟩ => rfl) φ).mp h1
      · intro h a
        have h1 := h (bij.toFun a)
        have h2 := (sat_env_congr (pureStruct B)
          (env1 := fun i => bij.toFun (extEnv env a i))
          (env2 := extEnv (fun i => bij.toFun (env i)) (bij.toFun a))
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) φ).mpr h1
        exact (sat_pure_bij bij (extEnv env a) φ).mpr h2
  | _, env, Formula.ex φ => by
      simp only [Sat]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨bij.toFun a, ?_⟩
        have h1 := (sat_pure_bij bij (extEnv env a) φ).mp ha
        exact (sat_env_congr (pureStruct B)
          (env1 := fun i => bij.toFun (extEnv env a i))
          (env2 := extEnv (fun i => bij.toFun (env i)) (bij.toFun a))
          (fun | ⟨0, _⟩ => rfl | ⟨k + 1, _⟩ => rfl) φ).mp h1
      · rintro ⟨b, hb⟩
        refine ⟨bij.invFun b, ?_⟩
        have h1 := (sat_env_congr (pureStruct B)
          (env1 := fun i => bij.toFun (extEnv env (bij.invFun b) i))
          (env2 := extEnv (fun i => bij.toFun (env i)) b)
          (fun | ⟨0, _⟩ => bij.right_inv b | ⟨k + 1, _⟩ => rfl) φ).mpr hb
        exact (sat_pure_bij bij (extEnv env (bij.invFun b)) φ).mpr h1

private theorem models_qfAxiom1DAux_iff {sig : RelSig} {A : Type}
    (M : RelStruct sig A) (I : PureInterp1D sig)
    (hinf : ∀ n : Nat, Models (pureStruct A) (infAxiom [] n)) :
    (m : Nat) → (hm : m ≤ sig.length) →
    (Models M (qfAxiom1DAux I m hm) ↔
      ∀ (r : Fin sig.length), r.val < m →
        ∀ v : Fin (sig.get r) → A, M.interp r v ↔ Sat (pureStruct A) v (I.rels r))
  | 0, _ => by
      simp only [qfAxiom1DAux, Models, Sat]
      exact ⟨fun _ r hr => absurd hr (Nat.not_lt_zero _), fun _ h => h⟩
  | m + 1, hm => by
      simp only [qfAxiom1DAux, Models, Sat]
      have ih := models_qfAxiom1DAux_iff M I hinf m (Nat.le_of_lt hm)
      simp only [Models] at ih
      rw [ih]
      have hcur : Sat M Fin.elim0 (wrapAll (Formula.and
          (Formula.imp (Formula.rel ⟨m, hm⟩ (fun k => k)) (embedPure sig (qePure (I.rels ⟨m, hm⟩))))
          (Formula.imp (embedPure sig (qePure (I.rels ⟨m, hm⟩))) (Formula.rel ⟨m, hm⟩ (fun k => k))))) ↔
          ∀ v : Fin (sig.get ⟨m, hm⟩) → A, M.interp ⟨m, hm⟩ v ↔ Sat (pureStruct A) v (I.rels ⟨m, hm⟩) := by
        change Models M _ ↔ _
        rw [sat_wrapAll_aux]
        refine forall_congr' (fun v => ?_)
        simp only [Sat]
        rw [sat_embedPure, sat_qePure hinf v (I.rels ⟨m, hm⟩)]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
      rw [hcur]
      constructor
      · rintro ⟨h1, h2⟩ r hr
        by_cases hrm : r.val = m
        · have hrEq : r = ⟨m, hm⟩ := Fin.ext hrm
          rw [hrEq]
          exact h1
        · exact h2 r (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hr) hrm)
      · intro h
        exact ⟨h ⟨m, hm⟩ (Nat.lt_succ_self m),
               fun r hr => h r (Nat.lt_trans hr (Nat.lt_succ_self m))⟩

private theorem infAxiom_to_pure {sig : RelSig} {A : Type} (M : RelStruct sig A)
    (hinf : ∀ n : Nat, Models M (infAxiom sig n)) (n : Nat) :
    Models (pureStruct A) (infAxiom [] n) :=
  (models_infAxiom_iff (pureStruct A) n).mpr ((models_infAxiom_iff M n).mp (hinf n))

private theorem theorem4_qfAxiom1D (sig : RelSig) (I : PureInterp1D sig) :
    IsTotallyCategoricalQF (qfAxiom1D I) ∧ SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) := by
  have hinfNat : ∀ n, Models (pureStruct Nat) (infAxiom [] n) := fun n => models_infAxiom_nat _ n
  have hsatNat : SatisfiesQF (interpStruct1D I Nat) (qfAxiom1D I) :=
    ⟨(models_qfAxiom1DAux_iff (interpStruct1D I Nat) I hinfNat sig.length (Nat.le_refl _)).mpr
        (fun _ _ _ => Iff.rfl),
     fun n => models_infAxiom_nat (interpStruct1D I Nat) n⟩
  refine ⟨⟨⟨Nat, interpStruct1D I Nat, hsatNat⟩, ?_⟩, hsatNat⟩
  intro A B M N ⟨hM, hMinf⟩ ⟨hN, hNinf⟩ ⟨bij⟩
  have hM' := (models_qfAxiom1DAux_iff M I (infAxiom_to_pure M hMinf) sig.length (Nat.le_refl _)).mp hM
  have hN' := (models_qfAxiom1DAux_iff N I (infAxiom_to_pure N hNinf) sig.length (Nat.le_refl _)).mp hN
  refine ⟨{ toBijection := bij, map_rel := fun r v => ?_ }⟩
  rw [hM' r r.isLt v, hN' r r.isLt (fun k => bij.toFun (v k))]
  exact sat_pure_bij bij v (I.rels r)

end OMA.P_mo_258306

open OMA.S_mo_258306 OMA.P_mo_258306 in
theorem OMA.solution : type_of% @OMA.S_mo_258306.main :=
  ⟨theorem1_tcReduction,
   theorem2_decidePureSet,
   theorem3_isValidPureInterp,
   theorem4_qfAxiom1D,
   ⟨(theorem4_qfAxiom1D [2] kInfInterp).1,
    (theorem4_qfAxiom1D [2] kInfInterp).2,
    by simp [interpStruct1D, kInfInterp, Sat],
    by simp [interpStruct1D, kInfInterp, Sat]⟩⟩
