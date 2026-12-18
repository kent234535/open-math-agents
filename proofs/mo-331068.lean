import OMAStatements.S_mo_331068

namespace OMA.S_mo_331068

/-!
Complete first-principles proof for MathOverflow 331068.
All helper definitions and lemmas are `private`; only `OMA.solution` is public.
-/

-- ============================================================================
-- Section 1: Environment and variable-renaming infrastructure
-- ============================================================================

private lemma envCons_val {L : Lang} {M : Struct L} {S : M.Dom → Prop} {n : Nat}
    (y : { x : M.Dom // S x }) (env : Fin n → { x : M.Dom // S x }) :
    (fun i => (envCons y env i).val) = envCons y.val (fun i => (env i).val) := by
  funext i
  cases i with
  | mk j hj =>
    cases j with
    | zero => rfl
    | succ k => rfl

private lemma evalTerm_subStruct {L : Lang} (M : Struct L) (S : M.Dom → Prop)
    (hC : ∀ c, S (M.constInterp c)) {n : Nat}
    (env : Fin n → { x : M.Dom // S x }) (t : Term L n) :
    (evalTerm (subStruct M S hC) env t).val = evalTerm M (fun i => (env i).val) t := by
  cases t with
  | var i => rfl
  | const c => rfl

private theorem elemSub_iff_tvTest (L : Lang) (M : Struct L) (S : M.Dom → Prop) :
    ElemSub M S ↔ TVTest M S := by
  constructor
  · rintro ⟨hC, hSat⟩
    refine ⟨hC, ?_⟩
    intro n φ env henv ⟨x, hx⟩
    let env' : Fin n → { y : M.Dom // S y } := fun i => ⟨env i, henv i⟩
    have hExM : Sat M (Formula.ex φ) (fun i => (env' i).val) := ⟨x, hx⟩
    have hExS : Sat (subStruct M S hC) (Formula.ex φ) env' :=
      (hSat (Formula.ex φ) env').mpr hExM
    rcases hExS with ⟨y, hy⟩
    refine ⟨y.val, y.property, ?_⟩
    have hM := (hSat φ (envCons y env')).mp hy
    have hVal : (fun i => (envCons y env' i).val) = envCons y.val env :=
      envCons_val y env'
    exact hVal ▸ hM
  · rintro ⟨hC, hTV⟩
    refine ⟨hC, ?_⟩
    intro n φ
    induction φ with
    | eq t1 t2 =>
      intro env
      simp only [Sat]
      have h1 := evalTerm_subStruct M S hC env t1
      have h2 := evalTerm_subStruct M S hC env t2
      constructor
      · intro h
        rw [← h1, ← h2]
        exact congrArg Subtype.val h
      · intro h
        apply Subtype.ext
        rw [h1, h2]
        exact h
    | rel r ts =>
      intro env
      change M.relInterp r (fun i => (evalTerm (subStruct M S hC) env (ts i)).val) ↔
        M.relInterp r (fun i => evalTerm M (fun j => (env j).val) (ts i))
      have hArg : (fun i => (evalTerm (subStruct M S hC) env (ts i)).val) =
          (fun i => evalTerm M (fun j => (env j).val) (ts i)) := by
        funext i
        exact evalTerm_subStruct M S hC env (ts i)
      rw [hArg]
    | not φ ih =>
      intro env
      simp only [Sat, ih]
    | and φ ψ ihφ ihψ =>
      intro env
      simp only [Sat, ihφ, ihψ]
    | ex φ ih =>
      intro env
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y.val, ?_⟩
        have hM := (ih (envCons y env)).mp hy
        have hVal : (fun i => (envCons y env i).val) = envCons y.val (fun i => (env i).val) :=
          envCons_val y env
        exact hVal ▸ hM
      · rintro ⟨x, hx⟩
        have hW := hTV φ (fun i => (env i).val) (fun i => (env i).property) ⟨x, hx⟩
        rcases hW with ⟨y, hyS, hySat⟩
        refine ⟨⟨y, hyS⟩, (ih (envCons ⟨y, hyS⟩ env)).mpr ?_⟩
        have hVal : (fun i => (envCons ⟨y, hyS⟩ env i).val) =
            envCons y (fun i => (env i).val) :=
          envCons_val ⟨y, hyS⟩ env
        exact hVal.symm ▸ hySat

private def liftFin {n m : Nat} (f : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
    | ⟨j + 1, hj⟩ =>
      let r := f ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

private def mapTerm {L : Lang} {n m : Nat} (f : Fin n → Fin m) : Term L n → Term L m
  | Term.var i => Term.var (f i)
  | Term.const c => Term.const c

private def mapFormula {L : Lang} : ∀ {n m : Nat}, (Fin n → Fin m) → Formula L n → Formula L m
  | _, _, f, Formula.eq t1 t2 => Formula.eq (mapTerm f t1) (mapTerm f t2)
  | _, _, f, Formula.rel r ts => Formula.rel r (fun i => mapTerm f (ts i))
  | _, _, f, Formula.not φ => Formula.not (mapFormula f φ)
  | _, _, f, Formula.and φ ψ => Formula.and (mapFormula f φ) (mapFormula f ψ)
  | _, _, f, Formula.ex φ => Formula.ex (mapFormula (liftFin f) φ)

private lemma evalTerm_mapTerm {L : Lang} (M : Struct L) {n m : Nat}
    (f : Fin n → Fin m) (env : Fin m → M.Dom) (t : Term L n) :
    evalTerm M env (mapTerm f t) = evalTerm M (fun i => env (f i)) t := by
  cases t with
  | var i => rfl
  | const c => rfl

private lemma envCons_liftFin {α : Type} {n m : Nat} (f : Fin n → Fin m)
    (x : α) (env : Fin m → α) :
    (fun i => envCons x env (liftFin f i)) = envCons x (fun i => env (f i)) := by
  funext i
  cases i with
  | mk j hj =>
    cases j with
    | zero => rfl
    | succ k => rfl

private lemma sat_mapFormula {L : Lang} (M : Struct L) :
    ∀ {n m : Nat} (f : Fin n → Fin m) (φ : Formula L n) (env : Fin m → M.Dom),
      Sat M (mapFormula f φ) env ↔ Sat M φ (fun i => env (f i))
  | _, _, f, Formula.eq t1 t2, env => by
    simp only [mapFormula, Sat, evalTerm_mapTerm]
  | _, _, f, Formula.rel r ts, env => by
    simp only [mapFormula, Sat, evalTerm_mapTerm]
  | _, _, f, Formula.not φ, env => by
    simp only [mapFormula, Sat, sat_mapFormula M f φ env]
  | _, _, f, Formula.and φ ψ, env => by
    simp only [mapFormula, Sat, sat_mapFormula M f φ env, sat_mapFormula M f ψ env]
  | _, _, f, Formula.ex φ, env => by
    simp only [mapFormula, Sat]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have h := (sat_mapFormula M (liftFin f) φ (envCons x env)).mp hx
      rwa [envCons_liftFin] at h
    · rintro ⟨x, hx⟩
      refine ⟨x, (sat_mapFormula M (liftFin f) φ (envCons x env)).mpr ?_⟩
      rwa [envCons_liftFin]

private def appendEnv {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α) :
    Fin (n + m) → α :=
  fun i =>
    if h : i.val < n then
      u ⟨i.val, h⟩
    else
      v ⟨i.val - n, by omega⟩

private lemma appendEnv_left {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α)
    (i : Fin n) :
    appendEnv u v ⟨i.val, by omega⟩ = u i := by
  simp only [appendEnv, i.isLt, dite_true]

private lemma appendEnv_right {α : Type} {n m : Nat} (u : Fin n → α) (v : Fin m → α)
    (j : Fin m) :
    appendEnv u v ⟨n + j.val, by omega⟩ = v j := by
  have h : ¬ (n + j.val < n) := by omega
  simp only [appendEnv, h, dite_false]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private lemma appendEnv_envCons {α : Type} {k m : Nat} (x : α)
    (u : Fin k → α) (v : Fin m → α) (i : Fin ((k + 1) + m)) :
    appendEnv (envCons x u) v i = envCons x (appendEnv u v) ⟨i.val, by omega⟩ := by
  cases i with
  | mk j hj =>
    cases j with
    | zero =>
      simp only [appendEnv, Nat.zero_lt_succ, dite_true, envCons]
    | succ t =>
      by_cases ht : t < k
      · have ht1 : t + 1 < k + 1 := by omega
        simp only [appendEnv, ht1, ht, dite_true, envCons]
      · have ht1 : ¬ (t + 1 < k + 1) := by omega
        simp only [appendEnv, ht1, ht, dite_false, envCons]
        congr 1
        apply Fin.ext
        dsimp only
        omega

-- ============================================================================
-- Section 2: Finite counting formulas `atMostN` and pigeonhole / extraction
-- ============================================================================

private def exN {L : Lang} {n : Nat} : (m : Nat) → Formula L (n + m) → Formula L n
  | 0, ψ => ψ
  | m + 1, ψ => exN m (Formula.ex ψ)

private def prependEnv {α : Type} {n : Nat} :
    ∀ {m : Nat}, (Fin m → α) → (Fin n → α) → Fin (n + m) → α
  | 0, _, env => env
  | _ + 1, f, env => envCons (f ⟨0, Nat.zero_lt_succ _⟩) (prependEnv (fun i => f i.succ) env)

private lemma prependEnv_left {α : Type} {n : Nat} :
    ∀ {m : Nat} (f : Fin m → α) (env : Fin n → α) (i : Fin m),
      prependEnv f env ⟨i.val, by omega⟩ = f i
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, _, _, ⟨0, _⟩ => rfl
  | m + 1, f, env, ⟨j + 1, hj⟩ => by
    change prependEnv (fun t : Fin m => f t.succ) env ⟨j, by omega⟩ = f ⟨j + 1, hj⟩
    rw [prependEnv_left (fun t : Fin m => f t.succ) env ⟨j, Nat.lt_of_succ_lt_succ hj⟩]
    rfl

private lemma prependEnv_right {α : Type} {n : Nat} :
    ∀ {m : Nat} (f : Fin m → α) (env : Fin n → α) (j : Fin n),
      prependEnv f env ⟨m + j.val, by omega⟩ = env j
  | 0, _, env, j => by
    change env ⟨0 + j.val, by omega⟩ = env j
    congr 1
    apply Fin.ext
    dsimp only
    omega
  | m + 1, f, env, j => by
    have hEq : (⟨(m + 1) + j.val, by omega⟩ : Fin (n + (m + 1))) =
        ⟨(m + j.val) + 1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    rw [hEq]
    simpa only [prependEnv, envCons] using
      prependEnv_right (fun t : Fin m => f t.succ) env j

private lemma sat_exN {L : Lang} (M : Struct L) {n : Nat} :
    ∀ {m : Nat} (ψ : Formula L (n + m)) (env : Fin n → M.Dom),
      Sat M (exN m ψ) env ↔ ∃ f : Fin m → M.Dom, Sat M ψ (prependEnv f env)
  | 0, ψ, env => by
    simp only [exN, prependEnv]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | m + 1, ψ, env => by
    rw [exN, sat_exN M (Formula.ex ψ) env]
    constructor
    · rintro ⟨g, x, hx⟩
      refine ⟨envCons x g, ?_⟩
      have hTail : (fun i : Fin m => envCons x g i.succ) = g := by
        funext i
        rfl
      change Sat M ψ (envCons x (prependEnv (fun i : Fin m => envCons x g i.succ) env))
      rwa [hTail]
    · rintro ⟨f, hf⟩
      refine ⟨fun i => f i.succ, f ⟨0, Nat.zero_lt_succ m⟩, ?_⟩
      exact hf

private def conjList {L : Lang} {k : Nat} (hk : 0 < k) : List (Formula L k) → Formula L k
  | [] => Formula.eq (Term.var ⟨0, hk⟩) (Term.var ⟨0, hk⟩)
  | φ :: rest => Formula.and φ (conjList hk rest)

private lemma sat_conjList {L : Lang} (M : Struct L) {k : Nat} (hk : 0 < k)
    (fs : List (Formula L k)) (env : Fin k → M.Dom) :
    Sat M (conjList hk fs) env ↔ ∀ ψ ∈ fs, Sat M ψ env := by
  induction fs with
  | nil =>
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | cons φ rest ih =>
    simp only [conjList, Sat, ih, List.mem_cons]
    constructor
    · rintro ⟨hφ, hrest⟩ ψ (rfl | hmem)
      · exact hφ
      · exact hrest ψ hmem
    · intro h
      exact ⟨h φ (Or.inl rfl), fun ψ hmem => h ψ (Or.inr hmem)⟩

private def finList : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => ⟨0, Nat.zero_lt_succ m⟩ :: (finList m).map Fin.succ

private lemma mem_finList : ∀ {m : Nat} (i : Fin m), i ∈ finList m
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | m + 1, ⟨j + 1, hj⟩ => by
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, mem_finList _, rfl⟩

private def atMostNSatItem {L : Lang} {n N : Nat} (φ : Formula L (n + 1))
    (i : Fin (N + 1)) : Formula L (n + (N + 1)) :=
  mapFormula
    (fun idx : Fin (n + 1) =>
      match idx with
      | ⟨0, _⟩ => ⟨i.val, by omega⟩
      | ⟨j + 1, hj⟩ => ⟨(N + 1) + j, by omega⟩)
    φ

private def atMostNNeqItem (L : Lang) (n N : Nat) (i j : Fin (N + 1)) :
    Formula L (n + (N + 1)) :=
  Formula.not
    (Formula.eq
      (Term.var ⟨i.val, by omega⟩)
      (Term.var ⟨j.val, by omega⟩))

private def atMostN {L : Lang} {n : Nat} (N : Nat) (φ : Formula L (n + 1)) : Formula L n :=
  let m := N + 1
  let hk : 0 < n + m := by omega
  let satFormulas : List (Formula L (n + m)) :=
    (finList m).map (atMostNSatItem φ)
  let neqFormulas : List (Formula L (n + m)) :=
    (finList m).flatMap fun i =>
      (finList m).flatMap fun j =>
        if i.val < j.val then [atMostNNeqItem L n N i j] else []
  Formula.not (exN m (conjList hk (satFormulas ++ neqFormulas)))

private lemma sat_atMostN {L : Lang} (M : Struct L) {n : Nat} (N : Nat)
    (φ : Formula L (n + 1)) (env : Fin n → M.Dom) :
    Sat M (atMostN N φ) env ↔
      ¬ ∃ f : Fin (N + 1) → M.Dom,
          (∀ i j, f i = f j → i = j) ∧ ∀ i, Sat M φ (envCons (f i) env) := by
  unfold atMostN
  simp only [Sat]
  rw [sat_exN]
  apply not_congr
  constructor
  · rintro ⟨f, hf⟩
    rw [sat_conjList] at hf
    refine ⟨f, ?_, ?_⟩
    · intro i j hij
      by_cases hlt : i.val < j.val
      · have hMem :
            atMostNNeqItem L n N i j ∈
            ((finList (N + 1)).flatMap fun a =>
              (finList (N + 1)).flatMap fun b =>
                if a.val < b.val then [atMostNNeqItem L n N a b] else []) := by
          rw [List.mem_flatMap]
          refine ⟨i, mem_finList i, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨j, mem_finList j, ?_⟩
          simp only [hlt, ite_true, List.mem_singleton]
        have hNe := hf _ (List.mem_append_right _ hMem)
        simp only [atMostNNeqItem, Sat, evalTerm, prependEnv_left] at hNe
        exact absurd hij hNe
      · by_cases hgt : j.val < i.val
        · have hMem :
              atMostNNeqItem L n N j i ∈
              ((finList (N + 1)).flatMap fun a =>
                (finList (N + 1)).flatMap fun b =>
                  if a.val < b.val then [atMostNNeqItem L n N a b] else []) := by
            rw [List.mem_flatMap]
            refine ⟨j, mem_finList j, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨i, mem_finList i, ?_⟩
            simp only [hgt, ite_true, List.mem_singleton]
          have hNe := hf _ (List.mem_append_right _ hMem)
          simp only [atMostNNeqItem, Sat, evalTerm, prependEnv_left] at hNe
          exact absurd hij.symm hNe
        · apply Fin.ext
          omega
    · intro i
      have hMem : atMostNSatItem φ i ∈ (finList (N + 1)).map (atMostNSatItem φ) :=
        List.mem_map.mpr ⟨i, mem_finList i, rfl⟩
      have hSat := hf _ (List.mem_append_left _ hMem)
      simp only [atMostNSatItem, sat_mapFormula] at hSat
      have hEnv :
          (fun idx : Fin (n + 1) =>
            prependEnv f env
              (match idx with
               | ⟨0, _⟩ => ⟨i.val, by omega⟩
               | ⟨j + 1, hj⟩ => ⟨(N + 1) + j, by omega⟩)) =
          envCons (f i) env := by
        funext idx
        cases idx with
        | mk t ht =>
          cases t with
          | zero =>
            simp only [envCons, prependEnv_left]
          | succ u =>
            simp only [envCons]
            exact prependEnv_right f env ⟨u, Nat.lt_of_succ_lt_succ ht⟩
      rwa [hEnv] at hSat
  · rintro ⟨f, hinj, hsat⟩
    refine ⟨f, ?_⟩
    rw [sat_conjList]
    intro ψ hψ
    rcases List.mem_append.mp hψ with hLeft | hRight
    · rcases List.mem_map.mp hLeft with ⟨i, _, rfl⟩
      simp only [atMostNSatItem, sat_mapFormula]
      have hEnv :
          (fun idx : Fin (n + 1) =>
            prependEnv f env
              (match idx with
               | ⟨0, _⟩ => ⟨i.val, by omega⟩
               | ⟨j + 1, hj⟩ => ⟨(N + 1) + j, by omega⟩)) =
          envCons (f i) env := by
        funext idx
        cases idx with
        | mk t ht =>
          cases t with
          | zero =>
            simp only [envCons, prependEnv_left]
          | succ u =>
            simp only [envCons]
            exact prependEnv_right f env ⟨u, Nat.lt_of_succ_lt_succ ht⟩
      rw [hEnv]
      exact hsat i
    · rw [List.mem_flatMap] at hRight
      rcases hRight with ⟨i, _, hR1⟩
      rw [List.mem_flatMap] at hR1
      rcases hR1 with ⟨j, _, hR2⟩
      by_cases hlt : i.val < j.val
      · simp only [hlt, ite_true, List.mem_singleton] at hR2
        subst hR2
        simp only [atMostNNeqItem, Sat, evalTerm, prependEnv_left]
        intro heq
        have hij := hinj i j heq
        omega
      · simp only [hlt, ite_false, List.not_mem_nil] at hR2

private lemma list_remove_mem {α : Type} {a : α} {B : List α} (ha : a ∈ B) :
    ∃ B' : List α, B'.length + 1 = B.length ∧ ∀ x, x ∈ B → x ≠ a → x ∈ B' := by
  induction B with
  | nil =>
    cases ha
  | cons b rest ih =>
    by_cases hab : a = b
    · subst hab
      refine ⟨rest, rfl, ?_⟩
      intro x hx hne
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    · rcases List.mem_cons.mp ha with rfl | hrest
      · exact absurd rfl hab
      · rcases ih hrest with ⟨rest', hlen, hsub⟩
        refine ⟨b :: rest', by simp only [List.length_cons]; omega, ?_⟩
        intro x hx hne
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub x hxrest hne)

private lemma pigeonhole_list {α : Type} :
    ∀ {N : Nat} (B : List α) (f : Fin (N + 1) → α),
      B.length ≤ N →
      (∀ i, f i ∈ B) →
      ¬ (∀ i j, f i = f j → i = j)
  | 0, B, f, hlen, hmem, _ => by
    cases B with
    | nil => exact nomatch hmem ⟨0, Nat.zero_lt_succ 0⟩
    | cons _ _ => simp only [List.length_cons] at hlen; omega
  | N + 1, B, f, hlen, hmem, hinj => by
    rcases list_remove_mem (hmem ⟨0, Nat.zero_lt_succ (N + 1)⟩) with ⟨B', hBlen, hBsub⟩
    apply pigeonhole_list B' (fun i : Fin (N + 1) => f i.succ) (by omega)
    · intro i
      apply hBsub (f i.succ) (hmem i.succ)
      intro heq
      have h0 := hinj i.succ ⟨0, Nat.zero_lt_succ (N + 1)⟩ heq
      have hval := congrArg Fin.val h0
      simp only [Fin.val_succ] at hval
      omega
    · intro i j hij
      have h := hinj i.succ j.succ hij
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))

private lemma atMostN_implies_list {α : Type} :
    ∀ (N : Nat) (P : α → Prop),
      (¬ ∃ f : Fin (N + 1) → α, (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i)) →
      ∃ B : List α, ∀ x, P x → x ∈ B
  | 0, P, h => by
    refine ⟨[], ?_⟩
    intro x hx
    exfalso
    apply h
    refine ⟨fun _ => x, ?_, fun _ => hx⟩
    intro i j _
    apply Fin.ext
    omega
  | N + 1, P, h => by
    by_cases hex : ∃ a : α, P a
    · rcases hex with ⟨a, ha⟩
      have hsub :
          ¬ ∃ f : Fin (N + 1) → α,
              (∀ i j, f i = f j → i = j) ∧ ∀ i, P (f i) ∧ f i ≠ a := by
        rintro ⟨f, hinj, hPf⟩
        apply h
        refine ⟨envCons a f, ?_, ?_⟩
        · intro i j hij
          cases i with
          | mk ii hii =>
            cases j with
            | mk jj hjj =>
              cases ii with
              | zero =>
                cases jj with
                | zero => rfl
                | succ j' =>
                  simp only [envCons] at hij
                  exact absurd hij.symm (hPf ⟨j', Nat.lt_of_succ_lt_succ hjj⟩).2
              | succ i' =>
                cases jj with
                | zero =>
                  simp only [envCons] at hij
                  exact absurd hij (hPf ⟨i', Nat.lt_of_succ_lt_succ hii⟩).2
                | succ j' =>
                  simp only [envCons] at hij
                  have heq := hinj ⟨i', Nat.lt_of_succ_lt_succ hii⟩
                    ⟨j', Nat.lt_of_succ_lt_succ hjj⟩ hij
                  apply Fin.ext
                  dsimp only
                  exact congrArg (· + 1) (congrArg Fin.val heq)
        · intro i
          cases i with
          | mk ii hii =>
            cases ii with
            | zero => exact ha
            | succ i' => exact (hPf ⟨i', Nat.lt_of_succ_lt_succ hii⟩).1
      rcases atMostN_implies_list N (fun x => P x ∧ x ≠ a) hsub with ⟨B', hB'⟩
      refine ⟨a :: B', ?_⟩
      intro x hx
      by_cases hxa : x = a
      · subst hxa
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hB' x ⟨hx, hxa⟩)
    · refine ⟨[], ?_⟩
      intro x hx
      exact absurd ⟨x, hx⟩ hex

-- ============================================================================
-- Section 3: Closure properties of `dcl` and `acl`
-- ============================================================================

private lemma mem_dcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) {x : M.Dom} (hx : A x) :
    InDcl M A x := by
  refine ⟨1, Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨1, by omega⟩), fun _ => x, ?_, ?_, ?_⟩
  · intro _
    exact hx
  · rfl
  · intro y hy
    exact hy

private lemma dcl_sub_acl {L : Lang} (M : Struct L) (A : M.Dom → Prop) {x : M.Dom}
    (hx : InDcl M A x) : InAcl M A x := by
  rcases hx with ⟨k, φ, a, ha, hsat, huniq⟩
  refine ⟨k, φ, a, [x], ha, hsat, ?_⟩
  intro y hy
  rw [huniq y hy]
  exact List.mem_singleton_self x

private lemma inDcl_const {L : Lang} (M : Struct L) (A : M.Dom → Prop) (c : L.Const) :
    InDcl M A (M.constInterp c) := by
  refine ⟨0, Formula.eq (Term.var ⟨0, by omega⟩) (Term.const c), Fin.elim0, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · rfl
  · intro y hy
    exact hy

private lemma inAcl_const {L : Lang} (M : Struct L) (A : M.Dom → Prop) (c : L.Const) :
    InAcl M A (M.constInterp c) :=
  dcl_sub_acl M A (inDcl_const M A c)

private lemma acl_mono {L : Lang} (M : Struct L) {A B : M.Dom → Prop}
    (hAB : ∀ x, A x → B x) {x : M.Dom} (hx : InAcl M A x) : InAcl M B x := by
  rcases hx with ⟨k, φ, a, Lst, ha, hsat, hfin⟩
  exact ⟨k, φ, a, Lst, fun i => hAB _ (ha i), hsat, hfin⟩

private lemma dcl_elim_params {L : Lang} (M : Struct L) (A : M.Dom → Prop) :
    ∀ (k m : Nat) (φ : Formula L ((k + m) + 1)) (u : Fin k → M.Dom) (v : Fin m → M.Dom)
      (b : M.Dom),
      (∀ i, InDcl M A (u i)) →
      (∀ j, A (v j)) →
      Sat M φ (envCons b (appendEnv u v)) →
      (∀ x, Sat M φ (envCons x (appendEnv u v)) → x = b) →
      InDcl M A b
  | 0, m, φ, u, v, b, _, hv, hsat, huniq => by
    refine ⟨0 + m, φ, appendEnv u v, ?_, hsat, huniq⟩
    intro i
    have h0 : ¬ (i.val < 0) := by omega
    simp only [appendEnv, h0, dite_false]
    exact hv _
  | k + 1, m, φ, u, v, b, hu, hv, hsat, huniq => by
    rcases hu ⟨0, Nat.zero_lt_succ k⟩ with ⟨r, ψ, p, hpA, hψsat, hψuniq⟩
    let uRest : Fin k → M.Dom := fun i => u i.succ
    let v' : Fin (r + m) → M.Dom := appendEnv p v
    let fPsi : Fin (r + 1) → Fin (((k + (r + m)) + 1) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨j + 1, hj⟩ => ⟨k + j + 2, by omega⟩
    let fPhi : Fin (((k + 1) + m) + 1) → Fin (((k + (r + m)) + 1) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨0, by omega⟩
        | ⟨j + 2, hj⟩ =>
          if hjk : j < k then
            ⟨j + 2, by omega⟩
          else
            ⟨r + j + 2, by omega⟩
    let χ : Formula L ((k + (r + m)) + 1) :=
      Formula.ex (Formula.and (mapFormula fPsi ψ) (mapFormula fPhi φ))
    have hChiIff : ∀ x : M.Dom,
        Sat M χ (envCons x (appendEnv uRest v')) ↔
        Sat M φ (envCons x (appendEnv u v)) := by
      intro x
      simp only [χ, Sat, sat_mapFormula]
      have hPsiEnv : ∀ y : M.Dom,
          (fun idx => envCons y (envCons x (appendEnv uRest v')) (fPsi idx)) =
          envCons y p := by
        intro y
        funext idx
        cases idx with
        | mk t ht =>
          cases t with
          | zero => rfl
          | succ j =>
            simp only [fPsi, envCons]
            rw [appendEnv_right uRest v' ⟨j, by omega⟩]
            exact appendEnv_left p v ⟨j, Nat.lt_of_succ_lt_succ ht⟩
      have hPhiEnv : ∀ y : M.Dom,
          (fun idx => envCons y (envCons x (appendEnv uRest v')) (fPhi idx)) =
          envCons x (appendEnv (envCons y uRest) v) := by
        intro y
        funext idx
        cases idx with
        | mk t ht =>
          cases t with
          | zero => rfl
          | succ t1 =>
            cases t1 with
            | zero =>
              simp only [fPhi, envCons, appendEnv, Nat.zero_lt_succ, dite_true]
            | succ j =>
              by_cases hjk : j < k
              · have hjk1 : j + 1 < k + 1 := by omega
                simp only [fPhi, hjk, hjk1, dite_true, envCons, appendEnv]
              · have hjk1 : ¬ (j + 1 < k + 1) := by omega
                have hkr : ¬ (r + j < k) := by omega
                have hrr : ¬ (r + j - k < r) := by omega
                simp only [fPhi, hjk, hjk1, hkr, hrr, dite_false, envCons, appendEnv, v']
                congr 1
                apply Fin.ext
                dsimp only
                omega
      have hUeq : envCons (u ⟨0, Nat.zero_lt_succ k⟩) uRest = u := by
        funext i
        cases i with
        | mk t ht =>
          cases t with
          | zero => rfl
          | succ j => rfl
      constructor
      · rintro ⟨y, hyPsi, hyPhi⟩
        rw [hPsiEnv y] at hyPsi
        rw [hPhiEnv y] at hyPhi
        have hyEq := hψuniq y hyPsi
        subst hyEq
        rwa [hUeq] at hyPhi
      · intro hxPhi
        refine ⟨u ⟨0, Nat.zero_lt_succ k⟩, ?_, ?_⟩
        · rw [hPsiEnv]
          exact hψsat
        · rw [hPhiEnv, hUeq]
          exact hxPhi
    apply dcl_elim_params M A k (r + m) χ uRest v' b
    · intro i
      exact hu i.succ
    · intro j
      by_cases hjr : j.val < r
      · simp only [v', appendEnv, hjr, dite_true]
        exact hpA _
      · simp only [v', appendEnv, hjr, dite_false]
        exact hv _
    · exact (hChiIff b).mpr hsat
    · intro x hx
      exact huniq x ((hChiIff x).mp hx)

private lemma dcl_idem {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) :
    InDcl M (InDcl M A) x ↔ InDcl M A x := by
  constructor
  · rintro ⟨k, φ, a, ha, hsat, huniq⟩
    have hEq : appendEnv a (Fin.elim0 : Fin 0 → M.Dom) = a := by
      funext i
      have hi : i.val < k := i.isLt
      simp only [appendEnv, hi, dite_true]
      rfl
    apply dcl_elim_params M A k 0 φ a Fin.elim0 x ha (fun j => Fin.elim0 j)
    · rwa [hEq]
    · intro y hy
      rw [hEq] at hy
      exact huniq y hy
  · intro hx
    exact mem_dcl M (InDcl M A) hx

private lemma acl_elim_params {L : Lang} (M : Struct L) (A : M.Dom → Prop) :
    ∀ (k m : Nat) (φ : Formula L ((k + m) + 1)) (u : Fin k → M.Dom) (v : Fin m → M.Dom)
      (B : List M.Dom) (b : M.Dom),
      (∀ i, InAcl M A (u i)) →
      (∀ j, A (v j)) →
      Sat M φ (envCons b (appendEnv u v)) →
      (∀ x, Sat M φ (envCons x (appendEnv u v)) → x ∈ B) →
      InAcl M A b
  | 0, m, φ, u, v, B, b, _, hv, hsat, hfin => by
    refine ⟨0 + m, φ, appendEnv u v, B, ?_, hsat, hfin⟩
    intro i
    have h0 : ¬ (i.val < 0) := by omega
    simp only [appendEnv, h0, dite_false]
    exact hv _
  | k + 1, m, φ, u, v, B, b, hu, hv, hsat, hfin => by
    classical
    rcases hu ⟨0, Nat.zero_lt_succ k⟩ with ⟨r, ψ, p, C, hpA, hψsat, hψfin⟩
    let uRest : Fin k → M.Dom := fun i => u i.succ
    let v' : Fin (r + m) → M.Dom := appendEnv p v
    let fPsi : Fin (r + 1) → Fin (((k + (r + m)) + 1) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨j + 1, hj⟩ => ⟨k + j + 2, by omega⟩
    let fPhi : Fin (((k + 1) + m) + 1) → Fin (((k + (r + m)) + 1) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨1, by omega⟩
        | ⟨1, _⟩ => ⟨0, by omega⟩
        | ⟨j + 2, hj⟩ =>
          if hjk : j < k then
            ⟨j + 2, by omega⟩
          else
            ⟨r + j + 2, by omega⟩
    let fBound : Fin ((k + 1) + m) → Fin (((k + (r + m)) + 1) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨j + 1, hj⟩ =>
          if hjk : j < k then
            ⟨j + 2, by omega⟩
          else
            ⟨r + j + 2, by omega⟩
    let boundF : Formula L ((k + 1) + m) := atMostN B.length φ
    let χ : Formula L ((k + (r + m)) + 1) :=
      Formula.ex
        (Formula.and
          (mapFormula fPsi ψ)
          (Formula.and (mapFormula fBound boundF) (mapFormula fPhi φ)))
    have hPsiEnv : ∀ x y : M.Dom,
        (fun idx => envCons y (envCons x (appendEnv uRest v')) (fPsi idx)) =
        envCons y p := by
      intro x y
      funext idx
      cases idx with
      | mk t ht =>
        cases t with
        | zero => rfl
        | succ j =>
          simp only [fPsi, envCons]
          rw [appendEnv_right uRest v' ⟨j, by omega⟩]
          exact appendEnv_left p v ⟨j, Nat.lt_of_succ_lt_succ ht⟩
    have hPhiEnv : ∀ x y : M.Dom,
        (fun idx => envCons y (envCons x (appendEnv uRest v')) (fPhi idx)) =
        envCons x (appendEnv (envCons y uRest) v) := by
      intro x y
      funext idx
      cases idx with
      | mk t ht =>
        cases t with
        | zero => rfl
        | succ t1 =>
          cases t1 with
          | zero =>
            simp only [fPhi, envCons, appendEnv, Nat.zero_lt_succ, dite_true]
          | succ j =>
            by_cases hjk : j < k
            · have hjk1 : j + 1 < k + 1 := by omega
              simp only [fPhi, hjk, hjk1, dite_true, envCons, appendEnv]
            · have hjk1 : ¬ (j + 1 < k + 1) := by omega
              have hkr : ¬ (r + j < k) := by omega
              have hrr : ¬ (r + j - k < r) := by omega
              simp only [fPhi, hjk, hjk1, hkr, hrr, dite_false, envCons, appendEnv, v']
              congr 1
              apply Fin.ext
              dsimp only
              omega
    have hBoundEnv : ∀ x y : M.Dom,
        (fun idx => envCons y (envCons x (appendEnv uRest v')) (fBound idx)) =
        appendEnv (envCons y uRest) v := by
      intro x y
      funext idx
      cases idx with
      | mk t ht =>
        cases t with
        | zero =>
          simp only [fBound, envCons, appendEnv, Nat.zero_lt_succ, dite_true]
        | succ j =>
          by_cases hjk : j < k
          · have hjk1 : j + 1 < k + 1 := by omega
            simp only [fBound, hjk, hjk1, dite_true, envCons, appendEnv]
          · have hjk1 : ¬ (j + 1 < k + 1) := by omega
            have hkr : ¬ (r + j < k) := by omega
            have hrr : ¬ (r + j - k < r) := by omega
            simp only [fBound, hjk, hjk1, hkr, hrr, dite_false, envCons, appendEnv, v']
            congr 1
            apply Fin.ext
            dsimp only
            omega
    have hUeq : envCons (u ⟨0, Nat.zero_lt_succ k⟩) uRest = u := by
      funext i
      cases i with
      | mk t ht =>
        cases t with
        | zero => rfl
        | succ j => rfl
    have hChiSat : Sat M χ (envCons b (appendEnv uRest v')) := by
      simp only [χ, Sat, sat_mapFormula]
      refine ⟨u ⟨0, Nat.zero_lt_succ k⟩, ?_, ?_, ?_⟩
      · rw [hPsiEnv]
        exact hψsat
      · rw [hBoundEnv, hUeq]
        rw [sat_atMostN]
        rintro ⟨f, hinj, hfsat⟩
        exact pigeonhole_list B f (Nat.le_refl _) (fun i => hfin (f i) (hfsat i)) hinj
      · rw [hPhiEnv, hUeq]
        exact hsat
    let listFor : M.Dom → List M.Dom := fun y =>
      if h : Sat M boundF (appendEnv (envCons y uRest) v) then
        Classical.choose
          (atMostN_implies_list B.length
            (fun x => Sat M φ (envCons x (appendEnv (envCons y uRest) v)))
            ((sat_atMostN M B.length φ (appendEnv (envCons y uRest) v)).mp h))
      else
        []
    let B' : List M.Dom := C.flatMap listFor
    have hChiFin : ∀ x, Sat M χ (envCons x (appendEnv uRest v')) → x ∈ B' := by
      intro x hx
      simp only [χ, Sat, sat_mapFormula] at hx
      rcases hx with ⟨y, hyPsi, hyBound, hyPhi⟩
      rw [hPsiEnv] at hyPsi
      rw [hBoundEnv] at hyBound
      rw [hPhiEnv] at hyPhi
      rw [List.mem_flatMap]
      refine ⟨y, hψfin y hyPsi, ?_⟩
      simp only [listFor, hyBound, dite_true]
      exact Classical.choose_spec
        (atMostN_implies_list B.length
          (fun z => Sat M φ (envCons z (appendEnv (envCons y uRest) v)))
          ((sat_atMostN M B.length φ (appendEnv (envCons y uRest) v)).mp hyBound))
        x hyPhi
    apply acl_elim_params M A k (r + m) χ uRest v' B' b
    · intro i
      exact hu i.succ
    · intro j
      by_cases hjr : j.val < r
      · simp only [v', appendEnv, hjr, dite_true]
        exact hpA _
      · simp only [v', appendEnv, hjr, dite_false]
        exact hv _
    · exact hChiSat
    · exact hChiFin

private lemma acl_idem {L : Lang} (M : Struct L) (A : M.Dom → Prop) (x : M.Dom) :
    InAcl M (InAcl M A) x ↔ InAcl M A x := by
  constructor
  · rintro ⟨k, φ, a, B, ha, hsat, hfin⟩
    have hEq : appendEnv a (Fin.elim0 : Fin 0 → M.Dom) = a := by
      funext i
      have hi : i.val < k := i.isLt
      simp only [appendEnv, hi, dite_true]
      rfl
    apply acl_elim_params M A k 0 φ a Fin.elim0 B x ha (fun j => Fin.elim0 j)
    · rwa [hEq]
    · intro y hy
      rw [hEq] at hy
      exact hfin y hy
  · intro hx
    exact dcl_sub_acl M (InAcl M A) (mem_dcl M (InAcl M A) hx)

-- ============================================================================
-- Section 4: Elementary substructures are algebraically closed, and automorphisms
-- ============================================================================

private lemma filter_sub_list {α : Type} (S : α → Prop) (B : List α) :
    ∃ C : List α, (∀ x ∈ C, S x) ∧ (∀ x ∈ B, S x → x ∈ C) := by
  induction B with
  | nil =>
    exact ⟨[], ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h _ => False.elim (List.not_mem_nil h)⟩⟩
  | cons b rest ih =>
    rcases ih with ⟨C, hCS, hBC⟩
    by_cases hb : S b
    · refine ⟨b :: C, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hb
        · exact hCS x hmem
      · intro x hx hxS
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hBC x hmem hxS)
    · refine ⟨C, hCS, ?_⟩
      intro x hx hxS
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd hxS hb
      · exact hBC x hmem hxS

private lemma elemSub_acl_eq {L : Lang} (M : Struct L) (S : M.Dom → Prop)
    (hElem : ElemSub M S) (b : M.Dom) :
    InAcl M S b ↔ S b := by
  constructor
  · intro hAcl
    rcases hAcl with ⟨k, φ, a, B, ha, hsat, hfin⟩
    rcases filter_sub_list S B with ⟨C, hCS, hBC⟩
    apply Classical.byContradiction
    intro hbNotS
    let m := C.length
    let cEnv : Fin m → M.Dom := fun j => C.get j
    let fPhi : Fin (k + 1) → Fin ((k + m) + 1) :=
      fun idx =>
        match idx with
        | ⟨0, _⟩ => ⟨0, by omega⟩
        | ⟨j + 1, hj⟩ => ⟨j + 1, by omega⟩
    let neqs : List (Formula L ((k + m) + 1)) :=
      (finList m).map fun j =>
        Formula.not (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨k + j.val + 1, by omega⟩))
    let ψ : Formula L ((k + m) + 1) :=
      Formula.and (mapFormula fPhi φ) (conjList (by omega) neqs)
    have hPhiEnv : ∀ x : M.Dom,
        (fun idx => envCons x (appendEnv a cEnv) (fPhi idx)) = envCons x a := by
      intro x
      funext idx
      cases idx with
      | mk t ht =>
        cases t with
        | zero => rfl
        | succ j =>
          simp only [fPhi, envCons]
          exact appendEnv_left a cEnv ⟨j, Nat.lt_of_succ_lt_succ ht⟩
    have hEx : ∃ x : M.Dom, Sat M ψ (envCons x (appendEnv a cEnv)) := by
      refine ⟨b, ?_, ?_⟩
      · rw [sat_mapFormula, hPhiEnv]
        exact hsat
      · rw [sat_conjList]
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨j, _, rfl⟩
        simp only [Sat, evalTerm, envCons]
        rw [appendEnv_right a cEnv j]
        intro hEq
        have hMemC : b ∈ C := by
          rw [hEq]
          exact List.get_mem C j
        exact hbNotS (hCS b hMemC)
    have hTV := (elemSub_iff_tvTest L M S).mp hElem
    have hEnvS : ∀ i : Fin (k + m), S (appendEnv a cEnv i) := by
      intro i
      by_cases hik : i.val < k
      · simp only [appendEnv, hik, dite_true]
        exact ha _
      · simp only [appendEnv, hik, dite_false]
        exact hCS _ (List.get_mem C _)
    rcases hTV.2 ψ (appendEnv a cEnv) hEnvS hEx with ⟨y, hyS, hyPhi, hyNeqs⟩
    rw [sat_mapFormula, hPhiEnv] at hyPhi
    have hyB : y ∈ B := hfin y hyPhi
    have hyC : y ∈ C := hBC y hyB hyS
    rcases List.mem_iff_get.mp hyC with ⟨j, hj⟩
    rw [sat_conjList] at hyNeqs
    have hMemNeq :
        Formula.not (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨k + j.val + 1, by omega⟩)) ∈
          neqs :=
      List.mem_map.mpr ⟨j, mem_finList j, rfl⟩
    have hNe := hyNeqs _ hMemNeq
    simp only [Sat, evalTerm, envCons] at hNe
    rw [appendEnv_right a cEnv j] at hNe
    exact hNe hj.symm
  · intro hb
    exact dcl_sub_acl M S (mem_dcl M S hb)

private lemma aut_evalTerm {L : Lang} {M : Struct L} (σ : Aut M) {n : Nat}
    (env : Fin n → M.Dom) (t : Term L n) :
    σ.toFun (evalTerm M env t) = evalTerm M (fun i => σ.toFun (env i)) t := by
  cases t with
  | var i => rfl
  | const c => exact σ.map_const c

private lemma aut_inj {L : Lang} {M : Struct L} (σ : Aut M) {x y : M.Dom}
    (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rwa [σ.left_inv, σ.left_inv] at this

private lemma aut_sat {L : Lang} {M : Struct L} (σ : Aut M) :
    ∀ {n : Nat} (φ : Formula L n) (env : Fin n → M.Dom),
      Sat M φ (fun i => σ.toFun (env i)) ↔ Sat M φ env
  | _, Formula.eq t1 t2, env => by
    simp only [Sat, ← aut_evalTerm]
    exact ⟨fun h => aut_inj σ h, fun h => congrArg σ.toFun h⟩
  | _, Formula.rel r ts, env => by
    simp only [Sat, ← aut_evalTerm]
    exact σ.map_rel r (fun i => evalTerm M env (ts i))
  | _, Formula.not φ, env => by
    simp only [Sat, aut_sat σ φ env]
  | _, Formula.and φ ψ, env => by
    simp only [Sat, aut_sat σ φ env, aut_sat σ ψ env]
  | _, Formula.ex φ, env => by
    simp only [Sat]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨σ.invFun x, ?_⟩
      apply (aut_sat σ φ (envCons (σ.invFun x) env)).mp
      have hEq : (fun i => σ.toFun (envCons (σ.invFun x) env i)) =
          envCons x (fun i => σ.toFun (env i)) := by
        funext i
        cases i with
        | mk j hj =>
          cases j with
          | zero => exact σ.right_inv x
          | succ t => rfl
      rwa [hEq]
    · rintro ⟨x, hx⟩
      refine ⟨σ.toFun x, ?_⟩
      have hEq : envCons (σ.toFun x) (fun i => σ.toFun (env i)) =
          (fun i => σ.toFun (envCons x env i)) := by
        funext i
        cases i with
        | mk j hj =>
          cases j with
          | zero => rfl
          | succ t => rfl
      rw [hEq]
      exact (aut_sat σ φ (envCons x env)).mpr hx

private lemma aut_fixes_dcl {L : Lang} (M : Struct L) (A : M.Dom → Prop) (σ : Aut M)
    (hFix : ∀ a, A a → σ.toFun a = a) (b : M.Dom) (hb : InDcl M A b) :
    σ.toFun b = b := by
  rcases hb with ⟨k, φ, a, ha, hsat, huniq⟩
  apply huniq (σ.toFun b)
  have hEq : envCons (σ.toFun b) a = (fun i => σ.toFun (envCons b a i)) := by
    funext i
    cases i with
    | mk j hj =>
      cases j with
      | zero => rfl
      | succ t => exact (hFix (a ⟨t, Nat.lt_of_succ_lt_succ hj⟩) (ha _)).symm
  rw [hEq]
  exact (aut_sat σ φ (envCons b a)).mpr hsat

-- ============================================================================
-- Section 5: Skolemization vs Property (*), and Strongly Minimal Theorem
-- ============================================================================

private lemma hasSkolem_implies {L : Lang} (M : Struct L) (hSk : HasSkolem M) :
    HasAlgSkolem M ∧ ∀ A x, InDcl M A x ↔ InAcl M A x := by
  have hEq : ∀ A x, InDcl M A x ↔ InAcl M A x := by
    intro A x
    constructor
    · exact dcl_sub_acl M A
    · intro hxAcl
      have hAclDcl : InAcl M (InDcl M A) x :=
        acl_mono M (fun _ hy => mem_dcl M A hy) hxAcl
      exact (elemSub_acl_eq M (InDcl M A) (hSk A) x).mp hAclDcl
  refine ⟨?_, hEq⟩
  intro A
  have hFun : InAcl M A = InDcl M A := by
    funext x
    exact propext (hEq A x).symm
  rw [hFun]
  exact hSk A

private lemma hasAlgSkolem_iff_minimal {L : Lang} (M : Struct L) :
    HasAlgSkolem M ↔
      ∀ A : M.Dom → Prop,
        ElemSub M (InAcl M A) ∧
        ∀ N : M.Dom → Prop, ElemSub M N → (∀ a, A a → N a) → ∀ x, InAcl M A x → N x := by
  constructor
  · intro hAlg A
    refine ⟨hAlg A, ?_⟩
    intro N hElem hAN x hx
    exact (elemSub_acl_eq M N hElem x).mp (acl_mono M hAN hx)
  · intro h A
    exact (h A).1

private lemma stronglyMinimal_hasAlgSkolem {L : Lang} (M : Struct L)
    (hSM : IsStronglyMinimal M) (hInf : IsInfinite (InAcl M (fun _ => False))) :
    HasAlgSkolem M := by
  intro A
  rw [elemSub_iff_tvTest]
  refine ⟨fun c => inAcl_const M A c, ?_⟩
  intro n φ env henv ⟨x0, hx0⟩
  rcases hSM.2 φ env with ⟨B, hFin⟩ | ⟨B, hCofin⟩
  · refine ⟨x0, ?_, hx0⟩
    have hxAcl : InAcl M (InAcl M A) x0 := ⟨n, φ, env, B, henv, hx0, hFin⟩
    exact (acl_idem M A x0).mp hxAcl
  · rcases hInf B with ⟨y, hyAcl0, hyNotB⟩
    have hySat : Sat M φ (envCons y env) :=
      Classical.byContradiction fun hNot => hyNotB (hCofin y hNot)
    exact ⟨y, acl_mono M (fun _ hF => False.elim hF) hyAcl0, hySat⟩

-- ============================================================================
-- Section 6: Constant expansion of strongly minimal structures
-- ============================================================================

private def collectFin : ∀ {k : Nat}, (Fin k → List Nat) → List Nat
  | 0, _ => []
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ ++ collectFin (fun i => f i.succ)

private lemma mem_collectFin :
    ∀ {k : Nat} (f : Fin k → List Nat) (i : Fin k) {x : Nat},
      x ∈ f i → x ∈ collectFin f
  | 0, _, i, _, _ => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩, _, hx => List.mem_append_left _ hx
  | _ + 1, f, ⟨j + 1, hj⟩, _, hx =>
    List.mem_append_right _
      (mem_collectFin (fun t => f t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hx)

private def termConsts {L : Lang} {n : Nat} : Term (expandLang L) n → List Nat
  | Term.var _ => []
  | Term.const (Sum.inl _) => []
  | Term.const (Sum.inr idx) => [idx]

private def formulaConsts {L : Lang} : ∀ {n : Nat}, Formula (expandLang L) n → List Nat
  | _, Formula.eq t1 t2 => termConsts t1 ++ termConsts t2
  | _, Formula.rel _ ts => collectFin (fun i => termConsts (ts i))
  | _, Formula.not φ => formulaConsts φ
  | _, Formula.and φ ψ => formulaConsts φ ++ formulaConsts ψ
  | _, Formula.ex φ => formulaConsts φ

private def findIdx (idx : Nat) : (cs : List Nat) → idx ∈ cs → Fin cs.length
  | [], h => nomatch h
  | a :: rest, h =>
    if heq : idx = a then
      ⟨0, Nat.zero_lt_succ rest.length⟩
    else
      let r := findIdx idx rest (by
        rcases List.mem_cons.mp h with rfl | hrest
        · exact absurd rfl heq
        · exact hrest)
      ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

private lemma get_findIdx (idx : Nat) :
    ∀ (cs : List Nat) (h : idx ∈ cs), cs.get (findIdx idx cs h) = idx
  | [], h => nomatch h
  | a :: rest, h => by
    unfold findIdx
    split
    · rename_i heq
      exact heq.symm
    · exact get_findIdx idx rest _

private def transTerm {L : Lang} {n : Nat} (cs : List Nat) :
    (t : Term (expandLang L) n) → (∀ idx ∈ termConsts t, idx ∈ cs) → Term L (n + cs.length)
  | Term.var i, _ => Term.var ⟨i.val, by omega⟩
  | Term.const (Sum.inl k), _ => Term.const k
  | Term.const (Sum.inr idx), h =>
    let pos := findIdx idx cs (h idx (List.mem_singleton_self idx))
    Term.var ⟨n + pos.val, by omega⟩

private def transFormula {L : Lang} (cs : List Nat) :
    ∀ {n : Nat} (φ : Formula (expandLang L) n),
      (∀ idx ∈ formulaConsts φ, idx ∈ cs) → Formula L (n + cs.length)
  | _, Formula.eq t1 t2, h =>
    Formula.eq
      (transTerm cs t1 (fun idx hi => h idx (List.mem_append_left _ hi)))
      (transTerm cs t2 (fun idx hi => h idx (List.mem_append_right _ hi)))
  | _, Formula.rel r ts, h =>
    Formula.rel r (fun i =>
      transTerm cs (ts i) (fun idx hi => h idx (mem_collectFin _ i hi)))
  | _, Formula.not φ, h =>
    Formula.not (transFormula cs φ h)
  | _, Formula.and φ ψ, h =>
    Formula.and
      (transFormula cs φ (fun idx hi => h idx (List.mem_append_left _ hi)))
      (transFormula cs ψ (fun idx hi => h idx (List.mem_append_right _ hi)))
  | n, Formula.ex φ, h =>
    Formula.ex
      (mapFormula (fun i : Fin ((n + 1) + cs.length) => ⟨i.val, by omega⟩)
        (transFormula cs φ h))

private lemma evalTerm_transTerm {L : Lang} (M : Struct L) (c : Nat → M.Dom)
    {n : Nat} (cs : List Nat) (env : Fin n → M.Dom)
    (t : Term (expandLang L) n) (ht : ∀ idx ∈ termConsts t, idx ∈ cs) :
    evalTerm M (appendEnv env (fun j => c (cs.get j))) (transTerm cs t ht) =
    evalTerm (expandStruct M c) env t := by
  cases t with
  | var i =>
    simp only [transTerm, evalTerm, appendEnv_left]
  | const s =>
    cases s with
    | inl k => rfl
    | inr idx =>
      simp only [transTerm, evalTerm, expandStruct]
      rw [appendEnv_right env (fun j => c (cs.get j))
        (findIdx idx cs (ht idx (List.mem_singleton_self idx)))]
      rw [get_findIdx]

private lemma sat_transFormula {L : Lang} (M : Struct L) (c : Nat → M.Dom) (cs : List Nat) :
    ∀ {n : Nat} (φ : Formula (expandLang L) n)
      (hφ : ∀ idx ∈ formulaConsts φ, idx ∈ cs) (env : Fin n → M.Dom),
      Sat M (transFormula cs φ hφ) (appendEnv env (fun j => c (cs.get j))) ↔
      Sat (expandStruct M c) φ env
  | _, Formula.eq t1 t2, _, env => by
    simp only [transFormula, Sat, evalTerm_transTerm]
    exact Iff.rfl
  | _, Formula.rel r ts, _, env => by
    simp only [transFormula, Sat, expandStruct, evalTerm_transTerm]
  | _, Formula.not φ, hφ, env => by
    simp only [transFormula, Sat, sat_transFormula M c cs φ hφ env]
  | _, Formula.and φ ψ, hφ, env => by
    simp only [transFormula, Sat,
      sat_transFormula M c cs φ (fun idx hi => hφ idx (List.mem_append_left _ hi)) env,
      sat_transFormula M c cs ψ (fun idx hi => hφ idx (List.mem_append_right _ hi)) env]
  | n, Formula.ex φ, hφ, env => by
    have hφ' : ∀ idx ∈ formulaConsts φ, idx ∈ cs := hφ
    simp only [transFormula, Sat]
    constructor
    · rintro ⟨x, hx⟩
      rw [sat_mapFormula] at hx
      refine ⟨x, (sat_transFormula M c cs φ hφ' (envCons x env)).mp ?_⟩
      have hEq :
          (fun i : Fin ((n + 1) + cs.length) =>
            envCons x (appendEnv env (fun j => c (cs.get j))) ⟨i.val, by omega⟩) =
          appendEnv (envCons x env) (fun j => c (cs.get j)) := by
        funext i
        exact (appendEnv_envCons x env (fun j => c (cs.get j)) i).symm
      exact hEq ▸ hx
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rw [sat_mapFormula]
      have hEq :
          (fun i : Fin ((n + 1) + cs.length) =>
            envCons x (appendEnv env (fun j => c (cs.get j))) ⟨i.val, by omega⟩) =
          appendEnv (envCons x env) (fun j => c (cs.get j)) := by
        funext i
        exact (appendEnv_envCons x env (fun j => c (cs.get j)) i).symm
      exact hEq.symm ▸ (sat_transFormula M c cs φ hφ' (envCons x env)).mpr hx

private lemma expandStruct_stronglyMinimal_and_algSkolem {L : Lang} (M : Struct L)
    (c : Nat → M.Dom) (hSM : IsStronglyMinimal M) (hc : ∀ i j, c i = c j → i = j) :
    IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c) := by
  have hSMExp : IsStronglyMinimal (expandStruct M c) := by
    refine ⟨hSM.1, ?_⟩
    intro k φ a
    let cs := formulaConsts φ
    let ψ : Formula L ((k + cs.length) + 1) :=
      mapFormula (fun i : Fin ((k + 1) + cs.length) => ⟨i.val, by omega⟩)
        (transFormula cs φ (fun _ hi => hi))
    let p : Fin cs.length → M.Dom := fun j => c (cs.get j)
    have hEquiv : ∀ x : M.Dom,
        Sat (expandStruct M c) φ (envCons x a) ↔
        Sat M ψ (envCons x (appendEnv a p)) := by
      intro x
      simp only [ψ, sat_mapFormula]
      have hEq :
          (fun i : Fin ((k + 1) + cs.length) =>
            envCons x (appendEnv a p) ⟨i.val, by omega⟩) =
          appendEnv (envCons x a) p := by
        funext i
        exact (appendEnv_envCons x a p i).symm
      rw [hEq]
      exact (sat_transFormula M c cs φ (fun _ hi => hi) (envCons x a)).symm
    rcases hSM.2 ψ (appendEnv a p) with ⟨B, hFin⟩ | ⟨B, hCofin⟩
    · left
      exact ⟨B, fun x hx => hFin x ((hEquiv x).mp hx)⟩
    · right
      exact ⟨B, fun x hx => hCofin x (fun h => hx ((hEquiv x).mpr h))⟩
  have hInfAcl : IsInfinite (InAcl (expandStruct M c) (fun _ => False)) := by
    intro B
    apply Classical.byContradiction
    intro hAll
    have hMem : ∀ i : Fin (B.length + 1), c i.val ∈ B := by
      intro i
      apply Classical.byContradiction
      intro hNot
      apply hAll
      refine ⟨c i.val, ?_, hNot⟩
      exact inAcl_const (expandStruct M c) (fun _ => False) (Sum.inr i.val)
    exact pigeonhole_list B (fun i : Fin (B.length + 1) => c i.val) (Nat.le_refl _) hMem
      (fun i j hij => Fin.ext (hc i.val j.val hij))
  exact ⟨hSMExp, stronglyMinimal_hasAlgSkolem (expandStruct M c) hSMExp hInfAcl⟩

-- ============================================================================
-- Section 7: Concrete separation 1 — Pure infinite equality `(Nat, =)`
-- ============================================================================

private def pureLang : Lang where
  Rel _ := Empty
  Const := Empty

private def pureNatStruct : Struct pureLang where
  Dom := Nat
  relInterp r := Empty.elim r
  constInterp c := Empty.elim c

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private lemma le_listMax : ∀ {B : List Nat} {x : Nat}, x ∈ B → x ≤ listMax B
  | [], _, h => nomatch h
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax hrest) (Nat.le_max_right _ _)

private lemma listMax_succ_not_mem (B : List Nat) : listMax B + 1 ∉ B := by
  intro h
  have hle := le_listMax h
  omega

private def tupleToList : ∀ {k : Nat}, (Fin k → Nat) → List Nat
  | 0, _ => []
  | _ + 1, a => a ⟨0, Nat.zero_lt_succ _⟩ :: tupleToList (fun i => a i.succ)

private lemma mem_tupleToList :
    ∀ {k : Nat} (a : Fin k → Nat) (i : Fin k), a i ∈ tupleToList a
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, a, ⟨j + 1, hj⟩ =>
    List.mem_cons_of_mem _ (mem_tupleToList (fun t => a t.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩)

private def swapNat (x y z : Nat) : Nat :=
  if z = x then y else if z = y then x else z

private lemma swapNat_left (x y : Nat) : swapNat x y x = y := by
  unfold swapNat
  simp only [ite_true]

private lemma swapNat_other {x y z : Nat} (h1 : z ≠ x) (h2 : z ≠ y) :
    swapNat x y z = z := by
  unfold swapNat
  simp only [h1, h2, ite_false]

private lemma swapNat_invol (x y z : Nat) : swapNat x y (swapNat x y z) = z := by
  unfold swapNat
  by_cases hzx : z = x
  · subst hzx
    by_cases hxy : z = y
    · subst hxy; simp
    · have hyx : y ≠ z := fun h => hxy h.symm
      simp [hyx]
  · by_cases hzy : z = y
    · subst hzy
      simp [hzx]
    · simp [hzx, hzy]

private def swapAut (x y : Nat) : Aut pureNatStruct where
  toFun := swapNat x y
  invFun := swapNat x y
  left_inv := swapNat_invol x y
  right_inv := swapNat_invol x y
  map_const c := Empty.elim c
  map_rel r := Empty.elim r

private lemma pureNat_stronglyMinimal : IsStronglyMinimal pureNatStruct := by
  refine ⟨fun B => ⟨listMax B + 1, trivial, listMax_succ_not_mem B⟩, ?_⟩
  intro k φ a
  let B : List Nat := tupleToList a
  let z0 : Nat := listMax B + 1
  have hz0 : z0 ∉ B := listMax_succ_not_mem B
  have hSame : ∀ x : Nat, x ∉ B →
      (Sat pureNatStruct φ (envCons (x : pureNatStruct.Dom) a) ↔
       Sat pureNatStruct φ (envCons (z0 : pureNatStruct.Dom) a)) := by
    intro x hx
    have hEq : envCons (x : pureNatStruct.Dom) a =
        (fun i => (swapAut z0 x).toFun (envCons (z0 : pureNatStruct.Dom) a i)) := by
      funext i
      cases i with
      | mk j hj =>
        cases j with
        | zero =>
          exact (swapNat_left z0 x).symm
        | succ t =>
          have hMem : (a ⟨t, Nat.lt_of_succ_lt_succ hj⟩ : Nat) ∈ B := mem_tupleToList a _
          have h1 : (a ⟨t, Nat.lt_of_succ_lt_succ hj⟩ : Nat) ≠ z0 := fun h => hz0 (h ▸ hMem)
          have h2 : (a ⟨t, Nat.lt_of_succ_lt_succ hj⟩ : Nat) ≠ x := fun h => hx (h ▸ hMem)
          exact (swapNat_other h1 h2).symm
    exact hEq.symm ▸ aut_sat (swapAut z0 x) φ (envCons (z0 : pureNatStruct.Dom) a)
  by_cases hzSat : Sat pureNatStruct φ (envCons (z0 : pureNatStruct.Dom) a)
  · right
    refine ⟨B, ?_⟩
    intro x hxNot
    exact Classical.byContradiction fun hxNotB => hxNot ((hSame x hxNotB).mpr hzSat)
  · left
    refine ⟨B, ?_⟩
    intro x hxSat
    exact Classical.byContradiction fun hxNotB => hzSat ((hSame x hxNotB).mp hxSat)

private lemma pureNat_not_hasAlgSkolem : ¬ HasAlgSkolem pureNatStruct := by
  intro hAlg
  have hTV := (elemSub_iff_tvTest pureLang pureNatStruct
    (InAcl pureNatStruct (fun _ => False))).mp (hAlg (fun _ => False))
  have hEx : ∃ x : pureNatStruct.Dom,
      Sat pureNatStruct (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨0, by omega⟩))
        (envCons x Fin.elim0) :=
    ⟨(0 : Nat), rfl⟩
  rcases hTV.2 (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨0, by omega⟩))
      Fin.elim0 (fun i => Fin.elim0 i) hEx with ⟨b, hbAcl, _⟩
  rcases hbAcl with ⟨k, φ, a, B, ha, hsat, hfin⟩
  have hAll : ∀ y : Nat, y ∈ (B : List Nat) := by
    intro y
    apply hfin y
    have hEq : envCons (y : pureNatStruct.Dom) a =
        (fun i => (swapAut b y).toFun (envCons b a i)) := by
      funext i
      cases i with
      | mk j hj =>
        cases j with
        | zero =>
          exact (swapNat_left b y).symm
        | succ t =>
          exact False.elim (ha ⟨t, Nat.lt_of_succ_lt_succ hj⟩)
    exact hEq.symm ▸ (aut_sat (swapAut b y) φ (envCons b a)).mpr hsat
  exact listMax_succ_not_mem B (hAll (listMax B + 1))

-- ============================================================================
-- Section 8: Concrete separation 2 — Paired universe `(Nat, {P_n})`
-- ============================================================================

private def pairLang : Lang where
  Rel
    | 1 => Nat
    | _ => Empty
  Const := Empty

private def pairRelInterp : ∀ {k : Nat}, pairLang.Rel k → (Fin k → Nat) → Prop
  | 0 => fun r _ => Empty.elim r
  | 1 => fun (n : Nat) v => v ⟨0, by omega⟩ = 2 * n ∨ v ⟨0, by omega⟩ = 2 * n + 1
  | _ + 2 => fun r _ => Empty.elim r

private def pairStruct : Struct pairLang where
  Dom := Nat
  relInterp := pairRelInterp
  constInterp c := Empty.elim c

private lemma pairStruct_hasAlgSkolem : HasAlgSkolem pairStruct := by
  intro A
  have hAllAcl : ∀ x : Nat, InAcl pairStruct A x := by
    intro x
    let r : pairLang.Rel 1 := x / 2
    let φ : Formula pairLang 1 := Formula.rel (k := 1) r (fun _ => Term.var ⟨0, by omega⟩)
    refine ⟨0, φ, Fin.elim0, ([2 * (x / 2), 2 * (x / 2) + 1] : List Nat),
      fun i => Fin.elim0 i, ?_, ?_⟩
    · change x = 2 * (x / 2) ∨ x = 2 * (x / 2) + 1
      omega
    · intro y hy
      change y = 2 * (x / 2) ∨ y = 2 * (x / 2) + 1 at hy
      rcases hy with h0 | h1
      · rw [h0]
        exact List.mem_cons_self
      · rw [h1]
        exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [elemSub_iff_tvTest]
  refine ⟨fun c => Empty.elim c, ?_⟩
  intro n φ env _ ⟨x, hx⟩
  exact ⟨x, hAllAcl x, hx⟩

private def swapPairFun (x : Nat) : Nat :=
  if x % 2 = 0 then x + 1 else x - 1

private lemma swapPairFun_invol (x : Nat) : swapPairFun (swapPairFun x) = x := by
  unfold swapPairFun
  by_cases h : x % 2 = 0
  · have h1 : (x + 1) % 2 ≠ 0 := by omega
    simp only [h, ite_true, h1, ite_false]
    omega
  · have h1 : (x - 1) % 2 = 0 := by omega
    simp only [h, ite_false, h1, ite_true]
    omega

private lemma swapPairFun_pair (x n : Nat) :
    (swapPairFun x = 2 * n ∨ swapPairFun x = 2 * n + 1) ↔
    (x = 2 * n ∨ x = 2 * n + 1) := by
  unfold swapPairFun
  by_cases h : x % 2 = 0
  · simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    omega

private def swapPairAut : Aut pairStruct where
  toFun := swapPairFun
  invFun := swapPairFun
  left_inv := swapPairFun_invol
  right_inv := swapPairFun_invol
  map_const c := Empty.elim c
  map_rel {k} r v := by
    cases k with
    | zero => exact Empty.elim r
    | succ k' =>
      cases k' with
      | zero => exact swapPairFun_pair (v ⟨0, by omega⟩) r
      | succ _ => exact Empty.elim r

private lemma pairStruct_not_hasSkolem : ¬ HasSkolem pairStruct := by
  intro hSk
  have hTV := (elemSub_iff_tvTest pairLang pairStruct
    (InDcl pairStruct (fun _ => False))).mp (hSk (fun _ => False))
  have hEx : ∃ x : pairStruct.Dom,
      Sat pairStruct (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨0, by omega⟩))
        (envCons x Fin.elim0) :=
    ⟨(0 : Nat), rfl⟩
  rcases hTV.2 (Formula.eq (Term.var ⟨0, by omega⟩) (Term.var ⟨0, by omega⟩))
      Fin.elim0 (fun i => Fin.elim0 i) hEx with ⟨b, hbDcl, _⟩
  have hFix : swapPairFun b = b :=
    aut_fixes_dcl pairStruct (fun _ => False) swapPairAut (fun _ hF => False.elim hF) b hbDcl
  have hNe : ∀ x : Nat, swapPairFun x ≠ x := by
    intro x
    unfold swapPairFun
    by_cases h : x % 2 = 0
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega
  exact hNe b hFix

end OMA.S_mo_331068

open OMA.S_mo_331068

theorem OMA.solution : type_of% @OMA.S_mo_331068.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact elemSub_iff_tvTest
  · intro L M A
    exact ⟨fun _ hx => mem_dcl M A hx, fun _ hx => dcl_sub_acl M A hx,
      dcl_idem M A, acl_idem M A⟩
  · exact fun _ M S hElem => elemSub_acl_eq M S hElem
  · exact fun _ M A σ hFix => aut_fixes_dcl M A σ hFix
  · exact fun _ M hSk => hasSkolem_implies M hSk
  · exact fun _ M => hasAlgSkolem_iff_minimal M
  · exact fun _ M hSM hInf => stronglyMinimal_hasAlgSkolem M hSM hInf
  · exact fun _ M c hSM hc => expandStruct_stronglyMinimal_and_algSkolem M c hSM hc
  · have hExp := expandStruct_stronglyMinimal_and_algSkolem pureNatStruct id
      pureNat_stronglyMinimal (fun _ _ h => h)
    exact ⟨pureLang, pureNatStruct, id, pureNat_stronglyMinimal,
      pureNat_not_hasAlgSkolem, hExp.1, hExp.2⟩
  · exact ⟨pairLang, pairStruct, pairStruct_hasAlgSkolem, pairStruct_not_hasSkolem⟩
