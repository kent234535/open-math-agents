import OMAStatements.S_mo_501698

namespace OMA.P_mo_501698

open OMA.S_mo_501698

/-! ### 1. First-Order Arithmetic Reducibility, Join, and Substitution -/

private def liftTerm : ArithTerm → ArithTerm
  | .var k => .var (k + 1)
  | .zero => .zero
  | .succ t => .succ (liftTerm t)
  | .add t₁ t₂ => .add (liftTerm t₁) (liftTerm t₂)
  | .mul t₁ t₂ => .mul (liftTerm t₁) (liftTerm t₂)
  | .pow2 t => .pow2 (liftTerm t)

private theorem evalTerm_liftTerm (env : Nat → Nat) (v : Nat) :
    ∀ t : ArithTerm, evalTerm (extendEnv env v) (liftTerm t) = evalTerm env t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg (· + 1) (evalTerm_liftTerm env v t)
  | .add t₁ t₂ => by
      dsimp only [liftTerm, evalTerm]
      rw [evalTerm_liftTerm env v t₁, evalTerm_liftTerm env v t₂]
  | .mul t₁ t₂ => by
      dsimp only [liftTerm, evalTerm]
      rw [evalTerm_liftTerm env v t₁, evalTerm_liftTerm env v t₂]
  | .pow2 t => by
      dsimp only [liftTerm, evalTerm]
      rw [evalTerm_liftTerm env v t]

private def substOracle (ψ : ArithForm) : ArithForm → ArithForm
  | .eq t₁ t₂ => .eq t₁ t₂
  | .oracle t => .ex (.and (.eq (.var 0) (liftTerm t)) ψ)
  | .neg φ => .neg (substOracle ψ φ)
  | .and φ₁ φ₂ => .and (substOracle ψ φ₁) (substOracle ψ φ₂)
  | .or φ₁ φ₂ => .or (substOracle ψ φ₁) (substOracle ψ φ₂)
  | .ex φ => .ex (substOracle ψ φ)

private theorem evalForm_substOracle {x y : Cantor} {ψ : ArithForm}
    (hψ : ∀ (n : Nat) (env : Nat → Nat), y n = true ↔ evalForm x (extendEnv env n) ψ) :
    ∀ (φ : ArithForm) (env : Nat → Nat),
      evalForm x env (substOracle ψ φ) ↔ evalForm y env φ
  | .eq _ _, _ => Iff.rfl
  | .oracle t, env => by
      dsimp only [substOracle, evalForm]
      constructor
      · rintro ⟨v, hv, hsat⟩
        dsimp only [evalTerm, extendEnv] at hv
        rw [evalTerm_liftTerm] at hv
        rw [hv] at hsat
        exact (hψ (evalTerm env t) env).mpr hsat
      · intro hy
        refine ⟨evalTerm env t, ?_, (hψ (evalTerm env t) env).mp hy⟩
        dsimp only [evalTerm, extendEnv]
        rw [evalTerm_liftTerm]
  | .neg φ, env =>
      not_congr (evalForm_substOracle hψ φ env)
  | .and φ₁ φ₂, env =>
      and_congr (evalForm_substOracle hψ φ₁ env) (evalForm_substOracle hψ φ₂ env)
  | .or φ₁ φ₂, env =>
      or_congr (evalForm_substOracle hψ φ₁ env) (evalForm_substOracle hψ φ₂ env)
  | .ex φ, env =>
      exists_congr (fun v => evalForm_substOracle hψ φ (extendEnv env v))

private theorem arithLe_refl (x : Cantor) : ArithLe x x :=
  ⟨.oracle (.var 0), fun _ _ => Iff.rfl⟩

private theorem arithLe_trans {x y z : Cantor} (hxy : ArithLe x y) (hyz : ArithLe y z) :
    ArithLe x z := by
  rcases hxy with ⟨φ, hφ⟩
  rcases hyz with ⟨ψ, hψ⟩
  refine ⟨substOracle ψ φ, fun n env => ?_⟩
  exact (hφ n env).trans (evalForm_substOracle hψ φ (extendEnv env n)).symm

private theorem arithEquiv_symm {x y : Cantor} (h : ArithEquiv x y) : ArithEquiv y x :=
  ⟨h.2, h.1⟩

private theorem arithLe_join_left (x y : Cantor) : ArithLe x (arithJoin x y) := by
  refine ⟨.oracle (.add (.var 0) (.var 0)), fun n env => ?_⟩
  dsimp only [evalForm, evalTerm, extendEnv, arithJoin]
  have hmod : (n + n) % 2 = 0 := by omega
  have hdiv : (n + n) / 2 = n := by omega
  rw [if_pos hmod, hdiv]

private theorem arithLe_join_right (x y : Cantor) : ArithLe y (arithJoin x y) := by
  refine ⟨.oracle (.succ (.add (.var 0) (.var 0))), fun n env => ?_⟩
  dsimp only [evalForm, evalTerm, extendEnv, arithJoin]
  have hmod : (n + n + 1) % 2 ≠ 0 := by omega
  have hdiv : (n + n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

private theorem arithLe_join_lub {x y z : Cantor}
    (hx : ArithLe x z) (hy : ArithLe y z) : ArithLe (arithJoin x y) z := by
  rcases hx with ⟨φx, hφx⟩
  rcases hy with ⟨φy, hφy⟩
  refine ⟨.ex (.or (.and (.eq (.var 1) (.add (.var 0) (.var 0))) φx)
                   (.and (.eq (.var 1) (.succ (.add (.var 0) (.var 0)))) φy)), fun n env => ?_⟩
  dsimp only [evalForm, evalTerm, extendEnv, arithJoin]
  by_cases hmod : n % 2 = 0
  · rw [if_pos hmod]
    constructor
    · intro hxn
      refine ⟨n / 2, Or.inl ⟨by omega, (hφx (n / 2) (extendEnv env n)).mp hxn⟩⟩
    · rintro ⟨k, ⟨heq, hsat⟩ | ⟨heq, _⟩⟩
      · have hk : k = n / 2 := by omega
        rw [hk] at hsat
        exact (hφx (n / 2) (extendEnv env n)).mpr hsat
      · omega
  · rw [if_neg hmod]
    constructor
    · intro hyn
      refine ⟨n / 2, Or.inr ⟨by omega, (hφy (n / 2) (extendEnv env n)).mp hyn⟩⟩
    · rintro ⟨k, ⟨heq, _⟩ | ⟨heq, hsat⟩⟩
      · omega
      · have hk : k = n / 2 := by omega
        rw [hk] at hsat
        exact (hφy (n / 2) (extendEnv env n)).mpr hsat

/-! ### 2. Countable Enumeration of `ArithForm` and Arithmetic Diagonalization -/

private def pair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
      match unpair n with
      | (0, b) => (b + 1, 0)
      | (a + 1, b) => (a, b + 1)

private theorem pair_succ_zero (a : Nat) : pair (a + 1) 0 = pair 0 a + 1 := by
  unfold pair
  have h1 : (a + 1 + 0) * (a + 1 + 0 + 1) = a * (a + 1) + 2 * (a + 1) := by
    have : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by
      rw [Nat.mul_comm (a + 1) (a + 2), Nat.add_mul]
    simpa only [Nat.add_zero] using this
  rw [h1, Nat.add_zero, Nat.zero_add, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  omega

private theorem pair_succ_right (a b : Nat) : pair a (b + 1) = pair (a + 1) b + 1 := by
  unfold pair
  have h1 : a + (b + 1) = a + 1 + b := by omega
  rw [h1]; omega

private theorem unpair_pair_aux : ∀ (s a b : Nat), a + b = s → unpair (pair a b) = (a, b)
  | 0, 0, 0, _ => rfl
  | 0, _ + 1, _, h => by omega
  | 0, 0, _ + 1, h => by omega
  | s + 1, a, 0, h => by
      cases a with
      | zero => omega
      | succ a' =>
        rw [pair_succ_zero]
        unfold unpair
        rw [unpair_pair_aux s 0 a' (by omega)]
  | s + 1, a, b + 1, h => by
      rw [pair_succ_right]
      unfold unpair
      rw [unpair_pair_aux (s + 1) (a + 1) b (by omega)]
termination_by s a b _ => (s, b)

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) :=
  unpair_pair_aux (a + b) a b rfl

private theorem le_pair_fst (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have h1 : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
    cases h : a + b with
    | zero => omega
    | succ k =>
      have : 2 * (k + 1) ≤ (k + 1) * (k + 2) := by
        rw [Nat.mul_comm (k + 1) (k + 2)]
        exact Nat.mul_le_mul_right (k + 1) (by omega : 2 ≤ k + 2)
      omega
  omega

private theorem le_pair_snd (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

private def encodeTerm : ArithTerm → Nat
  | .var k => 6 * k
  | .zero => 1
  | .succ t => 6 * encodeTerm t + 2
  | .add t₁ t₂ => 6 * pair (encodeTerm t₁) (encodeTerm t₂) + 3
  | .mul t₁ t₂ => 6 * pair (encodeTerm t₁) (encodeTerm t₂) + 4
  | .pow2 t => 6 * encodeTerm t + 5

private def decodeTermAux : Nat → Nat → ArithTerm
  | 0, _ => .zero
  | fuel + 1, n =>
      match n % 6 with
      | 0 => .var (n / 6)
      | 1 => .zero
      | 2 => .succ (decodeTermAux fuel (n / 6))
      | 3 =>
          let p := unpair (n / 6)
          .add (decodeTermAux fuel p.1) (decodeTermAux fuel p.2)
      | 4 =>
          let p := unpair (n / 6)
          .mul (decodeTermAux fuel p.1) (decodeTermAux fuel p.2)
      | _ => .pow2 (decodeTermAux fuel (n / 6))

private theorem decodeTermAux_encodeTerm : ∀ (t : ArithTerm) (fuel : Nat),
    encodeTerm t < fuel → decodeTermAux fuel (encodeTerm t) = t
  | _, 0, h => by omega
  | .var k, _ + 1, _ => by
      dsimp only [encodeTerm, decodeTermAux]
      have hmod : (6 * k) % 6 = 0 := by omega
      have hdiv : (6 * k) / 6 = k := by omega
      rw [hmod, hdiv]; rfl
  | .zero, _ + 1, _ => rfl
  | .succ t, fuel + 1, h => by
      dsimp only [encodeTerm] at h ⊢
      unfold decodeTermAux
      have hmod : (6 * encodeTerm t + 2) % 6 = 2 := by omega
      have hdiv : (6 * encodeTerm t + 2) / 6 = encodeTerm t := by omega
      rw [hmod, hdiv]
      exact congrArg ArithTerm.succ (decodeTermAux_encodeTerm t fuel (by omega))
  | .add t₁ t₂, fuel + 1, h => by
      dsimp only [encodeTerm] at h ⊢
      unfold decodeTermAux
      have hmod : (6 * pair (encodeTerm t₁) (encodeTerm t₂) + 3) % 6 = 3 := by omega
      have hdiv : (6 * pair (encodeTerm t₁) (encodeTerm t₂) + 3) / 6 =
          pair (encodeTerm t₁) (encodeTerm t₂) := by omega
      rw [hmod, hdiv, unpair_pair]
      have h1 : encodeTerm t₁ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_fst (encodeTerm t₁) (encodeTerm t₂)) (by omega)
      have h2 : encodeTerm t₂ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_snd (encodeTerm t₁) (encodeTerm t₂)) (by omega)
      dsimp only
      rw [decodeTermAux_encodeTerm t₁ fuel h1, decodeTermAux_encodeTerm t₂ fuel h2]; rfl
  | .mul t₁ t₂, fuel + 1, h => by
      dsimp only [encodeTerm] at h ⊢
      unfold decodeTermAux
      have hmod : (6 * pair (encodeTerm t₁) (encodeTerm t₂) + 4) % 6 = 4 := by omega
      have hdiv : (6 * pair (encodeTerm t₁) (encodeTerm t₂) + 4) / 6 =
          pair (encodeTerm t₁) (encodeTerm t₂) := by omega
      rw [hmod, hdiv, unpair_pair]
      have h1 : encodeTerm t₁ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_fst (encodeTerm t₁) (encodeTerm t₂)) (by omega)
      have h2 : encodeTerm t₂ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_snd (encodeTerm t₁) (encodeTerm t₂)) (by omega)
      dsimp only
      rw [decodeTermAux_encodeTerm t₁ fuel h1, decodeTermAux_encodeTerm t₂ fuel h2]; rfl
  | .pow2 t, fuel + 1, h => by
      dsimp only [encodeTerm] at h ⊢
      unfold decodeTermAux
      have hmod : (6 * encodeTerm t + 5) % 6 = 5 := by omega
      have hdiv : (6 * encodeTerm t + 5) / 6 = encodeTerm t := by omega
      rw [hmod, hdiv]
      exact congrArg ArithTerm.pow2 (decodeTermAux_encodeTerm t fuel (by omega))

private def enumTerm (n : Nat) : ArithTerm :=
  decodeTermAux (n + 1) n

private theorem enumTerm_encodeTerm (t : ArithTerm) : enumTerm (encodeTerm t) = t :=
  decodeTermAux_encodeTerm t (encodeTerm t + 1) (Nat.lt_succ_self _)

private def encodeForm : ArithForm → Nat
  | .eq t₁ t₂ => 6 * pair (encodeTerm t₁) (encodeTerm t₂)
  | .oracle t => 6 * encodeTerm t + 1
  | .neg φ => 6 * encodeForm φ + 2
  | .and φ₁ φ₂ => 6 * pair (encodeForm φ₁) (encodeForm φ₂) + 3
  | .or φ₁ φ₂ => 6 * pair (encodeForm φ₁) (encodeForm φ₂) + 4
  | .ex φ => 6 * encodeForm φ + 5

private def decodeFormAux : Nat → Nat → ArithForm
  | 0, _ => .eq .zero .zero
  | fuel + 1, n =>
      match n % 6 with
      | 0 =>
          let p := unpair (n / 6)
          .eq (enumTerm p.1) (enumTerm p.2)
      | 1 => .oracle (enumTerm (n / 6))
      | 2 => .neg (decodeFormAux fuel (n / 6))
      | 3 =>
          let p := unpair (n / 6)
          .and (decodeFormAux fuel p.1) (decodeFormAux fuel p.2)
      | 4 =>
          let p := unpair (n / 6)
          .or (decodeFormAux fuel p.1) (decodeFormAux fuel p.2)
      | _ => .ex (decodeFormAux fuel (n / 6))

private theorem decodeFormAux_encodeForm : ∀ (φ : ArithForm) (fuel : Nat),
    encodeForm φ < fuel → decodeFormAux fuel (encodeForm φ) = φ
  | _, 0, h => by omega
  | .eq t₁ t₂, _ + 1, _ => by
      dsimp only [encodeForm, decodeFormAux]
      have hmod : (6 * pair (encodeTerm t₁) (encodeTerm t₂)) % 6 = 0 := by omega
      have hdiv : (6 * pair (encodeTerm t₁) (encodeTerm t₂)) / 6 =
          pair (encodeTerm t₁) (encodeTerm t₂) := by omega
      rw [hmod, hdiv, unpair_pair]
      dsimp only
      rw [enumTerm_encodeTerm, enumTerm_encodeTerm]; rfl
  | .oracle t, _ + 1, _ => by
      dsimp only [encodeForm, decodeFormAux]
      have hmod : (6 * encodeTerm t + 1) % 6 = 1 := by omega
      have hdiv : (6 * encodeTerm t + 1) / 6 = encodeTerm t := by omega
      rw [hmod, hdiv, enumTerm_encodeTerm]; rfl
  | .neg φ, fuel + 1, h => by
      dsimp only [encodeForm] at h ⊢
      unfold decodeFormAux
      have hmod : (6 * encodeForm φ + 2) % 6 = 2 := by omega
      have hdiv : (6 * encodeForm φ + 2) / 6 = encodeForm φ := by omega
      rw [hmod, hdiv]
      exact congrArg ArithForm.neg (decodeFormAux_encodeForm φ fuel (by omega))
  | .and φ₁ φ₂, fuel + 1, h => by
      dsimp only [encodeForm] at h ⊢
      unfold decodeFormAux
      have hmod : (6 * pair (encodeForm φ₁) (encodeForm φ₂) + 3) % 6 = 3 := by omega
      have hdiv : (6 * pair (encodeForm φ₁) (encodeForm φ₂) + 3) / 6 =
          pair (encodeForm φ₁) (encodeForm φ₂) := by omega
      rw [hmod, hdiv, unpair_pair]
      have h1 : encodeForm φ₁ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_fst (encodeForm φ₁) (encodeForm φ₂)) (by omega)
      have h2 : encodeForm φ₂ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_snd (encodeForm φ₁) (encodeForm φ₂)) (by omega)
      dsimp only
      rw [decodeFormAux_encodeForm φ₁ fuel h1, decodeFormAux_encodeForm φ₂ fuel h2]; rfl
  | .or φ₁ φ₂, fuel + 1, h => by
      dsimp only [encodeForm] at h ⊢
      unfold decodeFormAux
      have hmod : (6 * pair (encodeForm φ₁) (encodeForm φ₂) + 4) % 6 = 4 := by omega
      have hdiv : (6 * pair (encodeForm φ₁) (encodeForm φ₂) + 4) / 6 =
          pair (encodeForm φ₁) (encodeForm φ₂) := by omega
      rw [hmod, hdiv, unpair_pair]
      have h1 : encodeForm φ₁ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_fst (encodeForm φ₁) (encodeForm φ₂)) (by omega)
      have h2 : encodeForm φ₂ < fuel :=
        Nat.lt_of_le_of_lt (le_pair_snd (encodeForm φ₁) (encodeForm φ₂)) (by omega)
      dsimp only
      rw [decodeFormAux_encodeForm φ₁ fuel h1, decodeFormAux_encodeForm φ₂ fuel h2]; rfl
  | .ex φ, fuel + 1, h => by
      dsimp only [encodeForm] at h ⊢
      unfold decodeFormAux
      have hmod : (6 * encodeForm φ + 5) % 6 = 5 := by omega
      have hdiv : (6 * encodeForm φ + 5) / 6 = encodeForm φ := by omega
      rw [hmod, hdiv]
      exact congrArg ArithForm.ex (decodeFormAux_encodeForm φ fuel (by omega))

private def enumForm (n : Nat) : ArithForm :=
  decodeFormAux (n + 1) n

private theorem enumForm_encodeForm (φ : ArithForm) : enumForm (encodeForm φ) = φ :=
  decodeFormAux_encodeForm φ (encodeForm φ + 1) (Nat.lt_succ_self _)

private noncomputable def arithDiag (c : Cantor) : Cantor :=
  fun n => @decide (¬ evalForm c (extendEnv (fun _ => 0) n) (enumForm n)) (Classical.propDecidable _)

private theorem not_arithLe_arithDiag (c : Cantor) : ¬ ArithLe (arithDiag c) c := by
  rintro ⟨φ, hφ⟩
  let n := encodeForm φ
  have h1 : arithDiag c n = true ↔ evalForm c (extendEnv (fun _ => 0) n) φ :=
    hφ n (fun _ => 0)
  have h2 : arithDiag c n = true ↔ ¬ evalForm c (extendEnv (fun _ => 0) n) φ := by
    unfold arithDiag
    rw [@decide_eq_true_iff _ (Classical.propDecidable _), enumForm_encodeForm]
  have hnot : ¬ evalForm c (extendEnv (fun _ => 0) n) φ :=
    fun hp => (h2.mp (h1.mpr hp)) hp
  exact hnot (h1.mp (h2.mpr hnot))

private theorem exists_strict_upper (c : Cantor) :
    ∃ y : Cantor, ArithLe c y ∧ ¬ ArithLe y c := by
  refine ⟨arithJoin c (arithDiag c), arithLe_join_left c (arithDiag c), ?_⟩
  intro hle
  exact not_arithLe_arithDiag c (arithLe_trans (arithLe_join_right c (arithDiag c)) hle)

/-! ### 3. Perfect Trees: Uncountability and Escape from Arithmetic Lower Cones -/

private theorem prefix_closed_append (T : PerfectTree) :
    ∀ (t s : List Bool), T.mem (s ++ t) = true → T.mem s = true
  | [], s, h => by rw [List.append_nil] at h; exact h
  | b :: rest, s, h => by
      have h' : T.mem ((s ++ [b]) ++ rest) = true := by
        rw [List.append_assoc, List.singleton_append]; exact h
      exact T.prefix_closed s b (prefix_closed_append T rest (s ++ [b]) h')

private theorem prefixOf_length (x : Cantor) : ∀ n : Nat, (prefixOf x n).length = n
  | 0 => rfl
  | n + 1 => by
      dsimp only [prefixOf]
      rw [List.length_append, List.length_singleton, prefixOf_length x n]

private theorem prefixOf_getElem (x : Cantor) :
    ∀ (n k : Nat) (hk : k < (prefixOf x n).length), (prefixOf x n)[k]'hk = x k
  | 0, _, hk => by
      simp [prefixOf] at hk
  | n + 1, k, hk => by
      have hlen : (prefixOf x n).length = n := prefixOf_length x n
      have hk' : k < n + 1 := by
        rw [prefixOf_length] at hk; exact hk
      dsimp only [prefixOf] at hk ⊢
      by_cases hlt : k < n
      · rw [List.getElem_append_left (by omega)]
        exact prefixOf_getElem x n k (by omega)
      · have heq : k = n := by omega
        subst heq
        rw [List.getElem_append_right (by omega)]
        have h0 : k - (prefixOf x k).length = 0 := by omega
        simp [h0]

private noncomputable def diagNode (T : PerfectTree) (g : Nat → Cantor) :
    Nat → { s : List Bool // T.mem s = true }
  | 0 => ⟨[], T.nonempty⟩
  | n + 1 =>
      let prev := diagNode T g n
      let t := Classical.choose (T.perfect prev.val prev.property)
      let ht := Classical.choose_spec (T.perfect prev.val prev.property)
      let b := !(g n (prev.val ++ t).length)
      ⟨prev.val ++ t ++ [b], by
        cases hb : b with
        | false => exact ht.1
        | true => exact ht.2⟩

private theorem diagNode_step (T : PerfectTree) (g : Nat → Cantor) (n : Nat) :
    ∃ t : List Bool,
      (diagNode T g (n + 1)).val =
        (diagNode T g n).val ++ t ++ [!(g n ((diagNode T g n).val ++ t).length)] :=
  ⟨Classical.choose (T.perfect (diagNode T g n).val (diagNode T g n).property), rfl⟩

private theorem diagNode_prefix (T : PerfectTree) (g : Nat → Cantor) :
    ∀ {n m : Nat}, n ≤ m → ∃ ext : List Bool, (diagNode T g m).val = (diagNode T g n).val ++ ext := by
  intro n m hnm
  induction hnm with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step m' _ ih =>
      rcases ih with ⟨ext, hext⟩
      rcases diagNode_step T g m' with ⟨t, ht⟩
      refine ⟨ext ++ t ++ [!(g m' ((diagNode T g m').val ++ t).length)], ?_⟩
      rw [ht, hext]
      simp only [List.append_assoc]

private theorem diagNode_length_ge (T : PerfectTree) (g : Nat → Cantor) :
    ∀ n : Nat, n ≤ (diagNode T g n).val.length
  | 0 => Nat.le_refl 0
  | n + 1 => by
      have ih := diagNode_length_ge T g n
      rcases diagNode_step T g n with ⟨t, ht⟩
      rw [ht, List.length_append, List.length_append, List.length_singleton]
      omega

private theorem diagNode_getElem_eq (T : PerfectTree) (g : Nat → Cantor)
    {n m k : Nat} (hn : k < (diagNode T g n).val.length)
    (hm : k < (diagNode T g m).val.length) :
    (diagNode T g n).val[k]'hn = (diagNode T g m).val[k]'hm := by
  by_cases hnm : n ≤ m
  · rcases diagNode_prefix T g hnm with ⟨ext, hext⟩
    have htr : ∀ (l1 l2 : List Bool) (h : l1 = l2) (h1 : k < l1.length) (h2 : k < l2.length),
        l1[k]'h1 = l2[k]'h2 := by
      intro l1 l2 h; subst h; intro _ _; rfl
    rw [htr (diagNode T g m).val ((diagNode T g n).val ++ ext) hext hm (by rw [← hext]; exact hm)]
    rw [List.getElem_append_left hn]
  · have hmn : m ≤ n := by omega
    rcases diagNode_prefix T g hmn with ⟨ext, hext⟩
    have htr : ∀ (l1 l2 : List Bool) (h : l1 = l2) (h1 : k < l1.length) (h2 : k < l2.length),
        l1[k]'h1 = l2[k]'h2 := by
      intro l1 l2 h; subst h; intro _ _; rfl
    rw [htr (diagNode T g n).val ((diagNode T g m).val ++ ext) hext hn (by rw [← hext]; exact hn)]
    rw [List.getElem_append_left hm]

private theorem perfectTree_uncountable (T : PerfectTree) (g : Nat → Cantor) :
    ∃ x : Cantor, IsBranch T x ∧ ∀ n : Nat, x ≠ g n := by
  let x : Cantor := fun k =>
    (diagNode T g (k + 1)).val[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (diagNode_length_ge T g (k + 1)))
  refine ⟨x, ?_, ?_⟩
  · intro n
    have hlen : n ≤ (diagNode T g n).val.length := diagNode_length_ge T g n
    have htake : prefixOf x n = (diagNode T g n).val.take n := by
      apply List.ext_getElem
      · rw [prefixOf_length, List.length_take]; omega
      · intro k h1 h2
        rw [prefixOf_getElem, List.getElem_take]
        have hk : k < (diagNode T g n).val.length := by
          rw [prefixOf_length] at h1; omega
        exact diagNode_getElem_eq T g _ hk
    have hsplit : (diagNode T g n).val = prefixOf x n ++ (diagNode T g n).val.drop n := by
      rw [htake, List.take_append_drop]
    have hmem : T.mem (prefixOf x n ++ (diagNode T g n).val.drop n) = true := by
      rw [← hsplit]; exact (diagNode T g n).property
    exact prefix_closed_append T ((diagNode T g n).val.drop n) (prefixOf x n) hmem
  · intro n hxeq
    rcases diagNode_step T g n with ⟨t, ht⟩
    let L := ((diagNode T g n).val ++ t).length
    have hLlt : L < (diagNode T g (n + 1)).val.length := by
      rw [ht, List.length_append, List.length_singleton]; omega
    have hxL : x L = (diagNode T g (n + 1)).val[L]'hLlt :=
      diagNode_getElem_eq T g _ hLlt
    have hval : (diagNode T g (n + 1)).val[L]'hLlt = !(g n L) := by
      have htr : ∀ (l1 l2 : List Bool) (h : l1 = l2) (h1 : L < l1.length) (h2 : L < l2.length),
          l1[L]'h1 = l2[L]'h2 := by
        intro l1 l2 h; subst h; intro _ _; rfl
      rw [htr _ _ ht hLlt (by rw [← ht]; exact hLlt)]
      rw [List.getElem_append_right (Nat.le_refl L)]
      simp [L]
    have hcontra : (!(g n L)) = g n L := by
      rw [← hval, ← hxL, hxeq]
    cases hg : g n L <;> rw [hg] at hcontra <;> exact Bool.noConfusion hcontra

private theorem perfectTree_escape_arithLe (T : PerfectTree) (c : Cantor) :
    ∃ x : Cantor, IsBranch T x ∧ ¬ ArithLe x c := by
  let g : Nat → Cantor := fun n k =>
    @decide (evalForm c (extendEnv (fun _ => 0) k) (enumForm n)) (Classical.propDecidable _)
  rcases perfectTree_uncountable T g with ⟨x, hxbr, hxne⟩
  refine ⟨x, hxbr, ?_⟩
  rintro ⟨φ, hφ⟩
  apply hxne (encodeForm φ)
  funext k
  have h1 : x k = true ↔ evalForm c (extendEnv (fun _ => 0) k) φ := hφ k (fun _ => 0)
  have h2 : g (encodeForm φ) k = true ↔ evalForm c (extendEnv (fun _ => 0) k) φ := by
    dsimp only [g]
    rw [@decide_eq_true_iff _ (Classical.propDecidable _), enumForm_encodeForm]
  cases hxk : x k <;> cases hgk : g (encodeForm φ) k
  · rfl
  · exact False.elim (Bool.noConfusion (hxk.symm.trans (h1.mpr (h2.mp hgk))))
  · exact False.elim (Bool.noConfusion (hgk.symm.trans (h2.mpr (h1.mp hxk))))
  · rfl

/-! ### 4. Arithmetically Pointed Coding Trees `codingTree c` -/

private theorem decodeBinAux_spec :
    ∀ m : Nat, 1 ≤ m →
      2 ^ (decodeBinAux m).length ≤ m ∧
      m < 2 ^ ((decodeBinAux m).length + 1) ∧
      ∀ (j : Nat) (hj : j < (decodeBinAux m).length),
        (decodeBinAux m)[j]'hj = ((m / 2 ^ j) % 2 == 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hle : m ≤ 1
    · have hm1 : m = 1 := by omega
      subst hm1
      have hdec : decodeBinAux 1 = [] := by
        unfold decodeBinAux; simp
      rw [hdec]
      refine ⟨by decide, by decide, fun j hj => by simp at hj⟩
    · have hgt : 2 ≤ m := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hdiv_ge : 1 ≤ m / 2 := by omega
      have hrec := ih (m / 2) hdiv_lt hdiv_ge
      have hdec : decodeBinAux m = (m % 2 == 1) :: decodeBinAux (m / 2) := by
        conv => lhs; unfold decodeBinAux
        rw [dif_neg hle]
      rw [hdec]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_cons, Nat.pow_succ]
        have h1 := hrec.1
        omega
      · rw [List.length_cons, Nat.pow_succ]
        have h2 := hrec.2.1
        omega
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.pow_zero, Nat.div_one]
        | succ j' =>
          simp only [List.getElem_cons_succ]
          have hj' : j' < (decodeBinAux (m / 2)).length := by
            rw [List.length_cons] at hj; omega
          rw [hrec.2.2 j' hj']
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ j'), ← Nat.pow_succ]

private def allForm (φ : ArithForm) : ArithForm :=
  .neg (.ex (.neg φ))

private def impForm (φ ψ : ArithForm) : ArithForm :=
  .or (.neg φ) ψ

private def iffForm (φ ψ : ArithForm) : ArithForm :=
  .and (impForm φ ψ) (impForm ψ φ)

private def leForm (t₁ t₂ : ArithTerm) : ArithForm :=
  .ex (.eq (.add (liftTerm t₁) (.var 0)) (liftTerm t₂))

private def ltForm (t₁ t₂ : ArithTerm) : ArithForm :=
  leForm (.succ t₁) t₂

private def bitForm (m j : ArithTerm) : ArithForm :=
  .ex (.ex (.and
    (.eq (liftTerm (liftTerm m))
      (.add (.mul (.succ (.add (.var 1) (.var 1))) (.pow2 (liftTerm (liftTerm j)))) (.var 0)))
    (ltForm (.var 0) (.pow2 (liftTerm (liftTerm j))))))

private theorem evalForm_allForm (x : Cantor) (env : Nat → Nat) (φ : ArithForm) :
    evalForm x env (allForm φ) ↔ ∀ v : Nat, evalForm x (extendEnv env v) φ := by
  dsimp only [allForm, evalForm]
  constructor
  · intro h v
    exact Classical.byContradiction (fun hn => h ⟨v, hn⟩)
  · rintro hall ⟨v, hn⟩
    exact hn (hall v)

private theorem evalForm_impForm (x : Cantor) (env : Nat → Nat) (φ ψ : ArithForm) :
    evalForm x env (impForm φ ψ) ↔ (evalForm x env φ → evalForm x env ψ) := by
  dsimp only [impForm, evalForm]
  constructor
  · rintro (hn | hψ) hφ
    · exact False.elim (hn hφ)
    · exact hψ
  · intro himp
    by_cases hφ : evalForm x env φ
    · exact Or.inr (himp hφ)
    · exact Or.inl hφ

private theorem evalForm_iffForm (x : Cantor) (env : Nat → Nat) (φ ψ : ArithForm) :
    evalForm x env (iffForm φ ψ) ↔ (evalForm x env φ ↔ evalForm x env ψ) := by
  dsimp only [iffForm, evalForm]
  rw [evalForm_impForm, evalForm_impForm]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem evalForm_leForm (x : Cantor) (env : Nat → Nat) (t₁ t₂ : ArithTerm) :
    evalForm x env (leForm t₁ t₂) ↔ evalTerm env t₁ ≤ evalTerm env t₂ := by
  dsimp only [leForm, evalForm, evalTerm, extendEnv]
  constructor
  · rintro ⟨d, hd⟩
    rw [evalTerm_liftTerm, evalTerm_liftTerm] at hd
    omega
  · intro hle
    refine ⟨evalTerm env t₂ - evalTerm env t₁, ?_⟩
    rw [evalTerm_liftTerm, evalTerm_liftTerm]
    omega

private theorem evalForm_ltForm (x : Cantor) (env : Nat → Nat) (t₁ t₂ : ArithTerm) :
    evalForm x env (ltForm t₁ t₂) ↔ evalTerm env t₁ < evalTerm env t₂ := by
  dsimp only [ltForm]
  rw [evalForm_leForm]
  dsimp only [evalTerm]
  omega

private theorem evalForm_bitForm (x : Cantor) (env : Nat → Nat) (m j : ArithTerm) :
    evalForm x env (bitForm m j) ↔ (evalTerm env m / 2 ^ evalTerm env j) % 2 = 1 := by
  dsimp only [bitForm, evalForm]
  constructor
  · rintro ⟨q, r, heq, hlt⟩
    rw [evalForm_ltForm] at hlt
    dsimp only [evalTerm, extendEnv] at heq hlt
    rw [evalTerm_liftTerm, evalTerm_liftTerm, evalTerm_liftTerm, evalTerm_liftTerm] at heq
    rw [evalTerm_liftTerm, evalTerm_liftTerm] at hlt
    have hpow_pos : 0 < 2 ^ evalTerm env j := Nat.two_pow_pos _
    have hdiv : evalTerm env m / 2 ^ evalTerm env j = q + q + 1 := by
      rw [heq, Nat.mul_comm (q + q + 1) (2 ^ evalTerm env j),
          Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlt, Nat.add_zero]
    rw [hdiv]; omega
  · intro hbit
    let M := evalTerm env m
    let J := evalTerm env j
    let P := 2 ^ J
    have hPpos : 0 < P := Nat.two_pow_pos J
    have hbit' : (M / P) % 2 = 1 := hbit
    refine ⟨(M / P) / 2, M % P, ?_, ?_⟩
    · dsimp only [evalTerm, extendEnv]
      rw [evalTerm_liftTerm, evalTerm_liftTerm, evalTerm_liftTerm, evalTerm_liftTerm]
      have hdm : P * (M / P) + M % P = M := Nat.div_add_mod M P
      have hq : (M / P) / 2 + (M / P) / 2 + 1 = M / P := by omega
      change M = ((M / P) / 2 + (M / P) / 2 + 1) * P + M % P
      rw [hq, Nat.mul_comm (M / P) P]
      exact hdm.symm
    · rw [evalForm_ltForm]
      dsimp only [evalTerm, extendEnv]
      rw [evalTerm_liftTerm, evalTerm_liftTerm]
      exact Nat.mod_lt M hPpos

private def codingTreeFormula : ArithForm :=
  .ex (.and
    (.and (leForm (.pow2 (.var 0)) (.succ (.var 1)))
          (ltForm (.succ (.var 1)) (.pow2 (.succ (.var 0)))))
    (allForm (impForm
      (ltForm (.add (.var 0) (.var 0)) (.var 1))
      (iffForm (bitForm (.succ (.var 2)) (.add (.var 0) (.var 0))) (.oracle (.var 0))))))

private theorem arithLe_codeTree_codingTree (c : Cantor) :
    ArithLe (codeTree (codingTree c)) c := by
  refine ⟨codingTreeFormula, fun n env => ?_⟩
  have hspec := decodeBinAux_spec (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have hlen_unique : ∀ L : Nat, 2 ^ L ≤ n + 1 → n + 1 < 2 ^ (L + 1) → L = (decodeBin n).length := by
    intro L hL1 hL2
    have h1 : 2 ^ (decodeBin n).length ≤ n + 1 := hspec.1
    have h2 : n + 1 < 2 ^ ((decodeBin n).length + 1) := hspec.2.1
    by_cases hlt : L < (decodeBin n).length
    · have hpow : 2 ^ (L + 1) ≤ 2 ^ (decodeBin n).length :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hlt
      exact False.elim (by omega)
    · by_cases hgt : (decodeBin n).length < L
      · have hpow : 2 ^ ((decodeBin n).length + 1) ≤ 2 ^ L :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        exact False.elim (by omega)
      · omega
  dsimp only [codingTreeFormula, evalForm]
  have hform : (∃ L : Nat,
      (evalForm c (extendEnv (extendEnv env n) L) (leForm (.pow2 (.var 0)) (.succ (.var 1))) ∧
       evalForm c (extendEnv (extendEnv env n) L) (ltForm (.succ (.var 1)) (.pow2 (.succ (.var 0))))) ∧
      evalForm c (extendEnv (extendEnv env n) L)
        (allForm (impForm
          (ltForm (.add (.var 0) (.var 0)) (.var 1))
          (iffForm (bitForm (.succ (.var 2)) (.add (.var 0) (.var 0))) (.oracle (.var 0)))))) ↔
      ∀ k : Nat, 2 * k < (decodeBin n).length →
        (((n + 1) / 2 ^ (2 * k)) % 2 = 1 ↔ c k = true) := by
    constructor
    · rintro ⟨L, ⟨hL1, hL2⟩, hall⟩ k hk
      rw [evalForm_leForm] at hL1
      rw [evalForm_ltForm] at hL2
      dsimp only [evalTerm, extendEnv] at hL1 hL2
      have hLeq : L = (decodeBin n).length := hlen_unique L hL1 hL2
      subst hLeq
      rw [evalForm_allForm] at hall
      have hk' := hall k
      rw [evalForm_impForm, evalForm_ltForm, evalForm_iffForm, evalForm_bitForm] at hk'
      dsimp only [evalForm, evalTerm, extendEnv] at hk'
      have h2k : k + k = 2 * k := by omega
      rw [h2k] at hk'
      exact hk' hk
    · intro hall
      refine ⟨(decodeBin n).length, ⟨?_, ?_⟩, ?_⟩
      · rw [evalForm_leForm]; exact hspec.1
      · rw [evalForm_ltForm]; exact hspec.2.1
      · rw [evalForm_allForm]
        intro k
        rw [evalForm_impForm, evalForm_ltForm, evalForm_iffForm, evalForm_bitForm]
        dsimp only [evalForm, evalTerm, extendEnv]
        have h2k : k + k = 2 * k := by omega
        rw [h2k]
        exact hall k
  rw [hform]
  dsimp only [codeTree, codingTree, codingTreeMem, decodeBin]
  rw [List.all_eq_true]
  constructor
  · intro hall k hk
    have hi := hall ⟨2 * k, hk⟩ (List.mem_finRange ⟨2 * k, hk⟩)
    dsimp only at hi
    have hpar : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    rw [if_pos hpar, hdiv, List.get_eq_getElem, hspec.2.2 (2 * k) hk, beq_iff_eq] at hi
    rw [← hi, beq_iff_eq]
  · intro hall i _
    rcases i with ⟨j, hj⟩
    dsimp only
    by_cases hpar : j % 2 = 0
    · rw [if_pos hpar, List.get_eq_getElem, hspec.2.2 j hj, beq_iff_eq]
      have hj2 : 2 * (j / 2) = j := by omega
      have hiff := hall (j / 2) (by omega)
      rw [hj2] at hiff
      cases hck : c (j / 2) with
      | true => exact beq_iff_eq.mpr (hiff.mpr hck)
      | false =>
        cases hbit : (((n + 1) / 2 ^ j) % 2 == 1) with
        | false => rfl
        | true =>
          have h1 : c (j / 2) = true := hiff.mp (beq_iff_eq.mp hbit)
          rw [hck] at h1; exact Bool.noConfusion h1
    · rw [if_neg hpar]

private theorem codingTree_branch_ge (c x : Cantor) (hx : IsBranch (codingTree c) x) :
    ArithLe c x := by
  have heven : ∀ k : Nat, x (2 * k) = c k := by
    intro k
    have hmem := hx (2 * k + 1)
    dsimp only [codingTree, codingTreeMem] at hmem
    rw [List.all_eq_true] at hmem
    have hk : 2 * k < (prefixOf x (2 * k + 1)).length := by
      rw [prefixOf_length]; omega
    have hi := hmem ⟨2 * k, hk⟩ (List.mem_finRange ⟨2 * k, hk⟩)
    dsimp only at hi
    have hpar : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    rw [if_pos hpar, hdiv, List.get_eq_getElem, prefixOf_getElem, beq_iff_eq] at hi
    exact hi
  refine ⟨.oracle (.add (.var 0) (.var 0)), fun k _ => ?_⟩
  dsimp only [evalForm, evalTerm, extendEnv]
  have h2k : k + k = 2 * k := by omega
  rw [h2k, heven k]

private theorem codingTree_pointed (c : Cantor) :
    IsArithPointed (codingTree c) ∧ ∀ x : Cantor, IsBranch (codingTree c) x → ArithLe c x :=
  ⟨fun x hx => arithLe_trans (arithLe_codeTree_codingTree c) (codingTree_branch_ge c x hx),
   codingTree_branch_ge c⟩

private theorem upperCone_imp_dichotomy (f : Cantor → Cantor) (c : Cantor)
    (h : (∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y) ∨
         (∀ x y : Cantor, ArithLe c x → ArithLe c y → f x = f y → x = y)) :
    HasArithPointedDichotomy f := by
  refine ⟨codingTree c, (codingTree_pointed c).1, ?_⟩
  rcases h with hconst | hinj
  · exact Or.inl (fun x y hx hy =>
      hconst x y (codingTree_branch_ge c x hx) (codingTree_branch_ge c y hy))
  · exact Or.inr (fun x y hx hy hxy =>
      hinj x y (codingTree_branch_ge c x hx) (codingTree_branch_ge c y hy) hxy)

/-! ### 5. Structural Obstructions on Perfect Trees -/

private theorem inflationary_not_constant (f : Cantor → Cantor)
    (hinf : ∀ x : Cantor, ArithLe x (f x)) :
    (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y) ∧
    (HasArithPointedDichotomy f →
      ∃ T : PerfectTree, IsArithPointed T ∧
        ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) := by
  have hnotconst : ∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y := by
    intro T hconst
    rcases perfectTree_uncountable T (fun _ => arithZero) with ⟨x₀, hx₀, _⟩
    rcases perfectTree_escape_arithLe T (f x₀) with ⟨x, hx, hnotle⟩
    have heq : f x = f x₀ := hconst x x₀ hx hx₀
    exact hnotle (heq ▸ hinf x)
  refine ⟨hnotconst, ?_⟩
  rintro ⟨T, hpt, hconst | hinj⟩
  · exact False.elim (hnotconst T hconst)
  · exact ⟨T, hpt, hinj⟩

private theorem classConstant_inj_inequiv (f : Cantor → Cantor) (T : PerfectTree)
    (hclass : ∀ x y : Cantor, ArithEquiv x y → f x = f y)
    (hinj : ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) :
    ∀ x y : Cantor, IsBranch T x → IsBranch T y → x ≠ y → ¬ ArithEquiv x y :=
  fun x y hx hy hne heq => hne (hinj x y hx hy (hclass x y heq))

/-! ### 6. Explicit Separating Witnesses: `cantorShift` and `chiArith` -/

private theorem cantorShift_arithEquiv (x : Cantor) : ArithEquiv (cantorShift x) x := by
  constructor
  · exact ⟨.oracle (.succ (.var 0)), fun _ _ => Iff.rfl⟩
  · cases hx0 : x 0 with
    | true =>
      refine ⟨.or (.eq (.var 0) .zero)
                  (.ex (.and (.eq (.var 1) (.succ (.var 0))) (.oracle (.var 0)))), fun n _ => ?_⟩
      dsimp only [evalForm, evalTerm, extendEnv, cantorShift]
      cases n with
      | zero =>
        simp only [hx0, Or.inl]
      | succ k =>
        constructor
        · intro h
          exact Or.inr ⟨k, rfl, h⟩
        · rintro (h0 | ⟨m, hm, hsat⟩)
          · omega
          · have hmk : m = k := by omega
            subst hmk; exact hsat
    | false =>
      refine ⟨.ex (.and (.eq (.var 1) (.succ (.var 0))) (.oracle (.var 0))), fun n _ => ?_⟩
      dsimp only [evalForm, evalTerm, extendEnv, cantorShift]
      cases n with
      | zero =>
        constructor
        · intro h; rw [hx0] at h; exact Bool.noConfusion h
        · rintro ⟨_, hm, _⟩; omega
      | succ k =>
        constructor
        · intro h; exact ⟨k, rfl, h⟩
        · rintro ⟨m, hm, hsat⟩
          have hmk : m = k := by omega
          subst hmk; exact hsat

private theorem cantorShift_witness :
    IsArithInvariant cantorShift ∧
    (∀ x : Cantor, ArithEquiv (cantorShift x) x) ∧
    (¬ ∀ x y : Cantor, cantorShift x = cantorShift y) ∧
    (¬ ∀ x y : Cantor, cantorShift x = cantorShift y → x = y) ∧
    HasArithPointedDichotomy cantorShift := by
  refine ⟨?_, cantorShift_arithEquiv, ?_, ?_, ?_⟩
  · intro x y ⟨hxy, hyx⟩
    have hx := cantorShift_arithEquiv x
    have hy := cantorShift_arithEquiv y
    exact ⟨arithLe_trans (arithLe_trans hx.1 hxy) hy.2,
           arithLe_trans (arithLe_trans hy.1 hyx) hx.2⟩
  · intro hconst
    have h0 := congrFun (hconst arithZero arithOne) 0
    exact Bool.noConfusion h0
  · intro hinj
    let y : Cantor := fun n => if n = 0 then true else false
    have hsh : cantorShift arithZero = cantorShift y := by
      funext n; rfl
    have h0 := congrFun (hinj arithZero y hsh) 0
    exact Bool.noConfusion h0
  · refine ⟨codingTree arithZero, (codingTree_pointed arithZero).1, Or.inr ?_⟩
    intro x y hx hy hsh
    have hx0 : x 0 = false := by
      have hmem := hx 1
      dsimp only [codingTree, codingTreeMem, prefixOf, arithZero] at hmem
      simpa using hmem
    have hy0 : y 0 = false := by
      have hmem := hy 1
      dsimp only [codingTree, codingTreeMem, prefixOf, arithZero] at hmem
      simpa using hmem
    funext n
    cases n with
    | zero => rw [hx0, hy0]
    | succ k => exact congrFun hsh k

private noncomputable def chiArith (x : Cantor) : Cantor :=
  if @decide (ArithLe x arithZero) (Classical.propDecidable _) then arithZero else arithOne

private theorem chiArith_spec (x : Cantor) :
    (ArithLe x arithZero → chiArith x = arithZero) ∧
    (¬ ArithLe x arithZero → chiArith x = arithOne) := by
  unfold chiArith
  constructor
  · intro h
    rw [if_pos ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h)]
  · intro h
    have hfalse : @decide (ArithLe x arithZero) (Classical.propDecidable _) = false := by
      cases hd : @decide (ArithLe x arithZero) (Classical.propDecidable _) with
      | false => rfl
      | true => exact False.elim (h ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hd))
    rw [hfalse]; rfl

private theorem chiArith_witness :
    ∃ f : Cantor → Cantor,
      (∀ x : Cantor, (ArithLe x arithZero → f x = arithZero) ∧
                     (¬ ArithLe x arithZero → f x = arithOne)) ∧
      IsArithInvariant f ∧
      (¬ ∀ x y : Cantor, IsBranch (codingTree arithZero) x → IsBranch (codingTree arithZero) y → f x = f y) ∧
      (∀ T : PerfectTree, ¬ ∀ x y : Cantor, IsBranch T x → IsBranch T y → f x = f y → x = y) ∧
      HasArithPointedDichotomy f := by
  refine ⟨chiArith, chiArith_spec, ?_, ?_, ?_, ?_⟩
  · intro x y ⟨hxy, hyx⟩
    by_cases hx : ArithLe x arithZero
    · have hy : ArithLe y arithZero := arithLe_trans hyx hx
      rw [(chiArith_spec x).1 hx, (chiArith_spec y).1 hy]
      exact ⟨arithLe_refl _, arithLe_refl _⟩
    · have hy : ¬ ArithLe y arithZero := fun h => hx (arithLe_trans hxy h)
      rw [(chiArith_spec x).2 hx, (chiArith_spec y).2 hy]
      exact ⟨arithLe_refl _, arithLe_refl _⟩
  · intro hconst
    have hzero_br : IsBranch (codingTree arithZero) arithZero := by
      intro n
      dsimp only [codingTree, codingTreeMem]
      rw [List.all_eq_true]
      intro i _
      by_cases hpar : i.val % 2 = 0
      · rw [if_pos hpar, List.get_eq_getElem, prefixOf_getElem]
        rfl
      · rw [if_neg hpar]
    rcases perfectTree_escape_arithLe (codingTree arithZero) arithZero with ⟨x, hxbr, hnotle⟩
    have heq : chiArith arithZero = chiArith x := hconst arithZero x hzero_br hxbr
    rw [(chiArith_spec arithZero).1 (arithLe_refl _), (chiArith_spec x).2 hnotle] at heq
    have h0 := congrFun heq 0
    exact Bool.noConfusion h0
  · intro T hinj
    rcases perfectTree_uncountable T (fun _ => arithZero) with ⟨x₁, hx₁, _⟩
    rcases perfectTree_uncountable T (fun _ => x₁) with ⟨x₂, hx₂, hne₂⟩
    rcases perfectTree_uncountable T (fun n => if n = 0 then x₁ else x₂) with ⟨x₃, hx₃, hne₃⟩
    have h12 : x₂ ≠ x₁ := hne₂ 0
    have h31 : x₃ ≠ x₁ := hne₃ 0
    have h32 : x₃ ≠ x₂ := hne₃ 1
    by_cases h1 : ArithLe x₁ arithZero
    · by_cases h2 : ArithLe x₂ arithZero
      · exact h12 (hinj x₂ x₁ hx₂ hx₁ (by rw [(chiArith_spec x₂).1 h2, (chiArith_spec x₁).1 h1]))
      · by_cases h3 : ArithLe x₃ arithZero
        · exact h31 (hinj x₃ x₁ hx₃ hx₁ (by rw [(chiArith_spec x₃).1 h3, (chiArith_spec x₁).1 h1]))
        · exact h32 (hinj x₃ x₂ hx₃ hx₂ (by rw [(chiArith_spec x₃).2 h3, (chiArith_spec x₂).2 h2]))
    · by_cases h2 : ArithLe x₂ arithZero
      · by_cases h3 : ArithLe x₃ arithZero
        · exact h32 (hinj x₃ x₂ hx₃ hx₂ (by rw [(chiArith_spec x₃).1 h3, (chiArith_spec x₂).1 h2]))
        · exact h31 (hinj x₃ x₁ hx₃ hx₁ (by rw [(chiArith_spec x₃).2 h3, (chiArith_spec x₁).2 h1]))
      · exact h12 (hinj x₂ x₁ hx₂ hx₁ (by rw [(chiArith_spec x₂).2 h2, (chiArith_spec x₁).2 h1]))
  · rcases exists_strict_upper arithZero with ⟨c, _, hnotc⟩
    refine upperCone_imp_dichotomy chiArith c (Or.inl ?_)
    intro x y hcx hcy
    have hnx : ¬ ArithLe x arithZero := fun hx => hnotc (arithLe_trans hcx hx)
    have hny : ¬ ArithLe y arithZero := fun hy => hnotc (arithLe_trans hcy hy)
    rw [(chiArith_spec x).2 hnx, (chiArith_spec y).2 hny]

end OMA.P_mo_501698

theorem OMA.solution : type_of% @OMA.S_mo_501698.main :=
  ⟨⟨OMA.P_mo_501698.arithLe_refl,
    fun _ _ _ h1 h2 => OMA.P_mo_501698.arithLe_trans h1 h2,
    fun _ _ h => OMA.P_mo_501698.arithEquiv_symm h,
    fun x y => ⟨OMA.P_mo_501698.arithLe_join_left x y,
                OMA.P_mo_501698.arithLe_join_right x y,
                fun _ hx hy => OMA.P_mo_501698.arithLe_join_lub hx hy⟩,
    OMA.P_mo_501698.exists_strict_upper⟩,
   ⟨OMA.P_mo_501698.perfectTree_uncountable,
    OMA.P_mo_501698.perfectTree_escape_arithLe,
    OMA.P_mo_501698.codingTree_pointed,
    OMA.P_mo_501698.upperCone_imp_dichotomy⟩,
   ⟨OMA.P_mo_501698.inflationary_not_constant,
    OMA.P_mo_501698.classConstant_inj_inequiv⟩,
   ⟨OMA.P_mo_501698.cantorShift_witness,
    OMA.P_mo_501698.chiArith_witness⟩⟩
