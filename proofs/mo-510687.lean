import OMAStatements.S_mo_510687

open OMA.S_mo_510687

/-!
# Proof of mo-510687: Bounded Companion of Peano Arithmetic on [n]

Constructive, zero-`Classical.choice` proof of all five parts of `OMA.S_mo_510687.main`.
-/

private lemma boolAllLt_eq_true {m : Nat} {f : Nat → Bool} :
    boolAllLt m f = true ↔ ∀ v, v < m → f v = true := by
  induction m with
  | zero =>
    simp [boolAllLt]
  | succ m ih =>
    simp only [boolAllLt, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ v hv
      by_cases hvm : v < m
      · exact h1 v hvm
      · have heq : v = m := by omega
        subst heq
        exact h2
    · intro h
      exact ⟨fun v hv => h v (by omega), h m (by omega)⟩

private lemma boolAnyLt_eq_true {m : Nat} {f : Nat → Bool} :
    boolAnyLt m f = true ↔ ∃ v, v < m ∧ f v = true := by
  induction m with
  | zero =>
    simp [boolAnyLt]
  | succ m ih =>
    simp only [boolAnyLt, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with ⟨v, hv, hfv⟩ | hfm
      · exact ⟨v, by omega, hfv⟩
      · exact ⟨m, by omega, hfm⟩
    · intro ⟨v, hv, hfv⟩
      by_cases hvm : v < m
      · exact Or.inl ⟨v, hvm, hfv⟩
      · have heq : v = m := by omega
        subst heq
        exact Or.inr hfv

private lemma exists_uniform_bound (m : Nat) (P : Nat → Nat → Prop)
    (hmono : ∀ v N M, N ≤ M → P v N → P v M)
    (hex : ∀ v, v < m → ∃ N, P v N) :
    ∃ N, ∀ v, v < m → P v N := by
  induction m with
  | zero =>
    exact ⟨0, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rcases ih (fun v hv => hex v (by omega)) with ⟨N1, hN1⟩
    rcases hex m (by omega) with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun v hv => ?_⟩
    by_cases hvm : v < m
    · exact hmono v N1 (max N1 N2) (Nat.le_max_left _ _) (hN1 v hvm)
    · have heq : v = m := by omega
      rw [heq]
      exact hmono m N2 (max N1 N2) (Nat.le_max_right _ _) hN2

private lemma min_mul_left_cancel {n x y : Nat} (hy : 1 ≤ y) :
    min (min x n * y) n = min (x * y) n := by
  by_cases hx : x ≤ n
  · rw [Nat.min_eq_left hx]
  · have hnx : n ≤ x := by omega
    rw [Nat.min_eq_right hnx]
    have hny : n ≤ n * y := Nat.le_mul_of_pos_right n (by omega)
    have hxy : n ≤ x * y := Nat.le_trans hny (Nat.mul_le_mul_right y hnx)
    rw [Nat.min_eq_right hny, Nat.min_eq_right hxy]

private lemma min_mul_right_cancel {n x y : Nat} (hx : 1 ≤ x) :
    min (x * min y n) n = min (x * y) n := by
  rw [Nat.mul_comm x (min y n), Nat.mul_comm x y]
  exact min_mul_left_cancel hx

private lemma part1_semiring (n a b c : Nat) (ha : a ≤ n) (_hb : b ≤ n) (_hc : c ≤ n) :
    truncAdd n a b = truncAdd n b a ∧
    truncAdd n (truncAdd n a b) c = truncAdd n a (truncAdd n b c) ∧
    truncAdd n a 0 = a ∧
    truncAdd n a n = n ∧
    truncMul n a b = truncMul n b a ∧
    truncMul n (truncMul n a b) c = truncMul n a (truncMul n b c) ∧
    truncMul n a 0 = 0 ∧
    (1 ≤ n → truncMul n a 1 = a) ∧
    truncMul n a (truncAdd n b c) = truncAdd n (truncMul n a b) (truncMul n a c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncAdd]; omega
  · simp only [truncMul, Nat.mul_comm]
  · simp only [truncMul]
    cases a with
    | zero => simp
    | succ a' =>
      cases c with
      | zero => simp
      | succ c' =>
        rw [min_mul_left_cancel (by omega : 1 ≤ c' + 1)]
        rw [min_mul_right_cancel (by omega : 1 ≤ a' + 1)]
        rw [Nat.mul_assoc]
  · simp [truncMul]
  · intro _
    simp only [truncMul, Nat.mul_one]
    exact Nat.min_eq_left ha
  · simp only [truncMul, truncAdd]
    cases a with
    | zero => simp
    | succ a' =>
      rw [min_mul_right_cancel (by omega : 1 ≤ a' + 1)]
      rw [Nat.mul_add]
      omega

private lemma part1_top_elem :
    (let φTop : ArithForm := .ex 0 (.all 1 (.eq (.add (.var 1) (.var 0)) (.var 0)));
      (∀ n : Nat, satFin n (fun _ => 0) φTop = true) ∧
      ¬ satNat (fun _ => 0) φTop) := by
  dsimp only
  constructor
  · intro n
    simp only [satFin, boolAnyLt_eq_true, boolAllLt_eq_true]
    refine ⟨n, by omega, fun v hv => ?_⟩
    simp only [evalTermFin, updateEnv, truncAdd]
    have h01 : (0 : Nat) ≠ 1 := by omega
    simp only [h01, ↓reduceIte, decide_eq_true_eq]
    omega
  · intro h
    simp only [satNat] at h
    rcases h with ⟨m, hm⟩
    have h1 := hm 1
    simp only [evalTermNat, updateEnv] at h1
    have h01 : (0 : Nat) ≠ 1 := by omega
    simp only [h01, ↓reduceIte] at h1
    omega

private lemma part2_induction (n x : Nat) (env : Nat → Nat) (φ : ArithForm)
    (hbase : satFin n (updateEnv env x 0) φ = true)
    (hstep : ∀ k : Nat, k ≤ n → satFin n (updateEnv env x k) φ = true →
      satFin n (updateEnv env x (truncAdd n k 1)) φ = true)
    (k : Nat) (hk : k ≤ n) :
    satFin n (updateEnv env x k) φ = true := by
  induction k with
  | zero => exact hbase
  | succ m ih =>
    have hm : m ≤ n := by omega
    have hprev := ih hm
    have hnext := hstep m hm hprev
    have htr : truncAdd n m 1 = m + 1 := by
      simp only [truncAdd]
      omega
    rw [htr] at hnext
    exact hnext

private lemma part3_term_stab (t : ArithTerm) (env : Nat → Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → evalTermFin n env t = evalTermNat env t := by
  induction t with
  | var i =>
    refine ⟨env i, fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat]
    exact Nat.min_eq_left hn
  | zero =>
    exact ⟨0, fun _ _ => rfl⟩
  | one =>
    refine ⟨1, fun n hn => ?_⟩
    simp only [evalTermFin, evalTermNat]
    exact Nat.min_eq_left hn
  | add s t ihs iht =>
    rcases ihs with ⟨Ns, hNs⟩
    rcases iht with ⟨Nt, hNt⟩
    refine ⟨max (max Ns Nt) (evalTermNat env s + evalTermNat env t), fun n hn => ?_⟩
    have h1 : Ns ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have h2 : Nt ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have h3 : evalTermNat env s + evalTermNat env t ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    simp only [evalTermFin, evalTermNat, truncAdd, hNs n h1, hNt n h2]
    exact Nat.min_eq_left h3
  | mul s t ihs iht =>
    rcases ihs with ⟨Ns, hNs⟩
    rcases iht with ⟨Nt, hNt⟩
    refine ⟨max (max Ns Nt) (evalTermNat env s * evalTermNat env t), fun n hn => ?_⟩
    have h1 : Ns ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
    have h2 : Nt ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
    have h3 : evalTermNat env s * evalTermNat env t ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    simp only [evalTermFin, evalTermNat, truncMul, hNs n h1, hNt n h2]
    exact Nat.min_eq_left h3

private lemma part3_delta0_transfer (φ : ArithForm) (hd : IsDelta0 φ) (env : Nat → Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (satFin n env φ = true ↔ satNat env φ) := by
  induction φ generalizing env with
  | eq s t =>
    rcases part3_term_stab s env with ⟨Ns, hNs⟩
    rcases part3_term_stab t env with ⟨Nt, hNt⟩
    refine ⟨max Ns Nt, fun n hn => ?_⟩
    simp only [satFin, satNat,
      hNs n (Nat.le_trans (Nat.le_max_left _ _) hn),
      hNt n (Nat.le_trans (Nat.le_max_right _ _) hn),
      decide_eq_true_eq]
  | lt s t =>
    rcases part3_term_stab s env with ⟨Ns, hNs⟩
    rcases part3_term_stab t env with ⟨Nt, hNt⟩
    refine ⟨max Ns Nt, fun n hn => ?_⟩
    simp only [satFin, satNat,
      hNs n (Nat.le_trans (Nat.le_max_left _ _) hn),
      hNt n (Nat.le_trans (Nat.le_max_right _ _) hn),
      decide_eq_true_eq]
  | not ψ ih =>
    rcases ih hd env with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hiff := hN n hn
    simp only [satFin, satNat, Bool.not_eq_true']
    constructor
    · intro hfalse htrue
      have ht := hiff.2 htrue
      rw [hfalse] at ht
      cases ht
    · intro hnot
      cases hval : satFin n env ψ with
      | false => rfl
      | true => exact False.elim (hnot (hiff.1 hval))
  | and ψ χ ih1 ih2 =>
    rcases ih1 hd.1 env with ⟨N1, hN1⟩
    rcases ih2 hd.2 env with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    simp only [satFin, satNat, Bool.and_eq_true,
      hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn),
      hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)]
  | imp ψ χ ih1 ih2 =>
    rcases ih1 hd.1 env with ⟨N1, hN1⟩
    rcases ih2 hd.2 env with ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    simp only [satFin, satNat, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro h hp
      rcases h with hf | ht
      · have htrue := h1.2 hp
        rw [hf] at htrue
        cases htrue
      · exact h2.1 ht
    · intro himp
      cases hval : satFin n env ψ with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h2.2 (himp (h1.1 hval)))
  | ball x b body ih =>
    rcases part3_term_stab b env with ⟨Nb, hNb⟩
    have hunif := exists_uniform_bound (evalTermNat env b)
      (fun v N => ∀ n, N ≤ n →
        (satFin n (updateEnv env x v) body = true ↔ satNat (updateEnv env x v) body))
      (fun _ _ _ hle h n hn => h n (Nat.le_trans hle hn))
      (fun v _ => ih hd (updateEnv env x v))
    rcases hunif with ⟨Nbody, hNbody⟩
    refine ⟨max Nb Nbody, fun n hn => ?_⟩
    have hbn := hNb n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hbody := fun v hv => hNbody v hv n (Nat.le_trans (Nat.le_max_right _ _) hn)
    simp only [satFin, satNat, hbn, boolAllLt_eq_true]
    exact ⟨fun h v hv => (hbody v hv).1 (h v hv), fun h v hv => (hbody v hv).2 (h v hv)⟩
  | bex x b body ih =>
    rcases part3_term_stab b env with ⟨Nb, hNb⟩
    have hunif := exists_uniform_bound (evalTermNat env b)
      (fun v N => ∀ n, N ≤ n →
        (satFin n (updateEnv env x v) body = true ↔ satNat (updateEnv env x v) body))
      (fun _ _ _ hle h n hn => h n (Nat.le_trans hle hn))
      (fun v _ => ih hd (updateEnv env x v))
    rcases hunif with ⟨Nbody, hNbody⟩
    refine ⟨max Nb Nbody, fun n hn => ?_⟩
    have hbn := hNb n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hbody := fun v hv => hNbody v hv n (Nat.le_trans (Nat.le_max_right _ _) hn)
    simp only [satFin, satNat, hbn, boolAnyLt_eq_true]
    constructor
    · intro ⟨v, hv, ht⟩
      exact ⟨v, hv, (hbody v hv).1 ht⟩
    · intro ⟨v, hv, ht⟩
      exact ⟨v, hv, (hbody v hv).2 ht⟩
  | all _ _ =>
    exact False.elim hd
  | ex _ _ =>
    exact False.elim hd

private lemma part4_sigma1_pres (x : Nat) (ψ : ArithForm) (hd : IsDelta0 ψ)
    (h : satNat (fun _ => 0) (.ex x ψ)) : InThBd (.ex x ψ) := by
  rcases h with ⟨w, hw⟩
  rcases part3_delta0_transfer ψ hd (updateEnv (fun _ => 0) x w) with ⟨Nw, hNw⟩
  refine ⟨max w Nw, fun n hn => ?_⟩
  simp only [satFin, boolAnyLt_eq_true]
  refine ⟨w, ?_, (hNw n (Nat.le_trans (Nat.le_max_right _ _) hn)).2 hw⟩
  have hwle : w ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  omega

private lemma part4_pi1_sound (x : Nat) (ψ : ArithForm) (hd : IsDelta0 ψ)
    (h : InThBd (.all x ψ)) : satNat (fun _ => 0) (.all x ψ) := by
  rcases h with ⟨N0, hN0⟩
  intro w
  rcases part3_delta0_transfer ψ hd (updateEnv (fun _ => 0) x w) with ⟨Nw, hNw⟩
  let n := max (max N0 Nw) w
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hnw : Nw ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hwn : w ≤ n := Nat.le_max_right _ _
  have hall := hN0 n hn0
  simp only [satFin, boolAllLt_eq_true] at hall
  exact (hNw n hnw).1 (hall w (by omega))

private lemma part4_pi1_sep :
    (let φNoFix : ArithForm := .all 0 (.not (.eq (.add (.var 0) .one) (.var 0)));
      satNat (fun _ => 0) φNoFix ∧
      ∀ n : Nat, satFin n (fun _ => 0) φNoFix = false) := by
  dsimp only
  constructor
  · intro v
    simp only [satNat, evalTermNat, updateEnv, ↓reduceIte]
    omega
  · intro n
    cases hval : satFin n (fun _ => 0) (.all 0 (.not (.eq (.add (.var 0) .one) (.var 0)))) with
    | false => rfl
    | true =>
      simp only [satFin, boolAllLt_eq_true] at hval
      have hn := hval n (by omega)
      simp only [evalTermFin, updateEnv, ↓reduceIte, truncAdd,
        Bool.not_eq_true', decide_eq_false_iff_not] at hn
      omega

private lemma part5_thbd_closure (φ ψ : ArithForm) :
    ¬ (InThBd φ ∧ InThBd (.not φ)) ∧
    (InThBd (.imp φ ψ) → InThBd φ → InThBd ψ) ∧
    (InThBd (.and φ ψ) ↔ (InThBd φ ∧ InThBd ψ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩
    let n := max N1 N2
    have h1 := hN1 n (Nat.le_max_left _ _)
    have h2 := hN2 n (Nat.le_max_right _ _)
    simp only [satFin, h1] at h2
    cases h2
  · intro ⟨N1, hN1⟩ ⟨N2, hN2⟩
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    simp only [satFin, h2] at h1
    exact h1
  · constructor
    · intro ⟨N, hN⟩
      refine ⟨⟨N, fun n hn => ?_⟩, ⟨N, fun n hn => ?_⟩⟩
      · have h := hN n hn
        simp only [satFin, Bool.and_eq_true] at h
        exact h.1
      · have h := hN n hn
        simp only [satFin, Bool.and_eq_true] at h
        exact h.2
    · intro ⟨⟨N1, hN1⟩, ⟨N2, hN2⟩⟩
      refine ⟨max N1 N2, fun n hn => ?_⟩
      simp only [satFin, Bool.and_eq_true]
      exact ⟨hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩

theorem OMA.solution : type_of% @OMA.S_mo_510687.main :=
  ⟨part1_semiring, part1_top_elem, part2_induction, part3_term_stab,
    part3_delta0_transfer, part4_sigma1_pres, part4_pi1_sound,
    part4_pi1_sep, part5_thbd_closure⟩
