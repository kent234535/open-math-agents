import OMAStatements.S_mo_117371
import Mathlib.Init

/-!
# Proof of MathOverflow 117371: Measuring the Strength of Zermelo over Bounded Zermelo

All helper definitions and lemmas are `private` and 100% reachable from `OMA.solution`.
The entire proof is constructive (zero `Classical.choice`).
-/

namespace OMA.P_mo_117371

open OMA.S_mo_117371

/-! ### Part 1: Levy Separation Hierarchy & Ackermann `V_ω` Witness -/

private theorem sep_level_monotone (M : SetStructure) (m n : Nat)
    (hmn : m ≤ n) (hn : SatisfiesSepLevel M n) : SatisfiesSepLevel M m :=
  fun φ hφ => hn φ (Nat.le_trans hφ hmn)

private theorem full_sep_iff_all_levels (M : SetStructure) :
    SatisfiesFullSep M ↔ ∀ n : Nat, SatisfiesSepLevel M n := by
  constructor
  · intro hfull n φ _
    exact hfull φ
  · intro hall φ
    exact hall (levyRank φ) φ (Nat.le_refl _)

private theorem sep_neg_of_setDiff (M : SetStructure) (φ : SetFormula)
    (hdiff : HasSetDiff M) (hsep : SatisfiesSepFor M φ) :
    SatisfiesSepFor M (.imp φ .bot) := by
  intro a env
  rcases hsep a env with ⟨b, hb⟩
  rcases hdiff a b with ⟨d, hd⟩
  refine ⟨d, fun x => ?_⟩
  constructor
  · intro hxd
    have ⟨hxa, hnxb⟩ := (hd x).mp hxd
    refine ⟨hxa, fun hsat => hnxb ((hb x).mpr ⟨hxa, hsat⟩)⟩
  · intro ⟨hxa, hnsat⟩
    apply (hd x).mpr
    refine ⟨hxa, fun hxb => hnsat ((hb x).mp hxb).2⟩

private theorem sep_conj_of_inter (M : SetStructure) (φ ψ : SetFormula)
    (hinter : HasInter M) (hφ : SatisfiesSepFor M φ) (hψ : SatisfiesSepFor M ψ) :
    SatisfiesSepFor M (.conj φ ψ) := by
  intro a env
  rcases hφ a env with ⟨b, hb⟩
  rcases hψ a env with ⟨c, hc⟩
  rcases hinter b c with ⟨d, hd⟩
  refine ⟨d, fun x => ?_⟩
  constructor
  · intro hxd
    have ⟨hxb, hxc⟩ := (hd x).mp hxd
    have ⟨hxa, hsat1⟩ := (hb x).mp hxb
    have ⟨_, hsat2⟩ := (hc x).mp hxc
    exact ⟨hxa, hsat1, hsat2⟩
  · intro ⟨hxa, hsat1, hsat2⟩
    exact (hd x).mpr ⟨(hb x).mpr ⟨hxa, hsat1⟩, (hc x).mpr ⟨hxa, hsat2⟩⟩

private theorem delta0_closed (φ ψ : SetFormula) (b : Nat)
    (hφ : IsDelta0 φ) (hψ : IsDelta0 ψ) :
    IsDelta0 (.conj φ ψ) ∧ IsDelta0 (.imp φ ψ) ∧ IsDelta0 (.bAll b φ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [IsDelta0, levyRank]; rw [hφ, hψ]; decide
  · simp only [IsDelta0, levyRank]; rw [hφ, hψ]; decide
  · exact hφ

/-! #### Constructive Ackermann `V_ω` model (`ackermannStruct`) -/

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

private theorem ackMem_lt {x a : Nat} (h : ackermannStruct.mem x a) : x < a := by
  have hge : 2 ^ x ≤ a := by
    cases Nat.lt_or_ge a (2 ^ x) with
    | inl hlt =>
      have hdiv : a / 2 ^ x = 0 := Nat.div_eq_of_lt hlt
      have h0 : (a / 2 ^ x) % 2 = 1 := h
      rw [hdiv] at h0
      contradiction
    | inr hle => exact hle
  have hlt : x < 2 ^ x := lt_two_pow x
  omega

private def checkBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => checkBelow p k && p k

private theorem checkBelow_eq_true (p : Nat → Bool) (m : Nat) :
    checkBelow p m = true ↔ ∀ x : Nat, x < m → p x = true := by
  induction m with
  | zero =>
    constructor
    · intro _ x hx; omega
    · intro _; rfl
  | succ k ih =>
    simp only [checkBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hprev, hk⟩ x hx
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | inl hlt => exact hprev x hlt
      | inr heq => rw [heq]; exact hk
    · intro hall
      exact ⟨fun x hx => hall x (Nat.lt_succ_of_lt hx), hall k (Nat.lt_succ_self k)⟩

private theorem levyRank_max_zero_left {a b : Nat} (h : max a b = 0) : a = 0 := by
  omega

private theorem levyRank_max_zero_right {a b : Nat} (h : max a b = 0) : b = 0 := by
  omega

private def evalDelta0 : (φ : SetFormula) → (Nat → Nat) → levyRank φ = 0 → Bool
  | .eq i j, env, _ => env i == env j
  | .mem i j, env, _ => (env j / 2 ^ env i) % 2 == 1
  | .bot, _, _ => false
  | .conj φ ψ, env, h =>
      evalDelta0 φ env (levyRank_max_zero_left h) &&
      evalDelta0 ψ env (levyRank_max_zero_right h)
  | .imp φ ψ, env, h =>
      (!evalDelta0 φ env (levyRank_max_zero_left h)) ||
      evalDelta0 ψ env (levyRank_max_zero_right h)
  | .bAll bound body, env, h =>
      checkBelow
        (fun x : Nat =>
          (!((env bound / 2 ^ x) % 2 == 1)) ||
          evalDelta0 body (extendEnv (M := ackermannStruct) x env) h)
        (env bound)
  | .uAll _, _, h => nomatch h

private theorem bool_imp_eq_true (b₁ b₂ : Bool) :
    ((!b₁) || b₂) = true ↔ (b₁ = true → b₂ = true) := by
  cases b₁ <;> cases b₂ <;> decide

private theorem evalDelta0_iff (φ : SetFormula) :
    ∀ (env : Nat → Nat) (h : levyRank φ = 0),
      evalDelta0 φ env h = true ↔ Sat ackermannStruct env φ := by
  induction φ with
  | eq i j =>
    intro env _
    simp [evalDelta0, Sat]
    exact Iff.rfl
  | mem i j =>
    intro env _
    simp [evalDelta0, Sat, ackermannStruct]
  | bot =>
    intro env _
    simp [evalDelta0, Sat]
  | conj φ ψ ihφ ihψ =>
    intro env h
    simp only [evalDelta0, Bool.and_eq_true, Sat]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(ihφ env _).mp h1, (ihψ env _).mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨(ihφ env _).mpr h1, (ihψ env _).mpr h2⟩⟩
  | imp φ ψ ihφ ihψ =>
    intro env h
    simp only [evalDelta0, bool_imp_eq_true, Sat]
    exact ⟨fun himp h1 => (ihψ env _).mp (himp ((ihφ env _).mpr h1)),
           fun himp h1 => (ihψ env _).mpr (himp ((ihφ env _).mp h1))⟩
  | bAll bound body ih =>
    intro env h
    simp only [evalDelta0, checkBelow_eq_true, bool_imp_eq_true, Sat]
    constructor
    · intro hall (x : Nat) hmem
      have hlt : x < env bound := ackMem_lt hmem
      have hbe : ((env bound / 2 ^ x) % 2 == 1) = true := beq_iff_eq.mpr hmem
      exact (ih (extendEnv (M := ackermannStruct) x env) h).mp (hall x hlt hbe)
    · intro hall (x : Nat) _ hbe
      have hmem : ackermannStruct.mem x (env bound) := beq_iff_eq.mp hbe
      exact (ih (extendEnv (M := ackermannStruct) x env) h).mpr (hall x hmem)
  | uAll _ _ =>
    intro _ h
    nomatch h

private def filterBits (p : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => filterBits p a k + if ((a / 2 ^ k) % 2 == 1) && p k then 2 ^ k else 0

private theorem filterBits_lt (p : Nat → Bool) (a : Nat) (m : Nat) :
    filterBits p a m < 2 ^ m := by
  induction m with
  | zero => simp [filterBits]
  | succ k ih =>
    simp only [filterBits]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    split <;> omega

private theorem bit_add_high {s k x b : Nat} (hsk : s < 2 ^ k) (hb : b ≤ 1) :
    ((s + b * 2 ^ k) / 2 ^ x) % 2 =
      if x < k then (s / 2 ^ x) % 2 else if x = k then b else 0 := by
  split
  · rename_i hlt
    have hk : k = x + ((k - x - 1) + 1) := by omega
    have hpow : 2 ^ k = 2 ^ x * (2 ^ (k - x - 1) * 2) := by
      conv => lhs; rw [hk]
      rw [Nat.pow_add, Nat.pow_succ]
    have hmul : b * 2 ^ k = (b * 2 ^ (k - x - 1) * 2) * 2 ^ x := by
      rw [hpow, Nat.mul_comm (2 ^ x)]
      simp only [Nat.mul_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos x)]
    have hmod : (s / 2 ^ x + b * 2 ^ (k - x - 1) * 2) % 2 = (s / 2 ^ x) % 2 := by
      omega
    exact hmod
  · split
    · rename_i hge heq
      subst heq
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos x), Nat.div_eq_of_lt hsk, Nat.zero_add]
      omega
    · rename_i hge hne
      have hkx : k + 1 ≤ x := by omega
      have hle : 2 ^ (k + 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hkx
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hlt : s + b * 2 ^ k < 2 ^ x := by
        have hb2 : b * 2 ^ k ≤ 2 ^ k := by
          cases b with
          | zero => simp
          | succ b' =>
            have hb0 : b' = 0 := by omega
            subst hb0
            simp
        omega
      rw [Nat.div_eq_of_lt hlt]

private theorem filterBits_mem (p : Nat → Bool) (a : Nat) (m : Nat) :
    ∀ x : Nat,
      ((filterBits p a m) / 2 ^ x) % 2 = 1 ↔
        x < m ∧ ackermannStruct.mem x a ∧ p x = true := by
  induction m with
  | zero =>
    intro x
    simp [filterBits]
  | succ k ih =>
    intro x
    have hsk : filterBits p a k < 2 ^ k := filterBits_lt p a k
    let cond : Bool := ((a / 2 ^ k) % 2 == 1) && p k
    have hstep :
        filterBits p a (k + 1) =
          filterBits p a k + (if cond then 1 else 0) * 2 ^ k := by
      change filterBits p a k + (if cond then 2 ^ k else 0) =
        filterBits p a k + (if cond then 1 else 0) * 2 ^ k
      cases cond <;> simp
    have hb : (if cond then 1 else 0) ≤ 1 := by
      cases cond <;> decide
    rw [hstep, bit_add_high hsk hb]
    split
    · rename_i hlt
      rw [ih x]
      constructor
      · intro ⟨_, hmem, hp⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hmem, hp⟩
      · intro ⟨_, hmem, hp⟩
        exact ⟨hlt, hmem, hp⟩
    · split
      · rename_i hge heq
        subst heq
        constructor
        · intro h1
          have hct : cond = true := by
            cases hc : cond with
            | false => rw [hc] at h1; simp at h1
            | true => rfl
          have hpair : ((a / 2 ^ x) % 2 == 1) = true ∧ p x = true :=
            Bool.and_eq_true _ _ |>.mp hct
          exact ⟨Nat.lt_succ_self x, beq_iff_eq.mp hpair.1, hpair.2⟩
        · intro ⟨_, hmem, hp⟩
          have hct : cond = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨beq_iff_eq.mpr hmem, hp⟩
          rw [hct]
          rfl
      · rename_i hge hne
        constructor
        · intro h0; contradiction
        · intro ⟨hlt, _, _⟩; omega

private theorem ackermann_sep0 : SatisfiesSepLevel ackermannStruct 0 := by
  intro φ hrank (a : Nat) (env : Nat → Nat)
  have h0 : levyRank φ = 0 := Nat.eq_zero_of_le_zero hrank
  let p : Nat → Bool := fun x => evalDelta0 φ (extendEnv (M := ackermannStruct) x env) h0
  refine ⟨filterBits p a a, fun (x : Nat) => ?_⟩
  change ((filterBits p a a) / 2 ^ x) % 2 = 1 ↔
    ackermannStruct.mem x a ∧ Sat ackermannStruct (extendEnv (M := ackermannStruct) x env) φ
  rw [filterBits_mem p a a x]
  constructor
  · intro ⟨_, hmem, hp⟩
    exact ⟨hmem, (evalDelta0_iff φ (extendEnv (M := ackermannStruct) x env) h0).mp hp⟩
  · intro ⟨hmem, hsat⟩
    exact ⟨ackMem_lt hmem, hmem,
           (evalDelta0_iff φ (extendEnv (M := ackermannStruct) x env) h0).mpr hsat⟩

private theorem ackermann_setDiff : HasSetDiff ackermannStruct := by
  intro (a : Nat) (b : Nat)
  let p : Nat → Bool := fun x => !((b / 2 ^ x) % 2 == 1)
  refine ⟨filterBits p a a, fun (x : Nat) => ?_⟩
  change ((filterBits p a a) / 2 ^ x) % 2 = 1 ↔
    ackermannStruct.mem x a ∧ ¬ ackermannStruct.mem x b
  rw [filterBits_mem p a a x]
  constructor
  · intro ⟨_, hmem, hp⟩
    refine ⟨hmem, fun hmb => ?_⟩
    have hbe : ((b / 2 ^ x) % 2 == 1) = true := beq_iff_eq.mpr hmb
    simp only [p, hbe] at hp
    contradiction
  · intro ⟨hmem, hnmb⟩
    refine ⟨ackMem_lt hmem, hmem, ?_⟩
    cases hbe : ((b / 2 ^ x) % 2 == 1) with
    | false => simp [p, hbe]
    | true => exact False.elim (hnmb (beq_iff_eq.mp hbe))

private theorem ackermann_inter : HasInter ackermannStruct := by
  intro (a : Nat) (b : Nat)
  let p : Nat → Bool := fun x => (b / 2 ^ x) % 2 == 1
  refine ⟨filterBits p a a, fun (x : Nat) => ?_⟩
  change ((filterBits p a a) / 2 ^ x) % 2 = 1 ↔
    ackermannStruct.mem x a ∧ ackermannStruct.mem x b
  rw [filterBits_mem p a a x]
  constructor
  · intro ⟨_, hmem, hp⟩
    exact ⟨hmem, beq_iff_eq.mp hp⟩
  · intro ⟨hmem, hmb⟩
    exact ⟨ackMem_lt hmem, hmem, beq_iff_eq.mpr hmb⟩

/-! ### Part 2: Mathias's Non-Standard Cut Model (`NatStar`) -/

private theorem mathias_cut_separation :
    (NatStar.isStandard NatStar.zero ∧
     (∀ k : NatStar, NatStar.isStandard k → NatStar.isStandard (NatStar.succ k)) ∧
     (∀ n : Nat, NatStar.isStandard (Sum.inl n)) ∧
     ¬ (∀ k : NatStar, NatStar.isStandard k)) ∧
    ((∀ x : NatStar, ¬ NatStar.lt x x) ∧
     (∀ x y z : NatStar, NatStar.lt x y → NatStar.lt y z → NatStar.lt x z) ∧
     (∀ x y : NatStar, NatStar.isStandard y → NatStar.lt x y → NatStar.isStandard x)) := by
  refine ⟨⟨trivial, ?_, fun _ => trivial, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | inl n => trivial
    | inr _ => exact False.elim hk
  · intro hall
    exact hall (Sum.inr 0)
  · intro x hxx
    cases x with
    | inl n => exact Nat.lt_irrefl n hxx
    | inr k => exact Nat.lt_irrefl k hxx
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp [NatStar.lt] at hxy hyz ⊢
    · exact Nat.lt_trans hxy hyz
    · exact Nat.lt_trans hxy hyz
  · intro x y hy hxy
    cases x <;> cases y <;> simp [NatStar.isStandard, NatStar.lt] at hy hxy ⊢

/-! ### Part 3: HBL, Gödel's Second Incompleteness Theorem, and Strict `ω`-Reflection Scale -/

private theorem imp_trans (T : TheorySystem) {A B C : T.Sent}
    (h1 : T.Provable (T.imp A B)) (h2 : T.Provable (T.imp B C)) :
    T.Provable (T.imp A C) :=
  T.mp (T.mp (T.s_ax A B C) (T.mp (T.k_ax (T.imp B C) A) h2)) h1

private theorem goedel_second (T : TheorySystem) (P : ProvabilityLogic T)
    (hCons : T.Consistent) : ¬ T.Provable P.Con := by
  intro hCon
  rcases P.diag_neg_box with ⟨G, hG1, hG2⟩
  have hBoxG1 : T.Provable (P.Box (T.imp G (T.not (P.Box G)))) := P.hbl1 hG1
  have hStep1 : T.Provable (T.imp (P.Box G) (P.Box (T.not (P.Box G)))) :=
    T.mp (P.hbl2 G (T.not (P.Box G))) hBoxG1
  have hStep2 :
      T.Provable (T.imp (P.Box (T.not (P.Box G))) (T.imp (P.Box (P.Box G)) (P.Box T.bot))) :=
    P.hbl2 (P.Box G) T.bot
  have hStep3 :
      T.Provable (T.imp (P.Box G) (T.imp (P.Box (P.Box G)) (P.Box T.bot))) :=
    imp_trans T hStep1 hStep2
  have hBoxGToBot : T.Provable (T.imp (P.Box G) (P.Box T.bot)) :=
    T.mp (T.mp (T.s_ax (P.Box G) (P.Box (P.Box G)) (P.Box T.bot)) hStep3) (P.hbl3 G)
  have hNotBoxG : T.Provable (T.not (P.Box G)) :=
    imp_trans T hBoxGToBot hCon
  have hG : T.Provable G := T.mp hG2 hNotBoxG
  have hBoxG : T.Provable (P.Box G) := P.hbl1 hG
  exact hCons (T.mp hNotBoxG hBoxG)

private theorem tower_reflection_scale (W : StratifiedTower) (hCons : W.UnionConsistent) :
    (∀ n : Nat, (W.level n).Consistent) ∧
    (∀ n : Nat, W.Prov (n + 1) (W.hbl n).Con ∧ ¬ W.Prov n (W.hbl n).Con) ∧
    (∀ n : Nat, ∃ φ : W.Sent, W.UnionProv φ ∧ ¬ W.Prov n φ) ∧
    (∀ k : Nat, W.UnionProv (W.hbl k).Con) := by
  have hLevelCons : ∀ n : Nat, (W.level n).Consistent := fun n hbot =>
    hCons ⟨n, hbot⟩
  have hUnprovCon : ∀ n : Nat, ¬ W.Prov n (W.hbl n).Con := fun n =>
    goedel_second (W.level n) (W.hbl n) (hLevelCons n)
  refine ⟨hLevelCons, ?_, ?_, ?_⟩
  · intro n
    exact ⟨W.step_con n, hUnprovCon n⟩
  · intro n
    exact ⟨(W.hbl n).Con, ⟨n + 1, W.step_con n⟩, hUnprovCon n⟩
  · intro k
    exact ⟨k + 1, W.step_con k⟩

/-! ### Part 4: Finite-Type Cantor Hierarchy & `Π¹₁`-Ordinal Monotonicity -/

private theorem typeStage_inj (n : Nat) :
    ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y := by
  refine ⟨fun x y => y = x, fun x y h => ?_⟩
  have hx : (x = x) = (x = y) := congrFun h x
  exact Eq.mp hx rfl

private theorem typeStage_no_surj (n : Nat) :
    ¬ ∃ f : TypeStage n → TypeStage (n + 1), ∀ g, ∃ x, f x = g := by
  rintro ⟨f, hf⟩
  rcases hf (fun x => ¬ f x x) with ⟨a, ha⟩
  have hdiag : f a a ↔ ¬ f a a := by
    have hfa : f a a = (¬ f a a) := congrFun ha a
    exact ⟨Eq.mp hfa, Eq.mpr hfa⟩
  have hnot : ¬ f a a := fun h => hdiag.mp h h
  exact hnot (hdiag.mpr hnot)

private theorem typeStage_z2_embed (n : Nat) :
    ∃ f : TypeStage 1 → TypeStage (n + 1), ∀ x y, f x = f y → x = y := by
  induction n with
  | zero =>
    exact ⟨fun x => x, fun _ _ h => h⟩
  | succ k ih =>
    rcases ih with ⟨f, hf⟩
    rcases typeStage_inj (k + 1) with ⟨g, hg⟩
    exact ⟨fun x => g (f x), fun x y h => hf x y (hg (f x) (f y) h)⟩

private theorem tower_pto_monotonicity
    (W : StratifiedTower) (wfSent : (Nat → Nat → Prop) → W.Sent)
    (baseWF : (Nat → Nat → Prop) → Prop)
    (hbase : PTOLe baseWF (fun R => W.Prov 0 (wfSent R))) :
    (∀ m n : Nat, m ≤ n →
      PTOLe (fun R => W.Prov m (wfSent R)) (fun R => W.Prov n (wfSent R))) ∧
    (∀ n : Nat,
      PTOLe baseWF (fun R => W.Prov n (wfSent R)) ∧
      PTOLe (fun R => W.Prov n (wfSent R)) (fun R => W.UnionProv (wfSent R))) ∧
    PTOLe baseWF (fun R => W.UnionProv (wfSent R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn R hR
    exact W.mono hmn hR
  · intro n
    exact ⟨fun R hR => W.mono (Nat.zero_le n) (hbase R hR),
           fun R hR => ⟨n, hR⟩⟩
  · intro R hR
    exact ⟨0, hbase R hR⟩

end OMA.P_mo_117371

theorem OMA.solution : type_of% @OMA.S_mo_117371.main :=
  ⟨⟨OMA.P_mo_117371.sep_level_monotone,
    OMA.P_mo_117371.full_sep_iff_all_levels,
    OMA.P_mo_117371.sep_neg_of_setDiff,
    OMA.P_mo_117371.sep_conj_of_inter,
    OMA.P_mo_117371.delta0_closed,
    ⟨OMA.P_mo_117371.ackermann_sep0,
     OMA.P_mo_117371.ackermann_setDiff,
     OMA.P_mo_117371.ackermann_inter⟩⟩,
   OMA.P_mo_117371.mathias_cut_separation,
   ⟨OMA.P_mo_117371.goedel_second,
    OMA.P_mo_117371.tower_reflection_scale⟩,
   ⟨OMA.P_mo_117371.typeStage_inj,
    OMA.P_mo_117371.typeStage_no_surj,
    OMA.P_mo_117371.typeStage_z2_embed,
    OMA.P_mo_117371.tower_pto_monotonicity⟩⟩
