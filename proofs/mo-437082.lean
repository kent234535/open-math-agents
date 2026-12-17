import OMAStatements.S_mo_437082

namespace OMA.S_mo_437082

universe u

/-! ### Section 1: Equivalence Relation Quotient Exactness and Pairing -/

private theorem quot_exact_of_equiv {X : Type u} {R : X → X → Prop}
    (hR : IsEquivRel R) {x y : X} (h : Quot.mk R x = Quot.mk R y) : R x y := by
  let P : Quot R → Prop :=
    Quot.lift (fun z => R x z)
      (fun _ _ hab => propext ⟨fun hxa => hR.2.2 hxa hab, fun hxb => hR.2.2 hxb (hR.2.1 hab)⟩)
  have hx : P (Quot.mk R x) := hR.1 x
  rw [h] at hx
  exact hx

private theorem e0_equiv : IsEquivRel E0 := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, fun h => ?_, fun h1 h2 => ?_⟩
  · obtain ⟨N, hN⟩ := h
    exact ⟨N, fun n hn => (hN n hn).symm⟩
  · obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    exact (hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)).trans
      (hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn))

private def pair (k m : Nat) : Nat :=
  (k + m) * (k + m + 1) / 2 + m

private def unpairStep : Nat × Nat → Nat × Nat
  | (0, m) => (m + 1, 0)
  | (k + 1, m) => (k, m + 1)

private def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 => unpairStep (unpair n)

private theorem mul_succ_div_two_step (s : Nat) :
    (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
    have h1 : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
    rw [h1, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem pair_unpairStep (p : Nat × Nat) :
    pair (unpairStep p).1 (unpairStep p).2 = pair p.1 p.2 + 1 := by
  rcases p with ⟨k, m⟩
  cases k with
  | zero =>
    simp only [unpairStep, pair, Nat.zero_add, Nat.add_zero]
    rw [mul_succ_div_two_step]
    omega
  | succ k =>
    simp only [unpairStep, pair]
    have h : k + (m + 1) = k + 1 + m := by omega
    rw [h]
    omega

private theorem unpair_pair_aux (s : Nat) :
    ∀ k m : Nat, k + m = s → unpair (pair k m) = (k, m) := by
  induction s with
  | zero =>
    intro k m h
    have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst hk; subst hm; rfl
  | succ s ih =>
    intro k m h
    induction m generalizing k with
    | zero =>
      have hk : k = s + 1 := by omega
      subst hk
      have hp : pair (s + 1) 0 = pair 0 s + 1 := by
        simpa [unpairStep] using pair_unpairStep (0, s)
      rw [hp, unpair, ih 0 s (by omega)]
      rfl
    | succ m ihm =>
      have hp : pair k (m + 1) = pair (k + 1) m + 1 := by
        simpa [unpairStep] using pair_unpairStep (k + 1, m)
      rw [hp, unpair, ihm (k + 1) (by omega)]
      rfl

private theorem unpair_pair (k m : Nat) : unpair (pair k m) = (k, m) :=
  unpair_pair_aux (k + m) k m rfl

private theorem pair_ge_right (k m : Nat) : m ≤ pair k m := by
  simp only [pair]
  omega

/-! ### Section 2: Part 1 — Well-Orderable Sets Admit No Paradoxical Partition -/

private theorem wellOrdering_exists_unique_min {X : Type u} (hLEM : LEM)
    (W : WellOrdering X) (P : X → Prop) (hne : ∃ x : X, P x) :
    ∃ m : X, (P m ∧ ∀ y : X, P y → ¬ W.lt y m) ∧
      ∀ m' : X, (P m' ∧ ∀ y : X, P y → ¬ W.lt y m') → m' = m := by
  have hex : ∃ m : X, P m ∧ ∀ y : X, P y → ¬ W.lt y m := by
    cases hLEM (∃ m : X, P m ∧ ∀ y : X, P y → ¬ W.lt y m) with
    | inl h => exact h
    | inr hno =>
      exfalso
      have hnone : ∀ x : X, ¬ P x := by
        intro x
        induction x using W.wf.induction with
        | h x ih =>
          intro hPx
          apply hno
          refine ⟨x, hPx, fun y hPy hyx => ih y hyx hPy⟩
      obtain ⟨x, hPx⟩ := hne
      exact hnone x hPx
  obtain ⟨m, hPm, hmin⟩ := hex
  refine ⟨m, ⟨hPm, hmin⟩, fun m' ⟨hPm', hmin'⟩ => ?_⟩
  rcases W.trich m' m with hlt | heq | hgt
  · exact False.elim (hmin m' hPm' hlt)
  · exact heq
  · exact False.elim (hmin' m hPm hgt)

private theorem part1_no_paradoxical_of_wellOrdering
    (hLEM : LEM) (hUC : UniqueChoice.{u, u})
    (X : Type u) (hW : Nonempty (WellOrdering X)) :
    ¬ AdmitsParadoxicalPartition X := by
  obtain ⟨W⟩ := hW
  rintro ⟨R, _, _, hnoInj⟩
  let rel : Quot R → X → Prop := fun c x =>
    Quot.mk R x = c ∧ ∀ y : X, Quot.mk R y = c → ¬ W.lt y x
  have huniq : ∀ c : Quot R, ∃ x : X, rel c x ∧ ∀ x' : X, rel c x' → x' = x := by
    intro c
    have hne : ∃ x : X, Quot.mk R x = c :=
      Quot.ind (β := fun q => ∃ x : X, Quot.mk R x = q) (fun x => ⟨x, rfl⟩) c
    exact wellOrdering_exists_unique_min hLEM W (fun x => Quot.mk R x = c) hne
  obtain ⟨f, hf⟩ := hUC (Quot R) X rel huniq
  apply hnoInj
  refine ⟨f, fun c₁ c₂ heq => ?_⟩
  have h1 := (hf c₁).1
  have h2 := (hf c₂).1
  rw [← h1, ← h2, heq]

/-! ### Section 3: Part 2 — Explicit Injection Cantor -> Quot E0 -/

private def spread (x : Cantor) : Cantor :=
  fun n => x (unpair n).1

private theorem spread_inj_mod_e0 {x y : Cantor} (h : E0 (spread x) (spread y)) : x = y := by
  obtain ⟨N, hN⟩ := h
  funext k
  have hle : N ≤ pair k N := pair_ge_right k N
  have heq := hN (pair k N) hle
  simp only [spread, unpair_pair] at heq
  exact heq

private theorem part2_cantor_inj_quot_e0 :
    ∃ ι : Cantor → Quot E0, Function.Injective ι := by
  refine ⟨fun x => Quot.mk E0 (spread x), fun x y h => ?_⟩
  exact spread_inj_mod_e0 (quot_exact_of_equiv e0_equiv h)

/-! ### Section 4: Part 3 — Power-Set Collapse 2^{|Cantor|} = 2^{|Cantor / E0|} -/

private inductive InChain {α β : Type 0} (f : α → β) (g : β → α) : α → Prop
  | base (a : α) : (∀ b : β, g b ≠ a) → InChain f g a
  | step (a : α) : InChain f g a → InChain f g (g (f a))

private theorem csb_of_lem_uc (hLEM : LEM) (hUC : UniqueChoice.{0, 0})
    {α β : Type 0} (f : α → β) (hf : Function.Injective f)
    (g : β → α) (hg : Function.Injective g) :
    ∃ h : α → β, Function.Injective h ∧ Function.Surjective h := by
  let R : α → β → Prop := fun a b =>
    (InChain f g a ∧ b = f a) ∨ (¬ InChain f g a ∧ g b = a)
  have huniq : ∀ a : α, ∃ b : β, R a b ∧ ∀ b' : β, R a b' → b' = b := by
    intro a
    cases hLEM (InChain f g a) with
    | inl hin =>
      refine ⟨f a, Or.inl ⟨hin, rfl⟩, fun b' hb' => ?_⟩
      rcases hb' with ⟨_, heq⟩ | ⟨hnot, _⟩
      · exact heq
      · exact False.elim (hnot hin)
    | inr hnot =>
      have hex : ∃ b : β, g b = a := by
        cases hLEM (∃ b : β, g b = a) with
        | inl h => exact h
        | inr hno =>
          exfalso
          exact hnot (InChain.base a (fun b hb => hno ⟨b, hb⟩))
      obtain ⟨b, hb⟩ := hex
      refine ⟨b, Or.inr ⟨hnot, hb⟩, fun b' hb' => ?_⟩
      rcases hb' with ⟨hin, _⟩ | ⟨_, hb'⟩
      · exact False.elim (hnot hin)
      · exact hg (hb'.trans hb.symm)
  obtain ⟨h, hh⟩ := hUC α β R huniq
  refine ⟨h, fun a₁ a₂ heq => ?_, fun b => ?_⟩
  · rcases hh a₁ with ⟨hin₁, hf₁⟩ | ⟨hnot₁, hg₁⟩
    · rcases hh a₂ with ⟨_, hf₂⟩ | ⟨hnot₂, hg₂⟩
      · exact hf (hf₁.symm.trans (heq.trans hf₂))
      · exfalso
        have hstep : InChain f g (g (f a₁)) := InChain.step a₁ hin₁
        rw [← hf₁, heq, hg₂] at hstep
        exact hnot₂ hstep
    · rcases hh a₂ with ⟨hin₂, hf₂⟩ | ⟨_, hg₂⟩
      · exfalso
        have hstep : InChain f g (g (f a₂)) := InChain.step a₂ hin₂
        rw [← hf₂, ← heq, hg₁] at hstep
        exact hnot₁ hstep
      · rw [← hg₁, heq, hg₂]
  · cases hLEM (InChain f g (g b)) with
    | inr hnot =>
      refine ⟨g b, ?_⟩
      rcases hh (g b) with ⟨hin, _⟩ | ⟨_, hgb⟩
      · exact False.elim (hnot hin)
      · exact hg hgb
    | inl hin =>
      generalize heq_g : g b = a at hin
      cases hin with
      | base _ hno => exact False.elim (hno b heq_g)
      | step a' ha' =>
        have hfa : f a' = b := hg heq_g.symm
        refine ⟨a', ?_⟩
        rcases hh a' with ⟨_, hha⟩ | ⟨hnot, _⟩
        · exact hha.trans hfa
        · exact False.elim (hnot ha')

private theorem part3_powerset_collapse (hLEM : LEM) (hUC : UniqueChoice.{0, 0}) :
    ∃ f : (Cantor → Prop) → (Quot E0 → Prop),
      Function.Injective f ∧ Function.Surjective f := by
  let ι : Cantor → Quot E0 := fun x => Quot.mk E0 (spread x)
  have hι : Function.Injective ι := fun x y h =>
    spread_inj_mod_e0 (quot_exact_of_equiv e0_equiv h)
  let F : (Cantor → Prop) → (Quot E0 → Prop) := fun A c => ∃ x : Cantor, ι x = c ∧ A x
  have hF : Function.Injective F := by
    intro A B hAB
    funext x
    apply propext
    have heq := congrFun hAB (ι x)
    constructor
    · intro hAx
      have h1 : F A (ι x) := ⟨x, rfl, hAx⟩
      rw [heq] at h1
      obtain ⟨y, hy, hBy⟩ := h1
      rw [← hι hy]
      exact hBy
    · intro hBx
      have h1 : F B (ι x) := ⟨x, rfl, hBx⟩
      rw [← heq] at h1
      obtain ⟨y, hy, hAy⟩ := h1
      rw [← hι hy]
      exact hAy
  let G : (Quot E0 → Prop) → (Cantor → Prop) := fun S x => S (Quot.mk E0 x)
  have hG : Function.Injective G := by
    intro S T hST
    funext c
    exact Quot.ind (β := fun q => S q = T q) (fun x => congrFun hST x) c
  exact csb_of_lem_uc hLEM hUC F hF G hG

/-! ### Section 5: Part 4 — Baire Category, Zero-One Law, and Division Paradox -/

private theorem dc0_to_cc0 (hDC : DependentChoice0)
    {α : Type 0} {P : Nat → α → Prop} (h : ∀ n : Nat, ∃ a : α, P n a) :
    ∃ f : Nat → α, ∀ n : Nat, P n (f n) := by
  obtain ⟨a₀, ha₀⟩ := h 0
  let R : Nat × α → Nat × α → Prop := fun s t => t.1 = s.1 + 1 ∧ P t.1 t.2
  have hR : ∀ s : Nat × α, ∃ t : Nat × α, R s t := by
    intro s
    obtain ⟨b, hb⟩ := h (s.1 + 1)
    exact ⟨(s.1 + 1, b), rfl, hb⟩
  obtain ⟨g, hg0, hgstep⟩ := hDC (Nat × α) R hR (0, a₀)
  have hgn : ∀ n : Nat, (g n).1 = n ∧ P n (g n).2 := by
    intro n
    induction n with
    | zero =>
      rw [hg0]
      exact ⟨rfl, ha₀⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hgstep n
      rw [ih.1] at h1
      have h2' : P (n + 1) (g (n + 1)).2 :=
        Eq.ndrec (motive := fun m => P m (g (n + 1)).2) h2 h1
      exact ⟨h1, h2'⟩
  exact ⟨fun n => (g n).2, fun n => (hgn n).2⟩

private theorem meager_mono {A B : Cantor → Prop}
    (hsub : ∀ x : Cantor, A x → B x) (hB : IsMeager B) : IsMeager A := by
  obtain ⟨F, hFnd, hFcov⟩ := hB
  exact ⟨F, hFnd, fun x hAx => hFcov x (hsub x hAx)⟩

private theorem meager_empty : IsMeager (fun _ : Cantor => False) :=
  ⟨fun _ _ => False, fun _ _ => ⟨[], fun _ _ h => h⟩, fun _ h => False.elim h⟩

private theorem meager_union {A B : Cantor → Prop} (hA : IsMeager A) (hB : IsMeager B) :
    IsMeager (fun x => A x ∨ B x) := by
  obtain ⟨F, hFnd, hFcov⟩ := hA
  obtain ⟨G, hGnd, hGcov⟩ := hB
  let H : Nat → (Cantor → Prop) := fun n =>
    if n % 2 = 0 then F (n / 2) else G (n / 2)
  refine ⟨H, fun n => ?_, fun x hx => ?_⟩
  · simp only [H]
    cases Nat.decEq (n % 2) 0 with
    | isTrue he => rw [if_pos he]; exact hFnd (n / 2)
    | isFalse he => rw [if_neg he]; exact hGnd (n / 2)
  · rcases hx with hAx | hBx
    · obtain ⟨n, hn⟩ := hFcov x hAx
      refine ⟨2 * n, ?_⟩
      simp only [H]
      rw [if_pos (Nat.mul_mod_right 2 n), Nat.mul_div_right n (by decide : 0 < 2)]
      exact hn
    · obtain ⟨n, hn⟩ := hGcov x hBx
      refine ⟨2 * n + 1, ?_⟩
      simp only [H]
      have hmod : (2 * n + 1) % 2 ≠ 0 := by rw [Nat.mul_add_mod]; decide
      have hdiv : (2 * n + 1) / 2 = n := by
        rw [Nat.add_comm, Nat.add_mul_div_left 1 n (by decide : 0 < 2)]
        exact Nat.zero_add n
      rw [if_neg hmod, hdiv]
      exact hn

private theorem meager_countable_union (hDC : DependentChoice0)
    (A : Nat → (Cantor → Prop)) (hA : ∀ k : Nat, IsMeager (A k)) :
    IsMeager (fun x => ∃ k : Nat, A k x) := by
  obtain ⟨F, hF⟩ := dc0_to_cc0 hDC hA
  refine ⟨fun n => F (unpair n).1 (unpair n).2, fun n => (hF (unpair n).1).1 (unpair n).2, ?_⟩
  rintro x ⟨k, hkx⟩
  obtain ⟨m, hm⟩ := (hF k).2 x hkx
  refine ⟨pair k m, ?_⟩
  dsimp only
  rw [unpair_pair]
  exact hm

/-- Baire Category Theorem on Cantor space: every comeager set is nonempty (under DC0 + LEM). -/
private theorem baire_category_cantor (hDC : DependentChoice0) (hLEM : LEM)
    {A : Cantor → Prop} (hA : IsMeager (fun x => ¬ A x)) : ∃ x : Cantor, A x := by
  obtain ⟨F, hFnd, hFcov⟩ := hA
  let R : Nat × List Bool → Nat × List Bool → Prop := fun p q =>
    q.1 = p.1 + 1 ∧
    ∃ t : List Bool, 1 ≤ t.length ∧ q.2 = p.2 ++ t ∧ ∀ x : Cantor, cyl q.2 x → ¬ F p.1 x
  have hR : ∀ p : Nat × List Bool, ∃ q : Nat × List Bool, R p q := by
    intro ⟨n, s⟩
    obtain ⟨t, ht⟩ := hFnd n (s ++ [false])
    refine ⟨(n + 1, s ++ (false :: t)), rfl, false :: t, Nat.le_add_left 1 t.length, rfl, ?_⟩
    intro x hx
    apply ht x
    rw [List.append_assoc]
    exact hx
  obtain ⟨g, hg0, hgstep⟩ := hDC (Nat × List Bool) R hR (0, [])
  have hgn : ∀ n : Nat, (g n).1 = n := by
    intro n
    induction n with
    | zero => rw [hg0]
    | succ n ih => exact (hgstep n).1.trans (congrArg (· + 1) ih)
  have hlen_ge : ∀ n : Nat, n ≤ (g n).2.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨_, t, ht_len, hq_eq, _⟩ := hgstep n
      rw [hq_eq, List.length_append]
      exact Nat.add_le_add ih ht_len
  have hget_step : ∀ (n k : Nat) (hk : k < (g n).2.length),
      (g (n + 1)).2[k]'(by
        obtain ⟨_, t, _, hq_eq, _⟩ := hgstep n
        rw [hq_eq, List.length_append]
        exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) = (g n).2[k]'hk := by
    intro n k hk
    obtain ⟨_, t, _, hq_eq, _⟩ := hgstep n
    have h1 : (g (n + 1)).2[k]'(by rw [hq_eq, List.length_append]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) =
        ((g n).2 ++ t)[k]'(by rw [List.length_append]; exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) := by
      congr 1
    rw [h1, List.getElem_append_left hk]
  have hlen_mono : ∀ {n m : Nat}, n ≤ m → (g n).2.length ≤ (g m).2.length := by
    intro n m hnm
    induction hnm with
    | refl => exact Nat.le_refl _
    | @step m' _ ih =>
      obtain ⟨_, t, _, hq_eq, _⟩ := hgstep m'
      rw [hq_eq, List.length_append]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
  have hget_le : ∀ {n m k : Nat} (hnm : n ≤ m) (hk : k < (g n).2.length),
      (g m).2[k]'(Nat.lt_of_lt_of_le hk (hlen_mono hnm)) = (g n).2[k]'hk := by
    intro n m k hnm hk
    induction hnm with
    | refl => rfl
    | @step m' hle ih =>
      have hkm' : k < (g m').2.length := Nat.lt_of_lt_of_le hk (hlen_mono hle)
      rw [hget_step m' k hkm', ih]
  let x : Cantor := fun k => (g (k + 1)).2[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hlen_ge (k + 1)))
  have hcyl : ∀ n : Nat, cyl (g n).2 x := by
    intro n k hk
    cases Nat.decLe (k + 1) n with
    | isTrue hle =>
      exact (hget_le hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hlen_ge (k + 1)))).symm
    | isFalse hnot =>
      have hle : n ≤ k + 1 := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
      exact hget_le hle hk
  have hnotF : ∀ n : Nat, ¬ F n x := by
    intro n
    obtain ⟨_, _, _, _, havoid⟩ := hgstep n
    have hgn_eq : (g n).1 = n := hgn n
    rw [hgn_eq] at havoid
    exact havoid x (hcyl (n + 1))
  refine ⟨x, ?_⟩
  cases hLEM (A x) with
  | inl hAx => exact hAx
  | inr hnotA =>
    exfalso
    obtain ⟨n, hn⟩ := hFcov x hnotA
    exact hnotF n hn

/-- Override the first t.length coordinates of x by t. -/
private def override (t : List Bool) (x : Cantor) : Cantor :=
  fun i => if hi : i < t.length then t[i] else x i

private theorem e0_override (t : List Bool) (x : Cantor) : E0 (override t x) x := by
  refine ⟨t.length, fun n hn => ?_⟩
  simp only [override]
  rw [dif_neg (Nat.not_lt.mpr hn)]

private theorem cyl_override (t : List Bool) (x : Cantor) : cyl t (override t x) := by
  intro i hi
  simp only [override, dif_pos hi]

/-- Check whether two prefixes u and t agree on their common indices. -/
private def prefixCompat : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | a :: u, b :: t => (a == b) && prefixCompat u t

private theorem prefixCompat_false_imp : ∀ {u t : List Bool}, prefixCompat u t = false →
    ∀ (x : Cantor), cyl u x → cyl t x → False
  | [], _, h, _, _, _ => by cases h
  | _ :: _, [], h, _, _, _ => by cases h
  | a :: u, b :: t, h, x, hu, ht => by
    simp only [prefixCompat, Bool.and_eq_false_iff] at h
    rcases h with hab | hrec
    · have h0 : a = b := (hu 0 (Nat.zero_lt_succ _)).symm.trans (ht 0 (Nat.zero_lt_succ _))
      subst h0
      cases a <;> cases hab
    · exact prefixCompat_false_imp hrec (fun i => x (i + 1))
        (fun i hi => hu (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => ht (i + 1) (Nat.succ_lt_succ hi))

/-- Transporting a nowhere dense set along prefix override preserves nowhere-denseness. -/
private theorem nowhereDense_override_cyl {s t : List Bool} (hlen : s.length = t.length)
    {F : Cantor → Prop} (hF : IsNowhereDense F) :
    IsNowhereDense (fun x => cyl t x ∧ F (override s x)) := by
  intro u
  cases hcomp : prefixCompat u t with
  | false =>
    refine ⟨[], fun x hx hxt => ?_⟩
    rw [List.append_nil] at hx
    exact prefixCompat_false_imp hcomp x hx hxt.1
  | true =>
    let u' : List Bool := u ++ t.drop u.length
    let w : List Bool := s ++ u'.drop s.length
    obtain ⟨v, hv⟩ := hF w
    refine ⟨t.drop u.length ++ v, fun x hx ⟨_, hFx⟩ => ?_⟩
    rw [← List.append_assoc] at hx
    refine hv (override s x) ?_ hFx
    intro i hi
    have hlen_u' : t.length ≤ u'.length := by
      simp only [u', List.length_append, List.length_drop]
      cases Nat.decLe u.length t.length with
      | isTrue hle =>
        rw [Nat.add_sub_of_le hle]
        exact Nat.le_refl _
      | isFalse hle =>
        exact Nat.le_trans (Nat.le_of_not_ge hle) (Nat.le_add_right _ _)
    have hlen_su' : s.length ≤ u'.length := by rw [hlen]; exact hlen_u'
    have hlen_w : w.length = u'.length := by
      simp only [w, List.length_append, List.length_drop]
      exact Nat.add_sub_of_le hlen_su'
    have hi' : i < (u' ++ v).length := by
      rw [List.length_append] at hi ⊢
      rw [hlen_w] at hi
      exact hi
    have hxi := hx i hi'
    cases Nat.decLt i s.length with
    | isTrue his =>
      have hiw : i < w.length := by
        simp only [w, List.length_append]
        exact Nat.lt_of_lt_of_le his (Nat.le_add_right _ _)
      rw [List.getElem_append_left hiw, List.getElem_append_left his]
      simp only [override, dif_pos his]
    | isFalse his =>
      simp only [override, dif_neg his]
      cases Nat.decLt i w.length with
      | isTrue hiw =>
        have hiu' : i < u'.length := by rw [← hlen_w]; exact hiw
        rw [List.getElem_append_left hiu'] at hxi
        rw [List.getElem_append_left hiw, List.getElem_append_right (Nat.le_of_not_lt his)]
        simp only [List.getElem_drop]
        rw [hxi]
        congr 1
        exact (Nat.add_sub_of_le (Nat.le_of_not_lt his)).symm
      | isFalse hiw =>
        have hiu' : ¬ (i < u'.length) := by rw [← hlen_w]; exact hiw
        rw [List.getElem_append_right (Nat.le_of_not_lt hiu')] at hxi
        rw [List.getElem_append_right (Nat.le_of_not_lt hiw)]
        rw [hxi]
        congr 1
        rw [hlen_w]

private theorem meager_override_cyl {s t : List Bool} (hlen : s.length = t.length)
    {A : Cantor → Prop} (hA : IsMeager A) :
    IsMeager (fun x => cyl t x ∧ A (override s x)) := by
  obtain ⟨F, hFnd, hFcov⟩ := hA
  refine ⟨fun n x => cyl t x ∧ F n (override s x),
    fun n => nowhereDense_override_cyl hlen (hFnd n),
    fun x ⟨ht, hAx⟩ => ?_⟩
  obtain ⟨n, hn⟩ := hFcov (override s x) hAx
  exact ⟨n, ht, hn⟩

/-- Finite list of all Boolean prefixes of a given length k. -/
private def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBoolLists k).map (false :: ·) ++ (allBoolLists k).map (true :: ·)

private theorem allBoolLists_length (k : Nat) :
    ∀ t ∈ allBoolLists k, t.length = k := by
  induction k with
  | zero =>
    intro t ht
    simp only [allBoolLists, List.mem_singleton] at ht
    rw [ht]; rfl
  | succ k ih =>
    intro t ht
    simp only [allBoolLists, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [ih u hu]
    · simp [ih u hu]

private theorem mem_allBoolLists (t : List Bool) : t ∈ allBoolLists t.length := by
  induction t with
  | nil => simp [allBoolLists]
  | cons b tl ih =>
    simp only [List.length_cons, allBoolLists, List.mem_append, List.mem_map]
    cases b with
    | false => exact Or.inl ⟨tl, ih, rfl⟩
    | true => exact Or.inr ⟨tl, ih, rfl⟩

private theorem meager_finite_list_union {α : Type 0} (L : List α) (P : α → Cantor → Prop)
    (hP : ∀ a ∈ L, IsMeager (P a)) :
    IsMeager (fun x => ∃ a ∈ L, P a x) := by
  induction L with
  | nil =>
    exact meager_mono (fun _ ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)) meager_empty
  | cons a tl ih =>
    have h1 : IsMeager (P a) := hP a List.mem_cons_self
    have h2 : IsMeager (fun x => ∃ b ∈ tl, P b x) :=
      ih (fun b hb => hP b (List.mem_cons_of_mem a hb))
    refine meager_mono ?_ (meager_union h1 h2)
    rintro x ⟨b, hb, hbx⟩
    cases List.mem_cons.mp hb with
    | inl hba => exact Or.inl (hba ▸ hbx)
    | inr hbtl => exact Or.inr ⟨b, hbtl, hbx⟩

/-- Kuratowski-Ulam Zero-One Law: every E0-invariant set with the Baire property
    is either meager or comeager. -/
private theorem zero_one_law_e0 (hLEM : LEM) {A : Cantor → Prop}
    (hInv : ∀ x y : Cantor, E0 x y → (A x ↔ A y))
    (hBP : HasBaireProperty A) :
    IsMeager A ∨ IsMeager (fun x => ¬ A x) := by
  obtain ⟨U, hUopen, hUmeag⟩ := hBP
  cases hLEM (∃ x : Cantor, U x) with
  | inr hUempty =>
    left
    refine meager_mono (fun x hAx => Or.inl ⟨hAx, fun hUx => hUempty ⟨x, hUx⟩⟩) hUmeag
  | inl hUne =>
    right
    obtain ⟨x₀, hUx₀⟩ := hUne
    obtain ⟨s, _, hsU⟩ := hUopen x₀ hUx₀
    have hs_meag : IsMeager (fun y => cyl s y ∧ ¬ A y) :=
      meager_mono (fun y ⟨hsy, hnAy⟩ => Or.inr ⟨hsU y hsy, hnAy⟩) hUmeag
    have hall : ∀ t ∈ allBoolLists s.length, IsMeager (fun x => cyl t x ∧ ¬ A x) := by
      intro t ht
      have hlen : s.length = t.length := (allBoolLists_length s.length t ht).symm
      have htr := meager_override_cyl hlen hs_meag
      refine meager_mono (fun x ⟨htx, hnAx⟩ => ⟨htx, cyl_override s x, ?_⟩) htr
      intro hAs
      exact hnAx ((hInv (override s x) x (e0_override s x)).mp hAs)
    have hfin := meager_finite_list_union (allBoolLists s.length)
      (fun t x => cyl t x ∧ ¬ A x) hall
    refine meager_mono (fun x hnAx => ?_) hfin
    let t : List Bool := List.ofFn (fun i : Fin s.length => x i.val)
    have ht_len : t.length = s.length := List.length_ofFn
    have ht_mem : t ∈ allBoolLists s.length := by
      rw [← ht_len]
      exact mem_allBoolLists t
    have ht_cyl : cyl t x := by
      intro i hi
      simp only [t, List.getElem_ofFn]
    exact ⟨t, ht_mem, ht_cyl, hnAx⟩

/-- Binary decoding of Nat into List Bool (surjective onto all finite Boolean lists). -/
private def decodeBoolList (n : Nat) : List Bool :=
  match n with
  | 0 => []
  | k + 1 =>
    have : k / 2 < k + 1 := Nat.lt_succ_of_le (Nat.div_le_self k 2)
    (decide (k % 2 = 1)) :: decodeBoolList (k / 2)
termination_by n

private def encodeBoolList : List Bool → Nat
  | [] => 0
  | false :: tl => 2 * encodeBoolList tl + 1
  | true :: tl => 2 * encodeBoolList tl + 2

private theorem decodeBoolList_encodeBoolList (s : List Bool) :
    decodeBoolList (encodeBoolList s) = s := by
  induction s with
  | nil =>
    simp only [encodeBoolList]
    rw [decodeBoolList]
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [encodeBoolList]
      rw [decodeBoolList]
      have hmod : (2 * encodeBoolList tl) % 2 = 0 := Nat.mul_mod_right 2 _
      have hdiv : (2 * encodeBoolList tl) / 2 = encodeBoolList tl :=
        Nat.mul_div_right _ (by decide : 0 < 2)
      rw [hmod, hdiv, ih]; rfl
    | true =>
      simp only [encodeBoolList]
      rw [decodeBoolList]
      have hmod : (2 * encodeBoolList tl + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
      have hdiv : (2 * encodeBoolList tl + 1) / 2 = encodeBoolList tl := by
        rw [Nat.add_comm, Nat.add_mul_div_left 1 _ (by decide : 0 < 2)]
        exact Nat.zero_add _
      rw [hmod, hdiv, ih]
      rfl

private theorem singleton_nowhereDense (z : Cantor) :
    IsNowhereDense (fun y : Cantor => y = z) := by
  intro s
  refine ⟨[!(z s.length)], fun x hx heq => ?_⟩
  have h1 := hx s.length (by simp)
  rw [List.getElem_append_right (Nat.le_refl s.length)] at h1
  simp only [Nat.sub_self, List.getElem_cons_zero] at h1
  rw [heq] at h1
  cases hz : z s.length <;> rw [hz] at h1 <;> cases h1

/-- Every E0 equivalence class is countable, hence meager in Cantor space. -/
private theorem e0_class_meager (x₀ : Cantor) : IsMeager (fun y : Cantor => E0 x₀ y) := by
  refine ⟨fun n y => y = override (decodeBoolList n) x₀,
    fun n => singleton_nowhereDense (override (decodeBoolList n) x₀),
    fun y hy => ?_⟩
  obtain ⟨N, hN⟩ := hy
  let s : List Bool := List.ofFn (fun i : Fin N => y i.val)
  refine ⟨encodeBoolList s, ?_⟩
  dsimp only
  rw [decodeBoolList_encodeBoolList]
  funext i
  simp only [override]
  have hslen : s.length = N := List.length_ofFn
  cases Nat.decLt i s.length with
  | isTrue hi =>
    rw [dif_pos hi]
    simp only [s, List.getElem_ofFn]
  | isFalse hi =>
    rw [dif_neg hi]
    have hge : N ≤ i := by rw [← hslen]; exact Nat.le_of_not_lt hi
    exact (hN i hge).symm

/-- Main Division Paradox Theorem: under DC0, LEM, and the Baire property for all
    subsets of Cantor space, there is no injection Quot E0 -> Cantor. -/
private theorem part4_no_inj_quot_e0_to_cantor
    (hDC : DependentChoice0) (hLEM : LEM) (hBP : AllBaireProperty) :
    ¬ ∃ f : Quot E0 → Cantor, Function.Injective f := by
  rintro ⟨f, hf⟩
  let g : Cantor → Cantor := fun x => f (Quot.mk E0 x)
  have hg_inv : ∀ x y : Cantor, E0 x y → g x = g y := by
    intro x y hxy
    simp only [g]
    rw [Quot.sound hxy]
  have hbit : ∀ n : Nat, ∃ b : Bool, IsMeager (fun x => g x n ≠ b) := by
    intro n
    have hinv : ∀ x y : Cantor, E0 x y → (g x n = true ↔ g y n = true) := by
      intro x y hxy
      rw [hg_inv x y hxy]
    cases zero_one_law_e0 hLEM hinv (hBP (fun x => g x n = true)) with
    | inl hmeag =>
      refine ⟨false, meager_mono (fun x hne => ?_) hmeag⟩
      cases hgx : g x n with
      | false => exact False.elim (hne hgx)
      | true => rfl
    | inr hcomeag =>
      exact ⟨true, hcomeag⟩
  obtain ⟨b, hb⟩ := dc0_to_cc0 hDC hbit
  have hC_comeag : IsMeager (fun x => ¬ (∀ n : Nat, g x n = b n)) := by
    have hunion := meager_countable_union hDC (fun n x => g x n ≠ b n) hb
    refine meager_mono (fun x hnot => ?_) hunion
    cases hLEM (∃ n : Nat, g x n ≠ b n) with
    | inl h => exact h
    | inr hno =>
      exfalso
      apply hnot
      intro n
      cases hLEM (g x n = b n) with
      | inl heq => exact heq
      | inr hne => exact False.elim (hno ⟨n, hne⟩)
  obtain ⟨x₁, hx₁⟩ := baire_category_cantor hDC hLEM hC_comeag
  have hC2_comeag : IsMeager (fun x => ¬ ((∀ n : Nat, g x n = b n) ∧ ¬ E0 x₁ x)) := by
    have hu := meager_union hC_comeag (e0_class_meager x₁)
    refine meager_mono (fun x hnot => ?_) hu
    cases hLEM (∀ n : Nat, g x n = b n) with
    | inr hnotC => exact Or.inl hnotC
    | inl hC =>
      cases hLEM (E0 x₁ x) with
      | inl hE => exact Or.inr hE
      | inr hnE => exact False.elim (hnot ⟨hC, hnE⟩)
  obtain ⟨x₂, hx₂_eq, hx₂_ne⟩ := baire_category_cantor hDC hLEM hC2_comeag
  have hg_eq : g x₁ = g x₂ := by
    funext n
    rw [hx₁ n, hx₂_eq n]
  have hq_eq : Quot.mk E0 x₁ = Quot.mk E0 x₂ := hf hg_eq
  exact hx₂_ne (quot_exact_of_equiv e0_equiv hq_eq)

/-! ### Main Theorem -/

private theorem main_proof :
    (LEM → UniqueChoice.{u, u} →
      ∀ (X : Type u), Nonempty (WellOrdering X) → ¬ AdmitsParadoxicalPartition X) ∧
    (∃ ι : Cantor → Quot E0, Function.Injective ι) ∧
    (LEM → UniqueChoice.{0, 0} →
      ∃ (f : (Cantor → Prop) → (Quot E0 → Prop)),
        Function.Injective f ∧ Function.Surjective f) ∧
    (DependentChoice0 → LEM → AllBaireProperty →
      (¬ ∃ f : Quot E0 → Cantor, Function.Injective f) ∧
      AdmitsParadoxicalPartition Cantor) := by
  refine ⟨part1_no_paradoxical_of_wellOrdering, part2_cantor_inj_quot_e0,
    part3_powerset_collapse, fun hDC hLEM hBP => ?_⟩
  have hno := part4_no_inj_quot_e0_to_cantor hDC hLEM hBP
  exact ⟨hno, E0, e0_equiv, part2_cantor_inj_quot_e0, hno⟩

end OMA.S_mo_437082

theorem OMA.solution : type_of% @OMA.S_mo_437082.main :=
  OMA.S_mo_437082.main_proof
