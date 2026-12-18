import OMAStatements.S_mo_413658

/-!
# Proof of `mo-413658`: Definable Partition Principle, PP, AC, and the Basic Fraenkel Model

We prove `OMA.S_mo_413658.main` from first principles (relying only on `Mathlib.Init`):
1. `AC → PP → DPP` for any `SetModel`.
2. Automorphism invariance of parameter-free definable sets in any extensional `SetModel`.
3. Construction of the Basic Fraenkel permutation model `FMModel` inside `V_{ω + ω}` over
   countably many Quine atoms via a reusable cumulative direct-limit tower (`BaseUniverse`),
   verification of all seven Zermelo axioms (`IsZermeloModel`), and refutation of `SatisfiesDPP`
   (hence `SatisfiesPP` and `SatisfiesAC`) using explicit parameter-free `{∈}`-formulas defining
   the finite subsets of atoms of cardinality `≥ 2` and their cardinality partition.
-/

namespace OMA.S_mo_413658

/-! ## Section 1: General Set-Model Implications and Automorphism Invariance -/

private theorem ac_implies_pp (M : SetModel) (hAC : SatisfiesAC M) : SatisfiesPP M := by
  intro B A hPart
  obtain ⟨f, hFunc, hChoice⟩ := hAC B A hPart.1
  refine ⟨f, hFunc, ?_⟩
  intro x₁ x₂ y p₁ p₂ hx₁ hx₂ hp₁ hp₂ hpair₁ hpair₂
  have hy₁ : M.mem y x₁ := hChoice x₁ y p₁ hx₁ hp₁ hpair₁
  have hy₂ : M.mem y x₂ := hChoice x₂ y p₂ hx₂ hp₂ hpair₂
  exact hPart.2.1 x₁ x₂ y hx₁ hx₂ hy₁ hy₂

private theorem pp_implies_dpp (M : SetModel) (hPP : SatisfiesPP M) : SatisfiesDPP M := by
  intro _φ _ψ A B _hA _hB hPart
  exact hPP B A hPart

private theorem aut_inj {M : SetModel} (σ : SetAut M) {x y : M.Carrier}
    (h : σ.toFun x = σ.toFun y) : x = y := by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact this

private theorem envUpdate_comp {α β : Type} (f : α → β) (env : Nat → α) (k : Nat) (x : α) :
    (fun n => f (envUpdate env k x n)) = envUpdate (fun n => f (env n)) k (f x) := by
  funext n
  unfold envUpdate
  by_cases h : n = k
  · simp [h]
  · simp [h]

private theorem satisfies_aut {M : SetModel} (σ : SetAut M) :
    ∀ (φ : Formula) (env : Nat → M.Carrier),
      Satisfies M (fun n => σ.toFun (env n)) φ ↔ Satisfies M env φ
  | .eq i j, env => by
      simp only [Satisfies]
      exact ⟨fun h => aut_inj σ h, fun h => congrArg σ.toFun h⟩
  | .mem i j, env => by
      simp only [Satisfies]
      exact σ.map_mem (env i) (env j)
  | .neg φ, env => by
      simp only [Satisfies]
      exact not_congr (satisfies_aut σ φ env)
  | .and φ ψ, env => by
      simp only [Satisfies]
      exact and_congr (satisfies_aut σ φ env) (satisfies_aut σ ψ env)
  | .ex k φ, env => by
      simp only [Satisfies]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨σ.invFun y, ?_⟩
        rw [← satisfies_aut σ φ (envUpdate env k (σ.invFun y))]
        rw [envUpdate_comp, σ.right_inv]
        exact hy
      · rintro ⟨x, hx⟩
        refine ⟨σ.toFun x, ?_⟩
        rw [← envUpdate_comp]
        exact (satisfies_aut σ φ (envUpdate env k x)).mpr hx

private theorem satisfies_env_agree {M : SetModel} :
    ∀ (φ : Formula) (env₁ env₂ : Nat → M.Carrier),
      (∀ v, IsFree v φ → env₁ v = env₂ v) →
      (Satisfies M env₁ φ ↔ Satisfies M env₂ φ)
  | .eq i j, env₁, env₂, h => by
      simp only [Satisfies]
      rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | .mem i j, env₁, env₂, h => by
      simp only [Satisfies]
      rw [h i (Or.inl rfl), h j (Or.inr rfl)]
  | .neg φ, env₁, env₂, h => by
      simp only [Satisfies]
      exact not_congr (satisfies_env_agree φ env₁ env₂ h)
  | .and φ ψ, env₁, env₂, h => by
      simp only [Satisfies]
      exact and_congr
        (satisfies_env_agree φ env₁ env₂ (fun v hv => h v (Or.inl hv)))
        (satisfies_env_agree ψ env₁ env₂ (fun v hv => h v (Or.inr hv)))
  | .ex k φ, env₁, env₂, h => by
      simp only [Satisfies]
      refine exists_congr (fun x => satisfies_env_agree φ _ _ ?_)
      intro v hv
      unfold envUpdate
      by_cases hvk : v = k
      · simp [hvk]
      · simp [hvk]
        exact h v ⟨hvk, hv⟩

private theorem aut_fixes_definable (M : SetModel) (hExt : SatisfiesExtensionality M)
    (σ : SetAut M) (φ : Formula) (a : M.Carrier) (hDef : DefinesSet M φ a) :
    σ.toFun a = a := by
  apply hExt
  intro z
  have h1 : M.mem z (σ.toFun a) ↔ M.mem (σ.invFun z) a := by
    have := σ.map_mem (σ.invFun z) a
    rw [σ.right_inv] at this
    exact this
  rw [h1, hDef.2 (σ.invFun z), hDef.2 z]
  have h2 := satisfies_aut σ φ (fun _ => σ.invFun z)
  have hfun : (fun (_ : Nat) => σ.toFun (σ.invFun z)) = (fun _ => z) := by
    funext _
    exact σ.right_inv z
  rw [hfun] at h2
  exact h2.symm

/-! ## Section 2: Permutations of `Nat` and Finite Supports -/

private structure NatPerm where
  toFun : Nat → Nat
  invFun : Nat → Nat
  left_inv : ∀ n, invFun (toFun n) = n
  right_inv : ∀ n, toFun (invFun n) = n

private theorem natPerm_ext {π₁ π₂ : NatPerm} (h : ∀ n, π₁.toFun n = π₂.toFun n) : π₁ = π₂ := by
  cases π₁ with
  | mk f₁ g₁ hl₁ hr₁ =>
      cases π₂ with
      | mk f₂ g₂ hl₂ hr₂ =>
          have hf : f₁ = f₂ := funext h
          subst hf
          have hg : g₁ = g₂ := by
            funext n
            have := congrArg g₁ (hr₂ n)
            rw [hl₁] at this
            exact this.symm
          subst hg
          rfl

private def NatPerm.id : NatPerm :=
  ⟨fun n => n, fun n => n, fun _ => rfl, fun _ => rfl⟩

private def NatPerm.symm (π : NatPerm) : NatPerm :=
  ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩

private def NatPerm.comp (π₁ π₂ : NatPerm) : NatPerm where
  toFun n := π₁.toFun (π₂.toFun n)
  invFun n := π₂.invFun (π₁.invFun n)
  left_inv n := by rw [π₁.left_inv, π₂.left_inv]
  right_inv n := by rw [π₂.right_inv, π₁.right_inv]

private theorem natPerm_comp_symm (π : NatPerm) : π.comp π.symm = NatPerm.id :=
  natPerm_ext (fun n => π.right_inv n)

private theorem natPerm_symm_comp (π : NatPerm) : π.symm.comp π = NatPerm.id :=
  natPerm_ext (fun n => π.left_inv n)

private def swapFun (a b n : Nat) : Nat :=
  if n = a then b else if n = b then a else n

private theorem swapFun_invol (a b n : Nat) : swapFun a b (swapFun a b n) = n := by
  unfold swapFun
  by_cases ha : n = a
  · rw [ha]
    by_cases hab : a = b
    · rw [hab]; simp
    · have hba : b ≠ a := Ne.symm hab
      simp [hba]
  · by_cases hb : n = b
    · rw [hb]; simp
    · simp [ha, hb]

private def NatPerm.swap (a b : Nat) : NatPerm :=
  ⟨swapFun a b, swapFun a b, swapFun_invol a b, swapFun_invol a b⟩

private theorem swap_left (a b : Nat) : (NatPerm.swap a b).toFun a = b := by
  change swapFun a b a = b
  simp [swapFun]

private theorem swap_right (a b : Nat) : (NatPerm.swap a b).toFun b = a := by
  change swapFun a b b = a
  unfold swapFun
  by_cases h : b = a
  · rw [h]; simp
  · simp [h]

private def FixesList (E : List Nat) (π : NatPerm) : Prop :=
  ∀ n, n ∈ E → π.toFun n = n

private theorem fixesList_symm {E : List Nat} {π : NatPerm} (h : FixesList E π) :
    FixesList E π.symm := by
  intro n hn
  change π.invFun n = n
  exact Eq.trans (congrArg π.invFun (h n hn).symm) (π.left_inv n)

private theorem fixesList_append_left {E₁ E₂ : List Nat} {π : NatPerm}
    (h : FixesList (E₁ ++ E₂) π) : FixesList E₁ π :=
  fun n hn => h n (List.mem_append_left E₂ hn)

private theorem fixesList_append_right {E₁ E₂ : List Nat} {π : NatPerm}
    (h : FixesList (E₁ ++ E₂) π) : FixesList E₂ π :=
  fun n hn => h n (List.mem_append_right E₁ hn)

private theorem fixesList_swap {E : List Nat} {a b : Nat} (ha : a ∉ E) (hb : b ∉ E) :
    FixesList E (NatPerm.swap a b) := by
  intro n hn
  change swapFun a b n = n
  unfold swapFun
  have hna : n ≠ a := fun h => ha (h ▸ hn)
  have hnb : n ≠ b := fun h => hb (h ▸ hn)
  simp [hna, hnb]

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

private theorem le_listMax {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp only [listMax]
      cases hx with
      | head => exact Nat.le_max_left x (listMax ys)
      | tail _ h => exact Nat.le_trans (ih h) (Nat.le_max_right y (listMax ys))

private def freshNat (E : List Nat) : Nat := listMax E + 1

private theorem freshNat_not_mem (E : List Nat) : freshNat E ∉ E := by
  intro h
  have := le_listMax h
  unfold freshNat at this
  omega

private def HasFinSupp {α : Type} (act : NatPerm → α → α) (x : α) : Prop :=
  ∃ E : List Nat, ∀ π : NatPerm, FixesList E π → act π x = x

private theorem hasFinSupp_empty {α : Type} {act : NatPerm → α → α} {x : α}
    (h : ∀ π, act π x = x) : HasFinSupp act x :=
  ⟨[], fun π _ => h π⟩

/-! ## Section 3: Reusable Cumulative Direct-Limit Tower (`BaseUniverse`) -/

private structure BaseUniverse where
  Carrier : Type
  mem : Carrier → Carrier → Prop
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  act : NatPerm → Carrier → Carrier
  act_id : ∀ x, act NatPerm.id x = x
  act_comp : ∀ π₁ π₂ x, act (π₁.comp π₂) x = act π₁ (act π₂ x)
  act_mem : ∀ π x y, mem (act π x) (act π y) ↔ mem x y
  hs : Carrier → Prop
  hs_iff : ∀ x, hs x ↔ (∀ z, mem z x → hs z) ∧ HasFinSupp act x
  hs_act : ∀ π x, hs x → hs (act π x)

private def liftEmb {α β : Type} (e : α → β) (S : α → Prop) : β → Prop :=
  fun y => ∃ x, e x = y ∧ S x

private theorem liftEmb_inj {α β : Type} {e : α → β} (he : ∀ x₁ x₂, e x₁ = e x₂ → x₁ = x₂)
    {S₁ S₂ : α → Prop} (h : liftEmb e S₁ = liftEmb e S₂) : S₁ = S₂ := by
  funext x
  apply propext
  have hx := congrFun h (e x)
  simp only [liftEmb] at hx
  constructor
  · intro h1
    have ⟨x', hx', hs2⟩ := hx.mp ⟨x, rfl, h1⟩
    rw [he x' x hx'] at hs2
    exact hs2
  · intro h2
    have ⟨x', hx', hs1⟩ := hx.mpr ⟨x, rfl, h2⟩
    rw [he x' x hx'] at hs1
    exact hs1

private def TowerStage (B : BaseUniverse) : Nat → Type
  | 0 => B.Carrier
  | n + 1 => TowerStage B n → Prop

private def towerEmb (B : BaseUniverse) : (n : Nat) → TowerStage B n → TowerStage B (n + 1)
  | 0 => fun x z => B.mem z x
  | n + 1 => liftEmb (towerEmb B n)

private theorem towerEmb_inj (B : BaseUniverse) :
    ∀ (n : Nat) (x y : TowerStage B n), towerEmb B n x = towerEmb B n y → x = y
  | 0, x, y, h => B.ext x y (fun z => eq_iff_iff.mp (congrFun h z))
  | n + 1, _, _, h => liftEmb_inj (towerEmb_inj B n) h

private def towerMem (B : BaseUniverse) : (n : Nat) → TowerStage B n → TowerStage B n → Prop
  | 0, x, y => B.mem x y
  | n + 1, x, y => ∃ x₀ : TowerStage B n, towerEmb B n x₀ = x ∧ y x₀

private theorem towerMem_emb_left (B : BaseUniverse) (n : Nat) (x : TowerStage B n)
    (y : TowerStage B (n + 1)) :
    towerMem B (n + 1) (towerEmb B n x) y ↔ y x := by
  constructor
  · rintro ⟨x₀, hx₀, hy⟩
    rw [towerEmb_inj B n x₀ x hx₀] at hy
    exact hy
  · intro hy
    exact ⟨x, rfl, hy⟩

private theorem towerMem_emb (B : BaseUniverse) :
    ∀ (n : Nat) (x y : TowerStage B n),
      towerMem B (n + 1) (towerEmb B n x) (towerEmb B n y) ↔ towerMem B n x y
  | 0, _, _ => by rw [towerMem_emb_left]; rfl
  | _ + 1, _, _ => by rw [towerMem_emb_left]; rfl

private theorem towerMem_emb_down (B : BaseUniverse) :
    ∀ (n : Nat) (z : TowerStage B (n + 1)) (y : TowerStage B n),
      towerMem B (n + 1) z (towerEmb B n y) →
        ∃ z₀ : TowerStage B n, towerEmb B n z₀ = z ∧ towerMem B n z₀ y
  | 0, _, _, ⟨z₀, hz₀, hy⟩ => ⟨z₀, hz₀, hy⟩
  | _ + 1, _, _, ⟨z₀, hz₀, hy⟩ => ⟨z₀, hz₀, hy⟩

private theorem towerExt (B : BaseUniverse) :
    ∀ (n : Nat) (x y : TowerStage B n),
      (∀ z : TowerStage B n, towerMem B n z x ↔ towerMem B n z y) → x = y
  | 0, x, y, h => B.ext x y h
  | n + 1, x, y, h => by
      funext z₀
      apply propext
      have hz := h (towerEmb B n z₀)
      rw [towerMem_emb_left, towerMem_emb_left] at hz
      exact hz

private def towerAct (B : BaseUniverse) : (n : Nat) → NatPerm → TowerStage B n → TowerStage B n
  | 0, π, x => B.act π x
  | n + 1, π, S => fun z => S (towerAct B n π.symm z)

private theorem towerAct_id (B : BaseUniverse) :
    ∀ (n : Nat) (x : TowerStage B n), towerAct B n NatPerm.id x = x
  | 0, x => B.act_id x
  | n + 1, S => by
      funext z
      change S (towerAct B n NatPerm.id z) = S z
      rw [towerAct_id B n z]

private theorem towerAct_comp (B : BaseUniverse) :
    ∀ (n : Nat) (π₁ π₂ : NatPerm) (x : TowerStage B n),
      towerAct B n (π₁.comp π₂) x = towerAct B n π₁ (towerAct B n π₂ x)
  | 0, π₁, π₂, x => B.act_comp π₁ π₂ x
  | n + 1, π₁, π₂, S => by
      funext z
      change S (towerAct B n (π₂.symm.comp π₁.symm) z) =
        S (towerAct B n π₂.symm (towerAct B n π₁.symm z))
      rw [towerAct_comp B n π₂.symm π₁.symm z]

private theorem towerAct_symm_cancel (B : BaseUniverse) (n : Nat) (π : NatPerm)
    (x : TowerStage B n) : towerAct B n π (towerAct B n π.symm x) = x := by
  rw [← towerAct_comp, natPerm_comp_symm, towerAct_id]

private theorem towerAct_cancel_symm (B : BaseUniverse) (n : Nat) (π : NatPerm)
    (x : TowerStage B n) : towerAct B n π.symm (towerAct B n π x) = x :=
  towerAct_symm_cancel B n π.symm x

private theorem towerAct_emb (B : BaseUniverse) :
    ∀ (n : Nat) (π : NatPerm) (x : TowerStage B n),
      towerAct B (n + 1) π (towerEmb B n x) = towerEmb B n (towerAct B n π x)
  | 0, π, x => by
      funext z
      apply propext
      change B.mem (B.act π.symm z) x ↔ B.mem z (B.act π x)
      rw [← B.act_mem π (B.act π.symm z) x]
      have h : B.act π (B.act π.symm z) = z := towerAct_symm_cancel B 0 π z
      rw [h]
  | n + 1, π, S => by
      funext y
      apply propext
      change (∃ x₀, towerEmb B n x₀ = towerAct B (n + 1) π.symm y ∧ S x₀) ↔
        (∃ x₁, towerEmb B n x₁ = y ∧ S (towerAct B n π.symm x₁))
      constructor
      · rintro ⟨x₀, hx₀, hS⟩
        refine ⟨towerAct B n π x₀, ?_, ?_⟩
        · rw [← towerAct_emb B n π x₀, hx₀, towerAct_symm_cancel]
        · rw [towerAct_cancel_symm]; exact hS
      · rintro ⟨x₁, hx₁, hS⟩
        refine ⟨towerAct B n π.symm x₁, ?_, hS⟩
        rw [← towerAct_emb B n π.symm x₁, hx₁]

private theorem towerAct_mem (B : BaseUniverse) :
    ∀ (n : Nat) (π : NatPerm) (x y : TowerStage B n),
      towerMem B n (towerAct B n π x) (towerAct B n π y) ↔ towerMem B n x y
  | 0, π, x, y => B.act_mem π x y
  | n + 1, π, x, y => by
      constructor
      · rintro ⟨x₀, hx₀, hy⟩
        refine ⟨towerAct B n π.symm x₀, ?_, hy⟩
        rw [← towerAct_emb B n π.symm x₀, hx₀, towerAct_cancel_symm]
      · rintro ⟨x₀, hx₀, hy⟩
        refine ⟨towerAct B n π x₀, ?_, ?_⟩
        · rw [← towerAct_emb B n π x₀, hx₀]
        · change y (towerAct B n π.symm (towerAct B n π x₀))
          rw [towerAct_cancel_symm]; exact hy

private def towerHS (B : BaseUniverse) : (n : Nat) → TowerStage B n → Prop
  | 0, x => B.hs x
  | n + 1, S => (∀ z, S z → towerHS B n z) ∧ HasFinSupp (towerAct B (n + 1)) S

private theorem towerHS_act (B : BaseUniverse) :
    ∀ (n : Nat) (π : NatPerm) (x : TowerStage B n),
      towerHS B n x → towerHS B n (towerAct B n π x)
  | 0, π, x, hx => B.hs_act π x hx
  | n + 1, π, S, ⟨hmem, E, hE⟩ => by
      refine ⟨?_, E.map π.toFun, ?_⟩
      · intro z hz
        have h1 : towerHS B n (towerAct B n π.symm z) := hmem _ hz
        have h2 := towerHS_act B n π _ h1
        rw [towerAct_symm_cancel] at h2
        exact h2
      · intro σ hσ
        rw [← towerAct_comp]
        have hconj : FixesList E (π.symm.comp (σ.comp π)) := by
          intro m hm
          change π.invFun (σ.toFun (π.toFun m)) = m
          have hmem' : π.toFun m ∈ E.map π.toFun := List.mem_map_of_mem hm
          rw [hσ _ hmem', π.left_inv]
        have hfix := hE _ hconj
        have h3 := congrArg (towerAct B (n + 1) π) hfix
        rw [← towerAct_comp] at h3
        have hperm : π.comp (π.symm.comp (σ.comp π)) = σ.comp π :=
          natPerm_ext (fun k => π.right_inv (σ.toFun (π.toFun k)))
        rw [hperm] at h3
        exact h3

private theorem towerHS_emb (B : BaseUniverse) :
    ∀ (n : Nat) (x : TowerStage B n),
      towerHS B (n + 1) (towerEmb B n x) ↔ towerHS B n x
  | 0, x => by
      change ((∀ z, B.mem z x → B.hs z) ∧ HasFinSupp (towerAct B 1) (towerEmb B 0 x)) ↔ B.hs x
      rw [B.hs_iff x]
      constructor
      · rintro ⟨hmem, E, hE⟩
        refine ⟨hmem, E, fun π hπ => ?_⟩
        apply towerEmb_inj B 0
        change towerEmb B 0 (towerAct B 0 π x) = towerEmb B 0 x
        rw [← towerAct_emb B 0 π x]
        exact hE π hπ
      · rintro ⟨hmem, E, hE⟩
        refine ⟨hmem, E, fun π hπ => ?_⟩
        rw [towerAct_emb]
        change towerEmb B 0 (B.act π x) = towerEmb B 0 x
        rw [hE π hπ]
  | n + 1, S => by
      constructor
      · rintro ⟨hmem, E, hE⟩
        refine ⟨?_, E, fun π hπ => ?_⟩
        · intro z hz
          exact (towerHS_emb B n z).mp (hmem (towerEmb B n z) ⟨z, rfl, hz⟩)
        · apply towerEmb_inj B (n + 1)
          rw [← towerAct_emb B (n + 1) π S]
          exact hE π hπ
      · rintro ⟨hmem, E, hE⟩
        refine ⟨?_, E, fun π hπ => ?_⟩
        · rintro y ⟨z, rfl, hz⟩
          exact (towerHS_emb B n z).mpr (hmem z hz)
        · rw [towerAct_emb, hE π hπ]

private theorem towerHS_mem (B : BaseUniverse) :
    ∀ (n : Nat) (x y : TowerStage B n), towerHS B n y → towerMem B n x y → towerHS B n x
  | 0, x, y, hy, hxy => ((B.hs_iff y).mp hy).1 x hxy
  | n + 1, _, _, hy, ⟨x₀, hx₀, hxy⟩ => hx₀ ▸ (towerHS_emb B n x₀).mpr (hy.1 x₀ hxy)

private def towerUp (B : BaseUniverse) (n : Nat) : (m : Nat) → n ≤ m → TowerStage B n → TowerStage B m
  | 0, h, x => (Nat.le_zero.mp h) ▸ x
  | m + 1, h, x =>
      if heq : n = m + 1 then heq ▸ x
      else towerEmb B m (towerUp B n m (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) x)

private theorem towerUp_refl (B : BaseUniverse) (n : Nat) (x : TowerStage B n) :
    towerUp B n n (Nat.le_refl n) x = x := by
  cases n with
  | zero => rfl
  | succ m => simp [towerUp]

private theorem towerUp_succ (B : BaseUniverse) (n m : Nat) (h : n ≤ m) (x : TowerStage B n) :
    towerUp B n (m + 1) (Nat.le_succ_of_le h) x = towerEmb B m (towerUp B n m h x) := by
  have hne : n ≠ m + 1 := by omega
  simp [towerUp, hne]

private theorem towerUp_trans (B : BaseUniverse) (n m k : Nat) (h1 : n ≤ m) (h2 : m ≤ k)
    (x : TowerStage B n) :
    towerUp B m k h2 (towerUp B n m h1 x) = towerUp B n k (Nat.le_trans h1 h2) x := by
  induction k with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp h2
      subst hm
      have hn : n = 0 := Nat.le_zero.mp h1
      subst hn
      rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk
        rw [towerUp_refl]
      · have h2' : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hmk)
        have hnk : n ≤ k := Nat.le_trans h1 h2'
        rw [towerUp_succ B m k h2', towerUp_succ B n k hnk, ih h2']

private theorem towerUp_inj (B : BaseUniverse) (n m : Nat) (h : n ≤ m)
    {x y : TowerStage B n} (heq : towerUp B n m h x = towerUp B n m h y) : x = y := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h
      subst hn
      simpa [towerUp] using heq
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm
        simpa [towerUp] using heq
      · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)
        rw [towerUp_succ B n m h', towerUp_succ B n m h'] at heq
        exact ih h' (towerEmb_inj B m _ _ heq)

private theorem towerUp_mem (B : BaseUniverse) (n m : Nat) (h : n ≤ m)
    (x y : TowerStage B n) :
    towerMem B m (towerUp B n m h x) (towerUp B n m h y) ↔ towerMem B n x y := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h
      subst hn
      simp [towerUp]
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm
        simp [towerUp]
      · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)
        rw [towerUp_succ B n m h', towerUp_succ B n m h', towerMem_emb, ih h']

private theorem towerUp_mem_down (B : BaseUniverse) (n m : Nat) (h : n ≤ m)
    (z : TowerStage B m) (y : TowerStage B n)
    (hmem : towerMem B m z (towerUp B n m h y)) :
    ∃ z₀ : TowerStage B n, towerUp B n m h z₀ = z ∧ towerMem B n z₀ y := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h
      subst hn
      exact ⟨z, by simp [towerUp], by simpa [towerUp] using hmem⟩
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm
        exact ⟨z, by simp [towerUp], by simpa [towerUp] using hmem⟩
      · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)
        rw [towerUp_succ B n m h'] at hmem
        obtain ⟨z₁, hz₁, hmem₁⟩ := towerMem_emb_down B m z _ hmem
        obtain ⟨z₀, hz₀, hmem₀⟩ := ih h' z₁ hmem₁
        refine ⟨z₀, ?_, hmem₀⟩
        rw [towerUp_succ B n m h', hz₀, hz₁]

private theorem towerUp_act (B : BaseUniverse) (n m : Nat) (h : n ≤ m)
    (π : NatPerm) (x : TowerStage B n) :
    towerAct B m π (towerUp B n m h x) = towerUp B n m h (towerAct B n π x) := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h
      subst hn
      simp [towerUp]
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm
        simp [towerUp]
      · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)
        rw [towerUp_succ B n m h', towerUp_succ B n m h', towerAct_emb, ih h']

private theorem towerUp_hs (B : BaseUniverse) (n m : Nat) (h : n ≤ m)
    (x : TowerStage B n) :
    towerHS B m (towerUp B n m h x) ↔ towerHS B n x := by
  induction m with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h
      subst hn
      simp [towerUp]
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm
        simp [towerUp]
      · have h' : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hnm)
        rw [towerUp_succ B n m h', towerHS_emb, ih h']

private abbrev TowerRaw (B : BaseUniverse) : Type := Σ n : Nat, TowerStage B n

private def towerEqv (B : BaseUniverse) (a b : TowerRaw B) : Prop :=
  towerUp B a.1 (max a.1 b.1) (Nat.le_max_left _ _) a.2 =
    towerUp B b.1 (max a.1 b.1) (Nat.le_max_right _ _) b.2

private theorem towerEqv_iff_exists (B : BaseUniverse) (a b : TowerRaw B) :
    towerEqv B a b ↔
      ∃ (k : Nat) (ha : a.1 ≤ k) (hb : b.1 ≤ k),
        towerUp B a.1 k ha a.2 = towerUp B b.1 k hb b.2 := by
  constructor
  · intro h
    exact ⟨max a.1 b.1, Nat.le_max_left _ _, Nat.le_max_right _ _, h⟩
  · rintro ⟨k, ha, hb, h⟩
    have hm : max a.1 b.1 ≤ k := Nat.max_le.mpr ⟨ha, hb⟩
    apply towerUp_inj B (max a.1 b.1) k hm
    rw [towerUp_trans, towerUp_trans]
    exact h

private def towerSetoid (B : BaseUniverse) : Setoid (TowerRaw B) where
  r := towerEqv B
  iseqv :=
    { refl := fun a => by
        rw [towerEqv_iff_exists]
        exact ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
      symm := fun {a b} h => by
        rw [towerEqv_iff_exists] at h ⊢
        obtain ⟨k, ha, hb, hk⟩ := h
        exact ⟨k, hb, ha, hk.symm⟩
      trans := fun {a b c} h1 h2 => by
        rw [towerEqv_iff_exists] at h1 h2 ⊢
        obtain ⟨k1, ha1, hb1, hk1⟩ := h1
        obtain ⟨k2, hb2, hc2, hk2⟩ := h2
        let k := max k1 k2
        have h1k : k1 ≤ k := Nat.le_max_left _ _
        have h2k : k2 ≤ k := Nat.le_max_right _ _
        refine ⟨k, Nat.le_trans ha1 h1k, Nat.le_trans hc2 h2k, ?_⟩
        have e1 : towerUp B a.1 k (Nat.le_trans ha1 h1k) a.2 =
            towerUp B b.1 k (Nat.le_trans hb1 h1k) b.2 := by
          rw [← towerUp_trans B a.1 k1 k ha1 h1k, ← towerUp_trans B b.1 k1 k hb1 h1k, hk1]
        have e2 : towerUp B b.1 k (Nat.le_trans hb2 h2k) b.2 =
            towerUp B c.1 k (Nat.le_trans hc2 h2k) c.2 := by
          rw [← towerUp_trans B b.1 k2 k hb2 h2k, ← towerUp_trans B c.1 k2 k hc2 h2k, hk2]
        exact e1.trans e2 }

private def TowerLim (B : BaseUniverse) : Type := Quotient (towerSetoid B)

private def towerIn (B : BaseUniverse) (n : Nat) (x : TowerStage B n) : TowerLim B :=
  Quotient.mk (towerSetoid B) ⟨n, x⟩

private theorem towerIn_eq_iff (B : BaseUniverse) (n : Nat) (x y : TowerStage B n) :
    towerIn B n x = towerIn B n y ↔ x = y := by
  constructor
  · intro h
    have hq : towerEqv B ⟨n, x⟩ ⟨n, y⟩ := Quotient.exact h
    rw [towerEqv_iff_exists] at hq
    obtain ⟨k, hk, _, heq⟩ := hq
    exact towerUp_inj B n k hk heq
  · intro h; subst h; rfl

private theorem towerIn_up (B : BaseUniverse) (n m : Nat) (h : n ≤ m) (x : TowerStage B n) :
    towerIn B m (towerUp B n m h x) = towerIn B n x := by
  apply Quotient.sound
  change towerEqv B _ _
  rw [towerEqv_iff_exists]
  exact ⟨m, Nat.le_refl m, h, towerUp_refl B m _⟩

private theorem towerIn_emb (B : BaseUniverse) (n : Nat) (x : TowerStage B n) :
    towerIn B (n + 1) (towerEmb B n x) = towerIn B n x := by
  have h1 : towerEmb B n x = towerUp B n (n + 1) (Nat.le_succ n) x := by
    rw [towerUp_succ B n n (Nat.le_refl n), towerUp_refl]
  rw [h1]
  exact towerIn_up B n (n + 1) (Nat.le_succ n) x

private def towerRawMem (B : BaseUniverse) (a b : TowerRaw B) : Prop :=
  towerMem B (max a.1 b.1)
    (towerUp B a.1 (max a.1 b.1) (Nat.le_max_left _ _) a.2)
    (towerUp B b.1 (max a.1 b.1) (Nat.le_max_right _ _) b.2)

private theorem towerRawMem_iff (B : BaseUniverse) (a b : TowerRaw B) (k : Nat)
    (ha : a.1 ≤ k) (hb : b.1 ≤ k) :
    towerRawMem B a b ↔ towerMem B k (towerUp B a.1 k ha a.2) (towerUp B b.1 k hb b.2) := by
  have hm : max a.1 b.1 ≤ k := Nat.max_le.mpr ⟨ha, hb⟩
  unfold towerRawMem
  rw [← towerUp_mem B (max a.1 b.1) k hm, towerUp_trans, towerUp_trans]

private def limMem (B : BaseUniverse) : TowerLim B → TowerLim B → Prop :=
  Quotient.lift₂ (towerRawMem B) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply propext
    change towerEqv B a₁ a₂ at ha
    change towerEqv B b₁ b₂ at hb
    rw [towerEqv_iff_exists] at ha hb
    obtain ⟨ka, ha1, ha2, hka⟩ := ha
    obtain ⟨kb, hb1, hb2, hkb⟩ := hb
    let k := max ka kb
    have hka' : ka ≤ k := Nat.le_max_left _ _
    have hkb' : kb ≤ k := Nat.le_max_right _ _
    rw [towerRawMem_iff B a₁ b₁ k (Nat.le_trans ha1 hka') (Nat.le_trans hb1 hkb'),
        towerRawMem_iff B a₂ b₂ k (Nat.le_trans ha2 hka') (Nat.le_trans hb2 hkb')]
    have ea : towerUp B a₁.1 k (Nat.le_trans ha1 hka') a₁.2 =
        towerUp B a₂.1 k (Nat.le_trans ha2 hka') a₂.2 := by
      rw [← towerUp_trans B a₁.1 ka k ha1 hka', ← towerUp_trans B a₂.1 ka k ha2 hka', hka]
    have eb : towerUp B b₁.1 k (Nat.le_trans hb1 hkb') b₁.2 =
        towerUp B b₂.1 k (Nat.le_trans hb2 hkb') b₂.2 := by
      rw [← towerUp_trans B b₁.1 kb k hb1 hkb', ← towerUp_trans B b₂.1 kb k hb2 hkb', hkb]
    rw [ea, eb])

private theorem limMem_in (B : BaseUniverse) (n : Nat) (x y : TowerStage B n) :
    limMem B (towerIn B n x) (towerIn B n y) ↔ towerMem B n x y := by
  change towerRawMem B ⟨n, x⟩ ⟨n, y⟩ ↔ towerMem B n x y
  rw [towerRawMem_iff B ⟨n, x⟩ ⟨n, y⟩ n (Nat.le_refl n) (Nat.le_refl n)]
  rw [towerUp_refl, towerUp_refl]

private theorem limMem_in0 (B : BaseUniverse) (x y : B.Carrier) :
    limMem B (towerIn B 0 x) (towerIn B 0 y) ↔ B.mem x y :=
  limMem_in B 0 x y

private theorem limMem_in_succ (B : BaseUniverse) (n : Nat) (x : TowerStage B n)
    (y : TowerStage B (n + 1)) :
    limMem B (towerIn B n x) (towerIn B (n + 1) y) ↔ y x := by
  rw [← towerIn_emb B n x, limMem_in, towerMem_emb_left]

private theorem limMem_in_down (B : BaseUniverse) (n : Nat) (z : TowerLim B)
    (y : TowerStage B n) (h : limMem B z (towerIn B n y)) :
    ∃ z₀ : TowerStage B n, z = towerIn B n z₀ ∧ towerMem B n z₀ y := by
  induction z using Quotient.ind with
  | _ a =>
      let k := max a.1 n
      have ha : a.1 ≤ k := Nat.le_max_left _ _
      have hn : n ≤ k := Nat.le_max_right _ _
      have hmem : towerMem B k (towerUp B a.1 k ha a.2) (towerUp B n k hn y) :=
        (towerRawMem_iff B a ⟨n, y⟩ k ha hn).mp h
      obtain ⟨z₀, hz₀, hmem₀⟩ := towerUp_mem_down B n k hn _ y hmem
      refine ⟨z₀, ?_, hmem₀⟩
      apply Quotient.sound
      change towerEqv B _ _
      rw [towerEqv_iff_exists]
      exact ⟨k, ha, hn, hz₀.symm⟩

private theorem limExt (B : BaseUniverse) (x y : TowerLim B)
    (h : ∀ z : TowerLim B, limMem B z x ↔ limMem B z y) : x = y := by
  induction x using Quotient.ind with
  | _ a =>
      induction y using Quotient.ind with
      | _ b =>
          let k := max a.1 b.1
          have ha : a.1 ≤ k := Nat.le_max_left _ _
          have hb : b.1 ≤ k := Nat.le_max_right _ _
          apply Quotient.sound
          change towerEqv B _ _
          rw [towerEqv_iff_exists]
          refine ⟨k, ha, hb, towerExt B k _ _ ?_⟩
          intro z
          have hz := h (towerIn B k z)
          have hax : Quotient.mk (towerSetoid B) a = towerIn B k (towerUp B a.1 k ha a.2) :=
            (towerIn_up B a.1 k ha a.2).symm
          have hby : Quotient.mk (towerSetoid B) b = towerIn B k (towerUp B b.1 k hb b.2) :=
            (towerIn_up B b.1 k hb b.2).symm
          rw [hax, hby, limMem_in, limMem_in] at hz
          exact hz

private def limAct (B : BaseUniverse) (π : NatPerm) : TowerLim B → TowerLim B :=
  Quotient.lift (fun a : TowerRaw B => towerIn B a.1 (towerAct B a.1 π a.2)) (by
    intro a b hab
    apply Quotient.sound
    change towerEqv B a b at hab
    change towerEqv B _ _
    rw [towerEqv_iff_exists] at hab ⊢
    obtain ⟨k, ha, hb, hk⟩ := hab
    refine ⟨k, ha, hb, ?_⟩
    rw [← towerUp_act, ← towerUp_act, hk])

private theorem limAct_in (B : BaseUniverse) (π : NatPerm) (n : Nat) (x : TowerStage B n) :
    limAct B π (towerIn B n x) = towerIn B n (towerAct B n π x) := rfl

private def limHS (B : BaseUniverse) : TowerLim B → Prop :=
  Quotient.lift (fun a : TowerRaw B => towerHS B a.1 a.2) (by
    intro a b hab
    apply propext
    change towerEqv B a b at hab
    rw [towerEqv_iff_exists] at hab
    obtain ⟨k, ha, hb, hk⟩ := hab
    rw [← towerUp_hs B a.1 k ha a.2, ← towerUp_hs B b.1 k hb b.2, hk])

private def buildTowerUniverse (B : BaseUniverse) : BaseUniverse where
  Carrier := TowerLim B
  mem := limMem B
  ext := limExt B
  act := limAct B
  act_id := fun x => by
    induction x using Quotient.ind with
    | _ a =>
        change towerIn B a.1 (towerAct B a.1 NatPerm.id a.2) = towerIn B a.1 a.2
        rw [towerAct_id]
  act_comp := fun π₁ π₂ x => by
    induction x using Quotient.ind with
    | _ a =>
        change towerIn B a.1 (towerAct B a.1 (π₁.comp π₂) a.2) =
          towerIn B a.1 (towerAct B a.1 π₁ (towerAct B a.1 π₂ a.2))
        rw [towerAct_comp]
  act_mem := fun π x y => by
    induction x using Quotient.ind with
    | _ a =>
        induction y using Quotient.ind with
        | _ b =>
            let k := max a.1 b.1
            have ha : a.1 ≤ k := Nat.le_max_left _ _
            have hb : b.1 ≤ k := Nat.le_max_right _ _
            have hax : Quotient.mk (towerSetoid B) a = towerIn B k (towerUp B a.1 k ha a.2) :=
              (towerIn_up B a.1 k ha a.2).symm
            have hby : Quotient.mk (towerSetoid B) b = towerIn B k (towerUp B b.1 k hb b.2) :=
              (towerIn_up B b.1 k hb b.2).symm
            rw [hax, hby, limAct_in, limAct_in, limMem_in, limMem_in, towerAct_mem]
  hs := limHS B
  hs_iff := fun x => by
    induction x using Quotient.ind with
    | _ a =>
        change towerHS B a.1 a.2 ↔
          (∀ z : TowerLim B, limMem B z (towerIn B a.1 a.2) → limHS B z) ∧
          HasFinSupp (limAct B) (towerIn B a.1 a.2)
        have hsupp_eq : HasFinSupp (limAct B) (towerIn B a.1 a.2) ↔
            HasFinSupp (towerAct B a.1) a.2 := by
          constructor
          · rintro ⟨E, hE⟩
            refine ⟨E, fun π hπ => (towerIn_eq_iff B a.1 _ _).mp (hE π hπ)⟩
          · rintro ⟨E, hE⟩
            refine ⟨E, fun π hπ => ?_⟩
            rw [limAct_in, hE π hπ]
        rw [hsupp_eq]
        cases a with
        | mk n s =>
            cases n with
            | zero =>
                rw [towerHS, B.hs_iff s]
                constructor
                · rintro ⟨h1, h2⟩
                  refine ⟨?_, h2⟩
                  intro z hz
                  obtain ⟨z₀, rfl, hz₀⟩ := limMem_in_down B 0 z s hz
                  exact h1 z₀ hz₀
                · rintro ⟨h1, h2⟩
                  refine ⟨fun z₀ hz₀ => h1 (towerIn B 0 z₀) ((limMem_in B 0 z₀ s).mpr hz₀), h2⟩
            | succ m =>
                simp only [towerHS]
                constructor
                · rintro ⟨h1, h2⟩
                  refine ⟨?_, h2⟩
                  intro z hz
                  obtain ⟨z₀, rfl, hz₀⟩ := limMem_in_down B (m + 1) z s hz
                  exact towerHS_mem B (m + 1) z₀ s ⟨h1, h2⟩ hz₀
                · rintro ⟨h1, h2⟩
                  refine ⟨?_, h2⟩
                  intro z₀ hz₀
                  have hm : limMem B (towerIn B (m + 1) (towerEmb B m z₀)) (towerIn B (m + 1) s) := by
                    rw [limMem_in, towerMem_emb_left]
                    exact hz₀
                  exact (towerHS_emb B m z₀).mp (h1 _ hm)
  hs_act := fun π x hx => by
    induction x using Quotient.ind with
    | _ a => exact towerHS_act B a.1 π a.2 hx

/-! ## Section 4: `Vω`, `Vω2`, and the Basic Fraenkel Model `FMModel` -/

private def AtomBase : BaseUniverse where
  Carrier := Nat
  mem x y := x = y
  ext x y h := (h x).mp rfl
  act π n := π.toFun n
  act_id _ := rfl
  act_comp _ _ _ := rfl
  act_mem π x y := by
    constructor
    · intro h
      have := congrArg π.invFun h
      rw [π.left_inv, π.left_inv] at this
      exact this
    · intro h; subst h; rfl
  hs _ := True
  hs_iff n := by
    constructor
    · intro _
      refine ⟨fun _ _ => trivial, [n], fun π hπ => hπ n (List.mem_cons_self)⟩
    · intro _; trivial
  hs_act _ _ _ := trivial

private abbrev VωUniv : BaseUniverse := buildTowerUniverse AtomBase
private abbrev Vω2Univ : BaseUniverse := buildTowerUniverse VωUniv

private def FMModel : SetModel where
  Carrier := { x : Vω2Univ.Carrier // Vω2Univ.hs x }
  mem x y := Vω2Univ.mem x.1 y.1

private theorem fm_ext : SatisfiesExtensionality FMModel := by
  intro x y h
  apply Subtype.ext
  apply Vω2Univ.ext
  intro z
  constructor
  · intro hzx
    have hzs : Vω2Univ.hs z := ((Vω2Univ.hs_iff x.1).mp x.2).1 z hzx
    exact (h ⟨z, hzs⟩).mp hzx
  · intro hzy
    have hzs : Vω2Univ.hs z := ((Vω2Univ.hs_iff y.1).mp y.2).1 z hzy
    exact (h ⟨z, hzs⟩).mpr hzy

private def fmAct (π : NatPerm) (x : FMModel.Carrier) : FMModel.Carrier :=
  ⟨Vω2Univ.act π x.1, Vω2Univ.hs_act π x.1 x.2⟩

private def fmAut (π : NatPerm) : SetAut FMModel where
  toFun := fmAct π
  invFun := fmAct π.symm
  left_inv x := by
    apply Subtype.ext
    change Vω2Univ.act π.symm (Vω2Univ.act π x.1) = x.1
    rw [← Vω2Univ.act_comp, natPerm_symm_comp, Vω2Univ.act_id]
  right_inv x := by
    apply Subtype.ext
    change Vω2Univ.act π (Vω2Univ.act π.symm x.1) = x.1
    rw [← Vω2Univ.act_comp, natPerm_comp_symm, Vω2Univ.act_id]
  map_mem x y := Vω2Univ.act_mem π x.1 y.1

private theorem fm_hasFinSupp (x : FMModel.Carrier) : HasFinSupp fmAct x := by
  obtain ⟨E, hE⟩ := ((Vω2Univ.hs_iff x.1).mp x.2).2
  exact ⟨E, fun π hπ => Subtype.ext (hE π hπ)⟩

private def fmEmpty : FMModel.Carrier :=
  ⟨towerIn VωUniv 1 (fun _ => False),
    ⟨fun _ h => False.elim h, hasFinSupp_empty (fun _ => rfl)⟩⟩

private theorem fm_empty : SatisfiesEmpty FMModel := by
  refine ⟨fmEmpty, fun z hz => ?_⟩
  obtain ⟨_, _, _, _, hf⟩ := limMem_in_down VωUniv 1 z.1 (fun _ => False) hz
  exact hf

private theorem fm_pairing : SatisfiesPairing FMModel := by
  intro x y
  rcases x with ⟨qx, hqx⟩
  rcases y with ⟨qy, hqy⟩
  induction qx using Quotient.ind with
  | _ ax =>
      induction qy using Quotient.ind with
      | _ ay =>
          let k := max ax.1 ay.1
          have hx : ax.1 ≤ k := Nat.le_max_left _ _
          have hy : ay.1 ≤ k := Nat.le_max_right _ _
          let xk : TowerStage VωUniv k := towerUp VωUniv ax.1 k hx ax.2
          let yk : TowerStage VωUniv k := towerUp VωUniv ay.1 k hy ay.2
          have hxk_hs : towerHS VωUniv k xk := (towerUp_hs VωUniv ax.1 k hx ax.2).mpr hqx
          have hyk_hs : towerHS VωUniv k yk := (towerUp_hs VωUniv ay.1 k hy ay.2).mpr hqy
          have hxk_eq : towerIn VωUniv k xk = Quotient.mk (towerSetoid VωUniv) ax :=
            towerIn_up VωUniv ax.1 k hx ax.2
          have hyk_eq : towerIn VωUniv k yk = Quotient.mk (towerSetoid VωUniv) ay :=
            towerIn_up VωUniv ay.1 k hy ay.2
          let P : TowerStage VωUniv (k + 1) := fun z => z = xk ∨ z = yk
          have hP_hs : towerHS VωUniv (k + 1) P := by
            refine ⟨?_, ?_⟩
            · rintro z (rfl | rfl)
              · exact hxk_hs
              · exact hyk_hs
            · obtain ⟨Ex, hEx⟩ := ((Vω2Univ.hs_iff (towerIn VωUniv k xk)).mp hxk_hs).2
              obtain ⟨Ey, hEy⟩ := ((Vω2Univ.hs_iff (towerIn VωUniv k yk)).mp hyk_hs).2
              refine ⟨Ex ++ Ey, fun π hπ => ?_⟩
              funext z
              apply propext
              have hfx : towerAct VωUniv k π.symm xk = xk := by
                apply (towerIn_eq_iff VωUniv k _ _).mp
                exact hEx π.symm (fixesList_symm (fixesList_append_left hπ))
              have hfy : towerAct VωUniv k π.symm yk = yk := by
                apply (towerIn_eq_iff VωUniv k _ _).mp
                exact hEy π.symm (fixesList_symm (fixesList_append_right hπ))
              change (towerAct VωUniv k π.symm z = xk ∨ towerAct VωUniv k π.symm z = yk) ↔
                (z = xk ∨ z = yk)
              constructor
              · rintro (h | h)
                · left
                  have := congrArg (towerAct VωUniv k π) h
                  rw [towerAct_symm_cancel] at this
                  have hx' : towerAct VωUniv k π xk = xk := by
                    apply (towerIn_eq_iff VωUniv k _ _).mp
                    exact hEx π (fixesList_append_left hπ)
                  rw [hx'] at this; exact this
                · right
                  have := congrArg (towerAct VωUniv k π) h
                  rw [towerAct_symm_cancel] at this
                  have hy' : towerAct VωUniv k π yk = yk := by
                    apply (towerIn_eq_iff VωUniv k _ _).mp
                    exact hEy π (fixesList_append_right hπ)
                  rw [hy'] at this; exact this
              · rintro (rfl | rfl)
                · exact Or.inl hfx
                · exact Or.inr hfy
          refine ⟨⟨towerIn VωUniv (k + 1) P, hP_hs⟩, ?_⟩
          intro z
          constructor
          · intro hz
            obtain ⟨z₁, hz₁, z₀, hz₀, hP⟩ := limMem_in_down VωUniv (k + 1) z.1 P hz
            rcases hP with rfl | rfl
            · left
              apply Subtype.ext
              rw [hz₁, ← hz₀, towerIn_emb, hxk_eq]
            · right
              apply Subtype.ext
              rw [hz₁, ← hz₀, towerIn_emb, hyk_eq]
          · rintro (rfl | rfl)
            · change limMem VωUniv (Quotient.mk (towerSetoid VωUniv) ax) (towerIn VωUniv (k + 1) P)
              rw [← hxk_eq, limMem_in_succ]
              exact Or.inl rfl
            · change limMem VωUniv (Quotient.mk (towerSetoid VωUniv) ay) (towerIn VωUniv (k + 1) P)
              rw [← hyk_eq, limMem_in_succ]
              exact Or.inr rfl

private theorem fm_union : SatisfiesUnion FMModel := by
  intro a
  rcases a with ⟨qa, hqa⟩
  induction qa using Quotient.ind with
  | _ ax =>
      rcases ax with ⟨k, ak⟩
      let U : TowerStage VωUniv (k + 1) :=
        fun z => ∃ y : TowerStage VωUniv k, towerMem VωUniv k y ak ∧ towerMem VωUniv k z y
      have hU_hs : towerHS VωUniv (k + 1) U := by
        refine ⟨?_, ?_⟩
        · rintro z ⟨y, hy, hzy⟩
          exact towerHS_mem VωUniv k z y (towerHS_mem VωUniv k y ak hqa hy) hzy
        · obtain ⟨E, hE⟩ := ((Vω2Univ.hs_iff (towerIn VωUniv k ak)).mp hqa).2
          refine ⟨E, fun π hπ => ?_⟩
          funext z
          apply propext
          have hfa : towerAct VωUniv k π.symm ak = ak := by
            apply (towerIn_eq_iff VωUniv k _ _).mp
            exact hE π.symm (fixesList_symm hπ)
          have hfa' : towerAct VωUniv k π ak = ak := by
            apply (towerIn_eq_iff VωUniv k _ _).mp
            exact hE π hπ
          change (∃ y, towerMem VωUniv k y ak ∧ towerMem VωUniv k (towerAct VωUniv k π.symm z) y) ↔
            (∃ y, towerMem VωUniv k y ak ∧ towerMem VωUniv k z y)
          constructor
          · rintro ⟨y, hy, hzy⟩
            refine ⟨towerAct VωUniv k π y, ?_, ?_⟩
            · rw [← hfa', towerAct_mem]; exact hy
            · have := (towerAct_mem VωUniv k π _ y).mpr hzy
              rw [towerAct_symm_cancel] at this; exact this
          · rintro ⟨y, hy, hzy⟩
            refine ⟨towerAct VωUniv k π.symm y, ?_, ?_⟩
            · rw [← hfa, towerAct_mem]; exact hy
            · rw [towerAct_mem]; exact hzy
      refine ⟨⟨towerIn VωUniv (k + 1) U, hU_hs⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨z₁, hz₁, z₀, hz₀, y₀, hy₀, hzy₀⟩ := limMem_in_down VωUniv (k + 1) z.1 U hz
        have hy_hs : towerHS VωUniv k y₀ := towerHS_mem VωUniv k y₀ ak hqa hy₀
        refine ⟨⟨towerIn VωUniv k y₀, hy_hs⟩, (limMem_in VωUniv k y₀ ak).mpr hy₀, ?_⟩
        have hzeq : z.1 = towerIn VωUniv k z₀ := by
          rw [hz₁, ← hz₀, towerIn_emb]
        change limMem VωUniv z.1 (towerIn VωUniv k y₀)
        rw [hzeq, limMem_in]
        exact hzy₀
      · rintro ⟨y, hya, hzy⟩
        obtain ⟨y₀, hy₀_eq, hy₀⟩ := limMem_in_down VωUniv k y.1 ak hya
        have hzy' : limMem VωUniv z.1 (towerIn VωUniv k y₀) := by rw [← hy₀_eq]; exact hzy
        obtain ⟨z₀, hz₀_eq, hz₀⟩ := limMem_in_down VωUniv k z.1 y₀ hzy'
        change limMem VωUniv z.1 (towerIn VωUniv (k + 1) U)
        rw [hz₀_eq, limMem_in_succ]
        exact ⟨y₀, hy₀, hz₀⟩

private theorem fm_powerset : SatisfiesPowerSet FMModel := by
  intro a
  rcases a with ⟨qa, hqa⟩
  induction qa using Quotient.ind with
  | _ ax =>
      rcases ax with ⟨k, ak⟩
      let P : TowerStage VωUniv (k + 2) :=
        fun y => towerHS VωUniv (k + 1) y ∧ ∀ z : TowerStage VωUniv k, y z → towerMem VωUniv k z ak
      have hP_hs : towerHS VωUniv (k + 2) P := by
        refine ⟨fun y hy => hy.1, ?_⟩
        obtain ⟨E, hE⟩ := ((Vω2Univ.hs_iff (towerIn VωUniv k ak)).mp hqa).2
        refine ⟨E, fun π hπ => ?_⟩
        funext y
        apply propext
        have hfa : towerAct VωUniv k π ak = ak := by
          apply (towerIn_eq_iff VωUniv k _ _).mp
          exact hE π hπ
        have hfa' : towerAct VωUniv k π.symm ak = ak := by
          apply (towerIn_eq_iff VωUniv k _ _).mp
          exact hE π.symm (fixesList_symm hπ)
        change (towerHS VωUniv (k + 1) (towerAct VωUniv (k + 1) π.symm y) ∧
          ∀ z, y (towerAct VωUniv k π z) → towerMem VωUniv k z ak) ↔
          (towerHS VωUniv (k + 1) y ∧ ∀ z, y z → towerMem VωUniv k z ak)
        constructor
        · rintro ⟨hhs, hsub⟩
          refine ⟨?_, ?_⟩
          · have := towerHS_act VωUniv (k + 1) π _ hhs
            rw [towerAct_symm_cancel] at this; exact this
          · intro z hz
            have h1 := hsub (towerAct VωUniv k π.symm z) (by rw [towerAct_symm_cancel]; exact hz)
            have h2 := (towerAct_mem VωUniv k π _ _).mpr h1
            rw [towerAct_symm_cancel, hfa] at h2
            exact h2
        · rintro ⟨hhs, hsub⟩
          refine ⟨towerHS_act VωUniv (k + 1) π.symm y hhs, ?_⟩
          intro z hz
          have h1 := hsub (towerAct VωUniv k π z) hz
          have h2 := (towerAct_mem VωUniv k π.symm _ _).mpr h1
          rw [towerAct_cancel_symm, hfa'] at h2
          exact h2
      refine ⟨⟨towerIn VωUniv (k + 2) P, hP_hs⟩, ?_⟩
      intro y
      constructor
      · intro hyP z hzy
        obtain ⟨y₂, hy₂, y₁, rfl, hP⟩ := limMem_in_down VωUniv (k + 2) y.1 P hyP
        have hyeq : y.1 = towerIn VωUniv (k + 1) y₁ := by rw [hy₂, towerIn_emb]
        have hzy' : limMem VωUniv z.1 (towerIn VωUniv (k + 1) y₁) := by rw [← hyeq]; exact hzy
        obtain ⟨z₁, hz₁, z₀, rfl, hy₁z₀⟩ := limMem_in_down VωUniv (k + 1) z.1 y₁ hzy'
        have hzeq : z.1 = towerIn VωUniv k z₀ := by rw [hz₁, towerIn_emb]
        change limMem VωUniv z.1 (towerIn VωUniv k ak)
        rw [hzeq, limMem_in]
        exact hP.2 z₀ hy₁z₀
      · intro hsub
        let y₁ : TowerStage VωUniv (k + 1) := fun z => limMem VωUniv (towerIn VωUniv k z) y.1
        have hyeq : y.1 = towerIn VωUniv (k + 1) y₁ := by
          apply Vω2Univ.ext
          intro z
          constructor
          · intro hzy
            have hzs : Vω2Univ.hs z := ((Vω2Univ.hs_iff y.1).mp y.2).1 z hzy
            have hza : limMem VωUniv z (towerIn VωUniv k ak) := hsub ⟨z, hzs⟩ hzy
            obtain ⟨z₀, hz₀_eq, _⟩ := limMem_in_down VωUniv k z ak hza
            change limMem VωUniv z (towerIn VωUniv (k + 1) y₁)
            rw [hz₀_eq, limMem_in_succ]
            change limMem VωUniv (towerIn VωUniv k z₀) y.1
            rw [← hz₀_eq]; exact hzy
          · intro hzy₁
            obtain ⟨z₁, hz₁, z₀, rfl, hy₁z₀⟩ := limMem_in_down VωUniv (k + 1) z y₁ hzy₁
            have hzeq : z = towerIn VωUniv k z₀ := by rw [hz₁, towerIn_emb]
            rw [hzeq]
            exact hy₁z₀
        have hy₁_hs : towerHS VωUniv (k + 1) y₁ := by
          have := y.2
          rw [hyeq] at this
          exact this
        change limMem VωUniv y.1 (towerIn VωUniv (k + 2) P)
        rw [hyeq, limMem_in_succ]
        refine ⟨hy₁_hs, fun z hz => ?_⟩
        have hzs : Vω2Univ.hs (towerIn VωUniv k z) := ((Vω2Univ.hs_iff y.1).mp y.2).1 _ hz
        exact (limMem_in VωUniv k z ak).mp (hsub ⟨towerIn VωUniv k z, hzs⟩ hz)

private def formulaBound : Formula → Nat
  | .eq i j => max i j + 1
  | .mem i j => max i j + 1
  | .neg φ => formulaBound φ
  | .and φ ψ => max (formulaBound φ) (formulaBound ψ)
  | .ex _ φ => formulaBound φ

private theorem isFree_lt_bound : ∀ (φ : Formula) (v : Nat), IsFree v φ → v < formulaBound φ
  | .eq i j, v, h => by
      simp only [IsFree] at h
      simp only [formulaBound]
      rcases h with rfl | rfl <;> omega
  | .mem i j, v, h => by
      simp only [IsFree] at h
      simp only [formulaBound]
      rcases h with rfl | rfl <;> omega
  | .neg φ, v, h => isFree_lt_bound φ v h
  | .and φ ψ, v, h => by
      simp only [IsFree] at h
      simp only [formulaBound]
      rcases h with h1 | h2
      · exact Nat.lt_of_lt_of_le (isFree_lt_bound φ v h1) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (isFree_lt_bound ψ v h2) (Nat.le_max_right _ _)
  | .ex _ φ, v, h => isFree_lt_bound φ v h.2

private theorem env_prefix_supp (env : Nat → FMModel.Carrier) :
    ∀ n : Nat, ∃ E : List Nat, ∀ π : NatPerm, FixesList E π →
      ∀ i : Nat, i < n → fmAct π (env i) = env i
  | 0 => ⟨[], fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | n + 1 => by
      obtain ⟨E₁, hE₁⟩ := env_prefix_supp env n
      obtain ⟨E₂, hE₂⟩ := fm_hasFinSupp (env n)
      refine ⟨E₁ ++ E₂, fun π hπ i hi => ?_⟩
      by_cases hin : i < n
      · exact hE₁ π (fixesList_append_left hπ) i hin
      · have heq : i = n := by omega
        subst heq
        exact hE₂ π (fixesList_append_right hπ)

private theorem fm_separation : SatisfiesSeparation FMModel := by
  intro φ env a
  rcases a with ⟨qa, hqa⟩
  induction qa using Quotient.ind with
  | _ ax =>
      rcases ax with ⟨k, ak⟩
      let S : TowerStage VωUniv (k + 1) :=
        fun z => ∃ hz : towerHS VωUniv k z,
          towerMem VωUniv k z ak ∧
          Satisfies FMModel (envUpdate env 0 ⟨towerIn VωUniv k z, hz⟩) φ
      have hS_hs : towerHS VωUniv (k + 1) S := by
        refine ⟨fun z hz => hz.1, ?_⟩
        obtain ⟨Ea, hEa⟩ := ((Vω2Univ.hs_iff (towerIn VωUniv k ak)).mp hqa).2
        obtain ⟨Ee, hEe⟩ := env_prefix_supp env (formulaBound φ)
        refine ⟨Ea ++ Ee, fun π hπ => ?_⟩
        funext z
        apply propext
        have hfa : towerAct VωUniv k π ak = ak := by
          apply (towerIn_eq_iff VωUniv k _ _).mp
          exact hEa π (fixesList_append_left hπ)
        have hfa' : towerAct VωUniv k π.symm ak = ak := by
          apply (towerIn_eq_iff VωUniv k _ _).mp
          exact hEa π.symm (fixesList_symm (fixesList_append_left hπ))
        have hfe : ∀ i, i < formulaBound φ → fmAct π (env i) = env i :=
          hEe π (fixesList_append_right hπ)
        have hfe' : ∀ i, i < formulaBound φ → fmAct π.symm (env i) = env i :=
          hEe π.symm (fixesList_symm (fixesList_append_right hπ))
        change (∃ hz : towerHS VωUniv k (towerAct VωUniv k π.symm z),
          towerMem VωUniv k (towerAct VωUniv k π.symm z) ak ∧
          Satisfies FMModel (envUpdate env 0 ⟨towerIn VωUniv k (towerAct VωUniv k π.symm z), hz⟩) φ) ↔
          (∃ hz : towerHS VωUniv k z,
            towerMem VωUniv k z ak ∧
            Satisfies FMModel (envUpdate env 0 ⟨towerIn VωUniv k z, hz⟩) φ)
        constructor
        · rintro ⟨hz', hmem', hsat'⟩
          have hz : towerHS VωUniv k z := by
            have := towerHS_act VωUniv k π _ hz'
            rw [towerAct_symm_cancel] at this; exact this
          refine ⟨hz, ?_, ?_⟩
          · have := (towerAct_mem VωUniv k π _ _).mpr hmem'
            rw [towerAct_symm_cancel, hfa] at this; exact this
          · have h1 := (satisfies_aut (fmAut π) φ _).mpr hsat'
            refine (satisfies_env_agree φ _ _ ?_).mp h1
            intro v hv
            unfold envUpdate
            by_cases hv0 : v = 0
            · simp [hv0]
              apply Subtype.ext
              change towerIn VωUniv k (towerAct VωUniv k π (towerAct VωUniv k π.symm z)) =
                towerIn VωUniv k z
              rw [towerAct_symm_cancel]
            · simp [hv0]
              exact hfe v (isFree_lt_bound φ v hv)
        · rintro ⟨hz, hmem, hsat⟩
          have hz' : towerHS VωUniv k (towerAct VωUniv k π.symm z) :=
            towerHS_act VωUniv k π.symm z hz
          refine ⟨hz', ?_, ?_⟩
          · rw [← hfa', towerAct_mem]; exact hmem
          · have h1 := (satisfies_aut (fmAut π.symm) φ _).mpr hsat
            refine (satisfies_env_agree φ _ _ ?_).mp h1
            intro v hv
            unfold envUpdate
            by_cases hv0 : v = 0
            · simp [hv0]
              rfl
            · simp [hv0]
              exact hfe' v (isFree_lt_bound φ v hv)
      refine ⟨⟨towerIn VωUniv (k + 1) S, hS_hs⟩, ?_⟩
      intro z
      constructor
      · intro hzS
        obtain ⟨z₁, hz₁, z₀, rfl, hz₀_hs, hz₀_mem, hz₀_sat⟩ := limMem_in_down VωUniv (k + 1) z.1 S hzS
        have hzeq : z = ⟨towerIn VωUniv k z₀, hz₀_hs⟩ := by
          apply Subtype.ext
          exact hz₁.trans (towerIn_emb VωUniv k z₀)
        rw [hzeq]
        exact ⟨(limMem_in VωUniv k z₀ ak).mpr hz₀_mem, hz₀_sat⟩
      · rintro ⟨hza, hsat⟩
        obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv k z.1 ak hza
        have hz₀_hs : towerHS VωUniv k z₀ := by
          have := z.2
          rw [hz₀_eq] at this
          exact this
        change limMem VωUniv z.1 (towerIn VωUniv (k + 1) S)
        rw [hz₀_eq, limMem_in_succ]
        refine ⟨hz₀_hs, hz₀_mem, ?_⟩
        have hzeq : (⟨towerIn VωUniv k z₀, hz₀_hs⟩ : FMModel.Carrier) = z :=
          Subtype.ext hz₀_eq.symm
        rw [hzeq]
        exact hsat

private def vnStage : (n : Nat) → TowerStage AtomBase (n + 1)
  | 0 => fun _ => False
  | n + 1 => fun z => towerMem AtomBase (n + 1) z (vnStage n) ∨ z = vnStage n

private theorem vnStage_act : ∀ (n : Nat) (π : NatPerm),
    towerAct AtomBase (n + 1) π (vnStage n) = vnStage n
  | 0, _ => rfl
  | n + 1, π => by
      funext z
      apply propext
      change (towerMem AtomBase (n + 1) (towerAct AtomBase (n + 1) π.symm z) (vnStage n) ∨
          towerAct AtomBase (n + 1) π.symm z = vnStage n) ↔
        (towerMem AtomBase (n + 1) z (vnStage n) ∨ z = vnStage n)
      have ih1 := vnStage_act n π
      have ih2 := vnStage_act n π.symm
      constructor
      · rintro (h | h)
        · left
          have := (towerAct_mem AtomBase (n + 1) π _ _).mpr h
          rw [towerAct_symm_cancel, ih1] at this; exact this
        · right
          have := congrArg (towerAct AtomBase (n + 1) π) h
          rw [towerAct_symm_cancel, ih1] at this; exact this
      · rintro (h | rfl)
        · left
          rw [← ih2, towerAct_mem]; exact h
        · right; exact ih2

private theorem vnStage_hs : ∀ n : Nat, towerHS AtomBase (n + 1) (vnStage n)
  | 0 => ⟨fun _ h => False.elim h, hasFinSupp_empty (fun π => vnStage_act 0 π)⟩
  | n + 1 => by
      have ih := vnStage_hs n
      refine ⟨?_, hasFinSupp_empty (fun π => vnStage_act (n + 1) π)⟩
      rintro z (h | rfl)
      · exact towerHS_mem AtomBase (n + 1) z (vnStage n) ih h
      · exact ih

private def vnNat (n : Nat) : VωUniv.Carrier := towerIn AtomBase (n + 1) (vnStage n)

private theorem vnNat_act (n : Nat) (π : NatPerm) : VωUniv.act π (vnNat n) = vnNat n := by
  change towerIn AtomBase (n + 1) (towerAct AtomBase (n + 1) π (vnStage n)) =
    towerIn AtomBase (n + 1) (vnStage n)
  rw [vnStage_act]

private theorem vnNat_hs (n : Nat) : VωUniv.hs (vnNat n) := vnStage_hs n

private theorem fm_infinity : SatisfiesInfinity FMModel := by
  let W : TowerStage VωUniv 1 := fun z => ∃ n : Nat, z = vnNat n
  have hW_hs : towerHS VωUniv 1 W := by
    refine ⟨?_, hasFinSupp_empty (fun π => ?_)⟩
    · rintro z ⟨n, rfl⟩; exact vnNat_hs n
    · funext z
      apply propext
      change (∃ n, VωUniv.act π.symm z = vnNat n) ↔ (∃ n, z = vnNat n)
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have := congrArg (VωUniv.act π) hn
        have hcan : VωUniv.act π (VωUniv.act π.symm z) = z := towerAct_symm_cancel VωUniv 0 π z
        rw [hcan, vnNat_act] at this
        exact this
      · rintro ⟨n, rfl⟩
        exact ⟨n, vnNat_act n π.symm⟩
  refine ⟨⟨towerIn VωUniv 1 W, hW_hs⟩, ?_, ?_⟩
  · refine ⟨⟨towerIn VωUniv 0 (vnNat 0), vnNat_hs 0⟩, ?_, ?_⟩
    · exact (limMem_in_succ VωUniv 0 (vnNat 0) W).mpr ⟨0, rfl⟩
    · intro z hz
      obtain ⟨z₀, _, hz₀⟩ := limMem_in_down VωUniv 0 z.1 (vnNat 0) hz
      obtain ⟨_, _, _, _, hfalse⟩ := limMem_in_down AtomBase 1 z₀ (vnStage 0) hz₀
      exact hfalse
  · intro x hx
    obtain ⟨x₁, hx₁, x₀, rfl, n, rfl⟩ := limMem_in_down VωUniv 1 x.1 W hx
    have hxeq : x.1 = towerIn VωUniv 0 (vnNat n) := hx₁.trans (towerIn_emb VωUniv 0 (vnNat n))
    refine ⟨⟨towerIn VωUniv 0 (vnNat (n + 1)), vnNat_hs (n + 1)⟩, ?_, ?_⟩
    · exact (limMem_in_succ VωUniv 0 (vnNat (n + 1)) W).mpr ⟨n + 1, rfl⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z.1 (vnNat (n + 1)) hz
        obtain ⟨z₂, hz₂_eq, z₁, rfl, hdisj⟩ := limMem_in_down AtomBase (n + 2) z₀ (vnStage (n + 1)) hz₀_mem
        have hz₀_eq' : z₀ = towerIn AtomBase (n + 1) z₁ :=
          hz₂_eq.trans (towerIn_emb AtomBase (n + 1) z₁)
        rcases hdisj with hlt | rfl
        · left
          change limMem VωUniv z.1 x.1
          rw [hz₀_eq, hxeq]
          apply (limMem_in0 VωUniv z₀ (vnNat n)).mpr
          change limMem AtomBase z₀ (vnNat n)
          rw [hz₀_eq', vnNat, limMem_in]
          exact hlt
        · right
          apply Subtype.ext
          rw [hz₀_eq, hz₀_eq', hxeq]; rfl
      · rintro (hzx | hzx)
        · change limMem VωUniv z.1 x.1 at hzx
          rw [hxeq] at hzx
          obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z.1 (vnNat n) hzx
          obtain ⟨z₁, hz₁_eq, hz₁_mem⟩ := limMem_in_down AtomBase (n + 1) z₀ (vnStage n) hz₀_mem
          change limMem VωUniv z.1 (towerIn VωUniv 0 (vnNat (n + 1)))
          rw [hz₀_eq]
          apply (limMem_in0 VωUniv z₀ (vnNat (n + 1))).mpr
          change limMem AtomBase z₀ (towerIn AtomBase (n + 2) (vnStage (n + 1)))
          rw [hz₁_eq, limMem_in_succ]
          exact Or.inl hz₁_mem
        · rw [hzx]
          change limMem VωUniv x.1 (towerIn VωUniv 0 (vnNat (n + 1)))
          rw [hxeq, limMem_in0 VωUniv]
          change limMem AtomBase (vnNat n) (towerIn AtomBase (n + 2) (vnStage (n + 1)))
          rw [vnNat, limMem_in_succ]
          exact Or.inr rfl

private theorem fm_isZermelo : IsZermeloModel FMModel :=
  ⟨fm_ext, fm_empty, fm_pairing, fm_union, fm_powerset, fm_separation, fm_infinity⟩

/-! ## Section 5: Quine Atoms, Finite Subsets of Atoms, and Kuratowski Pairs in `FMModel` -/

private def atomVω (n : Nat) : VωUniv.Carrier := towerIn AtomBase 0 n

private def atomFM (n : Nat) : FMModel.Carrier :=
  ⟨towerIn VωUniv 0 (atomVω n), trivial⟩

private theorem atomFM_inj {m n : Nat} (h : atomFM m = atomFM n) : m = n := by
  have h1 : towerIn VωUniv 0 (atomVω m) = towerIn VωUniv 0 (atomVω n) := congrArg Subtype.val h
  have h2 : atomVω m = atomVω n := (towerIn_eq_iff VωUniv 0 _ _).mp h1
  exact (towerIn_eq_iff AtomBase 0 m n).mp h2

private theorem atomFM_act (π : NatPerm) (n : Nat) : fmAct π (atomFM n) = atomFM (π.toFun n) :=
  rfl

private theorem atomFM_mem_iff (z : FMModel.Carrier) (n : Nat) :
    FMModel.mem z (atomFM n) ↔ z = atomFM n := by
  constructor
  · intro hz
    obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z.1 (atomVω n) hz
    obtain ⟨m, hm_eq, hm_mem⟩ := limMem_in_down AtomBase 0 z₀ n hz₀_mem
    have hmn : m = n := hm_mem
    subst hmn
    apply Subtype.ext
    rw [hz₀_eq, hm_eq]; rfl
  · rintro rfl
    apply (limMem_in0 VωUniv (atomVω n) (atomVω n)).mpr
    exact (limMem_in0 AtomBase n n).mpr rfl

private theorem towerMem_self_down (B : BaseUniverse) :
    ∀ (n : Nat) (x : TowerStage B n),
      towerMem B n x x → ∃ x₀ : B.Carrier, towerIn B n x = towerIn B 0 x₀ ∧ B.mem x₀ x₀
  | 0, x, hx => ⟨x, rfl, hx⟩
  | n + 1, x, ⟨x₁, hx₁, hx₁_mem⟩ => by
      have hself : towerMem B n x₁ x₁ := by
        rw [← towerMem_emb B n x₁ x₁, hx₁]
        exact ⟨x₁, hx₁, hx₁_mem⟩
      obtain ⟨x₀, hx₀_eq, hx₀_mem⟩ := towerMem_self_down B n x₁ hself
      refine ⟨x₀, ?_, hx₀_mem⟩
      rw [← hx₁, towerIn_emb, hx₀_eq]

private theorem quineAtom_iff (x : FMModel.Carrier) :
    (∀ z : FMModel.Carrier, FMModel.mem z x ↔ z = x) ↔ ∃ n : Nat, x = atomFM n := by
  constructor
  · intro h
    have hself : FMModel.mem x x := (h x).mpr rfl
    rcases x with ⟨qx, hqx⟩
    induction qx using Quotient.ind with
    | _ ax =>
        rcases ax with ⟨k, ak⟩
        have hmk : towerMem VωUniv k ak ak := (limMem_in VωUniv k ak ak).mp hself
        obtain ⟨x₀, hx₀_eq, hx₀_mem⟩ := towerMem_self_down VωUniv k ak hmk
        induction x₀ using Quotient.ind with
        | _ bx =>
            rcases bx with ⟨m, bm⟩
            have hmm : towerMem AtomBase m bm bm := (limMem_in AtomBase m bm bm).mp hx₀_mem
            obtain ⟨n, hn_eq, _⟩ := towerMem_self_down AtomBase m bm hmm
            refine ⟨n, Subtype.ext ?_⟩
            change towerIn VωUniv k ak = towerIn VωUniv 0 (atomVω n)
            rw [hx₀_eq]
            exact congrArg (towerIn VωUniv 0) hn_eq
  · rintro ⟨n, rfl⟩
    exact fun z => atomFM_mem_iff z n

private theorem singleton_eq {x s₁ s₂ : FMModel.Carrier}
    (h₁ : IsSingleton FMModel x s₁) (h₂ : IsSingleton FMModel x s₂) : s₁ = s₂ :=
  fm_ext s₁ s₂ (fun z => (h₁ z).trans (h₂ z).symm)

private theorem orderedPair_inj {x₁ y₁ x₂ y₂ p : FMModel.Carrier}
    (h₁ : IsOrderedPair FMModel x₁ y₁ p) (h₂ : IsOrderedPair FMModel x₂ y₂ p) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases h₁ with ⟨s₁, u₁, hs₁, hu₁, hp₁⟩
  rcases h₂ with ⟨s₂, u₂, hs₂, hu₂, hp₂⟩
  have hs₁_in : s₁ = s₂ ∨ s₁ = u₂ := (hp₂ s₁).mp ((hp₁ s₁).mpr (Or.inl rfl))
  have hx : x₁ = x₂ := by
    rcases hs₁_in with rfl | rfl
    · exact (hs₂ x₁).mp ((hs₁ x₁).mpr rfl)
    · have h1 : x₂ = x₁ := (hs₁ x₂).mp ((hu₂ x₂).mpr (Or.inl rfl))
      exact h1.symm
  subst hx
  have hs_eq : s₁ = s₂ := singleton_eq hs₁ hs₂
  subst hs_eq
  refine ⟨rfl, ?_⟩
  have hu₁_in : u₁ = s₁ ∨ u₁ = u₂ := (hp₂ u₁).mp ((hp₁ u₁).mpr (Or.inr rfl))
  rcases hu₁_in with h_eq | h_eq
  · have hy₁ : y₁ = x₁ := (hs₁ y₁).mp (h_eq ▸ (hu₁ y₁).mpr (Or.inr rfl))
    have hu₂_in : u₂ = s₁ ∨ u₂ = u₁ := (hp₁ u₂).mp ((hp₂ u₂).mpr (Or.inr rfl))
    rcases hu₂_in with h2 | h2
    · have hy₂ : y₂ = x₁ := (hs₁ y₂).mp (h2 ▸ (hu₂ y₂).mpr (Or.inr rfl))
      rw [hy₁, hy₂]
    · have hy₂ : y₂ = x₁ := (hs₁ y₂).mp (h_eq ▸ h2 ▸ (hu₂ y₂).mpr (Or.inr rfl))
      rw [hy₁, hy₂]
  · have hy₁_in : y₁ = x₁ ∨ y₁ = y₂ := (hu₂ y₁).mp (h_eq ▸ (hu₁ y₁).mpr (Or.inr rfl))
    rcases hy₁_in with rfl | h_y
    · have hy₂_in : y₂ = y₁ ∨ y₂ = y₁ := (hu₁ y₂).mp (h_eq.symm ▸ (hu₂ y₂).mpr (Or.inr rfl))
      rcases hy₂_in with h | h <;> exact h.symm
    · exact h_y

private theorem exists_orderedPair (x y : FMModel.Carrier) :
    ∃ p : FMModel.Carrier, IsOrderedPair FMModel x y p := by
  obtain ⟨s, hs⟩ := fm_pairing x x
  obtain ⟨u, hu⟩ := fm_pairing x y
  obtain ⟨p, hp⟩ := fm_pairing s u
  refine ⟨p, s, u, ?_, hu, hp⟩
  intro z
  rw [hs z]
  exact ⟨fun h => h.elim id id, Or.inl⟩

private theorem orderedPair_act (π : NatPerm) {x y p : FMModel.Carrier}
    (hp : IsOrderedPair FMModel x y p) :
    IsOrderedPair FMModel (fmAct π x) (fmAct π y) (fmAct π p) := by
  rcases hp with ⟨s, u, hs, hu, hsu⟩
  refine ⟨fmAct π s, fmAct π u, ?_, ?_, ?_⟩
  · intro z
    have hcan : fmAct π (fmAct π.symm z) = z := (fmAut π).right_inv z
    have h2 : FMModel.mem z (fmAct π s) ↔ FMModel.mem (fmAct π.symm z) s := by
      have h1 := (fmAut π).map_mem (fmAct π.symm z) s
      change FMModel.mem (fmAct π (fmAct π.symm z)) (fmAct π s) ↔ FMModel.mem (fmAct π.symm z) s at h1
      rw [hcan] at h1
      exact h1
    rw [h2, hs]
    constructor
    · intro h; rw [← hcan, h]
    · intro h; exact aut_inj (fmAut π) (hcan.trans h)
  · intro z
    have hcan : fmAct π (fmAct π.symm z) = z := (fmAut π).right_inv z
    have h2 : FMModel.mem z (fmAct π u) ↔ FMModel.mem (fmAct π.symm z) u := by
      have h1 := (fmAut π).map_mem (fmAct π.symm z) u
      change FMModel.mem (fmAct π (fmAct π.symm z)) (fmAct π u) ↔ FMModel.mem (fmAct π.symm z) u at h1
      rw [hcan] at h1
      exact h1
    rw [h2, hu]
    constructor
    · rintro (h | h)
      · left; rw [← hcan, h]
      · right; rw [← hcan, h]
    · rintro (h | h)
      · left; exact aut_inj (fmAut π) (hcan.trans h)
      · right; exact aut_inj (fmAut π) (hcan.trans h)
  · intro z
    have hcan : fmAct π (fmAct π.symm z) = z := (fmAut π).right_inv z
    have h2 : FMModel.mem z (fmAct π p) ↔ FMModel.mem (fmAct π.symm z) p := by
      have h1 := (fmAut π).map_mem (fmAct π.symm z) p
      change FMModel.mem (fmAct π (fmAct π.symm z)) (fmAct π p) ↔ FMModel.mem (fmAct π.symm z) p at h1
      rw [hcan] at h1
      exact h1
    rw [h2, hsu]
    constructor
    · rintro (h | h)
      · left; rw [← hcan, h]
      · right; rw [← hcan, h]
    · rintro (h | h)
      · left; exact aut_inj (fmAut π) (hcan.trans h)
      · right; exact aut_inj (fmAut π) (hcan.trans h)

private theorem fm_exists_finSet (L : List FMModel.Carrier) :
    ∃ S : FMModel.Carrier, ∀ z : FMModel.Carrier, FMModel.mem z S ↔ z ∈ L := by
  induction L with
  | nil =>
      refine ⟨fmEmpty, fun z => ⟨fun h => ?_, fun h => by cases h⟩⟩
      obtain ⟨_, _, _, _, hf⟩ := limMem_in_down VωUniv 1 z.1 (fun _ => False) h
      exact False.elim hf
  | cons a xs ih =>
      obtain ⟨Sxs, hSxs⟩ := ih
      obtain ⟨Sa, hSa⟩ := fm_pairing a a
      obtain ⟨P, hP⟩ := fm_pairing Sa Sxs
      obtain ⟨U, hU⟩ := fm_union P
      refine ⟨U, fun z => ?_⟩
      rw [hU z]
      constructor
      · rintro ⟨y, hyP, hzy⟩
        rcases (hP y).mp hyP with rfl | rfl
        · rcases (hSa z).mp hzy with rfl | rfl <;> exact List.mem_cons_self
        · exact List.mem_cons_of_mem a ((hSxs z).mp hzy)
      · intro hz
        cases hz with
        | head => exact ⟨Sa, (hP Sa).mpr (Or.inl rfl), (hSa a).mpr (Or.inl rfl)⟩
        | tail _ h => exact ⟨Sxs, (hP Sxs).mpr (Or.inr rfl), (hSxs z).mpr h⟩

/-! ## Section 6: Finite Subsets of Atoms, Cardinality Partition, and Refutation of DPP -/

private def IsFinAtomSet2 (x : FMModel.Carrier) : Prop :=
  (∀ z, FMModel.mem z x → ∃ n, z = atomFM n) ∧
  (∃ l : List Nat, l.Nodup ∧ 2 ≤ l.length ∧ ∀ n : Nat, FMModel.mem (atomFM n) x ↔ n ∈ l)

private theorem list_nodup_card_eq {l₁ l₂ : List Nat} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (heq : ∀ n, n ∈ l₁ ↔ n ∈ l₂) : l₁.length = l₂.length := by
  have hle : ∀ (a b : List Nat), a.Nodup → (∀ x, x ∈ a → x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
        intro b hnod hsub
        have hx_not : x ∉ xs := (List.nodup_cons.mp hnod).1
        have hxs_nod : xs.Nodup := (List.nodup_cons.mp hnod).2
        have hx_in : x ∈ b := hsub x List.mem_cons_self
        have hsub' : ∀ y, y ∈ xs → y ∈ b.erase x := by
          intro y hy
          have hne : y ≠ x := fun h => hx_not (h ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
        have hlen' : (b.erase x).length + 1 = b.length := by
          have h1' := List.length_erase_of_mem hx_in
          have hpos : 0 < b.length := List.length_pos_of_mem hx_in
          omega
        have hih := ih (b.erase x) hxs_nod hsub'
        simp only [List.length_cons]
        omega
  exact Nat.le_antisymm
    (hle l₁ l₂ h1 (fun x hx => (heq x).mp hx))
    (hle l₂ l₁ h2 (fun x hx => (heq x).mpr hx))

private theorem finAtomSet2_has_strict_tourney {x : FMModel.Carrier} (hx : IsFinAtomSet2 x) :
    ∃ r : FMModel.Carrier,
      ∀ a b : FMModel.Carrier, FMModel.mem a x → FMModel.mem b x → a ≠ b →
        ((∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel a b p) ∧
          ¬ ∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel b a p) ∨
        ((∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel b a p) ∧
          ¬ ∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel a b p) := by
  obtain ⟨hsub, l, _, _, hl⟩ := hx
  let pairs : List (Nat × Nat) :=
    l.flatMap (fun i => l.filterMap (fun j => if i < j then some (i, j) else none))
  let pairElems : List FMModel.Carrier :=
    pairs.map (fun ij => (exists_orderedPair (atomFM ij.1) (atomFM ij.2)).choose)
  obtain ⟨r, hr⟩ := fm_exists_finSet pairElems
  have hmem_r : ∀ i j : Nat, i ∈ l → j ∈ l →
      ((∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel (atomFM i) (atomFM j) p) ↔ i < j) := by
    intro i j hi hj
    constructor
    · rintro ⟨p, hp, hpair⟩
      have hpin : p ∈ pairElems := (hr p).mp hp
      obtain ⟨⟨i', j'⟩, hij', hp_eq⟩ := List.mem_map.mp hpin
      have hpair' : IsOrderedPair FMModel (atomFM i') (atomFM j') p :=
        hp_eq ▸ (exists_orderedPair (atomFM i') (atomFM j')).choose_spec
      obtain ⟨h1, h2⟩ := orderedPair_inj hpair hpair'
      have hi_eq : i = i' := atomFM_inj h1
      have hj_eq : j = j' := atomFM_inj h2
      subst hi_eq; subst hj_eq
      obtain ⟨a, _, hb⟩ := List.mem_flatMap.mp hij'
      obtain ⟨b, _, hfilt⟩ := List.mem_filterMap.mp hb
      by_cases hlt : a < b
      · simp [hlt] at hfilt
        rcases hfilt with ⟨rfl, rfl⟩
        exact hlt
      · simp [hlt] at hfilt
    · intro hlt
      let p := (exists_orderedPair (atomFM i) (atomFM j)).choose
      refine ⟨p, (hr p).mpr ?_, (exists_orderedPair (atomFM i) (atomFM j)).choose_spec⟩
      apply List.mem_map.mpr
      refine ⟨(i, j), ?_, rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨i, hi, ?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨j, hj, ?_⟩
      simp [hlt]
  refine ⟨r, fun a b ha hb hne => ?_⟩
  obtain ⟨i, rfl⟩ := hsub a ha
  obtain ⟨j, rfl⟩ := hsub b hb
  have hi : i ∈ l := (hl i).mp ha
  have hj : j ∈ l := (hl j).mp hb
  have hij : i ≠ j := fun h => hne (congrArg atomFM h)
  rw [hmem_r i j hi hj, hmem_r j i hj hi]
  by_cases hlt : i < j
  · exact Or.inl ⟨hlt, by omega⟩
  · exact Or.inr ⟨by omega, hlt⟩

private theorem dedup_nodup : ∀ l : List Nat, ∃ l' : List Nat, l'.Nodup ∧ ∀ n, n ∈ l' ↔ n ∈ l
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | x :: xs => by
      obtain ⟨l', hnod, hl'⟩ := dedup_nodup xs
      by_cases hx : x ∈ l'
      · refine ⟨l', hnod, fun n => ?_⟩
        rw [hl' n]
        constructor
        · intro h; exact List.mem_cons_of_mem x h
        · intro h
          cases h with
          | head => exact (hl' x).mp hx
          | tail _ h' => exact h'
      · refine ⟨x :: l', List.nodup_cons.mpr ⟨hx, hnod⟩, fun n => ?_⟩
        simp only [List.mem_cons, hl' n]

private theorem list_filter_pred (E : List Nat) (P : Nat → Prop) :
    ∃ l : List Nat, l.Nodup ∧ ∀ n, n ∈ l ↔ (n ∈ E ∧ P n) := by
  classical
  obtain ⟨E', hnod, hE'⟩ := dedup_nodup E
  refine ⟨E'.filter (fun n => decide (P n)), hnod.filter _, fun n => ?_⟩
  rw [List.mem_filter, hE' n, decide_eq_true_eq]

private theorem strict_tourney_implies_finAtomSet2 {x : FMModel.Carrier}
    (hsub : ∀ z, FMModel.mem z x → ∃ n, z = atomFM n)
    (htwo : ∃ a b, FMModel.mem a x ∧ FMModel.mem b x ∧ a ≠ b)
    (htour : ∃ r : FMModel.Carrier,
      ∀ a b : FMModel.Carrier, FMModel.mem a x → FMModel.mem b x → a ≠ b →
        ((∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel a b p) ∧
          ¬ ∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel b a p) ∨
        ((∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel b a p) ∧
          ¬ ∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel a b p)) :
    IsFinAtomSet2 x := by
  obtain ⟨r, hr⟩ := htour
  obtain ⟨E, hE⟩ := fm_hasFinSupp r
  have hatmost1 : ∀ m₁ m₂ : Nat,
      FMModel.mem (atomFM m₁) x → FMModel.mem (atomFM m₂) x →
      m₁ ∉ E → m₂ ∉ E → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ h1E h2E
    apply Classical.byContradiction
    intro hne
    have hane : atomFM m₁ ≠ atomFM m₂ := fun h => hne (atomFM_inj h)
    let π := NatPerm.swap m₁ m₂
    have hfix : fmAct π r = r := hE π (fixesList_swap h1E h2E)
    have hsym : (∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel (atomFM m₁) (atomFM m₂) p) ↔
        (∃ p, FMModel.mem p r ∧ IsOrderedPair FMModel (atomFM m₂) (atomFM m₁) p) := by
      constructor
      · rintro ⟨p, hp, hpair⟩
        refine ⟨fmAct π p, ?_, ?_⟩
        · rw [← hfix]; exact (fmAut π).map_mem p r |>.mpr hp
        · have h' := orderedPair_act π hpair
          rw [atomFM_act, atomFM_act, swap_left, swap_right] at h'
          exact h'
      · rintro ⟨p, hp, hpair⟩
        refine ⟨fmAct π p, ?_, ?_⟩
        · rw [← hfix]; exact (fmAut π).map_mem p r |>.mpr hp
        · have h' := orderedPair_act π hpair
          rw [atomFM_act, atomFM_act, swap_left, swap_right] at h'
          exact h'
    rcases hr (atomFM m₁) (atomFM m₂) hm₁ hm₂ hane with ⟨h12, h21⟩ | ⟨h21, h12⟩
    · exact h21 (hsym.mp h12)
    · exact h12 (hsym.mpr h21)
  have hex_bound : ∃ E' : List Nat, ∀ n, FMModel.mem (atomFM n) x → n ∈ E' := by
    by_cases hex : ∃ m, FMModel.mem (atomFM m) x ∧ m ∉ E
    · obtain ⟨m, hm, hmE⟩ := hex
      refine ⟨m :: E, fun n hn => ?_⟩
      by_cases hnE : n ∈ E
      · exact List.mem_cons_of_mem m hnE
      · rw [hatmost1 n m hn hm hnE hmE]
        exact List.mem_cons_self
    · refine ⟨E, fun n hn => ?_⟩
      apply Classical.byContradiction
      intro hnE
      exact hex ⟨n, hn, hnE⟩
  obtain ⟨E', hE'⟩ := hex_bound
  obtain ⟨l, hnod, hl⟩ := list_filter_pred E' (fun n => FMModel.mem (atomFM n) x)
  have hl_iff : ∀ n, FMModel.mem (atomFM n) x ↔ n ∈ l := by
    intro n
    rw [hl n]
    exact ⟨fun h => ⟨hE' n h, h⟩, fun h => h.2⟩
  refine ⟨hsub, l, hnod, ?_, hl_iff⟩
  obtain ⟨a, b, ha, hb, hab⟩ := htwo
  obtain ⟨i, rfl⟩ := hsub a ha
  obtain ⟨j, rfl⟩ := hsub b hb
  have hi : i ∈ l := (hl_iff i).mp ha
  have hj : j ∈ l := (hl_iff j).mp hb
  have hij : i ≠ j := fun h => hab (congrArg atomFM h)
  cases l with
  | nil => cases hi
  | cons u us =>
      cases us with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
          exact False.elim (hij (hi.trans hj.symm))
      | cons v vs =>
          simp only [List.length_cons]
          omega

/-! ### Explicit Parameter-Free Formulas `φ_X` and `φ_B` -/

private def fOr (φ ψ : Formula) : Formula := .neg (.and (.neg φ) (.neg ψ))
private def fImp (φ ψ : Formula) : Formula := .neg (.and φ (.neg ψ))
private def fIff (φ ψ : Formula) : Formula := .and (fImp φ ψ) (fImp ψ φ)
private def fAll (k : Nat) (φ : Formula) : Formula := .neg (.ex k (.neg φ))

private theorem sat_fOr {M : SetModel} {env : Nat → M.Carrier} {φ ψ : Formula} :
    Satisfies M env (fOr φ ψ) ↔ (Satisfies M env φ ∨ Satisfies M env ψ) := by
  simp only [fOr, Satisfies]
  exact ⟨fun h => Classical.byCases Or.inl (fun hn => Or.inr (Classical.byContradiction (fun h2 => h ⟨hn, h2⟩))),
    fun h ⟨h1, h2⟩ => h.elim h1 h2⟩

private theorem sat_fImp {M : SetModel} {env : Nat → M.Carrier} {φ ψ : Formula} :
    Satisfies M env (fImp φ ψ) ↔ (Satisfies M env φ → Satisfies M env ψ) := by
  simp only [fImp, Satisfies]
  exact ⟨fun h h1 => Classical.byContradiction (fun h2 => h ⟨h1, h2⟩), fun h ⟨h1, h2⟩ => h2 (h h1)⟩

private theorem sat_fIff {M : SetModel} {env : Nat → M.Carrier} {φ ψ : Formula} :
    Satisfies M env (fIff φ ψ) ↔ (Satisfies M env φ ↔ Satisfies M env ψ) := by
  simp only [fIff, Satisfies, sat_fImp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem sat_fAll {M : SetModel} {env : Nat → M.Carrier} {k : Nat} {φ : Formula} :
    Satisfies M env (fAll k φ) ↔ ∀ x : M.Carrier, Satisfies M (envUpdate env k x) φ := by
  simp only [fAll, Satisfies]
  exact ⟨fun h x => Classical.byContradiction (fun hx => h ⟨x, hx⟩), fun h ⟨x, hx⟩ => hx (h x)⟩

private def fAtom (v : Nat) : Formula :=
  fAll (v + 1) (fIff (.mem (v + 1) v) (.eq (v + 1) v))

private theorem sat_fAtom {M : SetModel} {env : Nat → M.Carrier} (v : Nat) :
    Satisfies M env (fAtom v) ↔ ∀ z : M.Carrier, M.mem z (env v) ↔ z = env v := by
  simp only [fAtom, sat_fAll, sat_fIff, Satisfies, envUpdate]
  simp

private def fSubAtoms (v : Nat) : Formula :=
  fAll (v + 1) (fImp (.mem (v + 1) v) (fAtom (v + 1)))

private theorem sat_fSubAtoms {M : SetModel} {env : Nat → M.Carrier} (v : Nat) :
    Satisfies M env (fSubAtoms v) ↔
      ∀ z : M.Carrier, M.mem z (env v) → ∀ w : M.Carrier, M.mem w z ↔ w = z := by
  simp only [fSubAtoms, sat_fAll, sat_fImp, Satisfies, sat_fAtom, envUpdate]
  simp

private def fHasTwo (v : Nat) : Formula :=
  .ex (v + 1) (.ex (v + 2)
    (.and (.mem (v + 1) v) (.and (.mem (v + 2) v) (.neg (.eq (v + 1) (v + 2))))))

private theorem sat_fHasTwo {M : SetModel} {env : Nat → M.Carrier} (v : Nat) :
    Satisfies M env (fHasTwo v) ↔
      ∃ a b : M.Carrier, M.mem a (env v) ∧ M.mem b (env v) ∧ a ≠ b := by
  simp only [fHasTwo, Satisfies, envUpdate]
  simp

private def fSing (x s w : Nat) : Formula :=
  fAll w (fIff (.mem w s) (.eq w x))

private def fUPair (x y p w : Nat) : Formula :=
  fAll w (fIff (.mem w p) (fOr (.eq w x) (.eq w y)))

private def fOPair (x y p s u w : Nat) : Formula :=
  .ex s (.ex u (.and (fSing x s w) (.and (fUPair x y u w) (fUPair s u p w))))

private def fRelMem (r x y p s u w : Nat) : Formula :=
  .ex p (.and (.mem p r) (fOPair x y p s u w))

private theorem sat_fOPair {M : SetModel} {env : Nat → M.Carrier} {x y p s u w : Nat}
    (hsx : x ≠ s) (hsy : y ≠ s) (hsp : p ≠ s)
    (hux : x ≠ u) (huy : y ≠ u) (hup : p ≠ u) (hsu : s ≠ u)
    (hwx : x ≠ w) (hwy : y ≠ w) (hwp : p ≠ w) (hws : s ≠ w) (hwu : u ≠ w) :
    Satisfies M env (fOPair x y p s u w) ↔ IsOrderedPair M (env x) (env y) (env p) := by
  simp only [fOPair, fSing, fUPair, Satisfies, sat_fAll, sat_fIff, sat_fOr, envUpdate,
    hsx, hsy, hsp, hux, huy, hup, hsu, hwx, hwy, hwp, hws, hwu,
    ↓reduceIte, IsOrderedPair, IsSingleton, IsUnorderedPair]

private theorem sat_fRelMem {M : SetModel} {env : Nat → M.Carrier} {r x y p s u w : Nat}
    (hpr : r ≠ p) (hpx : x ≠ p) (hpy : y ≠ p)
    (hsx : x ≠ s) (hsy : y ≠ s) (hsp : p ≠ s)
    (hux : x ≠ u) (huy : y ≠ u) (hup : p ≠ u) (hsu : s ≠ u)
    (hwx : x ≠ w) (hwy : y ≠ w) (hwp : p ≠ w) (hws : s ≠ w) (hwu : u ≠ w) :
    Satisfies M env (fRelMem r x y p s u w) ↔
      ∃ q : M.Carrier, M.mem q (env r) ∧ IsOrderedPair M (env x) (env y) q := by
  simp only [fRelMem, Satisfies]
  refine exists_congr (fun q => ?_)
  rw [sat_fOPair hsx hsy hsp hux huy hup hsu hwx hwy hwp hws hwu]
  simp only [envUpdate, hpr, hpx, hpy, ↓reduceIte]

private def fTourney (v : Nat) : Formula :=
  .ex (v + 1)
    (fAll (v + 2) (fAll (v + 3)
      (fImp (.and (.mem (v + 2) v) (.and (.mem (v + 3) v) (.neg (.eq (v + 2) (v + 3)))))
        (fOr
          (.and (fRelMem (v + 1) (v + 2) (v + 3) (v + 4) (v + 5) (v + 6) (v + 7))
                (.neg (fRelMem (v + 1) (v + 3) (v + 2) (v + 4) (v + 5) (v + 6) (v + 7))))
          (.and (fRelMem (v + 1) (v + 3) (v + 2) (v + 4) (v + 5) (v + 6) (v + 7))
                (.neg (fRelMem (v + 1) (v + 2) (v + 3) (v + 4) (v + 5) (v + 6) (v + 7))))))))

private theorem sat_fTourney {M : SetModel} {env : Nat → M.Carrier} (v : Nat) :
    Satisfies M env (fTourney v) ↔
      ∃ r : M.Carrier, ∀ a b : M.Carrier, M.mem a (env v) → M.mem b (env v) → a ≠ b →
        ((∃ p, M.mem p r ∧ IsOrderedPair M a b p) ∧
          ¬ ∃ p, M.mem p r ∧ IsOrderedPair M b a p) ∨
        ((∃ p, M.mem p r ∧ IsOrderedPair M b a p) ∧
          ¬ ∃ p, M.mem p r ∧ IsOrderedPair M a b p) := by
  simp only [fTourney, Satisfies, sat_fAll, sat_fImp, sat_fOr]
  refine exists_congr (fun r => forall_congr' (fun a => forall_congr' (fun b => ?_)))
  rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)]
  simp only [envUpdate]
  have h1 : v ≠ v + 3 := by omega
  have h2 : v ≠ v + 2 := by omega
  have h3 : v ≠ v + 1 := by omega
  have h4 : v + 1 ≠ v + 3 := by omega
  have h5 : v + 1 ≠ v + 2 := by omega
  have h6 : v + 2 ≠ v + 3 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  exact ⟨fun h ha hb hne => h ⟨ha, hb, hne⟩, fun h ⟨ha, hb, hne⟩ => h ha hb hne⟩

private def fInX (v : Nat) : Formula :=
  .and (fSubAtoms v) (.and (fHasTwo v) (fTourney v))

private theorem sat_fInX_fm {env : Nat → FMModel.Carrier} (v : Nat) :
    Satisfies FMModel env (fInX v) ↔ IsFinAtomSet2 (env v) := by
  simp only [fInX, Satisfies, sat_fSubAtoms, sat_fHasTwo, sat_fTourney]
  constructor
  · rintro ⟨hsub, htwo, htour⟩
    exact strict_tourney_implies_finAtomSet2
      (fun z hz => (quineAtom_iff z).mp (hsub z hz)) htwo htour
  · intro hx
    refine ⟨fun z hz => (quineAtom_iff z).mpr (hx.1 z hz), ?_, finAtomSet2_has_strict_tourney hx⟩
    obtain ⟨_, l, hnod, hlen, hl⟩ := hx
    cases l with
    | nil => simp at hlen
    | cons a xs =>
        cases xs with
        | nil => simp at hlen
        | cons b _ =>
            have hab : a ≠ b := fun h => (List.nodup_cons.mp hnod).1 (h ▸ List.mem_cons_self)
            refine ⟨atomFM a, atomFM b, (hl a).mpr List.mem_cons_self,
              (hl b).mpr (List.mem_cons_of_mem a List.mem_cons_self),
              fun h => hab (atomFM_inj h)⟩

private def fBij (f s t : Nat) : Formula :=
  .and
    (fAll 4 (fImp (.mem 4 s)
      (.and
        (.ex 5 (.and (.mem 5 t) (fRelMem f 4 5 8 9 10 11)))
        (fAll 5 (fAll 6 (fImp (.and (.mem 5 t) (.and (.mem 6 t)
          (.and (fRelMem f 4 5 8 9 10 11) (fRelMem f 4 6 8 9 10 11)))) (.eq 5 6)))))))
    (fAll 5 (fImp (.mem 5 t)
      (.and
        (.ex 4 (.and (.mem 4 s) (fRelMem f 4 5 8 9 10 11)))
        (fAll 4 (fAll 6 (fImp (.and (.mem 4 s) (.and (.mem 6 s)
          (.and (fRelMem f 4 5 8 9 10 11) (fRelMem f 6 5 8 9 10 11)))) (.eq 4 6)))))))

private theorem sat_fBij {M : SetModel} {env : Nat → M.Carrier} :
    Satisfies M env (fBij 3 1 2) ↔
      (∀ x, M.mem x (env 1) →
        (∃ y, M.mem y (env 2) ∧ ∃ p, M.mem p (env 3) ∧ IsOrderedPair M x y p) ∧
        (∀ y₁ y₂, M.mem y₁ (env 2) → M.mem y₂ (env 2) →
          (∃ p, M.mem p (env 3) ∧ IsOrderedPair M x y₁ p) →
          (∃ p, M.mem p (env 3) ∧ IsOrderedPair M x y₂ p) → y₁ = y₂)) ∧
      (∀ y, M.mem y (env 2) →
        (∃ x, M.mem x (env 1) ∧ ∃ p, M.mem p (env 3) ∧ IsOrderedPair M x y p) ∧
        (∀ x₁ x₂, M.mem x₁ (env 1) → M.mem x₂ (env 1) →
          (∃ p, M.mem p (env 3) ∧ IsOrderedPair M x₁ y p) →
          (∃ p, M.mem p (env 3) ∧ IsOrderedPair M x₂ y p) → x₁ = x₂)) := by
  simp only [fBij, Satisfies, sat_fAll, sat_fImp]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have ⟨hex, huniq⟩ := hL x hx
      refine ⟨?_, ?_⟩
      · rcases hex with ⟨y, hy2, hrel⟩
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hrel
        exact ⟨y, hy2, hrel⟩
      · intro y₁ y₂ hy₁ hy₂ hr₁ hr₂
        have hu := huniq y₁ y₂
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hu
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hu
        exact hu ⟨hy₁, hy₂, hr₁, hr₂⟩
    · have ⟨hex, huniq⟩ := hR y hy
      refine ⟨?_, ?_⟩
      · rcases hex with ⟨x, hx1, hrel⟩
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hrel
        exact ⟨x, hx1, hrel⟩
      · intro x₁ x₂ hx₁ hx₂ hr₁ hr₂
        have hu := huniq x₁ x₂
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hu
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hu
        exact hu ⟨hx₁, hx₂, hr₁, hr₂⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have ⟨hex, huniq⟩ := hL x hx
      refine ⟨?_, ?_⟩
      · rcases hex with ⟨y, hy2, hrel⟩
        refine ⟨y, hy2, ?_⟩
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
        exact hrel
      · intro y₁ y₂ hcond
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hcond
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hcond
        exact huniq y₁ y₂ hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    · have ⟨hex, huniq⟩ := hR y hy
      refine ⟨?_, ?_⟩
      · rcases hex with ⟨x, hx1, hrel⟩
        refine ⟨x, hx1, ?_⟩
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)]
        exact hrel
      · intro x₁ x₂ hcond
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hcond
        rw [sat_fRelMem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega)] at hcond
        exact huniq x₁ x₂ hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2

private def fInB : Formula :=
  .ex 1 (.and (fInX 1)
    (fAll 2 (fIff (.mem 2 0) (.and (fInX 2) (.ex 3 (fBij 3 1 2))))))

private def isFreeBool (v : Nat) : Formula → Bool
  | .eq i j => (v == i) || (v == j)
  | .mem i j => (v == i) || (v == j)
  | .neg φ => isFreeBool v φ
  | .and φ ψ => isFreeBool v φ || isFreeBool v ψ
  | .ex k φ => (v != k) && isFreeBool v φ

private theorem isFree_iff_bool (v : Nat) : ∀ φ : Formula, IsFree v φ ↔ isFreeBool v φ = true
  | .eq i j => by simp [IsFree, isFreeBool]
  | .mem i j => by simp [IsFree, isFreeBool]
  | .neg φ => isFree_iff_bool v φ
  | .and φ ψ => by
      simp only [IsFree, isFreeBool, Bool.or_eq_true]
      exact or_congr (isFree_iff_bool v φ) (isFree_iff_bool v ψ)
  | .ex k φ => by
      simp only [IsFree, isFreeBool, Bool.and_eq_true, bne_iff_ne]
      exact and_congr Iff.rfl (isFree_iff_bool v φ)

private theorem onlyVarZeroFree_of_bound (φ : Formula)
    (h : ∀ v : Fin (formulaBound φ), isFreeBool v.1 φ = true → v.1 = 0) :
    OnlyVarZeroFree φ := by
  intro v hv
  have hlt := isFree_lt_bound φ v hv
  exact h ⟨v, hlt⟩ ((isFree_iff_bool v φ).mp hv)

private theorem onlyVarZeroFree_fInX0 : OnlyVarZeroFree (fInX 0) :=
  onlyVarZeroFree_of_bound (fInX 0) (by decide)

private theorem onlyVarZeroFree_fInB : OnlyVarZeroFree fInB :=
  onlyVarZeroFree_of_bound fInB (by decide)

private theorem list_bij_same_length {l₁ l₂ : List Nat} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (f : Nat → Nat) (hmap : ∀ a, a ∈ l₁ → f a ∈ l₂)
    (hinj : ∀ a b, a ∈ l₁ → b ∈ l₁ → f a = f b → a = b)
    (hsurj : ∀ b, b ∈ l₂ → ∃ a, a ∈ l₁ ∧ f a = b) :
    l₁.length = l₂.length := by
  have hnod_map : (l₁.map f).Nodup := by
    clear hsurj h2
    induction l₁ with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        have ⟨hx, hxs⟩ := List.nodup_cons.mp h1
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs (fun a ha => hmap a (List.mem_cons_of_mem x ha))
          (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
        intro hmem
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
        have heq := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hfy
        exact hx (heq ▸ hy)
  have heq_mem : ∀ b, b ∈ l₁.map f ↔ b ∈ l₂ := by
    intro b
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hmap a ha
    · intro hb
      obtain ⟨a, ha, rfl⟩ := hsurj b hb
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have := list_nodup_card_eq hnod_map h2 heq_mem
  rw [List.length_map] at this
  exact this

private theorem zip_bijection_in_fm {l₁ l₂ : List Nat} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hlen : l₁.length = l₂.length) (x y : FMModel.Carrier)
    (hx : (∀ z, FMModel.mem z x → ∃ n, z = atomFM n) ∧ ∀ n, FMModel.mem (atomFM n) x ↔ n ∈ l₁)
    (hy : (∀ z, FMModel.mem z y → ∃ n, z = atomFM n) ∧ ∀ n, FMModel.mem (atomFM n) y ↔ n ∈ l₂) :
    ∃ f : FMModel.Carrier,
      Satisfies FMModel (envUpdate (envUpdate (envUpdate (fun _ => x) 1 x) 2 y) 3 f) (fBij 3 1 2) := by
  let pairElems := (List.zip l₁ l₂).map
    (fun ab => (exists_orderedPair (atomFM ab.1) (atomFM ab.2)).choose)
  obtain ⟨f, hf⟩ := fm_exists_finSet pairElems
  have hrel_iff : ∀ a b : Nat,
      (∃ p, FMModel.mem p f ∧ IsOrderedPair FMModel (atomFM a) (atomFM b) p) ↔
        (a, b) ∈ List.zip l₁ l₂ := by
    intro a b
    constructor
    · rintro ⟨p, hp, hpair⟩
      obtain ⟨⟨a', b'⟩, hab', hp_eq⟩ := List.mem_map.mp ((hf p).mp hp)
      have hpair' : IsOrderedPair FMModel (atomFM a') (atomFM b') p :=
        hp_eq ▸ (exists_orderedPair (atomFM a') (atomFM b')).choose_spec
      obtain ⟨ha', hb'⟩ := orderedPair_inj hpair hpair'
      rw [atomFM_inj ha', atomFM_inj hb']
      exact hab'
    · intro hab
      let p := (exists_orderedPair (atomFM a) (atomFM b)).choose
      refine ⟨p, (hf p).mpr (List.mem_map.mpr ⟨(a, b), hab, rfl⟩),
        (exists_orderedPair (atomFM a) (atomFM b)).choose_spec⟩
  have hzip_exL : ∀ (a₁ a₂ : List Nat), a₁.Nodup → a₂.Nodup → a₁.length = a₂.length →
      ∀ a, a ∈ a₁ → ∃ b, b ∈ a₂ ∧ (a, b) ∈ List.zip a₁ a₂ := by
    intro a₁
    induction a₁ with
    | nil => intro _ _ _ _ _ ha; cases ha
    | cons u us ih =>
        intro a₂ h1' h2' hlen' a ha
        cases a₂ with
        | nil => simp at hlen'
        | cons v vs =>
            have hlen'' : us.length = vs.length := by simpa using hlen'
            cases ha with
            | head => exact ⟨v, List.mem_cons_self, List.mem_cons_self⟩
            | tail _ ha' =>
                obtain ⟨b, hb, hmem⟩ := ih vs (List.nodup_cons.mp h1').2 (List.nodup_cons.mp h2').2 hlen'' a ha'
                exact ⟨b, List.mem_cons_of_mem v hb, List.mem_cons_of_mem (u, v) hmem⟩
  have hzip_exR : ∀ (a₁ a₂ : List Nat), a₁.Nodup → a₂.Nodup → a₁.length = a₂.length →
      ∀ b, b ∈ a₂ → ∃ a, a ∈ a₁ ∧ (a, b) ∈ List.zip a₁ a₂ := by
    intro a₁
    induction a₁ with
    | nil =>
        intro a₂ _ _ hlen' b hb
        cases a₂ with
        | nil => cases hb
        | cons _ _ => simp at hlen'
    | cons u us ih =>
        intro a₂ h1' h2' hlen' b hb
        cases a₂ with
        | nil => simp at hlen'
        | cons v vs =>
            have hlen'' : us.length = vs.length := by simpa using hlen'
            cases hb with
            | head => exact ⟨u, List.mem_cons_self, List.mem_cons_self⟩
            | tail _ hb' =>
                obtain ⟨a, ha, hmem⟩ := ih vs (List.nodup_cons.mp h1').2 (List.nodup_cons.mp h2').2 hlen'' b hb'
                exact ⟨a, List.mem_cons_of_mem u ha, List.mem_cons_of_mem (u, v) hmem⟩
  have hzip_uniqL : ∀ (a₁ a₂ : List Nat), a₁.Nodup → a₂.Nodup → a₁.length = a₂.length →
      ∀ a b₁ b₂, (a, b₁) ∈ List.zip a₁ a₂ → (a, b₂) ∈ List.zip a₁ a₂ → b₁ = b₂ := by
    intro a₁
    induction a₁ with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons u us ih =>
        intro a₂ h1' h2' hlen' a b₁ b₂ h₁' h₂'
        cases a₂ with
        | nil => simp at h₁'
        | cons v vs =>
            have ⟨hu, hus⟩ := List.nodup_cons.mp h1'
            have ⟨_, hvs⟩ := List.nodup_cons.mp h2'
            have hlen'' : us.length = vs.length := by simpa using hlen'
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁' h₂'
            rcases h₁' with ⟨rfl, rfl⟩ | h₁t
            · rcases h₂' with ⟨_, rfl⟩ | h₂t
              · rfl
              · exact False.elim (hu (List.of_mem_zip h₂t).1)
            · rcases h₂' with ⟨rfl, rfl⟩ | h₂t
              · exact False.elim (hu (List.of_mem_zip h₁t).1)
              · exact ih vs hus hvs hlen'' a b₁ b₂ h₁t h₂t
  have hzip_uniqR : ∀ (a₁ a₂ : List Nat), a₁.Nodup → a₂.Nodup → a₁.length = a₂.length →
      ∀ a₁' a₂' b, (a₁', b) ∈ List.zip a₁ a₂ → (a₂', b) ∈ List.zip a₁ a₂ → a₁' = a₂' := by
    intro a₁
    induction a₁ with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons u us ih =>
        intro a₂ h1' h2' hlen' a₁' a₂' b h₁' h₂'
        cases a₂ with
        | nil => simp at h₁'
        | cons v vs =>
            have ⟨_, hus⟩ := List.nodup_cons.mp h1'
            have ⟨hv, hvs⟩ := List.nodup_cons.mp h2'
            have hlen'' : us.length = vs.length := by simpa using hlen'
            simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h₁' h₂'
            rcases h₁' with ⟨rfl, rfl⟩ | h₁t
            · rcases h₂' with ⟨rfl, _⟩ | h₂t
              · rfl
              · exact False.elim (hv (List.of_mem_zip h₂t).2)
            · rcases h₂' with ⟨rfl, rfl⟩ | h₂t
              · exact False.elim (hv (List.of_mem_zip h₁t).2)
              · exact ih vs hus hvs hlen'' a₁' a₂' b h₁t h₂t
  refine ⟨f, (sat_fBij).mpr ⟨?_, ?_⟩⟩
  · intro u hu
    simp only [envUpdate] at hu ⊢
    obtain ⟨a, rfl⟩ := hx.1 u hu
    have ha : a ∈ l₁ := (hx.2 a).mp hu
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb, hab⟩ := hzip_exL l₁ l₂ h1 h2 hlen a ha
      exact ⟨atomFM b, (hy.2 b).mpr hb, (hrel_iff a b).mpr hab⟩
    · intro y₁ y₂ hy₁ hy₂ hr₁ hr₂
      obtain ⟨b₁, rfl⟩ := hy.1 y₁ hy₁
      obtain ⟨b₂, rfl⟩ := hy.1 y₂ hy₂
      have heq := hzip_uniqL l₁ l₂ h1 h2 hlen a b₁ b₂ ((hrel_iff a b₁).mp hr₁) ((hrel_iff a b₂).mp hr₂)
      rw [heq]
  · intro v hv
    simp only [envUpdate] at hv ⊢
    obtain ⟨b, rfl⟩ := hy.1 v hv
    have hb : b ∈ l₂ := (hy.2 b).mp hv
    refine ⟨?_, ?_⟩
    · obtain ⟨a, ha, hab⟩ := hzip_exR l₁ l₂ h1 h2 hlen b hb
      exact ⟨atomFM a, (hx.2 a).mpr ha, (hrel_iff a b).mpr hab⟩
    · intro x₁ x₂ hx₁ hx₂ hr₁ hr₂
      obtain ⟨a₁, rfl⟩ := hx.1 x₁ hx₁
      obtain ⟨a₂, rfl⟩ := hx.1 x₂ hx₂
      have heq := hzip_uniqR l₁ l₂ h1 h2 hlen a₁ a₂ b ((hrel_iff a₁ b).mp hr₁) ((hrel_iff a₂ b).mp hr₂)
      rw [heq]

private def X_stage : TowerStage AtomBase 2 :=
  fun s => ∃ l : List Nat, l.Nodup ∧ 2 ≤ l.length ∧ ∀ n : Nat, s n ↔ n ∈ l

private theorem X_stage_act (π : NatPerm) : towerAct AtomBase 2 π X_stage = X_stage := by
  funext s
  apply propext
  change (∃ l : List Nat, l.Nodup ∧ 2 ≤ l.length ∧ ∀ n, s (π.toFun n) ↔ n ∈ l) ↔
    (∃ l : List Nat, l.Nodup ∧ 2 ≤ l.length ∧ ∀ n, s n ↔ n ∈ l)
  constructor
  · rintro ⟨l, hnod, hlen, hl⟩
    refine ⟨l.map π.toFun, ?_, by rw [List.length_map]; exact hlen, fun n => ?_⟩
    · clear hl hlen
      induction l with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hnod
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hxs⟩
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          have heq : y = a := by
            have := congrArg π.invFun hfy
            rw [π.left_inv, π.left_inv] at this; exact this
          exact ha (heq ▸ hy)
    · have h1 : s n ↔ π.invFun n ∈ l := by have h0 := hl (π.invFun n); exact (congrArg s (π.right_inv n) ▸ h0)
      rw [h1]
      constructor
      · intro h; exact List.mem_map.mpr ⟨π.invFun n, h, π.right_inv n⟩
      · intro h
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h
        have heq : y = π.invFun n := by
          have := congrArg π.invFun hfy
          rw [π.left_inv] at this; exact this
        exact heq ▸ hy
  · rintro ⟨l, hnod, hlen, hl⟩
    refine ⟨l.map π.invFun, ?_, by rw [List.length_map]; exact hlen, fun n => ?_⟩
    · clear hl hlen
      induction l with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hnod
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hxs⟩
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          have heq : y = a := by
            have := congrArg π.toFun hfy
            rw [π.right_inv, π.right_inv] at this; exact this
          exact ha (heq ▸ hy)
    · rw [hl (π.toFun n)]
      constructor
      · intro h; exact List.mem_map.mpr ⟨π.toFun n, h, π.left_inv n⟩
      · intro h
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h
        have heq : y = π.toFun n := by
          have := congrArg π.toFun hfy
          rw [π.right_inv] at this; exact this
        exact heq ▸ hy

private theorem X_stage_hs : towerHS AtomBase 2 X_stage := by
  refine ⟨?_, hasFinSupp_empty X_stage_act⟩
  rintro s ⟨l, _, _, hl⟩
  refine ⟨fun _ _ => trivial, l, fun π hπ => ?_⟩
  funext n
  apply propext
  change s (π.invFun n) ↔ s n
  rw [hl (π.invFun n), hl n]
  constructor
  · intro h
    have hfix : π.toFun (π.invFun n) = π.invFun n := hπ _ h
    have heq : n = π.invFun n := (π.right_inv n).symm.trans hfix
    rw [heq]; exact h
  · intro h
    have hfix : π.invFun n = n := fixesList_symm hπ n h
    rw [hfix]; exact h

private def X_FM : FMModel.Carrier :=
  ⟨towerIn VωUniv 0 (towerIn AtomBase 2 X_stage), X_stage_hs⟩

private theorem mem_X_FM_iff (x : FMModel.Carrier) :
    FMModel.mem x X_FM ↔ IsFinAtomSet2 x := by
  constructor
  · intro hx
    obtain ⟨x₀, hx₀_eq, hx₀_mem⟩ := limMem_in_down VωUniv 0 x.1 (towerIn AtomBase 2 X_stage) hx
    obtain ⟨x₂, hx₂_eq, s, rfl, l, hnod, hlen, hl⟩ := limMem_in_down AtomBase 2 x₀ X_stage hx₀_mem
    have hxeq : x.1 = towerIn VωUniv 0 (towerIn AtomBase 1 s) := by
      rw [hx₀_eq, hx₂_eq, towerIn_emb]
    refine ⟨?_, l, hnod, hlen, ?_⟩
    · intro z hz
      change limMem VωUniv z.1 x.1 at hz
      rw [hxeq] at hz
      obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z.1 (towerIn AtomBase 1 s) hz
      obtain ⟨z₁, hz₁_eq, m, rfl, _⟩ := limMem_in_down AtomBase 1 z₀ s hz₀_mem
      refine ⟨m, Subtype.ext ?_⟩
      rw [hz₀_eq, hz₁_eq, towerIn_emb]
      rfl
    · intro n
      change limMem VωUniv (towerIn VωUniv 0 (atomVω n)) x.1 ↔ n ∈ l
      rw [hxeq]
      refine (limMem_in0 VωUniv (atomVω n) (towerIn AtomBase 1 s)).trans ?_
      exact (limMem_in_succ AtomBase 0 n s).trans (hl n)
  · rintro ⟨hsub, l, hnod, hlen, hl⟩
    let s : TowerStage AtomBase 1 := fun n => n ∈ l
    have hxeq : x.1 = towerIn VωUniv 0 (towerIn AtomBase 1 s) := by
      apply Vω2Univ.ext
      intro z
      constructor
      · intro hzx
        have hzs : Vω2Univ.hs z := ((Vω2Univ.hs_iff x.1).mp x.2).1 z hzx
        obtain ⟨n, hn_eq⟩ := hsub ⟨z, hzs⟩ hzx
        have hzeq : z = towerIn VωUniv 0 (atomVω n) := congrArg Subtype.val hn_eq
        have hn : n ∈ l := (hl n).mp (by rw [← hn_eq]; exact hzx)
        change limMem VωUniv z (towerIn VωUniv 0 (towerIn AtomBase 1 s))
        rw [hzeq]
        apply (limMem_in0 VωUniv (atomVω n) (towerIn AtomBase 1 s)).mpr
        exact (limMem_in_succ AtomBase 0 n s).mpr hn
      · intro hzs
        obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z (towerIn AtomBase 1 s) hzs
        obtain ⟨z₁, hz₁_eq, m, rfl, hm⟩ := limMem_in_down AtomBase 1 z₀ s hz₀_mem
        have hzeq : z = towerIn VωUniv 0 (atomVω m) := by
          rw [hz₀_eq, hz₁_eq, towerIn_emb]
          rfl
        rw [hzeq]
        exact (hl m).mpr hm
    change limMem VωUniv x.1 (towerIn VωUniv 0 (towerIn AtomBase 2 X_stage))
    rw [hxeq]
    apply (limMem_in0 VωUniv (towerIn AtomBase 1 s) (towerIn AtomBase 2 X_stage)).mpr
    exact (limMem_in_succ AtomBase 1 s X_stage).mpr ⟨l, hnod, hlen, fun _ => Iff.rfl⟩

private theorem defines_X_FM : DefinesSet FMModel (fInX 0) X_FM :=
  ⟨onlyVarZeroFree_fInX0, fun x => (mem_X_FM_iff x).trans (@sat_fInX_fm (fun _ => x) 0).symm⟩

private def Bn_stage (k : Nat) : TowerStage AtomBase 2 :=
  fun s => ∃ l : List Nat, l.Nodup ∧ l.length = k + 2 ∧ ∀ n : Nat, s n ↔ n ∈ l

private theorem Bn_stage_act (k : Nat) (π : NatPerm) :
    towerAct AtomBase 2 π (Bn_stage k) = Bn_stage k := by
  funext s
  apply propext
  change (∃ l : List Nat, l.Nodup ∧ l.length = k + 2 ∧ ∀ n, s (π.toFun n) ↔ n ∈ l) ↔
    (∃ l : List Nat, l.Nodup ∧ l.length = k + 2 ∧ ∀ n, s n ↔ n ∈ l)
  constructor
  · rintro ⟨l, hnod, hlen, hl⟩
    refine ⟨l.map π.toFun, ?_, by rw [List.length_map]; exact hlen, fun n => ?_⟩
    · clear hl hlen
      induction l with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hnod
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hxs⟩
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          have heq : y = a := by
            have := congrArg π.invFun hfy
            rw [π.left_inv, π.left_inv] at this; exact this
          exact ha (heq ▸ hy)
    · have h1 : s n ↔ π.invFun n ∈ l := by have h0 := hl (π.invFun n); exact (congrArg s (π.right_inv n) ▸ h0)
      rw [h1]
      constructor
      · intro h; exact List.mem_map.mpr ⟨π.invFun n, h, π.right_inv n⟩
      · intro h
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h
        have heq : y = π.invFun n := by
          have := congrArg π.invFun hfy
          rw [π.left_inv] at this; exact this
        exact heq ▸ hy
  · rintro ⟨l, hnod, hlen, hl⟩
    refine ⟨l.map π.invFun, ?_, by rw [List.length_map]; exact hlen, fun n => ?_⟩
    · clear hl hlen
      induction l with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hnod
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ih hxs⟩
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          have heq : y = a := by
            have := congrArg π.toFun hfy
            rw [π.right_inv, π.right_inv] at this; exact this
          exact ha (heq ▸ hy)
    · rw [hl (π.toFun n)]
      constructor
      · intro h; exact List.mem_map.mpr ⟨π.toFun n, h, π.left_inv n⟩
      · intro h
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp h
        have heq : y = π.toFun n := by
          have := congrArg π.toFun hfy
          rw [π.right_inv] at this; exact this
        exact heq ▸ hy

private theorem Bn_stage_hs (k : Nat) : towerHS AtomBase 2 (Bn_stage k) := by
  refine ⟨?_, hasFinSupp_empty (Bn_stage_act k)⟩
  rintro s ⟨l, _, _, hl⟩
  refine ⟨fun _ _ => trivial, l, fun π hπ => ?_⟩
  funext n
  apply propext
  change s (π.invFun n) ↔ s n
  rw [hl (π.invFun n), hl n]
  constructor
  · intro h
    have hfix : π.toFun (π.invFun n) = π.invFun n := hπ _ h
    have heq : n = π.invFun n := (π.right_inv n).symm.trans hfix
    rw [heq]; exact h
  · intro h
    have hfix : π.invFun n = n := fixesList_symm hπ n h
    rw [hfix]; exact h

private def Bn_FM (k : Nat) : FMModel.Carrier :=
  ⟨towerIn VωUniv 0 (towerIn AtomBase 2 (Bn_stage k)), Bn_stage_hs k⟩

private theorem Bn_FM_act (k : Nat) (π : NatPerm) : fmAct π (Bn_FM k) = Bn_FM k := by
  apply Subtype.ext
  change towerIn VωUniv 0 (towerIn AtomBase 2 (towerAct AtomBase 2 π (Bn_stage k))) =
    towerIn VωUniv 0 (towerIn AtomBase 2 (Bn_stage k))
  rw [Bn_stage_act]

private theorem mem_Bn_FM_iff (k : Nat) (x : FMModel.Carrier) :
    FMModel.mem x (Bn_FM k) ↔
      (∀ z, FMModel.mem z x → ∃ n, z = atomFM n) ∧
      ∃ l : List Nat, l.Nodup ∧ l.length = k + 2 ∧ ∀ n : Nat, FMModel.mem (atomFM n) x ↔ n ∈ l := by
  constructor
  · intro hx
    obtain ⟨x₀, hx₀_eq, hx₀_mem⟩ := limMem_in_down VωUniv 0 x.1 (towerIn AtomBase 2 (Bn_stage k)) hx
    obtain ⟨x₂, hx₂_eq, s, rfl, l, hnod, hlen, hl⟩ := limMem_in_down AtomBase 2 x₀ (Bn_stage k) hx₀_mem
    have hxeq : x.1 = towerIn VωUniv 0 (towerIn AtomBase 1 s) := by
      rw [hx₀_eq, hx₂_eq, towerIn_emb]
    refine ⟨?_, l, hnod, hlen, ?_⟩
    · intro z hz
      change limMem VωUniv z.1 x.1 at hz
      rw [hxeq] at hz
      obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z.1 (towerIn AtomBase 1 s) hz
      obtain ⟨z₁, hz₁_eq, m, rfl, _⟩ := limMem_in_down AtomBase 1 z₀ s hz₀_mem
      refine ⟨m, Subtype.ext ?_⟩
      rw [hz₀_eq, hz₁_eq, towerIn_emb]
      rfl
    · intro n
      change limMem VωUniv (towerIn VωUniv 0 (atomVω n)) x.1 ↔ n ∈ l
      rw [hxeq]
      refine (limMem_in0 VωUniv (atomVω n) (towerIn AtomBase 1 s)).trans ?_
      exact (limMem_in_succ AtomBase 0 n s).trans (hl n)
  · rintro ⟨hsub, l, hnod, hlen, hl⟩
    let s : TowerStage AtomBase 1 := fun n => n ∈ l
    have hxeq : x.1 = towerIn VωUniv 0 (towerIn AtomBase 1 s) := by
      apply Vω2Univ.ext
      intro z
      constructor
      · intro hzx
        have hzs : Vω2Univ.hs z := ((Vω2Univ.hs_iff x.1).mp x.2).1 z hzx
        obtain ⟨n, hn_eq⟩ := hsub ⟨z, hzs⟩ hzx
        have hzeq : z = towerIn VωUniv 0 (atomVω n) := congrArg Subtype.val hn_eq
        have hn : n ∈ l := (hl n).mp (by rw [← hn_eq]; exact hzx)
        change limMem VωUniv z (towerIn VωUniv 0 (towerIn AtomBase 1 s))
        rw [hzeq]
        apply (limMem_in0 VωUniv (atomVω n) (towerIn AtomBase 1 s)).mpr
        exact (limMem_in_succ AtomBase 0 n s).mpr hn
      · intro hzs
        obtain ⟨z₀, hz₀_eq, hz₀_mem⟩ := limMem_in_down VωUniv 0 z (towerIn AtomBase 1 s) hzs
        obtain ⟨z₁, hz₁_eq, m, rfl, hm⟩ := limMem_in_down AtomBase 1 z₀ s hz₀_mem
        have hzeq : z = towerIn VωUniv 0 (atomVω m) := by
          rw [hz₀_eq, hz₁_eq, towerIn_emb]
          rfl
        rw [hzeq]
        exact (hl m).mpr hm
    change limMem VωUniv x.1 (towerIn VωUniv 0 (towerIn AtomBase 2 (Bn_stage k)))
    rw [hxeq]
    apply (limMem_in0 VωUniv (towerIn AtomBase 1 s) (towerIn AtomBase 2 (Bn_stage k))).mpr
    exact (limMem_in_succ AtomBase 1 s (Bn_stage k)).mpr ⟨l, hnod, hlen, fun _ => Iff.rfl⟩

private def B_stage : TowerStage AtomBase 3 :=
  fun b => ∃ k : Nat, b = Bn_stage k

private theorem B_stage_act (π : NatPerm) : towerAct AtomBase 3 π B_stage = B_stage := by
  funext b
  apply propext
  change (∃ k, towerAct AtomBase 2 π.symm b = Bn_stage k) ↔ (∃ k, b = Bn_stage k)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg (towerAct AtomBase 2 π) hk
    rw [towerAct_symm_cancel, Bn_stage_act] at this
    exact this
  · rintro ⟨k, rfl⟩
    exact ⟨k, Bn_stage_act k π.symm⟩

private theorem B_stage_hs : towerHS AtomBase 3 B_stage :=
  ⟨fun _ ⟨k, hk⟩ => hk ▸ Bn_stage_hs k, hasFinSupp_empty B_stage_act⟩

private def B_FM : FMModel.Carrier :=
  ⟨towerIn VωUniv 0 (towerIn AtomBase 3 B_stage), B_stage_hs⟩

private theorem mem_B_FM_iff (c : FMModel.Carrier) :
    FMModel.mem c B_FM ↔ ∃ k : Nat, c = Bn_FM k := by
  constructor
  · intro hc
    obtain ⟨c₀, hc₀_eq, hc₀_mem⟩ := limMem_in_down VωUniv 0 c.1 (towerIn AtomBase 3 B_stage) hc
    obtain ⟨c₃, hc₃_eq, b, rfl, k, rfl⟩ := limMem_in_down AtomBase 3 c₀ B_stage hc₀_mem
    refine ⟨k, Subtype.ext ?_⟩
    rw [hc₀_eq, hc₃_eq, towerIn_emb]
    rfl
  · rintro ⟨k, rfl⟩
    apply (limMem_in0 VωUniv (towerIn AtomBase 2 (Bn_stage k)) (towerIn AtomBase 3 B_stage)).mpr
    exact (limMem_in_succ AtomBase 2 (Bn_stage k) B_stage).mpr ⟨k, rfl⟩

private theorem exists_witness_in_Bn (k : Nat) : ∃ x : FMModel.Carrier, FMModel.mem x (Bn_FM k) := by
  let l := List.range (k + 2)
  obtain ⟨x, hx⟩ := fm_exists_finSet (l.map atomFM)
  refine ⟨x, (mem_Bn_FM_iff k x).mpr ⟨?_, l, List.nodup_range, List.length_range, ?_⟩⟩
  · intro z hz
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ((hx z).mp hz)
    exact ⟨m, rfl⟩
  · intro n
    rw [hx (atomFM n)]
    constructor
    · intro h
      obtain ⟨m, hm, hmn⟩ := List.mem_map.mp h
      rw [← atomFM_inj hmn]; exact hm
    · intro hn
      exact List.mem_map.mpr ⟨n, hn, rfl⟩

private theorem Bn_FM_inj {k₁ k₂ : Nat} (h : Bn_FM k₁ = Bn_FM k₂) : k₁ = k₂ := by
  obtain ⟨x, hx⟩ := exists_witness_in_Bn k₁
  have hx1 := (mem_Bn_FM_iff k₁ x).mp hx
  have hx2 := (mem_Bn_FM_iff k₂ x).mp (h ▸ hx)
  obtain ⟨_, l₁, hn₁, hl₁, heq₁⟩ := hx1
  obtain ⟨_, l₂, hn₂, hl₂, heq₂⟩ := hx2
  have hlen := list_nodup_card_eq hn₁ hn₂ (fun n => (heq₁ n).symm.trans (heq₂ n))
  omega

private theorem partition_B_X : IsPartition FMModel B_FM X_FM := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨k, rfl⟩ := (mem_B_FM_iff b).mp hb
    refine ⟨exists_witness_in_Bn k, fun x hx => ?_⟩
    obtain ⟨hsub, l, hnod, hlen, hl⟩ := (mem_Bn_FM_iff k x).mp hx
    exact (mem_X_FM_iff x).mpr ⟨hsub, l, hnod, by omega, hl⟩
  · intro b₁ b₂ x hb₁ hb₂ hx₁ hx₂
    obtain ⟨k₁, rfl⟩ := (mem_B_FM_iff b₁).mp hb₁
    obtain ⟨k₂, rfl⟩ := (mem_B_FM_iff b₂).mp hb₂
    obtain ⟨_, l₁, hn₁, hl₁, heq₁⟩ := (mem_Bn_FM_iff k₁ x).mp hx₁
    obtain ⟨_, l₂, hn₂, hl₂, heq₂⟩ := (mem_Bn_FM_iff k₂ x).mp hx₂
    have hlen := list_nodup_card_eq hn₁ hn₂ (fun n => (heq₁ n).symm.trans (heq₂ n))
    have hk : k₁ = k₂ := by omega
    rw [hk]
  · intro x hx
    obtain ⟨hsub, l, hnod, hlen, hl⟩ := (mem_X_FM_iff x).mp hx
    refine ⟨Bn_FM (l.length - 2), (mem_B_FM_iff _).mpr ⟨l.length - 2, rfl⟩, ?_⟩
    exact (mem_Bn_FM_iff _ x).mpr ⟨hsub, l, hnod, by omega, hl⟩

private theorem defines_B_FM : DefinesSet FMModel fInB B_FM := by
  refine ⟨onlyVarZeroFree_fInB, fun c => ?_⟩
  rw [mem_B_FM_iff]
  simp only [fInB, Satisfies, sat_fAll, sat_fIff]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨s, hs⟩ := exists_witness_in_Bn k
    obtain ⟨hs_sub, ls, hls_nod, hls_len, hls⟩ := (mem_Bn_FM_iff k s).mp hs
    refine ⟨s, (sat_fInX_fm 1).mpr ⟨hs_sub, ls, hls_nod, by omega, hls⟩, fun t => ?_⟩
    simp only [envUpdate, show (0 : Nat) ≠ 2 by omega, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]
    rw [mem_Bn_FM_iff k t, sat_fInX_fm 2]
    simp only [envUpdate, ↓reduceIte]
    constructor
    · rintro ⟨ht_sub, lt, hlt_nod, hlt_len, hlt⟩
      refine ⟨⟨ht_sub, lt, hlt_nod, by omega, hlt⟩, ?_⟩
      obtain ⟨f, hf⟩ := zip_bijection_in_fm hls_nod hlt_nod (by omega) s t ⟨hs_sub, hls⟩ ⟨ht_sub, hlt⟩
      refine ⟨f, ?_⟩
      refine (satisfies_env_agree (fBij 3 1 2) _ _ ?_).mp hf
      intro v hv
      have hltb := isFree_lt_bound (fBij 3 1 2) v hv
      have hv123 : v = 1 ∨ v = 2 ∨ v = 3 := by
        have hbool := (isFree_iff_bool v (fBij 3 1 2)).mp hv
        have hcheck : ∀ w : Fin (formulaBound (fBij 3 1 2)),
            isFreeBool w.1 (fBij 3 1 2) = true → w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by decide
        exact hcheck ⟨v, hltb⟩ hbool
      rcases hv123 with rfl | rfl | rfl <;> rfl
    · rintro ⟨⟨ht_sub, lt, hlt_nod, _, hlt⟩, f, hf⟩
      have hbij := (sat_fBij).mp hf
      simp only [envUpdate, ↓reduceIte] at hbij
      have hmap : ∀ a, a ∈ ls → ∃ b, b ∈ lt ∧ ∃ p, FMModel.mem p f ∧
          IsOrderedPair FMModel (atomFM a) (atomFM b) p := by
        intro a ha
        obtain ⟨y, hy, hrel⟩ := (hbij.1 (atomFM a) ((hls a).mpr ha)).1
        obtain ⟨b, rfl⟩ := ht_sub y hy
        exact ⟨b, (hlt b).mp hy, hrel⟩
      let g : Nat → Nat := fun a =>
        if ha : a ∈ ls then (hmap a ha).choose else 0
      have hg_mem : ∀ a, a ∈ ls → g a ∈ lt := by
        intro a ha; simp only [g, ha, ↓reduceDIte]; exact (hmap a ha).choose_spec.1
      have hg_rel : ∀ a (ha : a ∈ ls), ∃ p, FMModel.mem p f ∧
          IsOrderedPair FMModel (atomFM a) (atomFM (g a)) p := by
        intro a ha; simp only [g, ha, ↓reduceDIte]; exact (hmap a ha).choose_spec.2
      have hg_inj : ∀ a₁ a₂, a₁ ∈ ls → a₂ ∈ ls → g a₁ = g a₂ → a₁ = a₂ := by
        intro a₁ a₂ ha₁ ha₂ hge
        have hr₁ := hg_rel a₁ ha₁
        have hr₂ := hg_rel a₂ ha₂
        rw [hge] at hr₁
        have huniq := (hbij.2 (atomFM (g a₂)) ((hlt _).mpr (hg_mem a₂ ha₂))).2
        have hEq := huniq (atomFM a₁) (atomFM a₂) ((hls a₁).mpr ha₁) ((hls a₂).mpr ha₂) hr₁ hr₂
        exact atomFM_inj hEq
      have hg_surj : ∀ b, b ∈ lt → ∃ a, a ∈ ls ∧ g a = b := by
        intro b hb
        obtain ⟨x, hx, hrel⟩ := (hbij.2 (atomFM b) ((hlt b).mpr hb)).1
        obtain ⟨a, rfl⟩ := hs_sub x hx
        have ha : a ∈ ls := (hls a).mp hx
        refine ⟨a, ha, ?_⟩
        have huniq := (hbij.1 (atomFM a) hx).2
        have hEq := huniq (atomFM (g a)) (atomFM b)
          ((hlt _).mpr (hg_mem a ha)) ((hlt b).mpr hb) (hg_rel a ha) hrel
        exact atomFM_inj hEq
      have hlen_eq := list_bij_same_length hls_nod hlt_nod g hg_mem hg_inj hg_surj
      exact ⟨ht_sub, lt, hlt_nod, by omega, hlt⟩
  · rintro ⟨s, hs_inX, hall⟩
    have hsX : IsFinAtomSet2 s := (sat_fInX_fm 1).mp hs_inX
    obtain ⟨hs_sub, ls, hls_nod, hls_len, hls⟩ := hsX
    refine ⟨ls.length - 2, fm_ext c (Bn_FM (ls.length - 2)) fun t => ?_⟩
    have ht := hall t
    simp only [envUpdate, show (0 : Nat) ≠ 2 by omega, show (0 : Nat) ≠ 1 by omega, ↓reduceIte] at ht
    rw [ht, mem_Bn_FM_iff (ls.length - 2) t, sat_fInX_fm 2]
    simp only [envUpdate, ↓reduceIte]
    constructor
    · rintro ⟨⟨ht_sub, lt, hlt_nod, _, hlt⟩, f, hf⟩
      have hbij := (sat_fBij).mp hf
      simp only [envUpdate, ↓reduceIte] at hbij
      have hmap : ∀ a, a ∈ ls → ∃ b, b ∈ lt ∧ ∃ p, FMModel.mem p f ∧
          IsOrderedPair FMModel (atomFM a) (atomFM b) p := by
        intro a ha
        obtain ⟨y, hy, hrel⟩ := (hbij.1 (atomFM a) ((hls a).mpr ha)).1
        obtain ⟨b, rfl⟩ := ht_sub y hy
        exact ⟨b, (hlt b).mp hy, hrel⟩
      let g : Nat → Nat := fun a =>
        if ha : a ∈ ls then (hmap a ha).choose else 0
      have hg_mem : ∀ a, a ∈ ls → g a ∈ lt := by
        intro a ha; simp only [g, ha, ↓reduceDIte]; exact (hmap a ha).choose_spec.1
      have hg_rel : ∀ a (ha : a ∈ ls), ∃ p, FMModel.mem p f ∧
          IsOrderedPair FMModel (atomFM a) (atomFM (g a)) p := by
        intro a ha; simp only [g, ha, ↓reduceDIte]; exact (hmap a ha).choose_spec.2
      have hg_inj : ∀ a₁ a₂, a₁ ∈ ls → a₂ ∈ ls → g a₁ = g a₂ → a₁ = a₂ := by
        intro a₁ a₂ ha₁ ha₂ hge
        have hr₁ := hg_rel a₁ ha₁
        have hr₂ := hg_rel a₂ ha₂
        rw [hge] at hr₁
        have huniq := (hbij.2 (atomFM (g a₂)) ((hlt _).mpr (hg_mem a₂ ha₂))).2
        have hEq := huniq (atomFM a₁) (atomFM a₂) ((hls a₁).mpr ha₁) ((hls a₂).mpr ha₂) hr₁ hr₂
        exact atomFM_inj hEq
      have hg_surj : ∀ b, b ∈ lt → ∃ a, a ∈ ls ∧ g a = b := by
        intro b hb
        obtain ⟨x, hx, hrel⟩ := (hbij.2 (atomFM b) ((hlt b).mpr hb)).1
        obtain ⟨a, rfl⟩ := hs_sub x hx
        have ha : a ∈ ls := (hls a).mp hx
        refine ⟨a, ha, ?_⟩
        have huniq := (hbij.1 (atomFM a) hx).2
        have hEq := huniq (atomFM (g a)) (atomFM b)
          ((hlt _).mpr (hg_mem a ha)) ((hlt b).mpr hb) (hg_rel a ha) hrel
        exact atomFM_inj hEq
      have hlen_eq := list_bij_same_length hls_nod hlt_nod g hg_mem hg_inj hg_surj
      exact ⟨ht_sub, lt, hlt_nod, by omega, hlt⟩
    · rintro ⟨ht_sub, lt, hlt_nod, hlt_len, hlt⟩
      refine ⟨⟨ht_sub, lt, hlt_nod, by omega, hlt⟩, ?_⟩
      obtain ⟨f, hf⟩ := zip_bijection_in_fm hls_nod hlt_nod (by omega) s t ⟨hs_sub, hls⟩ ⟨ht_sub, hlt⟩
      refine ⟨f, ?_⟩
      refine (satisfies_env_agree (fBij 3 1 2) _ _ ?_).mp hf
      intro v hv
      have hltb := isFree_lt_bound (fBij 3 1 2) v hv
      have hv123 : v = 1 ∨ v = 2 ∨ v = 3 := by
        have hbool := (isFree_iff_bool v (fBij 3 1 2)).mp hv
        have hcheck : ∀ w : Fin (formulaBound (fBij 3 1 2)),
            isFreeBool w.1 (fBij 3 1 2) = true → w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 := by decide
        exact hcheck ⟨v, hltb⟩ hbool
      rcases hv123 with rfl | rfl | rfl <;> rfl

/-! ### Pigeonhole on Bitvectors and Non-Existence of an Injection `B_FM → X_FM` -/

private theorem no_inj_nat_to_boolvec :
    ∀ L : Nat, ∀ g : Nat → List Bool,
      (∀ n, (g n).length = L) →
      ∃ n₁ n₂ : Nat, n₁ ≠ n₂ ∧ g n₁ = g n₂
  | 0, g, hlen => by
      refine ⟨0, 1, by omega, ?_⟩
      have h0 : g 0 = [] := List.eq_nil_of_length_eq_zero (hlen 0)
      have h1 : g 1 = [] := List.eq_nil_of_length_eq_zero (hlen 1)
      rw [h0, h1]
  | L + 1, g, hlen => by
      have hne_nil : ∀ n, g n ≠ [] := fun n h => by
        have := hlen n
        rw [h] at this
        simp at this
      have hhead_inf : (∀ N : Nat, ∃ n ≥ N, (g n).head (hne_nil n) = true) ∨
          (∀ N : Nat, ∃ n ≥ N, (g n).head (hne_nil n) = false) := by
        apply Classical.byContradiction
        intro h
        have h1 : ¬ ∀ N, ∃ n ≥ N, (g n).head (hne_nil n) = true := fun hx => h (Or.inl hx)
        have h2 : ¬ ∀ N, ∃ n ≥ N, (g n).head (hne_nil n) = false := fun hx => h (Or.inr hx)
        have ⟨N₁, hN₁⟩ : ∃ N, ∀ n ≥ N, (g n).head (hne_nil n) ≠ true := by
          apply Classical.byContradiction
          intro hc
          apply h1
          intro N
          apply Classical.byContradiction
          intro hN
          apply hc
          exact ⟨N, fun n hn ht => hN ⟨n, hn, ht⟩⟩
        have ⟨N₂, hN₂⟩ : ∃ N, ∀ n ≥ N, (g n).head (hne_nil n) ≠ false := by
          apply Classical.byContradiction
          intro hc
          apply h2
          intro N
          apply Classical.byContradiction
          intro hN
          apply hc
          exact ⟨N, fun n hn hf => hN ⟨n, hn, hf⟩⟩
        let M := max N₁ N₂
        cases hb : (g M).head (hne_nil M)
        · exact hN₂ M (Nat.le_max_right N₁ N₂) hb
        · exact hN₁ M (Nat.le_max_left N₁ N₂) hb
      have extract : ∀ b : Bool, (∀ N : Nat, ∃ n ≥ N, (g n).head (hne_nil n) = b) →
          ∃ n₁ n₂ : Nat, n₁ ≠ n₂ ∧ g n₁ = g n₂ := by
        intro b hinf
        let seq : Nat → Nat := Nat.rec (hinf 0).choose (fun _ prev => (hinf (prev + 1)).choose)
        have hseq_gt : ∀ k, seq k < seq (k + 1) := fun k => by
          have := (hinf (seq k + 1)).choose_spec.1
          change seq k < (hinf (seq k + 1)).choose
          omega
        have hseq_inj : ∀ k₁ k₂, seq k₁ = seq k₂ → k₁ = k₂ := by
          have hmono : ∀ a b, a < b → seq a < seq b := by
            intro a b hab
            induction b with
            | zero => omega
            | succ m ih =>
                by_cases ham : a = m
                · subst ham; exact hseq_gt a
                · exact Nat.lt_trans (ih (by omega)) (hseq_gt m)
          intro k₁ k₂ heq
          apply Classical.byContradiction
          intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.ne_of_lt (hmono k₁ k₂ hlt) heq
          · exact Nat.ne_of_gt (hmono k₂ k₁ hgt) heq
        have hseq_head : ∀ k, (g (seq k)).head (hne_nil (seq k)) = b := by
          intro k
          cases k with
          | zero => exact (hinf 0).choose_spec.2
          | succ m => exact (hinf (seq m + 1)).choose_spec.2
        let g' : Nat → List Bool := fun k => (g (seq k)).tail
        have hg'_len : ∀ k, (g' k).length = L := by
          intro k
          simp only [g', List.length_tail, hlen (seq k)]
          omega
        obtain ⟨k₁, k₂, hkne, htail⟩ := no_inj_nat_to_boolvec L g' hg'_len
        refine ⟨seq k₁, seq k₂, fun h => hkne (hseq_inj k₁ k₂ h), ?_⟩
        cases hg1 : g (seq k₁) with
        | nil => exact False.elim (hne_nil (seq k₁) hg1)
        | cons b1 t1 =>
            cases hg2 : g (seq k₂) with
            | nil => exact False.elim (hne_nil (seq k₂) hg2)
            | cons b2 t2 =>
                have hb1 : b1 = b := by
                  have := hseq_head k₁
                  simp [hg1] at this; exact this
                have hb2 : b2 = b := by
                  have := hseq_head k₂
                  simp [hg2] at this; exact this
                have ht : t1 = t2 := by
                  simp only [g', hg1, hg2, List.tail_cons] at htail
                  exact htail
                rw [hb1, hb2, ht]
      rcases hhead_inf with hT | hF
      · exact extract true hT
      · exact extract false hF

private theorem fm_not_dpp : ¬ SatisfiesDPP FMModel := by
  classical
  intro hDPP
  obtain ⟨f, hFunc, hInj⟩ := hDPP (fInX 0) fInB X_FM B_FM defines_X_FM defines_B_FM partition_B_X
  obtain ⟨E, hE⟩ := fm_hasFinSupp f
  have hval : ∀ k : Nat, ∃ y p : FMModel.Carrier,
      FMModel.mem y X_FM ∧ FMModel.mem p f ∧ IsOrderedPair FMModel (Bn_FM k) y p :=
    fun k => (hFunc.2 (Bn_FM k) ((mem_B_FM_iff _).mpr ⟨k, rfl⟩)).1
  let s : Nat → FMModel.Carrier := fun k => (hval k).choose
  have hs_spec : ∀ k : Nat, FMModel.mem (s k) X_FM ∧
      ∃ p : FMModel.Carrier, FMModel.mem p f ∧ IsOrderedPair FMModel (Bn_FM k) (s k) p := by
    intro k
    obtain ⟨p, hX, hpf, hp⟩ := (hval k).choose_spec
    exact ⟨hX, p, hpf, hp⟩
  have hs_fixed : ∀ k : Nat, ∀ π : NatPerm, FixesList E π → fmAct π (s k) = s k := by
    intro k π hπ
    obtain ⟨_, p, hpf, hp⟩ := hs_spec k
    have hp_act : FMModel.mem (fmAct π p) f := by
      rw [← hE π hπ]
      exact (fmAut π).map_mem p f |>.mpr hpf
    have hpair_act : IsOrderedPair FMModel (Bn_FM k) (fmAct π (s k)) (fmAct π p) := by
      have := orderedPair_act π hp
      rw [Bn_FM_act] at this
      exact this
    exact (hFunc.2 (Bn_FM k) ((mem_B_FM_iff _).mpr ⟨k, rfl⟩)).2
      (fmAct π (s k)) (s k) (fmAct π p) p hp_act hpf hpair_act hp
  have hs_sub_E : ∀ k m : Nat, FMModel.mem (atomFM m) (s k) → m ∈ E := by
    intro k m hm
    apply Classical.byContradiction
    intro hmE
    obtain ⟨_, l, _, _, hl⟩ := (mem_X_FM_iff (s k)).mp (hs_spec k).1
    let fresh := freshNat (E ++ l)
    have hfE : fresh ∉ E := fun h => freshNat_not_mem (E ++ l) (List.mem_append_left l h)
    have hfl : fresh ∉ l := fun h => freshNat_not_mem (E ++ l) (List.mem_append_right E h)
    let π := NatPerm.swap m fresh
    have hfix : fmAct π (s k) = s k := hs_fixed k π (fixesList_swap hmE hfE)
    have hmem_fresh : FMModel.mem (atomFM fresh) (s k) := by
      rw [← hfix, ← swap_left m fresh, ← atomFM_act π m]
      exact (fmAut π).map_mem (atomFM m) (s k) |>.mpr hm
    exact hfl ((hl fresh).mp hmem_fresh)
  let sig : Nat → List Bool := fun k => E.map (fun m => decide (FMModel.mem (atomFM m) (s k)))
  have hsig_len : ∀ k, (sig k).length = E.length := fun k => List.length_map ..
  obtain ⟨k₁, k₂, hkne, hsig_eq⟩ := no_inj_nat_to_boolvec E.length sig hsig_len
  have hs_eq : s k₁ = s k₂ := by
    apply fm_ext
    intro z
    have hsub1 := ((mem_X_FM_iff (s k₁)).mp (hs_spec k₁).1).1
    have hsub2 := ((mem_X_FM_iff (s k₂)).mp (hs_spec k₂).1).1
    have hlist_eq : ∀ m, m ∈ E → (FMModel.mem (atomFM m) (s k₁) ↔ FMModel.mem (atomFM m) (s k₂)) := by
      have hgen : ∀ (L : List Nat) (P Q : Nat → Prop),
          L.map (fun m => decide (P m)) = L.map (fun m => decide (Q m)) →
          ∀ m, m ∈ L → (P m ↔ Q m) := by
        intro L P Q hmap
        induction L with
        | nil => intro _ hm; cases hm
        | cons a xs ih =>
            simp only [List.map_cons, List.cons.injEq] at hmap
            intro m hm
            cases hm with
            | head =>
                have := hmap.1
                constructor
                · intro h; exact of_decide_eq_true (this ▸ decide_eq_true h)
                · intro h; exact of_decide_eq_true (this.symm ▸ decide_eq_true h)
            | tail _ hmx => exact ih hmap.2 m hmx
      exact hgen E _ _ hsig_eq
    constructor
    · intro hz1
      obtain ⟨m, rfl⟩ := hsub1 z hz1
      exact (hlist_eq m (hs_sub_E k₁ m hz1)).mp hz1
    · intro hz2
      obtain ⟨m, rfl⟩ := hsub2 z hz2
      exact (hlist_eq m (hs_sub_E k₂ m hz2)).mpr hz2
  obtain ⟨_, p₁, hp₁f, hp₁⟩ := hs_spec k₁
  obtain ⟨_, p₂, hp₂f, hp₂⟩ := hs_spec k₂
  rw [hs_eq] at hp₁
  have hBeq : Bn_FM k₁ = Bn_FM k₂ :=
    hInj (Bn_FM k₁) (Bn_FM k₂) (s k₂) p₁ p₂
      ((mem_B_FM_iff _).mpr ⟨k₁, rfl⟩) ((mem_B_FM_iff _).mpr ⟨k₂, rfl⟩)
      hp₁f hp₂f hp₁ hp₂
  exact hkne (Bn_FM_inj hBeq)

end OMA.S_mo_413658

theorem OMA.solution : type_of% @OMA.S_mo_413658.main := by
  refine ⟨OMA.S_mo_413658.ac_implies_pp,
          OMA.S_mo_413658.pp_implies_dpp,
          OMA.S_mo_413658.aut_fixes_definable,
          OMA.S_mo_413658.FMModel,
          OMA.S_mo_413658.fm_isZermelo,
          OMA.S_mo_413658.fm_not_dpp,
          fun hPP => OMA.S_mo_413658.fm_not_dpp (OMA.S_mo_413658.pp_implies_dpp _ hPP),
          fun hAC => OMA.S_mo_413658.fm_not_dpp
            (OMA.S_mo_413658.pp_implies_dpp _ (OMA.S_mo_413658.ac_implies_pp _ hAC))⟩
