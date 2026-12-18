import OMAStatements.S_mo_289190

open OMA.S_mo_289190

/-!
# Proof for `mo-289190`: Internal Categoricity of `ZFC²` and Universe vs. Multiverse

First-principles proof of `OMA.S_mo_289190.main` using only `Mathlib.Init`:
1. `SOLForm` combinators and Comprehension (`CA`) helper lemmas.
2. Ordinal theory (`IsOrd`) and cumulative hierarchy `V_α` inside any normal Henkin model of `ZF²_base`.
3. Väänänen–Wang Internal Categoricity Theorem (Theorem 3) via maximal transitive partial isomorphisms.
4. Preservation of `FOForm` truth under set isomorphisms, yielding internal elementary equivalence
   and external non-categoricity across separate Henkin models.
5. Concrete Ackermann hereditarily finite Henkin model `HFHenkin`.
-/

/-! ## Section 1: Second-Order Formula Combinators & Comprehension Helpers -/

private def sNot (φ : SOLForm) : SOLForm := .imp φ .bot
private def sOr (φ ψ : SOLForm) : SOLForm := .imp (sNot φ) ψ
private def sAnd (φ ψ : SOLForm) : SOLForm := sNot (.imp φ (sNot ψ))
private def sIff (φ ψ : SOLForm) : SOLForm := sAnd (.imp φ ψ) (.imp ψ φ)
private def sEx0 (φ : SOLForm) : SOLForm := sNot (.all0 (sNot φ))
private def sEx2 (φ : SOLForm) : SOLForm := sNot (.all2 (sNot φ))

private lemma solSat_sNot (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sNot φ) ↔ ¬ SOLSat H ρ0 ρ1 ρ2 φ := Iff.rfl

private lemma solSat_sOr (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sOr φ ψ) ↔ SOLSat H ρ0 ρ1 ρ2 φ ∨ SOLSat H ρ0 ρ1 ρ2 ψ := by
  simp only [sOr, sNot, SOLSat]
  exact ⟨fun h => Classical.byCases Or.inl (fun hn => Or.inr (h hn)),
         fun h hn => h.elim (fun hp => False.elim (hn hp)) id⟩

private lemma solSat_sAnd (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sAnd φ ψ) ↔ SOLSat H ρ0 ρ1 ρ2 φ ∧ SOLSat H ρ0 ρ1 ρ2 ψ := by
  simp only [sAnd, sNot, SOLSat]
  constructor
  · intro h
    refine ⟨Classical.byContradiction (fun hn => h (fun hp _ => hn hp)),
            Classical.byContradiction (fun hn => h (fun _ hq => hn hq))⟩
  · rintro ⟨hp, hq⟩ h
    exact h hp hq

private lemma solSat_sIff (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ ψ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sIff φ ψ) ↔ (SOLSat H ρ0 ρ1 ρ2 φ ↔ SOLSat H ρ0 ρ1 ρ2 ψ) := by
  rw [sIff, solSat_sAnd]
  simp only [SOLSat]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private lemma solSat_sEx0 (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sEx0 φ) ↔ ∃ x : H.Dom, SOLSat H (extendEnv ρ0 x) ρ1 ρ2 φ := by
  simp only [sEx0, sNot, SOLSat]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun x hx => hne ⟨x, hx⟩))
  · rintro ⟨x, hx⟩ hall
    exact hall x hx

private lemma solSat_sEx2 (H : HenkinFrame) (ρ0 : Nat → H.Dom) (ρ1 : Nat → (H.Dom → Prop))
    (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (φ : SOLForm) :
    SOLSat H ρ0 ρ1 ρ2 (sEx2 φ) ↔
      ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ SOLSat H ρ0 ρ1 (extendEnv ρ2 R) φ := by
  simp only [sEx2, sNot, SOLSat]
  constructor
  · intro h
    exact Classical.byContradiction (fun hne => h (fun R hR hsat => hne ⟨R, hR, hsat⟩))
  · rintro ⟨R, hR, hsat⟩ hall
    exact hall R hR hsat

private def env1 {α : Type} (a : α) : Nat → α := fun _ => a
private def env2 {α : Type} (a b : α) : Nat → α := extendEnv (env1 b) a
private def env3 {α : Type} (a b c : α) : Nat → α := extendEnv (env2 b c) a
private def env4 {α : Type} (a b c d : α) : Nat → α := extendEnv (env3 b c d) a

private lemma env1_cls1 {H : HenkinFrame} {A : H.Dom → Prop} (hA : H.Cls1 A) :
    ∀ i, H.Cls1 (env1 A i) := fun _ => hA

private lemma env2_cls1 {H : HenkinFrame} {A B : H.Dom → Prop} (hA : H.Cls1 A) (hB : H.Cls1 B) :
    ∀ i, H.Cls1 (env2 A B i)
  | 0 => hA
  | _ + 1 => hB

private lemma env1_cls2 {H : HenkinFrame} {R : H.Dom → H.Dom → Prop} (hR : H.Cls2 R) :
    ∀ i, H.Cls2 (env1 R i) := fun _ => hR

private lemma env2_cls2 {H : HenkinFrame} {R S : H.Dom → H.Dom → Prop} (hR : H.Cls2 R) (hS : H.Cls2 S) :
    ∀ i, H.Cls2 (env2 R S i)
  | 0 => hR
  | _ + 1 => hS

private lemma env3_cls2 {H : HenkinFrame} {R S T : H.Dom → H.Dom → Prop}
    (hR : H.Cls2 R) (hS : H.Cls2 S) (hT : H.Cls2 T) :
    ∀ i, H.Cls2 (env3 R S T i)
  | 0 => hR
  | 1 => hS
  | _ + 2 => hT

private lemma env4_cls2 {H : HenkinFrame} {R S T U : H.Dom → H.Dom → Prop}
    (hR : H.Cls2 R) (hS : H.Cls2 S) (hT : H.Cls2 T) (hU : H.Cls2 U) :
    ∀ i, H.Cls2 (env4 R S T U i)
  | 0 => hR
  | 1 => hS
  | 2 => hT
  | _ + 3 => hU

private lemma cls1_eq_or2 {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} (hV : H.Cls1 V) {E : H.Dom → H.Dom → Prop} (hE : H.Cls2 E)
    (a b : H.Dom) : H.Cls1 (fun z => z = a ∨ z = b) := by
  have h := hCA.1 (sOr (.eq 0 1) (.eq 0 2)) (env2 a b) (env1 V) (env1 E) (env1_cls1 hV) (env1_cls2 hE)
  have heq : (fun z => SOLSat H (extendEnv (env2 a b) z) (env1 V) (env1 E) (sOr (.eq 0 1) (.eq 0 2))) =
      (fun z => z = a ∨ z = b) := by
    funext z
    exact propext (by simp [solSat_sOr, SOLSat, extendEnv, env2, env1])
  exact heq ▸ h

private lemma cls1_eq_or3 {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} (hV : H.Cls1 V) {E : H.Dom → H.Dom → Prop} (hE : H.Cls2 E)
    (a b c : H.Dom) : H.Cls1 (fun z => z = a ∨ z = b ∨ z = c) := by
  have h := hCA.1 (sOr (.eq 0 1) (sOr (.eq 0 2) (.eq 0 3))) (env3 a b c) (env1 V) (env1 E)
    (env1_cls1 hV) (env1_cls2 hE)
  have heq : (fun z => SOLSat H (extendEnv (env3 a b c) z) (env1 V) (env1 E)
      (sOr (.eq 0 1) (sOr (.eq 0 2) (.eq 0 3)))) = (fun z => z = a ∨ z = b ∨ z = c) := by
    funext z
    exact propext (by simp [solSat_sOr, SOLSat, extendEnv, env3, env2, env1])
  exact heq ▸ h

/-- Formula expressing `IsOrd (ρ1 vIdx) (ρ2 eIdx) (ρ0 aIdx)`. -/
private def isOrdForm (vIdx eIdx aIdx : Nat) : SOLForm :=
  sAnd (.app1 vIdx aIdx)
    (sAnd (.all0 (.imp (.app2 eIdx 0 (aIdx + 1))
            (.all0 (.imp (.app2 eIdx 0 1) (.app2 eIdx 0 (aIdx + 2))))))
          (.all0 (.all0 (.imp (.app2 eIdx 1 (aIdx + 2))
            (.imp (.app2 eIdx 0 (aIdx + 2))
              (sOr (.app2 eIdx 1 0) (sOr (.eq 1 0) (.app2 eIdx 0 1))))))))

private lemma solSat_isOrdForm (H : HenkinFrame) (ρ0 : Nat → H.Dom)
    (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)) (vIdx eIdx aIdx : Nat) :
    SOLSat H ρ0 ρ1 ρ2 (isOrdForm vIdx eIdx aIdx) ↔ IsOrd (ρ1 vIdx) (ρ2 eIdx) (ρ0 aIdx) := by
  simp only [isOrdForm, solSat_sAnd, solSat_sOr, SOLSat, extendEnv, IsOrd]

private lemma cls2_insert {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} (hV : H.Cls1 V) {S : H.Dom → H.Dom → Prop} (hS : H.Cls2 S)
    (a b : H.Dom) : H.Cls2 (fun x y => S x y ∨ (x = a ∧ y = b)) := by
  let φ : SOLForm := sOr (.app2 0 1 0) (sAnd (.eq 1 2) (.eq 0 3))
  have h := hCA.2 φ (env2 a b) (env1 V) (env1 S) (env1_cls1 hV) (env1_cls2 hS)
  have heq : (fun x y => SOLSat H (extendEnv (extendEnv (env2 a b) x) y) (env1 V) (env1 S) φ) =
      (fun x y => S x y ∨ (x = a ∧ y = b)) := by
    funext x y
    exact propext (by simp [φ, solSat_sOr, solSat_sAnd, SOLSat, extendEnv, env2, env1])
  exact heq ▸ h

/-! ## Section 2: Ordinal Theory and Cumulative Hierarchy `V_α` Inside `ZF²_base` -/

private lemma zf2_asym {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {x y : H.Dom} (hxy : E x y) (hyx : E y x) : False := by
  have hVx : V x := (hZF.2.2.1 x y hxy).1
  have hX : H.Cls1 (fun z => z = x ∨ z = y) := cls1_eq_or2 hCA hZF.1 hZF.2.1 x y
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX ⟨x, hVx, Or.inl rfl⟩ with ⟨m, _, rfl | rfl, hmin⟩
  · exact hmin y hyx (Or.inr rfl)
  · exact hmin x hxy (Or.inl rfl)

private lemma zf2_no3cycle {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {x y z : H.Dom} (h1 : E x y) (h2 : E y z) (h3 : E z x) : False := by
  have hVx : V x := (hZF.2.2.1 x y h1).1
  have hX : H.Cls1 (fun u => u = x ∨ u = y ∨ u = z) := cls1_eq_or3 hCA hZF.1 hZF.2.1 x y z
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX ⟨x, hVx, Or.inl rfl⟩ with ⟨m, _, rfl | rfl | rfl, hmin⟩
  · exact hmin z h3 (Or.inr (Or.inr rfl))
  · exact hmin x h1 (Or.inl rfl)
  · exact hmin y h2 (Or.inr (Or.inl rfl))

private lemma isOrd_mem {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {α β : H.Dom} (hα : IsOrd V E α) (hβα : E β α) : IsOrd V E β := by
  refine ⟨(hZF.2.2.1 β α hβα).1, ?_, ?_⟩
  · intro x hxβ y hyx
    have hxα : E x α := hα.2.1 β hβα x hxβ
    have hyα : E y α := hα.2.1 x hxα y hyx
    rcases hα.2.2 y β hyα hβα with h | rfl | h
    · exact h
    · exact False.elim (zf2_asym hCA hZF hxβ hyx)
    · exact False.elim (zf2_no3cycle hCA hZF h hyx hxβ)
  · intro x y hxβ hyβ
    exact hα.2.2 x y (hα.2.1 β hβα x hxβ) (hα.2.1 β hβα y hyβ)

private lemma isOrd_trichotomy {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {α β : H.Dom} (hα : IsOrd V E α) (hβ : IsOrd V E β) :
    E α β ∨ α = β ∨ E β α := by
  apply Classical.byContradiction
  intro hnot
  let φ₁ : SOLForm := sAnd (isOrdForm 0 0 0)
    (sNot (.all0 (.imp (isOrdForm 0 0 0) (sOr (.app2 0 1 0) (sOr (.eq 1 0) (.app2 0 0 1))))))
  have hX1_cls : H.Cls1 (fun a => IsOrd V E a ∧ ¬ ∀ b, IsOrd V E b → E a b ∨ a = b ∨ E b a) := by
    have h := hCA.1 φ₁ (env1 α) (env1 V) (env1 E) (env1_cls1 hZF.1) (env1_cls2 hZF.2.1)
    have heq : (fun a => SOLSat H (extendEnv (env1 α) a) (env1 V) (env1 E) φ₁) =
        (fun a => IsOrd V E a ∧ ¬ ∀ b, IsOrd V E b → E a b ∨ a = b ∨ E b a) := by
      funext a
      exact propext (by simp [φ₁, solSat_sAnd, solSat_sNot, solSat_sOr, solSat_isOrdForm, SOLSat, extendEnv, env1])
    exact heq ▸ h
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX1_cls ⟨α, hα.1, hα, fun hall => hnot (hall β hβ)⟩ with
    ⟨a, _, ⟨haOrd, haFail⟩, haMin⟩
  let φ₂ : SOLForm := sAnd (isOrdForm 0 0 0)
    (sNot (sOr (.app2 0 1 0) (sOr (.eq 1 0) (.app2 0 0 1))))
  have hX2_cls : H.Cls1 (fun b => IsOrd V E b ∧ ¬ (E a b ∨ a = b ∨ E b a)) := by
    have h := hCA.1 φ₂ (env1 a) (env1 V) (env1 E) (env1_cls1 hZF.1) (env1_cls2 hZF.2.1)
    have heq : (fun b => SOLSat H (extendEnv (env1 a) b) (env1 V) (env1 E) φ₂) =
        (fun b => IsOrd V E b ∧ ¬ (E a b ∨ a = b ∨ E b a)) := by
      funext b
      exact propext (by simp [φ₂, solSat_sAnd, solSat_sNot, solSat_sOr, solSat_isOrdForm, SOLSat, extendEnv, env1])
    exact heq ▸ h
  have hex_b : ∃ b, V b ∧ IsOrd V E b ∧ ¬ (E a b ∨ a = b ∨ E b a) :=
    Classical.byContradiction (fun hne => haFail (fun b hb =>
      Classical.byContradiction (fun hnb => hne ⟨b, hb.1, hb, hnb⟩)))
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX2_cls hex_b with ⟨b, _, ⟨hbOrd, hbFail⟩, hbMin⟩
  have hext : ∀ z : H.Dom, V z → (E z a ↔ E z b) := by
    intro z _
    constructor
    · intro hza
      apply Classical.byContradiction
      intro hnzb
      have hzOrd : IsOrd V E z := isOrd_mem hCA hZF haOrd hza
      have htri : E z b ∨ z = b ∨ E b z :=
        Classical.byContradiction (fun hn => haMin z hza ⟨hzOrd, fun hall => hn (hall b hbOrd)⟩)
      rcases htri with h | rfl | h
      · exact hnzb h
      · exact hbFail (Or.inr (Or.inr hza))
      · exact hbFail (Or.inr (Or.inr (haOrd.2.1 z hza b h)))
    · intro hzb
      apply Classical.byContradiction
      intro hnza
      have hzOrd : IsOrd V E z := isOrd_mem hCA hZF hbOrd hzb
      have htri : E a z ∨ a = z ∨ E z a :=
        Classical.byContradiction (fun hn => hbMin z hzb ⟨hzOrd, hn⟩)
      rcases htri with h | rfl | h
      · exact hbFail (Or.inl (hbOrd.2.1 z hzb a h))
      · exact hbFail (Or.inl hzb)
      · exact hnza h
  exact hbFail (Or.inr (Or.inl (hZF.2.2.2.1 a b haOrd.1 hbOrd.1 hext)))

private lemma isOrd_succ_exists {H : HenkinFrame}
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {α : H.Dom} (hα : IsOrd V E α) :
    ∃ s : H.Dom, IsOrd V E s ∧ ∀ z : H.Dom, E z s ↔ E z α ∨ z = α := by
  rcases hZF.2.2.2.2.2.1 α α hα.1 hα.1 with ⟨sing, hVsing, hsing⟩
  rcases hZF.2.2.2.2.2.1 α sing hα.1 hVsing with ⟨p, hVp, hp⟩
  rcases hZF.2.2.2.2.2.2.1 p hVp with ⟨s, hVs, hs⟩
  have hspec : ∀ z : H.Dom, E z s ↔ E z α ∨ z = α := by
    intro z
    rw [hs z]
    constructor
    · rintro ⟨y, hyp, hzy⟩
      rcases (hp y).mp hyp with rfl | rfl
      · exact Or.inl hzy
      · exact Or.inr (((hsing z).mp hzy).elim id id)
    · rintro (h | heq)
      · exact ⟨α, (hp α).mpr (Or.inl rfl), h⟩
      · subst heq
        exact ⟨sing, (hp sing).mpr (Or.inr rfl), (hsing z).mpr (Or.inl rfl)⟩
  refine ⟨s, ⟨hVs, ?_, ?_⟩, hspec⟩
  · intro x hxs y hyx
    rcases (hspec x).mp hxs with hxα | rfl
    · exact (hspec y).mpr (Or.inl (hα.2.1 x hxα y hyx))
    · exact (hspec y).mpr (Or.inl hyx)
  · intro x y hxs hys
    rcases (hspec x).mp hxs with hxα | rfl <;> rcases (hspec y).mp hys with hyα | rfl
    · exact hα.2.2 x y hxα hyα
    · exact Or.inl hxα
    · exact Or.inr (Or.inr hyα)
    · exact Or.inr (Or.inl rfl)

private lemma isOrd_union {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {A u : H.Dom} (hVu : V u) (hAord : ∀ α : H.Dom, E α A → IsOrd V E α)
    (hu : ∀ z : H.Dom, E z u ↔ ∃ α : H.Dom, E α A ∧ E z α) :
    IsOrd V E u := by
  refine ⟨hVu, ?_, ?_⟩
  · intro x hxu y hyx
    rcases (hu x).mp hxu with ⟨α, hαA, hxα⟩
    exact (hu y).mpr ⟨α, hαA, (hAord α hαA).2.1 x hxα y hyx⟩
  · intro x y hxu hyu
    rcases (hu x).mp hxu with ⟨α, hαA, hxα⟩
    rcases (hu y).mp hyu with ⟨β, hβA, hyβ⟩
    exact isOrd_trichotomy hCA hZF (isOrd_mem hCA hZF (hAord α hαA) hxα)
      (isOrd_mem hCA hZF (hAord β hβA) hyβ)

/-- Predicate stating that binary relation `S` is a downward-closed partial cumulative hierarchy
`α ↦ V_α` in `(V, E)`. -/
private def IsVHierarchy {D : Type} (V : D → Prop) (E : D → D → Prop) (S : D → D → Prop) : Prop :=
  (∀ α v : D, S α v → IsOrd V E α ∧ V v) ∧
  (∀ α v₁ v₂ : D, S α v₁ → S α v₂ → v₁ = v₂) ∧
  (∀ α v β : D, S α v → E β α → ∃ w : D, S β w) ∧
  (∀ α v : D, S α v → ∀ z : D,
    E z v ↔ V z ∧ ∃ β : D, E β α ∧ ∃ w : D, S β w ∧ ∀ u : D, E u z → E u w)

/-- Formula expressing `IsVHierarchy (ρ1 0) (ρ2 1) (ρ2 0)`. -/
private def isVHierarchyForm : SOLForm :=
  sAnd (.all0 (.all0 (.imp (.app2 0 1 0) (sAnd (isOrdForm 0 1 1) (.app1 0 0)))))
    (sAnd (.all0 (.all0 (.all0 (.imp (.app2 0 2 1) (.imp (.app2 0 2 0) (.eq 1 0))))))
      (sAnd (.all0 (.all0 (.all0 (.imp (.app2 0 2 1) (.imp (.app2 1 0 2) (sEx0 (.app2 0 1 0)))))))
            (.all0 (.all0 (.imp (.app2 0 1 0)
              (.all0 (sIff (.app2 1 0 1)
                (sAnd (.app1 0 0)
                  (sEx0 (sAnd (.app2 1 0 3)
                    (sEx0 (sAnd (.app2 0 1 0)
                      (.all0 (.imp (.app2 1 0 3) (.app2 1 0 1)))))))))))))))

private lemma solSat_isVHierarchyForm (H : HenkinFrame) (ρ0 : Nat → H.Dom)
    (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)) :
    SOLSat H ρ0 ρ1 ρ2 isVHierarchyForm ↔ IsVHierarchy (ρ1 0) (ρ2 1) (ρ2 0) := by
  simp only [isVHierarchyForm, solSat_sAnd, solSat_sIff, solSat_sEx0, solSat_isOrdForm,
    SOLSat, extendEnv, IsVHierarchy]

private lemma vHierarchy_agree {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {S₁ S₂ : H.Dom → H.Dom → Prop} (hS₁c : H.Cls2 S₁) (hS₂c : H.Cls2 S₂)
    (hS₁ : IsVHierarchy V E S₁) (hS₂ : IsVHierarchy V E S₂) :
    ∀ α v₁ v₂ : H.Dom, S₁ α v₁ → S₂ α v₂ → v₁ = v₂ := by
  apply Classical.byContradiction
  intro hnot
  let φ : SOLForm := sAnd (isOrdForm 0 2 0)
    (sEx0 (sEx0 (sAnd (.app2 0 2 1) (sAnd (.app2 1 2 0) (sNot (.eq 1 0))))))
  have hX_cls : H.Cls1 (fun α => IsOrd V E α ∧ ∃ v₁ v₂, S₁ α v₁ ∧ S₂ α v₂ ∧ v₁ ≠ v₂) := by
    have h := hCA.1 φ (env1 (Classical.choose hZF.2.2.2.2.1)) (env1 V) (env3 S₁ S₂ E)
      (env1_cls1 hZF.1) (env3_cls2 hS₁c hS₂c hZF.2.1)
    have heq : (fun α => SOLSat H (extendEnv (env1 (Classical.choose hZF.2.2.2.2.1)) α)
        (env1 V) (env3 S₁ S₂ E) φ) =
        (fun α => IsOrd V E α ∧ ∃ v₁ v₂, S₁ α v₁ ∧ S₂ α v₂ ∧ v₁ ≠ v₂) := by
      funext α
      exact propext (by simp [φ, solSat_sAnd, solSat_sEx0, solSat_sNot, solSat_isOrdForm,
        SOLSat, extendEnv, env3, env2, env1])
    exact heq ▸ h
  have hex : ∃ α, V α ∧ IsOrd V E α ∧ ∃ v₁ v₂, S₁ α v₁ ∧ S₂ α v₂ ∧ v₁ ≠ v₂ :=
    Classical.byContradiction (fun hne => hnot (fun α v₁ v₂ h1 h2 =>
      Classical.byContradiction (fun hneq => hne ⟨α, (hS₁.1 α v₁ h1).1.1, (hS₁.1 α v₁ h1).1, v₁, v₂, h1, h2, hneq⟩)))
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX_cls hex with ⟨α, _, ⟨hαOrd, v₁, v₂, hv1, hv2, hne⟩, hmin⟩
  have hext : ∀ z : H.Dom, V z → (E z v₁ ↔ E z v₂) := by
    intro z _
    rw [hS₁.2.2.2 α v₁ hv1 z, hS₂.2.2.2 α v₂ hv2 z]
    constructor
    · rintro ⟨hVz, β, hβα, w₁, hw1, hsub⟩
      rcases hS₂.2.2.1 α v₂ β hv2 hβα with ⟨w₂, hw2⟩
      have hweq : w₁ = w₂ := Classical.byContradiction (fun hwn =>
        hmin β hβα ⟨isOrd_mem hCA hZF hαOrd hβα, w₁, w₂, hw1, hw2, hwn⟩)
      exact ⟨hVz, β, hβα, w₂, hw2, hweq ▸ hsub⟩
    · rintro ⟨hVz, β, hβα, w₂, hw2, hsub⟩
      rcases hS₁.2.2.1 α v₁ β hv1 hβα with ⟨w₁, hw1⟩
      have hweq : w₁ = w₂ := Classical.byContradiction (fun hwn =>
        hmin β hβα ⟨isOrd_mem hCA hZF hαOrd hβα, w₁, w₂, hw1, hw2, hwn⟩)
      exact ⟨hVz, β, hβα, w₁, hw1, hweq.symm ▸ hsub⟩
  exact hne (hZF.2.2.2.1 v₁ v₂ (hS₁.1 α v₁ hv1).2 (hS₂.1 α v₂ hv2).2 hext)

/-- Total cumulative hierarchy `VH` exists in `H.Cls2` and covers every `x ∈ V`. -/
private lemma exists_vHierarchy_total {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E) :
    ∃ VH : H.Dom → H.Dom → Prop, H.Cls2 VH ∧ IsVHierarchy V E VH ∧
      (∀ α : H.Dom, IsOrd V E α → ∃ v : H.Dom, VH α v) ∧
      (∀ x : H.Dom, V x → ∃ α v : H.Dom, VH α v ∧ E x v) := by
  let e0 : H.Dom := Classical.choose hZF.2.2.2.2.1
  let VH : H.Dom → H.Dom → Prop := fun α v =>
    ∃ S : H.Dom → H.Dom → Prop, H.Cls2 S ∧ IsVHierarchy V E S ∧ S α v
  have hVH_cls : H.Cls2 VH := by
    let φ : SOLForm := sEx2 (sAnd isVHierarchyForm (.app2 0 1 0))
    have h := hCA.2 φ (env1 e0) (env1 V) (env1 E) (env1_cls1 hZF.1) (env1_cls2 hZF.2.1)
    have heq : (fun α v => SOLSat H (extendEnv (extendEnv (env1 e0) α) v)
        (env1 V) (env1 E) φ) = VH := by
      funext α v
      exact propext (by simp [φ, VH, solSat_sEx2, solSat_sAnd, solSat_isVHierarchyForm, SOLSat, extendEnv, env1])
    exact heq ▸ h
  have hVH : IsVHierarchy V E VH := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro α v ⟨S, _, hS, hSav⟩; exact hS.1 α v hSav
    · rintro α v₁ v₂ ⟨S₁, hS₁c, hS₁, h1⟩ ⟨S₂, hS₂c, hS₂, h2⟩
      exact vHierarchy_agree hCA hZF hS₁c hS₂c hS₁ hS₂ α v₁ v₂ h1 h2
    · rintro α v β ⟨S, hSc, hS, hSav⟩ hβα
      rcases hS.2.2.1 α v β hSav hβα with ⟨w, hw⟩
      exact ⟨w, S, hSc, hS, hw⟩
    · rintro α v ⟨S, hSc, hS, hSav⟩ z
      rw [hS.2.2.2 α v hSav z]
      constructor
      · rintro ⟨hVz, β, hβα, w, hw, hsub⟩
        exact ⟨hVz, β, hβα, w, ⟨S, hSc, hS, hw⟩, hsub⟩
      · rintro ⟨hVz, β, hβα, w, ⟨S', hS'c, hS', hw'⟩, hsub⟩
        rcases hS.2.2.1 α v β hSav hβα with ⟨w₁, hw1⟩
        have hweq : w₁ = w := vHierarchy_agree hCA hZF hSc hS'c hS hS' β w₁ w hw1 hw'
        exact ⟨hVz, β, hβα, w₁, hw1, hweq.symm ▸ hsub⟩
  have hTotal : ∀ α : H.Dom, IsOrd V E α → ∃ v : H.Dom, VH α v := by
    apply Classical.byContradiction
    intro hnot
    let φ : SOLForm := sAnd (isOrdForm 0 1 0) (sNot (sEx0 (.app2 0 1 0)))
    have hX_cls : H.Cls1 (fun α => IsOrd V E α ∧ ¬ ∃ v, VH α v) := by
      have h := hCA.1 φ (env1 e0) (env1 V) (env2 VH E) (env1_cls1 hZF.1) (env2_cls2 hVH_cls hZF.2.1)
      have heq : (fun α => SOLSat H (extendEnv (env1 e0) α) (env1 V) (env2 VH E) φ) =
          (fun α => IsOrd V E α ∧ ¬ ∃ v, VH α v) := by
        funext α
        exact propext (by simp [φ, solSat_sAnd, solSat_sNot, solSat_sEx0, solSat_isOrdForm,
          SOLSat, extendEnv, env2, env1])
      exact heq ▸ h
    have hex : ∃ α, V α ∧ IsOrd V E α ∧ ¬ ∃ v, VH α v :=
      Classical.byContradiction (fun hne => hnot (fun α hα =>
        Classical.byContradiction (fun hnv => hne ⟨α, hα.1, hα, hnv⟩)))
    rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX_cls hex with ⟨α, _, ⟨hαOrd, hαNo⟩, hαMin⟩
    let Rpow : H.Dom → H.Dom → Prop := fun β p =>
      V p ∧ ∃ w, VH β w ∧ ∀ z, V z → (E z p ↔ ∀ u, E u z → E u w)
    have hRpow_cls : H.Cls2 Rpow := by
      let ψ : SOLForm := sAnd (.app1 0 0)
        (sEx0 (sAnd (.app2 0 2 0)
          (.all0 (.imp (.app1 0 0) (sIff (.app2 1 0 2) (.all0 (.imp (.app2 1 0 1) (.app2 1 0 2))))))))
      have h := hCA.2 ψ (env1 α) (env1 V) (env2 VH E) (env1_cls1 hZF.1) (env2_cls2 hVH_cls hZF.2.1)
      have heq : (fun β p => SOLSat H (extendEnv (extendEnv (env1 α) β) p) (env1 V) (env2 VH E) ψ) = Rpow := by
        funext β p
        exact propext (by simp [ψ, Rpow, solSat_sAnd, solSat_sEx0, solSat_sIff, SOLSat, extendEnv, env2, env1])
      exact heq ▸ h
    have hRpow_fun : ∀ β : H.Dom, E β α →
        ∃ p : H.Dom, V p ∧ Rpow β p ∧ ∀ p' : H.Dom, V p' → Rpow β p' → p' = p := by
      intro β hβα
      have hβOrd : IsOrd V E β := isOrd_mem hCA hZF hαOrd hβα
      have hexw : ∃ w, VH β w := Classical.byContradiction (fun hn => hαMin β hβα ⟨hβOrd, hn⟩)
      rcases hexw with ⟨w, hw⟩
      rcases hZF.2.2.2.2.2.2.2.1 w (hVH.1 β w hw).2 with ⟨p, hVp, hp⟩
      refine ⟨p, hVp, ⟨hVp, w, hw, hp⟩, fun p' hVp' ⟨_, w', hw', hp'⟩ => ?_⟩
      have hweq : w' = w := hVH.2.1 β w' w hw' hw
      subst hweq
      exact hZF.2.2.2.1 p' p hVp' hVp (fun z hVz => (hp' z hVz).trans (hp z hVz).symm)
    rcases hZF.2.2.2.2.2.2.2.2.2.1 Rpow hRpow_cls α hαOrd.1 hRpow_fun with ⟨B, hVB, hB⟩
    rcases hZF.2.2.2.2.2.2.1 B hVB with ⟨v, hVv, hv⟩
    have hv_spec : ∀ z : H.Dom, E z v ↔
        V z ∧ ∃ β : H.Dom, E β α ∧ ∃ w : H.Dom, VH β w ∧ ∀ u : H.Dom, E u z → E u w := by
      intro z
      rw [hv z]
      constructor
      · rintro ⟨p, hpB, hzp⟩
        rcases (hB p).mp hpB with ⟨β, hβα, _, w, hw, hp⟩
        exact ⟨(hZF.2.2.1 z p hzp).1, β, hβα, w, hw, (hp z (hZF.2.2.1 z p hzp).1).mp hzp⟩
      · rintro ⟨hVz, β, hβα, w, hw, hsub⟩
        rcases hRpow_fun β hβα with ⟨p, hVp, ⟨_, w', hw', hp⟩, _⟩
        have hweq : w' = w := hVH.2.1 β w' w hw' hw
        rw [hweq] at hw' hp
        exact ⟨p, (hB p).mpr ⟨β, hβα, hVp, w, hw, hp⟩, (hp z hVz).mpr hsub⟩
    let S' : H.Dom → H.Dom → Prop := fun x y => VH x y ∨ (x = α ∧ y = v)
    have hS'_hier : IsVHierarchy V E S' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro x y (hxy | ⟨rfl, rfl⟩)
        · exact hVH.1 x y hxy
        · exact ⟨hαOrd, hVv⟩
      · rintro x y₁ y₂ (h1 | ⟨hx1, hy1⟩) (h2 | ⟨hx2, hy2⟩)
        · exact hVH.2.1 x y₁ y₂ h1 h2
        · subst hx2; exact False.elim (hαNo ⟨y₁, h1⟩)
        · subst hx1; exact False.elim (hαNo ⟨y₂, h2⟩)
        · exact hy1.trans hy2.symm
      · rintro x y β (hxy | ⟨rfl, rfl⟩) hβx
        · rcases hVH.2.2.1 x y β hxy hβx with ⟨w, hw⟩
          exact ⟨w, Or.inl hw⟩
        · have hβOrd : IsOrd V E β := isOrd_mem hCA hZF hαOrd hβx
          have hexw : ∃ w, VH β w := Classical.byContradiction (fun hn => hαMin β hβx ⟨hβOrd, hn⟩)
          rcases hexw with ⟨w, hw⟩
          exact ⟨w, Or.inl hw⟩
      · rintro x y (hxy | ⟨rfl, rfl⟩) z
        · rw [hVH.2.2.2 x y hxy z]
          constructor
          · rintro ⟨hVz, β, hβx, w, hw, hsub⟩
            exact ⟨hVz, β, hβx, w, Or.inl hw, hsub⟩
          · rintro ⟨hVz, β, hβx, w, hw | ⟨rfl, rfl⟩, hsub⟩
            · exact ⟨hVz, β, hβx, w, hw, hsub⟩
            · rcases hVH.2.2.1 x y β hxy hβx with ⟨w₁, hw1⟩
              exact False.elim (hαNo ⟨w₁, hw1⟩)
        · rw [hv_spec z]
          constructor
          · rintro ⟨hVz, β, hβα, w, hw, hsub⟩
            exact ⟨hVz, β, hβα, w, Or.inl hw, hsub⟩
          · rintro ⟨hVz, β, hβα, w, hw | ⟨rfl, rfl⟩, hsub⟩
            · exact ⟨hVz, β, hβα, w, hw, hsub⟩
            · exact False.elim (zf2_asym hCA hZF hβα hβα)
    exact hαNo ⟨v, S', cls2_insert hCA hZF.1 hVH_cls α v, hS'_hier, Or.inr ⟨rfl, rfl⟩⟩
  have hCover : ∀ x : H.Dom, V x → ∃ α v : H.Dom, VH α v ∧ E x v := by
    apply Classical.byContradiction
    intro hnot
    let φ : SOLForm := sNot (sEx0 (sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0))))
    have hX_cls : H.Cls1 (fun x => ¬ ∃ α v, VH α v ∧ E x v) := by
      have h := hCA.1 φ (env1 e0) (env1 V) (env2 VH E) (env1_cls1 hZF.1) (env2_cls2 hVH_cls hZF.2.1)
      have heq : (fun x => SOLSat H (extendEnv (env1 e0) x) (env1 V) (env2 VH E) φ) =
          (fun x => ¬ ∃ α v, VH α v ∧ E x v) := by
        funext x
        exact propext (by simp [φ, solSat_sNot, solSat_sEx0, solSat_sAnd, SOLSat, extendEnv, env2, env1])
      exact heq ▸ h
    have hex : ∃ x, V x ∧ ¬ ∃ α v, VH α v ∧ E x v :=
      Classical.byContradiction (fun hne => hnot (fun x hVx =>
        Classical.byContradiction (fun hnc => hne ⟨x, hVx, hnc⟩)))
    rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX_cls hex with ⟨m, hVm, hmNo, hmMin⟩
    let Rrank : H.Dom → H.Dom → Prop := fun u α =>
      IsOrd V E α ∧ (∃ v, VH α v ∧ E u v) ∧ ∀ β, E β α → ¬ ∃ w, VH β w ∧ E u w
    have hRrank_cls : H.Cls2 Rrank := by
      -- 0 = α, 1 = u; ρ1 = [V], ρ2 = [VH, E]
      let ψ : SOLForm := sAnd (isOrdForm 0 1 0)
        (sAnd (sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0)))
              (.all0 (.imp (.app2 1 0 1) (sNot (sEx0 (sAnd (.app2 0 1 0) (.app2 1 3 0)))))))
      have h := hCA.2 ψ (env1 e0) (env1 V) (env2 VH E) (env1_cls1 hZF.1) (env2_cls2 hVH_cls hZF.2.1)
      have heq : (fun u α => SOLSat H (extendEnv (extendEnv (env1 e0) u) α) (env1 V) (env2 VH E) ψ) = Rrank := by
        funext u α
        exact propext (by simp [ψ, Rrank, solSat_sAnd, solSat_sEx0, solSat_sNot, solSat_isOrdForm,
          SOLSat, extendEnv, env2, env1])
      exact heq ▸ h
    have hRrank_fun : ∀ u : H.Dom, E u m →
        ∃ α : H.Dom, V α ∧ Rrank u α ∧ ∀ α' : H.Dom, V α' → Rrank u α' → α' = α := by
      intro u hum
      have hexu : ∃ α v, VH α v ∧ E u v := Classical.byContradiction (fun hn => hmMin u hum hn)
      let φu : SOLForm := sAnd (isOrdForm 0 1 0) (sEx0 (sAnd (.app2 0 1 0) (.app2 1 2 0)))
      have hYu_cls : H.Cls1 (fun α => IsOrd V E α ∧ ∃ v, VH α v ∧ E u v) := by
        have h := hCA.1 φu (env1 u) (env1 V) (env2 VH E) (env1_cls1 hZF.1) (env2_cls2 hVH_cls hZF.2.1)
        have heq : (fun α => SOLSat H (extendEnv (env1 u) α) (env1 V) (env2 VH E) φu) =
            (fun α => IsOrd V E α ∧ ∃ v, VH α v ∧ E u v) := by
          funext α
          exact propext (by simp [φu, solSat_sAnd, solSat_sEx0, solSat_isOrdForm, SOLSat, extendEnv, env2, env1])
        exact heq ▸ h
      rcases hexu with ⟨α0, v0, hv0, huv0⟩
      have hexYu : ∃ α, V α ∧ IsOrd V E α ∧ ∃ v, VH α v ∧ E u v :=
        ⟨α0, (hVH.1 α0 v0 hv0).1.1, (hVH.1 α0 v0 hv0).1, v0, hv0, huv0⟩
      rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hYu_cls hexYu with ⟨α, hVα, ⟨hαOrd, hαEx⟩, hαMin⟩
      have hR : Rrank u α := ⟨hαOrd, hαEx, fun β hβα hβEx => hαMin β hβα ⟨isOrd_mem hCA hZF hαOrd hβα, hβEx⟩⟩
      refine ⟨α, hVα, hR, fun α' _ hR' => ?_⟩
      rcases isOrd_trichotomy hCA hZF hR'.1 hαOrd with hlt | heq | hgt
      · exact False.elim (hR.2.2 α' hlt hR'.2.1)
      · exact heq
      · exact False.elim (hR'.2.2 α hgt hR.2.1)
    rcases hZF.2.2.2.2.2.2.2.2.2.1 Rrank hRrank_cls m hVm hRrank_fun with ⟨A, hVA, hA⟩
    rcases hZF.2.2.2.2.2.2.1 A hVA with ⟨γ, hVγ, hγ⟩
    have hAord : ∀ α : H.Dom, E α A → IsOrd V E α := fun α hαA => by
      rcases (hA α).mp hαA with ⟨_, _, hR⟩
      exact hR.1
    have hγOrd : IsOrd V E γ := isOrd_union hCA hZF hVγ hAord hγ
    rcases isOrd_succ_exists hZF hγOrd with ⟨γ₁, hγ₁Ord, hγ₁⟩
    rcases isOrd_succ_exists hZF hγ₁Ord with ⟨γ₂, hγ₂Ord, hγ₂⟩
    rcases hTotal γ₁ hγ₁Ord with ⟨v₁, hv₁⟩
    rcases hTotal γ₂ hγ₂Ord with ⟨v₂, hv₂⟩
    have hsub : ∀ u : H.Dom, E u m → E u v₁ := by
      intro u hum
      rcases hRrank_fun u hum with ⟨α, _, hR, _⟩
      have hαA : E α A := (hA α).mpr ⟨u, hum, hR⟩
      have hαγ₁ : E α γ₁ := by
        rw [hγ₁ α]
        rcases isOrd_trichotomy hCA hZF hR.1 hγOrd with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr heq
        · have hγγ : E γ γ := (hγ γ).mpr ⟨α, hαA, hgt⟩
          exact False.elim (zf2_asym hCA hZF hγγ hγγ)
      rcases hR.2.1 with ⟨w, hw, huw⟩
      rcases (hVH.2.2.2 α w hw u).mp huw with ⟨hVu, β, hβα, w', hw', hsubu⟩
      have hβγ₁ : E β γ₁ := hγ₁Ord.2.1 α hαγ₁ β hβα
      exact (hVH.2.2.2 γ₁ v₁ hv₁ u).mpr ⟨hVu, β, hβγ₁, w', hw', hsubu⟩
    have hmv₂ : E m v₂ := (hVH.2.2.2 γ₂ v₂ hv₂ m).mpr
      ⟨hVm, γ₁, (hγ₂ γ₁).mpr (Or.inr rfl), v₁, hv₁, hsub⟩
    exact hmNo ⟨γ₂, v₂, hv₂, hmv₂⟩
  exact ⟨VH, hVH_cls, hVH, hTotal, hCover⟩

/-! ## Section 3: Väänänen–Wang Internal Categoricity (Theorem 3) -/

/-- A downward-closed partial isomorphism between `(V, E)` and `(V', E')`. -/
private def IsTransIso {D : Type} (V : D → Prop) (E : D → D → Prop)
    (V' : D → Prop) (E' : D → D → Prop) (S : D → D → Prop) : Prop :=
  (∀ x y : D, S x y → V x ∧ V' y) ∧
  (∀ x y₁ y₂ : D, S x y₁ → S x y₂ → y₁ = y₂) ∧
  (∀ x₁ x₂ y : D, S x₁ y → S x₂ y → x₁ = x₂) ∧
  (∀ x y u : D, S x y → E u x → ∃ u' : D, S u u' ∧ E' u' y) ∧
  (∀ x y u' : D, S x y → E' u' y → ∃ u : D, S u u' ∧ E u x)

/-- Formula expressing `IsTransIso (ρ1 0) (ρ2 1) (ρ1 1) (ρ2 2) (ρ2 0)`. -/
private def isTransIsoForm : SOLForm :=
  sAnd (.all0 (.all0 (.imp (.app2 0 1 0) (sAnd (.app1 0 1) (.app1 1 0)))))
    (sAnd (.all0 (.all0 (.all0 (.imp (.app2 0 2 1) (.imp (.app2 0 2 0) (.eq 1 0))))))
      (sAnd (.all0 (.all0 (.all0 (.imp (.app2 0 2 0) (.imp (.app2 0 1 0) (.eq 2 1))))))
        (sAnd (.all0 (.all0 (.all0 (.imp (.app2 0 2 1) (.imp (.app2 1 0 2)
                (sEx0 (sAnd (.app2 0 1 0) (.app2 2 0 2))))))))
              (.all0 (.all0 (.all0 (.imp (.app2 0 2 1) (.imp (.app2 2 0 1)
                (sEx0 (sAnd (.app2 0 0 1) (.app2 1 0 3)))))))))))

private lemma solSat_isTransIsoForm (H : HenkinFrame) (ρ0 : Nat → H.Dom)
    (ρ1 : Nat → (H.Dom → Prop)) (ρ2 : Nat → (H.Dom → H.Dom → Prop)) :
    SOLSat H ρ0 ρ1 ρ2 isTransIsoForm ↔ IsTransIso (ρ1 0) (ρ2 1) (ρ1 1) (ρ2 2) (ρ2 0) := by
  simp only [isTransIsoForm, solSat_sAnd, solSat_sEx0, SOLSat, extendEnv, IsTransIso]

private lemma transIso_agree {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop} (hZF' : SatisfiesZF2Base H V' E')
    {S₁ S₂ : H.Dom → H.Dom → Prop} (hS₁c : H.Cls2 S₁) (hS₂c : H.Cls2 S₂)
    (hS₁ : IsTransIso V E V' E' S₁) (hS₂ : IsTransIso V E V' E' S₂) :
    ∀ x y₁ y₂ : H.Dom, S₁ x y₁ → S₂ x y₂ → y₁ = y₂ := by
  apply Classical.byContradiction
  intro hnot
  let e0 : H.Dom := Classical.choose hZF.2.2.2.2.1
  let φ : SOLForm := sEx0 (sEx0 (sAnd (.app2 0 2 1) (sAnd (.app2 1 2 0) (sNot (.eq 1 0)))))
  have hX_cls : H.Cls1 (fun x => ∃ y₁ y₂, S₁ x y₁ ∧ S₂ x y₂ ∧ y₁ ≠ y₂) := by
    have h := hCA.1 φ (env1 e0) (env1 V) (env2 S₁ S₂) (env1_cls1 hZF.1) (env2_cls2 hS₁c hS₂c)
    have heq : (fun x => SOLSat H (extendEnv (env1 e0) x) (env1 V) (env2 S₁ S₂) φ) =
        (fun x => ∃ y₁ y₂, S₁ x y₁ ∧ S₂ x y₂ ∧ y₁ ≠ y₂) := by
      funext x
      exact propext (by simp [φ, solSat_sEx0, solSat_sAnd, solSat_sNot, SOLSat, extendEnv, env2, env1])
    exact heq ▸ h
  have hex : ∃ x, V x ∧ ∃ y₁ y₂, S₁ x y₁ ∧ S₂ x y₂ ∧ y₁ ≠ y₂ :=
    Classical.byContradiction (fun hne => hnot (fun x y₁ y₂ h1 h2 =>
      Classical.byContradiction (fun hneq => hne ⟨x, (hS₁.1 x y₁ h1).1, y₁, y₂, h1, h2, hneq⟩)))
  rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX_cls hex with ⟨x, _, ⟨y₁, y₂, h1, h2, hne⟩, hmin⟩
  have hext : ∀ z' : H.Dom, V' z' → (E' z' y₁ ↔ E' z' y₂) := by
    intro z' _
    constructor
    · intro hz1
      rcases hS₁.2.2.2.2 x y₁ z' h1 hz1 with ⟨z, hzS1, hzx⟩
      rcases hS₂.2.2.2.1 x y₂ z h2 hzx with ⟨z₂', hzS2, hz2⟩
      have heq : z' = z₂' := Classical.byContradiction (fun hn => hmin z hzx ⟨z', z₂', hzS1, hzS2, hn⟩)
      exact heq ▸ hz2
    · intro hz2
      rcases hS₂.2.2.2.2 x y₂ z' h2 hz2 with ⟨z, hzS2, hzx⟩
      rcases hS₁.2.2.2.1 x y₁ z h1 hzx with ⟨z₁', hzS1, hz1⟩
      have heq : z₁' = z' := Classical.byContradiction (fun hn => hmin z hzx ⟨z₁', z', hzS1, hzS2, hn⟩)
      exact heq ▸ hz1
  exact hne (hZF'.2.2.2.1 y₁ y₂ (hS₁.1 x y₁ h1).2 (hS₂.1 x y₂ h2).2 hext)

private lemma transIso_agree_left {H : HenkinFrame} (hCA : SatisfiesCA H)
    {V : H.Dom → Prop} {E : H.Dom → H.Dom → Prop} (hZF : SatisfiesZF2Base H V E)
    {V' : H.Dom → Prop} {E' : H.Dom → H.Dom → Prop} (hZF' : SatisfiesZF2Base H V' E')
    {S₁ S₂ : H.Dom → H.Dom → Prop} (hS₁c : H.Cls2 S₁) (hS₂c : H.Cls2 S₂)
    (hS₁ : IsTransIso V E V' E' S₁) (hS₂ : IsTransIso V E V' E' S₂) :
    ∀ x₁ x₂ y : H.Dom, S₁ x₁ y → S₂ x₂ y → x₁ = x₂ := by
  apply Classical.byContradiction
  intro hnot
  let e0 : H.Dom := Classical.choose hZF'.2.2.2.2.1
  let φ : SOLForm := sEx0 (sEx0 (sAnd (.app2 0 1 2) (sAnd (.app2 1 0 2) (sNot (.eq 1 0)))))
  have hY_cls : H.Cls1 (fun y => ∃ x₁ x₂, S₁ x₁ y ∧ S₂ x₂ y ∧ x₁ ≠ x₂) := by
    have h := hCA.1 φ (env1 e0) (env1 V') (env2 S₁ S₂) (env1_cls1 hZF'.1) (env2_cls2 hS₁c hS₂c)
    have heq : (fun y => SOLSat H (extendEnv (env1 e0) y) (env1 V') (env2 S₁ S₂) φ) =
        (fun y => ∃ x₁ x₂, S₁ x₁ y ∧ S₂ x₂ y ∧ x₁ ≠ x₂) := by
      funext y
      exact propext (by simp [φ, solSat_sEx0, solSat_sAnd, solSat_sNot, SOLSat, extendEnv, env2, env1])
    exact heq ▸ h
  have hex : ∃ y, V' y ∧ ∃ x₁ x₂, S₁ x₁ y ∧ S₂ x₂ y ∧ x₁ ≠ x₂ :=
    Classical.byContradiction (fun hne => hnot (fun x₁ x₂ y h1 h2 =>
      Classical.byContradiction (fun hneq => hne ⟨y, (hS₁.1 x₁ y h1).2, x₁, x₂, h1, h2, hneq⟩)))
  rcases hZF'.2.2.2.2.2.2.2.2.2.2 _ hY_cls hex with ⟨y, _, ⟨x₁, x₂, h1, h2, hne⟩, hmin⟩
  have hext : ∀ z : H.Dom, V z → (E z x₁ ↔ E z x₂) := by
    intro z _
    constructor
    · intro hz1
      rcases hS₁.2.2.2.1 x₁ y z h1 hz1 with ⟨z', hzS1, hzy⟩
      rcases hS₂.2.2.2.2 x₂ y z' h2 hzy with ⟨z₂, hzS2, hz2⟩
      have heq : z = z₂ := Classical.byContradiction (fun hn => hmin z' hzy ⟨z, z₂, hzS1, hzS2, hn⟩)
      exact heq ▸ hz2
    · intro hz2
      rcases hS₂.2.2.2.1 x₂ y z h2 hz2 with ⟨z', hzS2, hzy⟩
      rcases hS₁.2.2.2.2 x₁ y z' h1 hzy with ⟨z₁, hzS1, hz1⟩
      have heq : z₁ = z := Classical.byContradiction (fun hn => hmin z' hzy ⟨z₁, z, hzS1, hzS2, hn⟩)
      exact heq ▸ hz1
  exact hne (hZF.2.2.2.1 x₁ x₂ (hS₁.1 x₁ y h1).1 (hS₂.1 x₂ y h2).1 hext)

/-- Väänänen–Wang Internal Categoricity Theorem (Theorem 3) for `ZF²_base`. -/
private theorem internal_categoricity_zf2base (H : HenkinFrame) (hCA : SatisfiesCA H)
    (V : H.Dom → Prop) (E : H.Dom → H.Dom → Prop)
    (V' : H.Dom → Prop) (E' : H.Dom → H.Dom → Prop)
    (hZF : SatisfiesZF2Base H V E) (hZF' : SatisfiesZF2Base H V' E')
    (hπex : ∃ π : H.Dom → H.Dom → Prop, H.Cls2 π ∧ IsOrdIso V E V' E' π) :
    ∃ R : H.Dom → H.Dom → Prop, H.Cls2 R ∧ IsSetIso V E V' E' R ∧
      ∀ R' : H.Dom → H.Dom → Prop, H.Cls2 R' → IsSetIso V E V' E' R' →
        ∀ x y, R' x y ↔ R x y := by
  rcases hπex with ⟨π, hπc, hπ⟩
  rcases exists_vHierarchy_total hCA hZF with ⟨VH, hVH_cls, hVH, hTotal, hCover⟩
  rcases exists_vHierarchy_total hCA hZF' with ⟨VH', hVH'_cls, hVH', hTotal', hCover'⟩
  let e0 : H.Dom := Classical.choose hZF.2.2.2.2.1
  let Rmax : H.Dom → H.Dom → Prop := fun x y =>
    ∃ S : H.Dom → H.Dom → Prop, H.Cls2 S ∧ IsTransIso V E V' E' S ∧ S x y
  have hRmax_cls : H.Cls2 Rmax := by
    let φ : SOLForm := sEx2 (sAnd isTransIsoForm (.app2 0 1 0))
    have h := hCA.2 φ (env1 e0) (env2 V V') (env2 E E')
      (env2_cls1 hZF.1 hZF'.1) (env2_cls2 hZF.2.1 hZF'.2.1)
    have heq : (fun x y => SOLSat H (extendEnv (extendEnv (env1 e0) x) y)
        (env2 V V') (env2 E E') φ) = Rmax := by
      funext x y
      exact propext (by simp [φ, Rmax, solSat_sEx2, solSat_sAnd, solSat_isTransIsoForm,
        SOLSat, extendEnv, env2, env1])
    exact heq ▸ h
  have hRmax_trans : IsTransIso V E V' E' Rmax := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x y ⟨S, _, hS, hSxy⟩; exact hS.1 x y hSxy
    · rintro x y₁ y₂ ⟨S₁, hS₁c, hS₁, h1⟩ ⟨S₂, hS₂c, hS₂, h2⟩
      exact transIso_agree hCA hZF hZF' hS₁c hS₂c hS₁ hS₂ x y₁ y₂ h1 h2
    · rintro x₁ x₂ y ⟨S₁, hS₁c, hS₁, h1⟩ ⟨S₂, hS₂c, hS₂, h2⟩
      exact transIso_agree_left hCA hZF hZF' hS₁c hS₂c hS₁ hS₂ x₁ x₂ y h1 h2
    · rintro x y u ⟨S, hSc, hS, hSxy⟩ hux
      rcases hS.2.2.2.1 x y u hSxy hux with ⟨u', hu', hu'y⟩
      exact ⟨u', ⟨S, hSc, hS, hu'⟩, hu'y⟩
    · rintro x y u' ⟨S, hSc, hS, hSxy⟩ hu'y
      rcases hS.2.2.2.2 x y u' hSxy hu'y with ⟨u, hu, hux⟩
      exact ⟨u, ⟨S, hSc, hS, hu⟩, hux⟩
  have hRmax_mem : ∀ x₁ x₂ y₁ y₂ : H.Dom, Rmax x₁ y₁ → Rmax x₂ y₂ → (E x₁ x₂ ↔ E' y₁ y₂) := by
    intro x₁ x₂ y₁ y₂ h1 h2
    constructor
    · intro h12
      rcases hRmax_trans.2.2.2.1 x₂ y₂ x₁ h2 h12 with ⟨y₁', h1', hy'⟩
      have heq : y₁' = y₁ := hRmax_trans.2.1 x₁ y₁' y₁ h1' h1
      exact heq ▸ hy'
    · intro h12
      rcases hRmax_trans.2.2.2.2 x₂ y₂ y₁ h2 h12 with ⟨x₁', h1', hx'⟩
      have heq : x₁' = x₁ := hRmax_trans.2.2.1 x₁' x₁ y₁ h1' h1
      exact heq ▸ hx'
  have hRmax_extend : ∀ a b : H.Dom, V a → V' b →
      (∀ u : H.Dom, E u a → ∃ u' : H.Dom, Rmax u u' ∧ E' u' b) →
      (∀ u' : H.Dom, E' u' b → ∃ u : H.Dom, Rmax u u' ∧ E u a) → Rmax a b := by
    intro a b hVa hVb hfwd hbwd
    let S' : H.Dom → H.Dom → Prop := fun x y => Rmax x y ∨ (x = a ∧ y = b)
    have hS' : IsTransIso V E V' E' S' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro x y (hxy | ⟨rfl, rfl⟩)
        · exact hRmax_trans.1 x y hxy
        · exact ⟨hVa, hVb⟩
      · rintro x y₁ y₂ (h1 | ⟨hx1, hy1⟩) (h2 | ⟨hx2, hy2⟩)
        · exact hRmax_trans.2.1 x y₁ y₂ h1 h2
        · rw [hx2] at h1; rw [hy2]
          apply hZF'.2.2.2.1 y₁ b (hRmax_trans.1 a y₁ h1).2 hVb
          intro z' _
          constructor
          · intro hz1
            rcases hRmax_trans.2.2.2.2 a y₁ z' h1 hz1 with ⟨z, hzR, hza⟩
            rcases hfwd z hza with ⟨z₂', hz₂'R, hz₂'b⟩
            have heq : z' = z₂' := hRmax_trans.2.1 z z' z₂' hzR hz₂'R
            exact heq ▸ hz₂'b
          · intro hzb
            rcases hbwd z' hzb with ⟨z, hzR, hza⟩
            exact (hRmax_mem z a z' y₁ hzR h1).mp hza
        · rw [hx1] at h2; rw [hy1]
          apply hZF'.2.2.2.1 b y₂ hVb (hRmax_trans.1 a y₂ h2).2
          intro z' _
          constructor
          · intro hzb
            rcases hbwd z' hzb with ⟨z, hzR, hza⟩
            exact (hRmax_mem z a z' y₂ hzR h2).mp hza
          · intro hz2
            rcases hRmax_trans.2.2.2.2 a y₂ z' h2 hz2 with ⟨z, hzR, hza⟩
            rcases hfwd z hza with ⟨z₂', hz₂'R, hz₂'b⟩
            have heq : z' = z₂' := hRmax_trans.2.1 z z' z₂' hzR hz₂'R
            exact heq ▸ hz₂'b
        · exact hy1.trans hy2.symm
      · rintro x₁ x₂ y (h1 | ⟨hx1, hy1⟩) (h2 | ⟨hx2, hy2⟩)
        · exact hRmax_trans.2.2.1 x₁ x₂ y h1 h2
        · rw [hy2] at h1; rw [hx2]
          apply hZF.2.2.2.1 x₁ a (hRmax_trans.1 x₁ b h1).1 hVa
          intro z _
          constructor
          · intro hz1
            rcases hRmax_trans.2.2.2.1 x₁ b z h1 hz1 with ⟨z', hzR, hz'b⟩
            rcases hbwd z' hz'b with ⟨z₂, hz₂R, hz₂a⟩
            have heq : z = z₂ := hRmax_trans.2.2.1 z z₂ z' hzR hz₂R
            exact heq ▸ hz₂a
          · intro hza
            rcases hfwd z hza with ⟨z', hzR, hz'b⟩
            exact (hRmax_mem z x₁ z' b hzR h1).mpr hz'b
        · rw [hy1] at h2; rw [hx1]
          apply hZF.2.2.2.1 a x₂ hVa (hRmax_trans.1 x₂ b h2).1
          intro z _
          constructor
          · intro hza
            rcases hfwd z hza with ⟨z', hzR, hz'b⟩
            exact (hRmax_mem z x₂ z' b hzR h2).mpr hz'b
          · intro hz2
            rcases hRmax_trans.2.2.2.1 x₂ b z h2 hz2 with ⟨z', hzR, hz'b⟩
            rcases hbwd z' hz'b with ⟨z₂, hz₂R, hz₂a⟩
            have heq : z = z₂ := hRmax_trans.2.2.1 z z₂ z' hzR hz₂R
            exact heq ▸ hz₂a
        · exact hx1.trans hx2.symm
      · rintro x y u (hxy | ⟨rfl, rfl⟩) hux
        · rcases hRmax_trans.2.2.2.1 x y u hxy hux with ⟨u', hu', hu'y⟩
          exact ⟨u', Or.inl hu', hu'y⟩
        · rcases hfwd u hux with ⟨u', hu', hu'b⟩
          exact ⟨u', Or.inl hu', hu'b⟩
      · rintro x y u' (hxy | ⟨rfl, rfl⟩) hu'y
        · rcases hRmax_trans.2.2.2.2 x y u' hxy hu'y with ⟨u, hu, hux⟩
          exact ⟨u, Or.inl hu, hux⟩
        · rcases hbwd u' hu'y with ⟨u, hu, hua⟩
          exact ⟨u, Or.inl hu, hua⟩
    exact ⟨S', cls2_insert hCA hZF.1 hRmax_cls a b, hS', Or.inr ⟨rfl, rfl⟩⟩
  have hMatchVH : ∀ α α' v v' : H.Dom, π α α' → VH α v → VH' α' v' → Rmax v v' := by
    apply Classical.byContradiction
    intro hnot
    -- ρ1 = [V], ρ2 = [π, VH, VH', Rmax] and E at index 4? Let's avoid env5 by using `VH α v` directly
    -- since `VH α v → IsOrd V E α`! No `isOrdForm` needed at all!
    let φ : SOLForm :=
      sEx0 (sEx0 (sEx0 (sAnd (.app2 0 3 2) (sAnd (.app2 1 3 1) (sAnd (.app2 2 2 0) (sNot (.app2 3 1 0)))))))
    have hX_cls : H.Cls1 (fun α => ∃ α' v v', π α α' ∧ VH α v ∧ VH' α' v' ∧ ¬ Rmax v v') := by
      have h := hCA.1 φ (env1 e0) (env1 V) (env4 π VH VH' Rmax)
        (env1_cls1 hZF.1) (env4_cls2 hπc hVH_cls hVH'_cls hRmax_cls)
      have heq : (fun α => SOLSat H (extendEnv (env1 e0) α) (env1 V) (env4 π VH VH' Rmax) φ) =
          (fun α => ∃ α' v v', π α α' ∧ VH α v ∧ VH' α' v' ∧ ¬ Rmax v v') := by
        funext α
        exact propext (by simp [φ, solSat_sEx0, solSat_sAnd, solSat_sNot, SOLSat, extendEnv, env4, env3, env2, env1])
      exact heq ▸ h
    have hex : ∃ α, V α ∧ ∃ α' v v', π α α' ∧ VH α v ∧ VH' α' v' ∧ ¬ Rmax v v' :=
      Classical.byContradiction (fun hne => hnot (fun α α' v v' hπα hv hv' =>
        Classical.byContradiction (fun hnr => hne ⟨α, (hVH.1 α v hv).1.1, α', v, v', hπα, hv, hv', hnr⟩)))
    rcases hZF.2.2.2.2.2.2.2.2.2.2 _ hX_cls hex with ⟨α, _, ⟨α', v, v', hπα, hv, hv', hnr⟩, hαMin⟩
    have hαOrd : IsOrd V E α := (hVH.1 α v hv).1
    have hα'Ord : IsOrd V' E' α' := (hVH'.1 α' v' hv').1
    apply hnr
    apply hRmax_extend v v' (hVH.1 α v hv).2 (hVH'.1 α' v' hv').2
    · intro u huv
      rcases (hVH.2.2.2 α v hv u).mp huv with ⟨hVu, β, hβα, w, hw, hsubu⟩
      have hβOrd : IsOrd V E β := isOrd_mem hCA hZF hαOrd hβα
      rcases hπ.2.1 β hβOrd with ⟨β', hπβ, _⟩
      have hβ'α' : E' β' α' := (hπ.2.2.2 β α β' α' hπβ hπα).mp hβα
      have hβ'Ord : IsOrd V' E' β' := (hπ.1 β β' hπβ).2
      rcases hTotal' β' hβ'Ord with ⟨w', hw'⟩
      have hRww' : Rmax w w' := Classical.byContradiction (fun hn => hαMin β hβα ⟨β', w, w', hπβ, hw, hw', hn⟩)
      let φY : SOLForm := sEx0 (sAnd (.app2 0 0 2) (.app2 1 0 1))
      have hY_cls : H.Cls1 (fun t' => ∃ t, E t u ∧ Rmax t t') := by
        have h := hCA.1 φY (env1 u) (env1 V') (env2 E Rmax) (env1_cls1 hZF'.1) (env2_cls2 hZF.2.1 hRmax_cls)
        have heq : (fun t' => SOLSat H (extendEnv (env1 u) t') (env1 V') (env2 E Rmax) φY) =
            (fun t' => ∃ t, E t u ∧ Rmax t t') := by
          funext t'
          exact propext (by simp [φY, solSat_sEx0, solSat_sAnd, SOLSat, extendEnv, env2, env1])
        exact heq ▸ h
      rcases hZF'.2.2.2.2.2.2.2.2.1 _ hY_cls w' (hVH'.1 β' w' hw').2 with ⟨u', hVu', hu'⟩
      have hRuu' : Rmax u u' := by
        apply hRmax_extend u u' hVu hVu'
        · intro t htu
          have htw : E t w := hsubu t htu
          rcases hRmax_trans.2.2.2.1 w w' t hRww' htw with ⟨t', hRtt', ht'w'⟩
          exact ⟨t', hRtt', (hu' t').mpr ⟨ht'w', t, htu, hRtt'⟩⟩
        · intro t' ht'u'
          rcases ((hu' t').mp ht'u').2 with ⟨t, htu, hRtt'⟩
          exact ⟨t, hRtt', htu⟩
      have hu'v' : E' u' v' := (hVH'.2.2.2 α' v' hv' u').mpr
        ⟨hVu', β', hβ'α', w', hw', fun t' ht'u' => ((hu' t').mp ht'u').1⟩
      exact ⟨u', hRuu', hu'v'⟩
    · intro u' hu'v'
      rcases (hVH'.2.2.2 α' v' hv' u').mp hu'v' with ⟨hVu', β', hβ'α', w', hw', hsubu'⟩
      have hβ'Ord : IsOrd V' E' β' := isOrd_mem hCA hZF' hα'Ord hβ'α'
      rcases hπ.2.2.1 β' hβ'Ord with ⟨β, hπβ, _⟩
      have hβα : E β α := (hπ.2.2.2 β α β' α' hπβ hπα).mpr hβ'α'
      have hβOrd : IsOrd V E β := (hπ.1 β β' hπβ).1
      rcases hTotal β hβOrd with ⟨w, hw⟩
      have hRww' : Rmax w w' := Classical.byContradiction (fun hn => hαMin β hβα ⟨β', w, w', hπβ, hw, hw', hn⟩)
      let φZ : SOLForm := sEx0 (sAnd (.app2 0 0 2) (.app2 1 1 0))
      have hZ_cls : H.Cls1 (fun t => ∃ t', E' t' u' ∧ Rmax t t') := by
        have h := hCA.1 φZ (env1 u') (env1 V) (env2 E' Rmax) (env1_cls1 hZF.1) (env2_cls2 hZF'.2.1 hRmax_cls)
        have heq : (fun t => SOLSat H (extendEnv (env1 u') t) (env1 V) (env2 E' Rmax) φZ) =
            (fun t => ∃ t', E' t' u' ∧ Rmax t t') := by
          funext t
          exact propext (by simp [φZ, solSat_sEx0, solSat_sAnd, SOLSat, extendEnv, env2, env1])
        exact heq ▸ h
      rcases hZF.2.2.2.2.2.2.2.2.1 _ hZ_cls w (hVH.1 β w hw).2 with ⟨u, hVu, hu⟩
      have hRuu' : Rmax u u' := by
        apply hRmax_extend u u' hVu hVu'
        · intro t htu
          rcases ((hu t).mp htu).2 with ⟨t', ht'u', hRtt'⟩
          exact ⟨t', hRtt', ht'u'⟩
        · intro t' ht'u'
          have ht'w' : E' t' w' := hsubu' t' ht'u'
          rcases hRmax_trans.2.2.2.2 w w' t' hRww' ht'w' with ⟨t, hRtt', htw⟩
          exact ⟨t, hRtt', (hu t).mpr ⟨htw, t', ht'u', hRtt'⟩⟩
      have huv : E u v := (hVH.2.2.2 α v hv u).mpr
        ⟨hVu, β, hβα, w, hw, fun t htu => ((hu t).mp htu).1⟩
      exact ⟨u, hRuu', huv⟩
  have hRmax_iso : IsSetIso V E V' E' Rmax := by
    refine ⟨hRmax_trans.1, ?_, ?_, hRmax_mem⟩
    · intro x hVx
      rcases hCover x hVx with ⟨α, v, hv, hxv⟩
      rcases hπ.2.1 α (hVH.1 α v hv).1 with ⟨α', hπα, _⟩
      rcases hTotal' α' (hπ.1 α α' hπα).2 with ⟨v', hv'⟩
      have hRvv' : Rmax v v' := hMatchVH α α' v v' hπα hv hv'
      rcases hRmax_trans.2.2.2.1 v v' x hRvv' hxv with ⟨y, hRxy, _⟩
      exact ⟨y, hRxy, fun y' hRxy' => hRmax_trans.2.1 x y' y hRxy' hRxy⟩
    · intro y hVy
      rcases hCover' y hVy with ⟨α', v', hv', hyv'⟩
      rcases hπ.2.2.1 α' (hVH'.1 α' v' hv').1 with ⟨α, hπα, _⟩
      rcases hTotal α (hπ.1 α α' hπα).1 with ⟨v, hv⟩
      have hRvv' : Rmax v v' := hMatchVH α α' v v' hπα hv hv'
      rcases hRmax_trans.2.2.2.2 v v' y hRvv' hyv' with ⟨x, hRxy, _⟩
      exact ⟨x, hRxy, fun x' hRx'y => hRmax_trans.2.2.1 x' x y hRx'y hRxy⟩
  refine ⟨Rmax, hRmax_cls, hRmax_iso, ?_⟩
  intro R' hR'c hR' x y
  have hR'trans : IsTransIso V E V' E' R' := by
    refine ⟨hR'.1, fun a b₁ b₂ h1 h2 => ?_, fun a₁ a₂ b h1 h2 => ?_, ?_, ?_⟩
    · rcases hR'.2.1 a (hR'.1 a b₁ h1).1 with ⟨b0, _, huniq⟩
      exact (huniq b₁ h1).trans (huniq b₂ h2).symm
    · rcases hR'.2.2.1 b (hR'.1 a₁ b h1).2 with ⟨a0, _, huniq⟩
      exact (huniq a₁ h1).trans (huniq a₂ h2).symm
    · intro a b u hab hua
      rcases hR'.2.1 u (hZF.2.2.1 u a hua).1 with ⟨u', hu', _⟩
      exact ⟨u', hu', (hR'.2.2.2 u a u' b hu' hab).mp hua⟩
    · intro a b u' hab hu'b
      rcases hR'.2.2.1 u' (hZF'.2.2.1 u' b hu'b).1 with ⟨u, hu, _⟩
      exact ⟨u, hu, (hR'.2.2.2 u a u' b hu hab).mpr hu'b⟩
  constructor
  · intro hR'xy
    exact ⟨R', hR'c, hR'trans, hR'xy⟩
  · intro hRmaxxy
    rcases hR'.2.1 x (hRmax_trans.1 x y hRmaxxy).1 with ⟨y', hR'xy', _⟩
    have hRmaxxy' : Rmax x y' := ⟨R', hR'c, hR'trans, hR'xy'⟩
    have heq : y' = y := hRmax_trans.2.1 x y' y hRmaxxy' hRmaxxy
    exact heq ▸ hR'xy'

/-! ## Section 4: First-Order Satisfaction Preservation & External Non-Categoricity -/

private lemma foSat_iso {D₁ D₂ : Type} {V₁ : D₁ → Prop} {E₁ : D₁ → D₁ → Prop}
    {V₂ : D₂ → Prop} {E₂ : D₂ → D₂ → Prop} {R : D₁ → D₂ → Prop}
    (hR : IsSetIso V₁ E₁ V₂ E₂ R) :
    ∀ (φ : FOForm) (k : Nat) (ρ₁ : Nat → D₁) (ρ₂ : Nat → D₂),
      IsFOSentenceAt k φ → (∀ i : Nat, i < k → R (ρ₁ i) (ρ₂ i)) →
      (FOSat V₁ E₁ ρ₁ φ ↔ FOSat V₂ E₂ ρ₂ φ)
  | .eq i j, _, ρ₁, ρ₂, ⟨hi, hj⟩, hρ => by
      simp only [FOSat]
      have hRi : R (ρ₁ i) (ρ₂ i) := hρ i hi
      have hRj : R (ρ₁ j) (ρ₂ j) := hρ j hj
      constructor
      · intro heq
        rw [heq] at hRi
        rcases hR.2.1 (ρ₁ j) (hR.1 _ _ hRj).1 with ⟨y0, _, huniq⟩
        exact (huniq _ hRi).trans (huniq _ hRj).symm
      · intro heq
        rw [heq] at hRi
        rcases hR.2.2.1 (ρ₂ j) (hR.1 _ _ hRj).2 with ⟨x0, _, huniq⟩
        exact (huniq _ hRi).trans (huniq _ hRj).symm
  | .mem i j, _, ρ₁, ρ₂, ⟨hi, hj⟩, hρ => hR.2.2.2 (ρ₁ i) (ρ₁ j) (ρ₂ i) (ρ₂ j) (hρ i hi) (hρ j hj)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .imp φ ψ, k, ρ₁, ρ₂, ⟨hφ, hψ⟩, hρ => by
      simp only [FOSat]
      rw [foSat_iso hR φ k ρ₁ ρ₂ hφ hρ, foSat_iso hR ψ k ρ₁ ρ₂ hψ hρ]
  | .all φ, k, ρ₁, ρ₂, hφ, hρ => by
      simp only [FOSat]
      constructor
      · intro hall y hVy
        rcases hR.2.2.1 y hVy with ⟨x, hRxy, _⟩
        have hVx : V₁ x := (hR.1 x y hRxy).1
        have hρ' : ∀ i : Nat, i < k + 1 → R (extendEnv ρ₁ x i) (extendEnv ρ₂ y i) := by
          intro i hi
          cases i with
          | zero => exact hRxy
          | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)
        exact (foSat_iso hR φ (k + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ y) hφ hρ').mp (hall x hVx)
      · intro hall x hVx
        rcases hR.2.1 x hVx with ⟨y, hRxy, _⟩
        have hVy : V₂ y := (hR.1 x y hRxy).2
        have hρ' : ∀ i : Nat, i < k + 1 → R (extendEnv ρ₁ x i) (extendEnv ρ₂ y i) := by
          intro i hi
          cases i with
          | zero => exact hRxy
          | succ j => exact hρ j (Nat.lt_of_succ_lt_succ hi)
        exact (foSat_iso hR φ (k + 1) (extendEnv ρ₁ x) (extendEnv ρ₂ y) hφ hρ').mpr (hall y hVy)

private lemma foHolds_iso {D₁ D₂ : Type} {V₁ : D₁ → Prop} {E₁ : D₁ → D₁ → Prop}
    {V₂ : D₂ → Prop} {E₂ : D₂ → D₂ → Prop} {R : D₁ → D₂ → Prop}
    (hR : IsSetIso V₁ E₁ V₂ E₂ R) {φ : FOForm} (hφ : IsFOSentenceAt 0 φ) :
    FOHolds V₁ E₁ φ ↔ FOHolds V₂ E₂ φ := by
  constructor
  · intro h1 ρ₂ hρ₂
    let ρ₁ : Nat → D₁ := fun i => Classical.choose (hR.2.2.1 (ρ₂ i) (hρ₂ i))
    have hρ₁ : ∀ i, V₁ (ρ₁ i) := fun i => (hR.1 _ _ (Classical.choose_spec (hR.2.2.1 (ρ₂ i) (hρ₂ i))).1).1
    exact (foSat_iso hR φ 0 ρ₁ ρ₂ hφ (fun i hi => absurd hi (Nat.not_lt_zero i))).mp (h1 ρ₁ hρ₁)
  · intro h2 ρ₁ hρ₁
    let ρ₂ : Nat → D₂ := fun i => Classical.choose (hR.2.1 (ρ₁ i) (hρ₁ i))
    have hρ₂ : ∀ i, V₂ (ρ₂ i) := fun i => (hR.1 _ _ (Classical.choose_spec (hR.2.1 (ρ₁ i) (hρ₁ i))).1).2
    exact (foSat_iso hR φ 0 ρ₁ ρ₂ hφ (fun i hi => absurd hi (Nat.not_lt_zero i))).mpr (h2 ρ₂ hρ₂)

/-! ## Section 5: Concrete Ackermann Hereditarily Finite Model `HFHenkin` -/

private lemma lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private lemma memHF_lt {m n : Nat} (h : memHF m n) : m < n := by
  have hdiv : n / 2 ^ m % 2 = 1 := by
    have htb : n.testBit m = decide (n / 2 ^ m % 2 = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases hrem : (n / 2 ^ m) % 2 with
      | zero => rfl
      | succ k =>
          cases k with
          | zero => rfl
          | succ j =>
              have hlt : (n / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
              omega
    unfold memHF at h
    rw [htb] at h
    exact of_decide_eq_true h
  have hpos : 0 < n / 2 ^ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hdiv; exact Nat.noConfusion hdiv)
  have hle : 2 ^ m ≤ n := (Nat.div_pos_iff (a := n) (b := 2 ^ m)).mp hpos |>.2
  exact Nat.lt_of_lt_of_le (lt_two_pow m) hle

private lemma lt_two_pow_of_testBit_false : ∀ (a z : Nat),
    (∀ u : Nat, a ≤ u → z.testBit u = false) → z < 2 ^ a
  | 0, z, h => by
      have hz0 : z = 0 := Nat.eq_of_testBit_eq (fun u => by rw [h u (Nat.zero_le u), Nat.zero_testBit])
      rw [hz0]
      decide
  | a + 1, z, h => by
      have hhalf : ∀ u : Nat, a ≤ u → (z / 2).testBit u = false := by
        intro u hu
        have h1 := h (u + 1) (Nat.succ_le_succ hu)
        rwa [Nat.testBit_succ] at h1
      have ih : z / 2 < 2 ^ a := lt_two_pow_of_testBit_false a (z / 2) hhalf
      rw [Nat.pow_succ]
      omega

private noncomputable def natSetOf (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      haveI := Classical.propDecidable (P n)
      if P n then natSetOf P n ||| (1 <<< n) else natSetOf P n

private lemma testBit_one_shiftLeft (n z : Nat) :
    (1 <<< n).testBit z = decide (n = z) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private lemma testBit_natSetOf (P : Nat → Prop) : ∀ (N z : Nat),
    (natSetOf P N).testBit z = true ↔ z < N ∧ P z
  | 0, z => by
      simp [natSetOf, Nat.zero_testBit]
  | n + 1, z => by
      classical
      simp only [natSetOf]
      split
      · rename_i hPn
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_natSetOf P n z, testBit_one_shiftLeft]
        constructor
        · rintro (⟨hzn, hPz⟩ | heq)
          · exact ⟨Nat.lt_succ_of_lt hzn, hPz⟩
          · have hnz : n = z := of_decide_eq_true heq
            subst hnz
            exact ⟨Nat.lt_succ_self n, hPn⟩
        · rintro ⟨hzn1, hPz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hzn1 with hlt | rfl
          · exact Or.inl ⟨hlt, hPz⟩
          · exact Or.inr (decide_eq_true rfl)
      · rename_i hnPn
        rw [testBit_natSetOf P n z]
        constructor
        · rintro ⟨hzn, hPz⟩
          exact ⟨Nat.lt_succ_of_lt hzn, hPz⟩
        · rintro ⟨hzn1, hPz⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hzn1 with hlt | rfl
          · exact ⟨hlt, hPz⟩
          · exact False.elim (hnPn hPz)

private lemma exists_bound_nat (f : Nat → Nat) : ∀ k : Nat, ∃ M : Nat, ∀ x : Nat, x < k → f x < M
  | 0 => ⟨0, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | k + 1 => by
      rcases exists_bound_nat f k with ⟨M, hM⟩
      refine ⟨max M (f k + 1), fun x hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact Nat.lt_of_lt_of_le (hM x hlt) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)

private lemma nat_exists_min (X : Nat → Prop) :
    ∀ n : Nat, X n → ∃ m : Nat, X m ∧ ∀ z : Nat, z < m → ¬ X z := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hXn
      exact Classical.byCases
        (fun h : ∃ z, z < n ∧ X z => let ⟨z, hzn, hXz⟩ := h; ih z hzn hXz)
        (fun hn => ⟨n, hXn, fun z hzn hXz => hn ⟨z, hzn, hXz⟩⟩)

private lemma hfHenkin_satisfiesZF2Base : SatisfiesZF2Base HFHenkin (fun _ => True) memHF := by
  dsimp only [SatisfiesZF2Base, HFHenkin, FullHenkinFrame]
  refine ⟨trivial, trivial, fun _ _ _ => ⟨trivial, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Extensionality
    intro x y _ _ hext
    apply Nat.eq_of_testBit_eq
    intro z
    have hiff := hext z trivial
    cases hx : x.testBit z <;> cases hy : y.testBit z
    · rfl
    · exact False.elim (by have := hiff.mpr hy; rw [memHF, hx] at this; exact Bool.noConfusion this)
    · exact False.elim (by have := hiff.mp hx; rw [memHF, hy] at this; exact Bool.noConfusion this)
    · rfl
  · -- Empty Set
    exact ⟨0, trivial, fun z hz => by rw [memHF, Nat.zero_testBit] at hz; exact Bool.noConfusion hz⟩
  · -- Pairing
    intro a b _ _
    refine ⟨natSetOf (fun z => z = a ∨ z = b) (max a b + 1), trivial, fun z => ?_⟩
    rw [memHF, testBit_natSetOf]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _), Or.inl rfl⟩
      · exact ⟨Nat.lt_succ_of_le (Nat.le_max_right _ _), Or.inr rfl⟩
  · -- Union
    intro a _
    refine ⟨natSetOf (fun z => ∃ y, memHF y a ∧ memHF z y) a, trivial, fun z => ?_⟩
    rw [memHF, testBit_natSetOf]
    constructor
    · exact fun h => h.2
    · rintro ⟨y, hya, hzy⟩
      exact ⟨Nat.lt_trans (memHF_lt hzy) (memHF_lt hya), y, hya, hzy⟩
  · -- Power Set
    intro a _
    refine ⟨natSetOf (fun z => ∀ u, memHF u z → memHF u a) (2 ^ a), trivial, fun z _ => ?_⟩
    rw [memHF, testBit_natSetOf]
    constructor
    · exact fun h => h.2
    · intro hsub
      refine ⟨lt_two_pow_of_testBit_false a z (fun u hu => ?_), hsub⟩
      cases hzu : z.testBit u with
      | false => rfl
      | true =>
          have hua : memHF u a := hsub u hzu
          exact False.elim (Nat.not_lt.mpr hu (memHF_lt hua))
  · -- Sep²
    intro X _ a _
    refine ⟨natSetOf (fun z => memHF z a ∧ X z) a, trivial, fun z => ?_⟩
    rw [memHF, testBit_natSetOf]
    exact ⟨fun h => h.2, fun h => ⟨memHF_lt h.1, h⟩⟩
  · -- Rep²
    intro R _ a _ hfun
    classical
    let f : Nat → Nat := fun x => if h : memHF x a then Classical.choose (hfun x h) else 0
    rcases exists_bound_nat f a with ⟨M, hM⟩
    refine ⟨natSetOf (fun y => ∃ x, memHF x a ∧ R x y) M, trivial, fun y => ?_⟩
    rw [memHF, testBit_natSetOf]
    constructor
    · exact fun h => h.2
    · rintro ⟨x, hxa, hRxy⟩
      have hspec := Classical.choose_spec (hfun x hxa)
      have heq : y = f x := by
        simp only [f, hxa, dite_true]
        exact hspec.2.2 y trivial hRxy
      exact ⟨heq ▸ hM x (memHF_lt hxa), x, hxa, hRxy⟩
  · -- Found²
    intro X _ hex
    rcases hex with ⟨x, _, hXx⟩
    rcases nat_exists_min X x hXx with ⟨m, hXm, hmin⟩
    exact ⟨m, trivial, hXm, fun z hzm => hmin z (memHF_lt hzm)⟩

private lemma hfHenkin_not_inf : ¬ SatisfiesInf (fun _ : Nat => True) memHF := by
  rintro ⟨w, _, ⟨e, hew, _⟩, hsucc⟩
  have hge : ∀ k : Nat, ∃ x : Nat, memHF x w ∧ k ≤ x := by
    intro k
    induction k with
    | zero => exact ⟨e, hew, Nat.zero_le e⟩
    | succ k ih =>
        rcases ih with ⟨x, hxw, hkx⟩
        rcases hsucc x hxw with ⟨s, hsw, hs⟩
        have hxs : memHF x s := (hs x).mpr (Or.inr rfl)
        have hlt : x < s := memHF_lt hxs
        exact ⟨s, hsw, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hkx hlt)⟩
  rcases hge w with ⟨x, hxw, hwx⟩
  exact Nat.not_lt.mpr hwx (memHF_lt hxw)

private lemma inf_iso_transfer {D₁ D₂ : Type} {V₁ : D₁ → Prop} {E₁ : D₁ → D₁ → Prop}
    {V₂ : D₂ → Prop} {E₂ : D₂ → D₂ → Prop} {R : D₁ → D₂ → Prop}
    (hR : IsSetIso V₁ E₁ V₂ E₂ R) (hE₁ : ∀ x y, E₁ x y → V₁ x ∧ V₁ y)
    (hE₂ : ∀ x y, E₂ x y → V₂ x ∧ V₂ y) (hInf₂ : SatisfiesInf V₂ E₂) :
    SatisfiesInf V₁ E₁ := by
  rcases hInf₂ with ⟨w₂, hVw₂, ⟨e₂, he₂w₂, he₂empty⟩, hsucc₂⟩
  rcases hR.2.2.1 w₂ hVw₂ with ⟨w₁, hRw, _⟩
  rcases hR.2.2.1 e₂ (hE₂ e₂ w₂ he₂w₂).1 with ⟨e₁, hRe, _⟩
  refine ⟨w₁, (hR.1 w₁ w₂ hRw).1, ⟨e₁, (hR.2.2.2 e₁ w₁ e₂ w₂ hRe hRw).mpr he₂w₂, ?_⟩, ?_⟩
  · intro z₁ hz₁e₁
    rcases hR.2.1 z₁ (hE₁ z₁ e₁ hz₁e₁).1 with ⟨z₂, hRz, _⟩
    exact he₂empty z₂ ((hR.2.2.2 z₁ e₁ z₂ e₂ hRz hRe).mp hz₁e₁)
  · intro x₁ hx₁w₁
    rcases hR.2.1 x₁ (hE₁ x₁ w₁ hx₁w₁).1 with ⟨x₂, hRx, _⟩
    have hx₂w₂ : E₂ x₂ w₂ := (hR.2.2.2 x₁ w₁ x₂ w₂ hRx hRw).mp hx₁w₁
    rcases hsucc₂ x₂ hx₂w₂ with ⟨s₂, hs₂w₂, hs₂⟩
    rcases hR.2.2.1 s₂ (hE₂ s₂ w₂ hs₂w₂).1 with ⟨s₁, hRs, _⟩
    refine ⟨s₁, (hR.2.2.2 s₁ w₁ s₂ w₂ hRs hRw).mpr hs₂w₂, fun z₁ => ?_⟩
    constructor
    · intro hz₁s₁
      rcases hR.2.1 z₁ (hE₁ z₁ s₁ hz₁s₁).1 with ⟨z₂, hRz, _⟩
      rcases (hs₂ z₂).mp ((hR.2.2.2 z₁ s₁ z₂ s₂ hRz hRs).mp hz₁s₁) with hz₂x₂ | rfl
      · exact Or.inl ((hR.2.2.2 z₁ x₁ z₂ x₂ hRz hRx).mpr hz₂x₂)
      · rcases hR.2.2.1 z₂ (hR.1 _ _ hRz).2 with ⟨x0, _, huniq⟩
        exact Or.inr ((huniq z₁ hRz).trans (huniq x₁ hRx).symm)
    · rintro (hz₁x₁ | rfl)
      · rcases hR.2.1 z₁ (hE₁ z₁ x₁ hz₁x₁).1 with ⟨z₂, hRz, _⟩
        have hz₂x₂ : E₂ z₂ x₂ := (hR.2.2.2 z₁ x₁ z₂ x₂ hRz hRx).mp hz₁x₁
        exact (hR.2.2.2 z₁ s₁ z₂ s₂ hRz hRs).mpr ((hs₂ z₂).mpr (Or.inl hz₂x₂))
      · exact (hR.2.2.2 z₁ s₁ x₂ s₂ hRx hRs).mpr ((hs₂ x₂).mpr (Or.inr rfl))

/-! ## Section 6: Final Assembly (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_289190.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Väänänen–Wang Internal Categoricity for `ZF²_base`
    exact internal_categoricity_zf2base
  · -- (1b) Väänänen–Wang Internal Categoricity for `ZFC²`
    intro H hCA V E V' E' hZFC hZFC' hπ
    exact internal_categoricity_zf2base H hCA V E V' E' hZFC.1 hZFC'.1 hπ
  · -- (2) Internal Elementary Equivalence & Single-Henkin-Model Multiverse Obstruction
    intro H hCA V E V' E' hZFC hZFC' hπ φ hφ
    rcases internal_categoricity_zf2base H hCA V E V' E' hZFC.1 hZFC'.1 hπ with ⟨R, _, hR, _⟩
    exact foHolds_iso hR hφ
  · -- (3a) Full Henkin frames satisfy `CA`
    intro D
    exact ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  · -- (3b) External Non-Categoricity across separate Henkin models
    rintro H₁ H₂ V₁ E₁ V₂ E₂ ⟨φ, hφ, h1, h2⟩ ⟨R, hR⟩
    exact h2 ((foHolds_iso hR hφ).mp h1)
  · -- (4) Concrete Ackermann `HFHenkin` instantiation
    refine ⟨⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩,
      hfHenkin_satisfiesZF2Base, hfHenkin_not_inf, ?_, ?_⟩
    · intro V' E' hZF' ⟨π, hπ⟩
      rcases internal_categoricity_zf2base HFHenkin
        ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
        (fun _ => True) memHF V' E' hfHenkin_satisfiesZF2Base hZF' ⟨π, trivial, hπ⟩ with
        ⟨R, _, hR, huniq⟩
      exact ⟨R, hR, fun R' hR' => huniq R' trivial hR'⟩
    · rintro H V E hZFC ⟨R, hR⟩
      exact hfHenkin_not_inf (inf_iso_transfer hR (fun _ _ _ => ⟨trivial, trivial⟩) hZFC.1.2.2.1 hZFC.2.1)
