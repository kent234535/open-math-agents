import OMAStatements.S_mo_277680

namespace OMA.P_mo_277680

open OMA.S_mo_277680

-- Part 1: Balmer's universal property
private lemma balmer_prime_is_prime (K : TTCategory) (X : Type) (σ : SupportDatum K X) (x : X) :
    IsPrimeIdeal K (balmerPrime K σ x) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact σ.supp_zero x
  · intro a b hr hb
    cases ha : σ.supp a x with
    | false => exact ha
    | true =>
      have hbt := σ.supp_retract x hr ha
      rw [hb] at hbt
      cases hbt
  · intro a ha
    change σ.supp (K.shift a) x = false
    rw [σ.supp_shift]
    exact ha
  · intro a ha
    change σ.supp (K.unshift a) x = false
    rw [σ.supp_unshift]
    exact ha
  · intro a b ha hb
    change σ.supp (K.oplus a b) x = false
    rw [σ.supp_oplus, ha, hb]
    rfl
  · intro a b c htri ha hc
    cases hb : σ.supp b x with
    | false => exact hb
    | true =>
      rcases σ.supp_tri x htri hb with hat | hct
      · rw [ha] at hat; cases hat
      · rw [hc] at hct; cases hct
  · intro a b ha
    change σ.supp (K.tensor a b) x = false
    rw [σ.supp_tensor, ha]
    rfl
  · intro a b hb
    change σ.supp (K.tensor a b) x = false
    rw [σ.supp_tensor, hb, Bool.and_false]
  · intro hunit
    change σ.supp K.unit x = false at hunit
    rw [σ.supp_unit] at hunit
    cases hunit
  · intro a b hab
    change σ.supp (K.tensor a b) x = false at hab
    rw [σ.supp_tensor] at hab
    cases ha : σ.supp a x with
    | false => exact Or.inl ha
    | true =>
      rw [ha, Bool.true_and] at hab
      exact Or.inr hab

private lemma balmer_closed_iff (K : TTCategory) (X : Type) (σ : SupportDatum K X)
    (x : X) (a : K.Obj) :
    balmerClosed K a (balmerPrime K σ x) ↔ σ.supp a x = true := by
  unfold balmerClosed balmerPrime
  constructor
  · intro h
    cases ha : σ.supp a x with
    | false => exact absurd ha h
    | true => rfl
  · intro h hf
    rw [h] at hf
    cases hf

-- Part 2: Constructible separation kills non-trivial specialization
private lemma constructible_incomparable (K : TTCategory) (X : Type) (σ : SupportDatum K X)
    (hsep : ∀ x y : X, x ≠ y → ∃ a, σ.supp a x = true ∧ σ.supp a y = false)
    (x y : X) (hxy : x ≠ y) :
    ¬ (∀ a, balmerPrime K σ x a → balmerPrime K σ y a) := by
  intro hsub
  rcases hsep y x (fun h => hxy h.symm) with ⟨a, hay, hax⟩
  have hyf : σ.supp a y = false := hsub a hax
  rw [hay] at hyf
  cases hyf

-- Part 3: Classification of prime ideals for finite classifying support with point complements
private lemma exists_tensor_avoiding (K : TTCategory) {X : Type} (σ : SupportDatum K X)
    (hcomp : ∀ x : X, ∃ c : K.Obj, ∀ y : X, σ.supp c y = false ↔ y = x)
    (P : K.Obj → Prop) (hP : IsPrimeIdeal K P) :
    ∀ l : List X,
      ∃ t : K.Obj, (∀ x, x ∈ l → σ.supp t x = false) ∧
        (P t → ∃ x, x ∈ l ∧ ∃ c : K.Obj, (∀ y, σ.supp c y = false ↔ y = x) ∧ P c) := by
  intro l
  induction l with
  | nil =>
    refine ⟨K.unit, ?_, ?_⟩
    · intro x hx; cases hx
    · intro hPu; exact absurd hPu hP.proper
  | cons x xs ih =>
    rcases hcomp x with ⟨c, hc⟩
    rcases ih with ⟨t, ht_supp, ht_prime⟩
    refine ⟨K.tensor c t, ?_, ?_⟩
    · intro y hy
      rw [σ.supp_tensor]
      cases hy with
      | head =>
        have hcx : σ.supp c x = false := (hc x).mpr rfl
        rw [hcx]
        rfl
      | tail _ hmem =>
        rw [ht_supp y hmem, Bool.and_false]
    · intro hPct
      rcases hP.prime hPct with hPc | hPt
      · exact ⟨x, List.Mem.head xs, c, hc, hPc⟩
      · rcases ht_prime hPt with ⟨x', hx', c', hc', hPc'⟩
        exact ⟨x', List.Mem.tail x hx', c', hc', hPc'⟩

private lemma classify_primes (K : TTCategory) (X : Type) (σ : SupportDatum K X) (pts : List X)
    (hpts : ∀ x : X, x ∈ pts)
    (hclass : ∀ {a b : K.Obj}, (∀ x, σ.supp a x = true → σ.supp b x = true) →
      ∀ I, IsThickTensorIdeal K I → I b → I a)
    (hcomp : ∀ x : X, ∃ c : K.Obj, ∀ y : X, σ.supp c y = false ↔ y = x)
    (P : K.Obj → Prop) (hP : IsPrimeIdeal K P) :
    ∃ x : X, (∀ a, P a ↔ balmerPrime K σ x a) ∧
      (∀ y : X, (∀ a, P a ↔ balmerPrime K σ y a) → y = x) := by
  rcases exists_tensor_avoiding K σ hcomp P hP pts with ⟨t, ht_supp, ht_prime⟩
  have hPt : P t := by
    apply hclass (b := K.zero) _ P hP.ideal hP.ideal.zero_mem
    intro x htx
    have htf := ht_supp x (hpts x)
    rw [htf] at htx
    cases htx
  rcases ht_prime hPt with ⟨x, _, c, hc, hPc⟩
  refine ⟨x, ?_, ?_⟩
  · intro a
    constructor
    · intro hPa
      change σ.supp a x = false
      cases hax : σ.supp a x with
      | false => rfl
      | true =>
        have hPac : P (K.oplus a c) := hP.ideal.oplus_closed hPa hPc
        have hPu : P K.unit := by
          apply hclass (b := K.oplus a c) _ P hP.ideal hPac
          intro y _
          rw [σ.supp_oplus]
          cases hcy : σ.supp c y with
          | true => rw [Bool.or_true]
          | false =>
            have hyx : y = x := (hc y).mp hcy
            subst hyx
            rw [hax]
            rfl
        exact absurd hPu hP.proper
    · intro hax
      change σ.supp a x = false at hax
      apply hclass (b := c) _ P hP.ideal hPc
      intro y hay
      cases hcy : σ.supp c y with
      | true => rfl
      | false =>
        have hyx : y = x := (hc y).mp hcy
        subst hyx
        rw [hax] at hay
        cases hay
  · intro y hy
    rcases hcomp y with ⟨cy, hcy⟩
    have hPcy : P cy := (hy cy).mpr ((hcy y).mpr rfl)
    have hcyx : σ.supp cy x = false := by
      cases h : σ.supp cy x with
      | false => rfl
      | true =>
        have hPacy : P (K.oplus cy c) := hP.ideal.oplus_closed hPcy hPc
        have hPu : P K.unit := by
          apply hclass (b := K.oplus cy c) _ P hP.ideal hPacy
          intro z _
          rw [σ.supp_oplus]
          cases hcz : σ.supp c z with
          | true => rw [Bool.or_true]
          | false =>
            have hzx : z = x := (hc z).mp hcz
            subst hzx
            rw [h]
            rfl
        exact absurd hPu hP.proper
    exact ((hcy x).mp hcyx).symm

-- Part 4: Explicit point model (X = pt)
private def K_pt : TTCategory where
  Obj := Bool
  zero := false
  unit := true
  oplus := fun a b => a || b
  shift := fun a => a
  unshift := fun a => a
  tensor := fun a b => a && b
  isTri := fun a b c =>
    (b = true → a = true ∨ c = true) ∧
    (a = true → b = true ∨ c = true) ∧
    (c = true → a = true ∨ b = true)
  isRetract := fun a b => a = true → b = true
  tri_rotate := fun ⟨h1, h2, h3⟩ => ⟨fun hc => (h3 hc).symm, fun hb => (h1 hb).symm, h2⟩
  tri_rotate_inv := fun ⟨h1, h2, h3⟩ => ⟨fun ha => (h2 ha).symm, h3, fun hb => (h1 hb).symm⟩
  retract_refl := fun _ h => h
  retract_oplus_left := fun a b ha => by rw [ha]; rfl
  retract_oplus_right := fun a b hb => by rw [hb, Bool.or_true]
  tensor_comm_retract := fun a b h => by rw [Bool.and_comm]; exact h
  tensor_unit_retract := fun _ h => h

private lemma point_case_unique :
    ∃ K : TTCategory,
      ∃ P₀ : K.Obj → Prop, IsPrimeIdeal K P₀ ∧
        ∀ P : K.Obj → Prop, IsPrimeIdeal K P → ∀ a, P a ↔ P₀ a := by
  refine ⟨K_pt, fun a => a = false, ?_, ?_⟩
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro a b hr hb
      cases a with
      | false => rfl
      | true =>
        have := hr rfl
        rw [hb] at this
        cases this
    · intro _ ha; exact ha
    · intro _ ha; exact ha
    · intro a b ha hb; rw [ha, hb]; rfl
    · intro a b c ⟨h1, _, _⟩ ha hc
      cases b with
      | false => rfl
      | true =>
        rcases h1 rfl with hat | hct
        · rw [ha] at hat; cases hat
        · rw [hc] at hct; cases hct
    · intro (a : Bool) (b : Bool) ha; change (a && b) = false; rw [ha]; rfl
    · intro (a : Bool) (b : Bool) hb; change (a && b) = false; rw [hb, Bool.and_false]
    · intro h; cases h
    · intro (a : Bool) (b : Bool) hab
      change (a && b) = false at hab
      cases a with
      | false => exact Or.inl rfl
      | true => rw [Bool.true_and] at hab; exact Or.inr hab
  · intro P hP a
    cases a with
    | false => exact ⟨fun _ => rfl, fun _ => hP.ideal.zero_mem⟩
    | true => exact ⟨fun h => absurd h hP.proper, fun h => by cases h⟩

-- Part 5a: Two-stratum constructible model (D_h^b(D_X))
private def K_Dmod : TTCategory where
  Obj := Bool × Bool
  zero := (false, false)
  unit := (true, true)
  oplus := fun a b => (a.1 || b.1, a.2 || b.2)
  shift := fun a => a
  unshift := fun a => a
  tensor := fun a b => (a.1 && b.1, a.2 && b.2)
  isTri := fun a b c =>
    ((b.1 = true → a.1 = true ∨ c.1 = true) ∧
     (a.1 = true → b.1 = true ∨ c.1 = true) ∧
     (c.1 = true → a.1 = true ∨ b.1 = true)) ∧
    ((b.2 = true → a.2 = true ∨ c.2 = true) ∧
     (a.2 = true → b.2 = true ∨ c.2 = true) ∧
     (c.2 = true → a.2 = true ∨ b.2 = true))
  isRetract := fun a b => (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
  tri_rotate := fun ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩ =>
    ⟨⟨fun hc => (h3 hc).symm, fun hb => (h1 hb).symm, h2⟩, ⟨fun hc => (g3 hc).symm, fun hb => (g1 hb).symm, g2⟩⟩
  tri_rotate_inv := fun ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩ =>
    ⟨⟨fun ha => (h2 ha).symm, h3, fun hb => (h1 hb).symm⟩, ⟨fun ha => (g2 ha).symm, g3, fun hb => (g1 hb).symm⟩⟩
  retract_refl := fun _ => ⟨fun h => h, fun h => h⟩
  retract_oplus_left := fun a b =>
    ⟨fun h => by change (a.1 || b.1) = true; rw [h]; rfl,
     fun h => by change (a.2 || b.2) = true; rw [h]; rfl⟩
  retract_oplus_right := fun a b =>
    ⟨fun h => by change (a.1 || b.1) = true; rw [h, Bool.or_true],
     fun h => by change (a.2 || b.2) = true; rw [h, Bool.or_true]⟩
  tensor_comm_retract := fun a b =>
    ⟨fun h => by change (b.1 && a.1) = true; rw [Bool.and_comm]; exact h,
     fun h => by change (b.2 && a.2) = true; rw [Bool.and_comm]; exact h⟩
  tensor_unit_retract := fun _ => ⟨fun h => h, fun h => h⟩

private def σ_Dmod : SupportDatum K_Dmod Bool where
  supp := fun a x => if x then a.2 else a.1
  supp_zero := fun x => by cases x <;> rfl
  supp_unit := fun x => by cases x <;> rfl
  supp_shift := fun _ _ => rfl
  supp_unshift := fun _ _ => rfl
  supp_oplus := fun _ _ x => by cases x <;> rfl
  supp_retract := fun x hr ha => by
    cases x with
    | false => exact hr.1 ha
    | true => exact hr.2 ha
  supp_tri := fun x htri hb => by
    cases x with
    | false => exact htri.1.1 hb
    | true => exact htri.2.1 hb
  supp_tensor := fun _ _ x => by cases x <;> rfl

-- Part 5b: Two-stratum Zariski model (D^perf on Sierpinski space)
private abbrev ZarObj : Type := { s : Bool × Bool // s.1 = true → s.2 = true }

private def K_Perf : TTCategory where
  Obj := ZarObj
  zero := ⟨(false, false), fun h => by cases h⟩
  unit := ⟨(true, true), fun _ => rfl⟩
  oplus := fun a b => ⟨(a.val.1 || b.val.1, a.val.2 || b.val.2), by
    intro h
    cases ha : a.val.1 with
    | true => rw [a.property ha]; rfl
    | false =>
      rw [ha, Bool.false_or] at h
      rw [b.property h, Bool.or_true]⟩
  shift := fun a => a
  unshift := fun a => a
  tensor := fun a b => ⟨(a.val.1 && b.val.1, a.val.2 && b.val.2), by
    intro h
    cases ha : a.val.1 with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha, Bool.true_and] at h
      rw [a.property ha, b.property h]
      rfl⟩
  isTri := fun a b c =>
    ((b.val.1 = true → a.val.1 = true ∨ c.val.1 = true) ∧
     (a.val.1 = true → b.val.1 = true ∨ c.val.1 = true) ∧
     (c.val.1 = true → a.val.1 = true ∨ b.val.1 = true)) ∧
    ((b.val.2 = true → a.val.2 = true ∨ c.val.2 = true) ∧
     (a.val.2 = true → b.val.2 = true ∨ c.val.2 = true) ∧
     (c.val.2 = true → a.val.2 = true ∨ b.val.2 = true))
  isRetract := fun a b =>
    (a.val.1 = true → b.val.1 = true) ∧ (a.val.2 = true → b.val.2 = true)
  tri_rotate := fun ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩ =>
    ⟨⟨fun hc => (h3 hc).symm, fun hb => (h1 hb).symm, h2⟩, ⟨fun hc => (g3 hc).symm, fun hb => (g1 hb).symm, g2⟩⟩
  tri_rotate_inv := fun ⟨⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩ =>
    ⟨⟨fun ha => (h2 ha).symm, h3, fun hb => (h1 hb).symm⟩, ⟨fun ha => (g2 ha).symm, g3, fun hb => (g1 hb).symm⟩⟩
  retract_refl := fun _ => ⟨fun h => h, fun h => h⟩
  retract_oplus_left := fun a b =>
    ⟨fun h => by change (a.val.1 || b.val.1) = true; rw [h]; rfl,
     fun h => by change (a.val.2 || b.val.2) = true; rw [h]; rfl⟩
  retract_oplus_right := fun a b =>
    ⟨fun h => by change (a.val.1 || b.val.1) = true; rw [h, Bool.or_true],
     fun h => by change (a.val.2 || b.val.2) = true; rw [h, Bool.or_true]⟩
  tensor_comm_retract := fun a b =>
    ⟨fun h => by change (b.val.1 && a.val.1) = true; rw [Bool.and_comm]; exact h,
     fun h => by change (b.val.2 && a.val.2) = true; rw [Bool.and_comm]; exact h⟩
  tensor_unit_retract := fun _ => ⟨fun h => h, fun h => h⟩

private def σ_Perf : SupportDatum K_Perf Bool where
  supp := fun a x => if x then a.val.2 else a.val.1
  supp_zero := fun x => by cases x <;> rfl
  supp_unit := fun x => by cases x <;> rfl
  supp_shift := fun _ _ => rfl
  supp_unshift := fun _ _ => rfl
  supp_oplus := fun _ _ x => by cases x <;> rfl
  supp_retract := fun x hr ha => by
    cases x with
    | false => exact hr.1 ha
    | true => exact hr.2 ha
  supp_tri := fun x htri hb => by
    cases x with
    | false => exact htri.1.1 hb
    | true => exact htri.2.1 hb
  supp_tensor := fun _ _ x => by cases x <;> rfl

private lemma two_stratum_contrast :
    ∃ (K₁ K₂ : TTCategory),
      (∃ P_U P_Z : K₁.Obj → Prop,
        IsPrimeIdeal K₁ P_U ∧ IsPrimeIdeal K₁ P_Z ∧
        ¬ (∀ a, P_U a → P_Z a) ∧ ¬ (∀ a, P_Z a → P_U a) ∧
        ∀ P : K₁.Obj → Prop, IsPrimeIdeal K₁ P →
          (∀ a, P a ↔ P_U a) ∨ (∀ a, P a ↔ P_Z a)) ∧
      (∃ Q_U Q_Z : K₂.Obj → Prop,
        IsPrimeIdeal K₂ Q_U ∧ IsPrimeIdeal K₂ Q_Z ∧
        (∀ a, Q_U a → Q_Z a) ∧ (∃ a, Q_Z a ∧ ¬ Q_U a)) := by
  refine ⟨K_Dmod, K_Perf, ?_, ?_⟩
  · refine ⟨balmerPrime K_Dmod σ_Dmod false, balmerPrime K_Dmod σ_Dmod true,
      balmer_prime_is_prime K_Dmod Bool σ_Dmod false,
      balmer_prime_is_prime K_Dmod Bool σ_Dmod true, ?_, ?_, ?_⟩
    · intro hsub
      have h := hsub (false, true) rfl
      cases h
    · intro hsub
      have h := hsub (true, false) rfl
      cases h
    · intro P hP
      have hclass : ∀ {a b : K_Dmod.Obj},
          (∀ x, σ_Dmod.supp a x = true → σ_Dmod.supp b x = true) →
          ∀ I, IsThickTensorIdeal K_Dmod I → I b → I a := by
        intro a b hsub I hI hIb
        exact hI.retract_closed ⟨hsub false, hsub true⟩ hIb
      have hcomp : ∀ x : Bool, ∃ c : K_Dmod.Obj, ∀ y : Bool, σ_Dmod.supp c y = false ↔ y = x := by
        intro x
        cases x with
        | false =>
          refine ⟨(false, true), fun y => ?_⟩
          cases y <;> simp [σ_Dmod]
        | true =>
          refine ⟨(true, false), fun y => ?_⟩
          cases y <;> simp [σ_Dmod]
      have hpts : ∀ x : Bool, x ∈ ([false, true] : List Bool) := by
        intro x
        cases x with
        | false => exact List.Mem.head [true]
        | true => exact List.Mem.tail false (List.Mem.head [])
      rcases classify_primes K_Dmod Bool σ_Dmod [false, true] hpts hclass hcomp P hP with
        ⟨x, hx, _⟩
      cases x with
      | false => exact Or.inl hx
      | true => exact Or.inr hx
  · refine ⟨balmerPrime K_Perf σ_Perf true, balmerPrime K_Perf σ_Perf false,
      balmer_prime_is_prime K_Perf Bool σ_Perf true,
      balmer_prime_is_prime K_Perf Bool σ_Perf false, ?_, ?_⟩
    · intro a ha
      change a.val.2 = false at ha
      change a.val.1 = false
      cases h1 : a.val.1 with
      | false => rfl
      | true =>
        have h2 := a.property h1
        rw [ha] at h2
        cases h2
    · refine ⟨⟨(false, true), fun h => by cases h⟩, rfl, fun h => by cases h⟩

end OMA.P_mo_277680

theorem OMA.solution : type_of% @OMA.S_mo_277680.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K X σ x
    exact ⟨OMA.P_mo_277680.balmer_prime_is_prime K X σ x,
      OMA.P_mo_277680.balmer_closed_iff K X σ x⟩
  · intro K X σ hsep x y hxy
    exact OMA.P_mo_277680.constructible_incomparable K X σ hsep x y hxy
  · intro K X σ pts hpts hclass hcomp P hP
    exact OMA.P_mo_277680.classify_primes K X σ pts hpts hclass hcomp P hP
  · exact OMA.P_mo_277680.point_case_unique
  · exact OMA.P_mo_277680.two_stratum_contrast
