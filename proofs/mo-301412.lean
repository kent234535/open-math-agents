import OMAStatements.S_mo_301412

/-!
# Proof of MathOverflow 301412: Representability of torsors and exact sequence of group schemes

We prove `OMA.S_mo_301412.main` in five stages:
1. Grothendieck topology utilities (monotonicity, intersection of covering sieves, sheaf
   separatedness) and group-sheaf kernel normality (`F = ker π ◁ G`).
2. Explicit construction of the quotient sheaf `Q = P / F` as the sheaf of local `F`-orbits
   of `P` (with restriction, gluing, and canonical projection `q : P → Q`).
3. Construction of the right `H`-action on `Q` and proof that `Q` is an `H`-torsor over `e`.
4. Proof that `q : P → Q` equips `P` with the structure of an `F`-torsor over `Q`.
5. Assembly: represent `Q` by `T : C.Obj` via Hypothesis 1, then represent `P` via
   Hypothesis 2 applied to `P → Q ≅ y(T)`.
-/

namespace OMA.P_mo_301412

open OMA.S_mo_301412

universe u

/-! ## Section 1: Grothendieck topology, sheaf separatedness, and group-sheaf utilities -/

private lemma sieve_ext {C : SiteCat.{u}} {U : C.Obj} {S₁ S₂ : Sieve C U}
    (h : ∀ {V : C.Obj} (f : C.Hom V U), S₁.mem f ↔ S₂.mem f) : S₁ = S₂ := by
  cases S₁; cases S₂
  congr
  funext V f
  exact propext (h f)

private lemma cov_mono {C : SiteCat.{u}} {J : GrothendieckTopology C} {U : C.Obj}
    {S R : Sieve C U} (hS : J.cov U S)
    (hsub : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → R.mem f) : J.cov U R := by
  refine J.cov_trans hS (fun f hf => ?_)
  have heq : pullbackSieve C R f = topSieve C _ := by
    apply sieve_ext
    intro W u
    exact ⟨fun _ => trivial, fun _ => hsub (C.comp f u) (S.down u hf)⟩
  rw [heq]
  exact J.cov_top _

private def interSieve {C : SiteCat.{u}} {U : C.Obj} (S₁ S₂ : Sieve C U) : Sieve C U where
  mem f := S₁.mem f ∧ S₂.mem f
  down u hf := ⟨S₁.down u hf.1, S₂.down u hf.2⟩

private lemma cov_inter {C : SiteCat.{u}} {J : GrothendieckTopology C} {U : C.Obj}
    {S₁ S₂ : Sieve C U} (h₁ : J.cov U S₁) (h₂ : J.cov U S₂) :
    J.cov U (interSieve S₁ S₂) := by
  refine J.cov_trans h₁ (fun f hf => ?_)
  have heq : pullbackSieve C (interSieve S₁ S₂) f = pullbackSieve C S₂ f := by
    apply sieve_ext
    intro W u
    exact ⟨fun h => h.2, fun h => ⟨S₁.down u hf, h⟩⟩
  rw [heq]
  exact J.cov_pullback f h₂

private lemma sheaf_sep {C : SiteCat.{u}} {J : GrothendieckTopology C} (X : Sheaf J)
    {U : C.Obj} {S : Sieve C U} (hS : J.cov U S) {s₁ s₂ : X.sec U}
    (h : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → X.res f s₁ = X.res f s₂) : s₁ = s₂ := by
  have hmatch : ∀ {V W : C.Obj} (f : C.Hom V U) (_ : S.mem f) (u : C.Hom W V),
      X.res u (X.res f s₂) = X.res (C.comp f u) s₂ :=
    fun f _ u => (X.res_comp u f s₂).symm
  obtain ⟨s, _, huniq⟩ := X.glue S hS (fun f _ => X.res f s₂) hmatch
  have h1 : s₁ = s := huniq s₁ (fun f hf => h f hf)
  have h2 : s₂ = s := huniq s₂ (fun _ _ => rfl)
  exact h1.trans h2.symm

private lemma group_mul_left_cancel {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (G : GroupSheaf J) {U : C.Obj} {a b c : G.toSheaf.sec U}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private lemma group_inv_mul_cancel_left {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (G : GroupSheaf J) {U : C.Obj} (a b : G.toSheaf.sec U) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

private lemma group_mul_inv_cancel_left {C : SiteCat.{u}} {J : GrothendieckTopology C}
    (G : GroupSheaf J) {U : C.Obj} (a b : G.toSheaf.sec U) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private lemma π_map_ι {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    {U : C.Obj} (a : F.toSheaf.sec U) : E.π.map (E.ι.map a) = H.one U :=
  (E.exact (E.ι.map a)).mpr ⟨a, rfl⟩

private lemma torsor_act_cancel_left {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {G : GroupSheaf J} {X : Sheaf J} (P : TorsorOver G X)
    {U : C.Obj} {x : P.total.sec U} {g₁ g₂ : G.toSheaf.sec U}
    (h : P.act x g₁ = P.act x g₂) : g₁ = g₂ := by
  have hproj : P.proj.map x = P.proj.map (P.act x g₂) := (P.proj_act x g₂).symm
  obtain ⟨g, _, huniq⟩ := P.simply_trans x (P.act x g₂) hproj
  exact (huniq g₁ h).trans (huniq g₂ rfl).symm

/-! ## Section 2: Explicit construction of the quotient sheaf `Q = P / F` -/

/-- A local `F`-orbit of `P` over `U`: a subsheaf of `P|_U` that is locally inhabited and
consists of a single `F`-orbit wherever it is inhabited. -/
private structure LocalOrbit {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) (U : C.Obj) : Type (u + 1) where
  mem : ∀ {V : C.Obj}, C.Hom V U → P.total.sec V → Prop
  down : ∀ {V W : C.Obj} {f : C.Hom V U} {x : P.total.sec V} (u : C.Hom W V),
    mem f x → mem (C.comp f u) (P.total.res u x)
  local_mem : ∀ {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) (S : Sieve C V),
    J.cov V S →
    (∀ {W : C.Obj} (u : C.Hom W V), S.mem u → mem (C.comp f u) (P.total.res u x)) →
    mem f x
  orbit : ∀ {V : C.Obj} (f : C.Hom V U) {x y : P.total.sec V},
    mem f x → (mem f y ↔ ∃ a : F.toSheaf.sec V, P.act x (E.ι.map a) = y)
  loc_inh :
    J.cov U
      { mem := fun {V} f => ∃ x : P.total.sec V, mem f x
        down := fun {_ _} {_} u ⟨x, hx⟩ => ⟨P.total.res u x, down u hx⟩ }

private lemma LocalOrbit.ext {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U : C.Obj}
    {O₁ O₂ : LocalOrbit E P U}
    (h : ∀ {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V), O₁.mem f x ↔ O₂.mem f x) :
    O₁ = O₂ := by
  cases O₁; cases O₂
  congr
  funext V f x
  exact propext (h f x)

private def LocalOrbit.inhSieve {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U : C.Obj} (O : LocalOrbit E P U) : Sieve C U where
  mem f := ∃ x : P.total.sec _, O.mem f x
  down u := fun ⟨x, hx⟩ => ⟨P.total.res u x, O.down u hx⟩

private def LocalOrbit.res {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U W : C.Obj}
    (g : C.Hom W U) (O : LocalOrbit E P U) : LocalOrbit E P W where
  mem f x := O.mem (C.comp g f) x
  down u hx := C.comp_assoc g _ u ▸ O.down u hx
  local_mem f x S hS h :=
    O.local_mem (C.comp g f) x S hS (fun u hu => C.comp_assoc g f u ▸ h u hu)
  orbit {_} f {_ _} hx := O.orbit (C.comp g f) hx
  loc_inh := J.cov_pullback g O.loc_inh

private lemma mem_cast {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U W : C.Obj} {S : Sieve C U}
    (O : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → LocalOrbit E P V)
    {f₁ f₂ : C.Hom W U} (h : f₁ = f₂) {hf₁ : S.mem f₁} {hf₂ : S.mem f₂}
    {y : P.total.sec W} (hm : (O f₁ hf₁).mem (C.id W) y) :
    (O f₂ hf₂).mem (C.id W) y := by
  subst h; exact hm

private def LocalOrbit.glueObj {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj} (S : Sieve C U) (hS : J.cov U S)
    (O : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → LocalOrbit E P V)
    (hmatch : ∀ {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f) (u : C.Hom W V),
      LocalOrbit.res u (O f hf) = O (C.comp f u) (S.down u hf)) :
    LocalOrbit E P U where
  mem {V} f x :=
    ∀ {W : C.Obj} (u : C.Hom W V) (hfu : S.mem (C.comp f u)),
      (O (C.comp f u) hfu).mem (C.id W) (P.total.res u x)
  down {V W} {f} {x} u hx := fun {Z} w hfw => by
    have h1 := hx (C.comp u w) (C.comp_assoc f u w ▸ hfw)
    rw [← P.total.res_comp]
    exact mem_cast O (C.comp_assoc f u w).symm h1
  local_mem {V} f x T hT h := fun {W} u hfu => by
    apply (O (C.comp f u) hfu).local_mem (C.id W) (P.total.res u x) (pullbackSieve C T u)
      (J.cov_pullback u hT)
    intro Z w hw
    have h1 := h (C.comp u w) hw (C.id Z) (by
      have : C.comp (C.comp f (C.comp u w)) (C.id Z) = C.comp (C.comp f u) w := by
        rw [C.comp_id, C.comp_assoc]
      rw [this]
      exact S.down w hfu)
    have hEq := hmatch (C.comp f u) hfu w
    have hmem : (LocalOrbit.res w (O (C.comp f u) hfu)).mem (C.id Z)
        (P.total.res w (P.total.res u x)) := by
      rw [hEq]
      have hres : P.total.res w (P.total.res u x) = P.total.res (C.id Z) (P.total.res (C.comp u w) x) := by
        rw [P.total.res_id, P.total.res_comp]
      rw [hres]
      have hc : C.comp (C.comp f (C.comp u w)) (C.id Z) = C.comp (C.comp f u) w := by
        rw [C.comp_id, C.comp_assoc]
      exact mem_cast O hc h1
    change (O (C.comp f u) hfu).mem (C.comp w (C.id Z)) (P.total.res w (P.total.res u x)) at hmem
    rw [C.comp_id] at hmem
    rw [C.id_comp]
    exact hmem
  orbit {V} f {x y} hx := by
    constructor
    · intro hy
      obtain ⟨g, hg, _⟩ := P.simply_trans x y rfl
      have hπ1 : E.π.map g = H.one V := by
        apply sheaf_sep H.toSheaf (J.cov_pullback f hS)
        intro W u hu
        have hxu := hx u hu
        have hyu := hy u hu
        obtain ⟨a, ha⟩ := ((O (C.comp f u) hu).orbit (C.id W) hxu).mp hyu
        have hgu : G.toSheaf.res u g = E.ι.map a := by
          apply torsor_act_cancel_left P (x := P.total.res u x)
          rw [← P.act_res, hg, ha]
        rw [← E.π.nat, hgu, π_map_ι E a, H.res_one]
      obtain ⟨a, ha⟩ := (E.exact g).mp hπ1
      exact ⟨a, ha.symm ▸ hg⟩
    · rintro ⟨a, rfl⟩ W u hfu
      have hxu := hx u hfu
      rw [P.act_res, ← E.ι.nat]
      exact ((O (C.comp f u) hfu).orbit (C.id W) hxu).mpr ⟨F.toSheaf.res u a, rfl⟩
  loc_inh := by
    refine J.cov_trans hS (fun {V} f hf => ?_)
    refine cov_mono (O f hf).loc_inh (fun {W} u ⟨x, hx⟩ => ?_)
    refine ⟨x, fun {Z} w hfw => ?_⟩
    have hEq := hmatch f hf (C.comp u w)
    have h1 : (LocalOrbit.res (C.comp u w) (O f hf)).mem (C.id Z) (P.total.res w x) := by
      change (O f hf).mem (C.comp (C.comp u w) (C.id Z)) (P.total.res w x)
      rw [C.comp_id]
      exact (O f hf).down w hx
    rw [hEq] at h1
    exact mem_cast O (C.comp_assoc f u w).symm h1

private def quotientSheaf {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) : Sheaf J where
  sec U := LocalOrbit E P U
  res g O := LocalOrbit.res g O
  res_id O := by
    apply LocalOrbit.ext
    intro V f x
    change O.mem (C.comp (C.id _) f) x ↔ O.mem f x
    rw [C.id_comp]
  res_comp g f O := by
    apply LocalOrbit.ext
    intro Z h x
    change O.mem (C.comp (C.comp f g) h) x ↔ O.mem (C.comp f (C.comp g h)) x
    rw [C.comp_assoc]
  glue {U} S hS O hmatch := by
    let Og := LocalOrbit.glueObj E P S hS O hmatch
    refine ⟨Og, ?_, ?_⟩
    · intro V f hf
      apply LocalOrbit.ext
      intro W u x
      constructor
      · intro h
        have h1 := h (C.id W) (by
          have : C.comp (C.comp f u) (C.id W) = C.comp f u := C.comp_id _
          rw [this]; exact S.down u hf)
        have hEq := hmatch f hf u
        have h2 : (LocalOrbit.res u (O f hf)).mem (C.id W) (P.total.res (C.id W) x) := by
          rw [hEq]
          exact mem_cast O (C.comp_id (C.comp f u)) h1
        change (O f hf).mem (C.comp u (C.id W)) (P.total.res (C.id W) x) at h2
        rw [C.comp_id, P.total.res_id] at h2
        exact h2
      · intro h Z w hfw
        have hEq := hmatch f hf (C.comp u w)
        have h1 : (LocalOrbit.res (C.comp u w) (O f hf)).mem (C.id Z) (P.total.res w x) := by
          change (O f hf).mem (C.comp (C.comp u w) (C.id Z)) (P.total.res w x)
          rw [C.comp_id]
          exact (O f hf).down w h
        rw [hEq] at h1
        exact mem_cast O (C.comp_assoc f u w).symm h1
    · intro O' hO'
      apply LocalOrbit.ext
      intro V f x
      constructor
      · intro hx W u hfu
        have hEq := hO' (C.comp f u) hfu
        have h1 : (LocalOrbit.res (C.comp f u) O').mem (C.id W) (P.total.res u x) := by
          change O'.mem (C.comp (C.comp f u) (C.id W)) (P.total.res u x)
          rw [C.comp_id]
          exact O'.down u hx
        rw [hEq] at h1
        exact h1
      · intro hx
        apply O'.local_mem f x (pullbackSieve C S f) (J.cov_pullback f hS)
        intro W u hu
        have h1 : (O (C.comp f u) hu).mem (C.id W) (P.total.res u x) := hx u hu
        rw [← hO' (C.comp f u) hu] at h1
        change O'.mem (C.comp (C.comp f u) (C.id W)) (P.total.res u x) at h1
        rw [C.comp_id] at h1
        exact h1

/-- Canonical projection `q : P → Q = P / F` sending a section `x ∈ P(U)` to its `F`-orbit. -/
private def orbitOf {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj} (x : P.total.sec U) :
    LocalOrbit E P U where
  mem {V} f y := ∃ a : F.toSheaf.sec V, P.act (P.total.res f x) (E.ι.map a) = y
  down u := fun ⟨a, ha⟩ =>
    ⟨F.toSheaf.res u a, by
      rw [← ha, P.act_res, P.total.res_comp, E.ι.nat]⟩
  local_mem {V} f y S hS h := by
    obtain ⟨g, hg, _⟩ := P.simply_trans (P.total.res f x) y rfl
    have hπ1 : E.π.map g = H.one V := by
      apply sheaf_sep H.toSheaf hS
      intro W u hu
      obtain ⟨a, ha⟩ := h u hu
      have hgu : G.toSheaf.res u g = E.ι.map a := by
        apply torsor_act_cancel_left P (x := P.total.res (C.comp f u) x)
        rw [P.total.res_comp, ← P.act_res, hg, ← P.total.res_comp, ha]
      rw [← E.π.nat, hgu, π_map_ι E a, H.res_one]
    obtain ⟨a, ha⟩ := (E.exact g).mp hπ1
    exact ⟨a, ha.symm ▸ hg⟩
  orbit {V} f {y z} hy := by
    obtain ⟨a, rfl⟩ := hy
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨F.mul (F.inv a) b, ?_⟩
      rw [P.act_mul, E.ι.map_mul, E.ι.map_inv, group_mul_inv_cancel_left]
    · rintro ⟨c, rfl⟩
      refine ⟨F.mul a c, ?_⟩
      rw [P.act_mul, E.ι.map_mul]
  loc_inh := by
    refine cov_mono (J.cov_top U) (fun {V} f _ => ?_)
    exact ⟨P.total.res f x, F.one V, by rw [E.ι.map_one, P.act_one]⟩

private def quotProj {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) : SheafHom P.total (quotientSheaf E P) where
  map x := orbitOf E P x
  nat f x := by
    apply LocalOrbit.ext
    intro W u y
    change (∃ a, P.act (P.total.res u (P.total.res f x)) (E.ι.map a) = y) ↔
      (∃ a, P.act (P.total.res (C.comp f u) x) (E.ι.map a) = y)
    rw [P.total.res_comp]

private lemma orbitOf_eq_of_mem {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U V : C.Obj}
    (O : LocalOrbit E P U) (f : C.Hom V U) (x : P.total.sec V) (hx : O.mem f x) :
    orbitOf E P x = LocalOrbit.res f O := by
  apply LocalOrbit.ext
  intro W u y
  have hxu : O.mem (C.comp f u) (P.total.res u x) := O.down u hx
  exact (O.orbit (C.comp f u) hxu).symm

/-! ## Section 3: Right `H`-action on `Q = P / F` and `H`-torsor structure over `e` -/

private def actSieve {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U V : C.Obj}
    (O : LocalOrbit E P U) (h : H.toSheaf.sec U)
    (f : C.Hom V U) (y : P.total.sec V) : Sieve C V where
  mem {W} u :=
    ∃ x : P.total.sec W, O.mem (C.comp f u) x ∧
      ∃ g : G.toSheaf.sec W, E.π.map g = H.toSheaf.res (C.comp f u) h ∧
        P.act x g = P.total.res u y
  down {_ _} {u} w := fun ⟨x, hx, g, hg, hact⟩ =>
    ⟨P.total.res w x, C.comp_assoc f u w ▸ O.down w hx,
      G.toSheaf.res w g,
      by rw [E.π.nat, hg, ← H.toSheaf.res_comp, C.comp_assoc],
      by rw [← P.act_res, hact, ← P.total.res_comp]⟩

private def actMem {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U V : C.Obj}
    (O : LocalOrbit E P U) (h : H.toSheaf.sec U)
    (f : C.Hom V U) (y : P.total.sec V) : Prop :=
  J.cov V (actSieve E P O h f y)

private lemma actMem_of_witness {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} {E : ShortExactGroupSheaves F G H}
    {P : TorsorOver G (terminalSheaf J)} {U V : C.Obj}
    {O : LocalOrbit E P U} {h : H.toSheaf.sec U}
    {f : C.Hom V U} {x y : P.total.sec V} (hx : O.mem f x)
    {g : G.toSheaf.sec V} (hg : E.π.map g = H.toSheaf.res f h) (hact : P.act x g = y) :
    actMem E P O h f y := by
  refine cov_mono (J.cov_top V) (fun {W} u _ => ?_)
  exact ⟨P.total.res u x, O.down u hx, G.toSheaf.res u g,
    by rw [E.π.nat, hg, ← H.toSheaf.res_comp],
    by rw [← P.act_res, hact]⟩

private def quotAct {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj}
    (O : LocalOrbit E P U) (h : H.toSheaf.sec U) : LocalOrbit E P U where
  mem f y := actMem E P O h f y
  down {V W} {f} {y} u hy := by
    refine cov_mono (J.cov_pullback u hy) (fun {Z} w ⟨x, hx, g, hg, hact⟩ => ?_)
    refine ⟨x, C.comp_assoc f u w ▸ hx, g, ?_, ?_⟩
    · rw [C.comp_assoc]; exact hg
    · rw [P.total.res_comp] at hact; exact hact
  local_mem {V} f y S hS hmem := by
    refine J.cov_trans hS (fun {W} u hu => ?_)
    refine cov_mono (hmem u hu) (fun {Z} w ⟨x, hx, g, hg, hact⟩ => ?_)
    refine ⟨x, (C.comp_assoc f u w).symm ▸ hx, g, ?_, ?_⟩
    · rw [← C.comp_assoc]; exact hg
    · rw [← P.total.res_comp] at hact; exact hact
  orbit {V} f {y z} hy := by
    constructor
    · intro hz
      obtain ⟨g₀, hg₀, _⟩ := P.simply_trans y z rfl
      have hπ1 : E.π.map g₀ = H.one V := by
        apply sheaf_sep H.toSheaf (cov_inter hy hz)
        intro W u ⟨⟨x₁, hx₁, g₁, hg₁, hact₁⟩, ⟨x₂, hx₂, g₂, hg₂, hact₂⟩⟩
        obtain ⟨a, ha⟩ := (O.orbit (C.comp f u) hx₁).mp hx₂
        have heq : P.act x₁ (G.mul g₁ (G.toSheaf.res u g₀)) = P.act x₁ (G.mul (E.ι.map a) g₂) := by
          rw [← P.act_mul, hact₁, ← P.act_res, hg₀, ← hact₂, ← ha, P.act_mul]
        have hg_eq : G.mul g₁ (G.toSheaf.res u g₀) = G.mul (E.ι.map a) g₂ :=
          torsor_act_cancel_left P heq
        have hπ_eq := congrArg E.π.map hg_eq
        rw [E.π.map_mul, E.π.map_mul, π_map_ι E a, H.one_mul, hg₁, hg₂, E.π.nat] at hπ_eq
        have hcancel : H.toSheaf.res u (E.π.map g₀) = H.one W := by
          apply group_mul_left_cancel H (a := H.toSheaf.res (C.comp f u) h)
          rw [H.mul_one]
          exact hπ_eq
        rw [hcancel, H.res_one]
      obtain ⟨a, ha⟩ := (E.exact g₀).mp hπ1
      exact ⟨a, ha.symm ▸ hg₀⟩
    · rintro ⟨a, rfl⟩
      refine cov_mono hy (fun {W} u ⟨x, hx, g, hg, hact⟩ => ?_)
      refine ⟨x, hx, G.mul g (E.ι.map (F.toSheaf.res u a)), ?_, ?_⟩
      · rw [E.π.map_mul, hg, π_map_ι E, H.mul_one]
      · rw [← P.act_mul, hact, P.act_res, E.ι.nat]
  loc_inh := by
    refine cov_mono (cov_inter O.loc_inh (E.π_epi h)) (fun {V} f ⟨⟨x, hx⟩, ⟨g, hg⟩⟩ => ?_)
    exact ⟨P.act x g, actMem_of_witness hx hg rfl⟩

private lemma quotAct_one {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj} (O : LocalOrbit E P U) :
    quotAct E P O (H.one U) = O := by
  apply LocalOrbit.ext
  intro V f y
  constructor
  · intro hy
    apply O.local_mem f y _ hy
    intro W u ⟨x, hx, g, hg, hact⟩
    rw [H.res_one] at hg
    obtain ⟨a, ha⟩ := (E.exact g).mp hg
    rw [← ha] at hact
    exact (O.orbit (C.comp f u) hx).mpr ⟨a, hact⟩
  · intro hy
    exact actMem_of_witness hy (by rw [E.π.map_one, H.res_one]) (P.act_one y)

private lemma quotAct_mul {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj} (O : LocalOrbit E P U)
    (h₁ h₂ : H.toSheaf.sec U) :
    quotAct E P (quotAct E P O h₁) h₂ = quotAct E P O (H.mul h₁ h₂) := by
  apply LocalOrbit.ext
  intro V f z
  constructor
  · intro hz
    refine J.cov_trans hz (fun {W} u ⟨y, hy, g₂, hg₂, hact₂⟩ => ?_)
    refine cov_mono hy (fun {Z} w ⟨x, hx, g₁, hg₁, hact₁⟩ => ?_)
    refine ⟨x, (C.comp_assoc f u w).symm ▸ hx, G.mul g₁ (G.toSheaf.res w g₂), ?_, ?_⟩
    · rw [E.π.map_mul, hg₁, E.π.nat, hg₂, ← H.toSheaf.res_comp, ← H.res_mul, ← C.comp_assoc]
    · rw [← P.act_mul, hact₁, ← P.act_res, hact₂, ← P.total.res_comp]
  · intro hz
    have hcov : J.cov V (interSieve (actSieve E P O (H.mul h₁ h₂) f z) (pullbackSieve C _ f)) :=
      cov_inter hz (J.cov_pullback f (E.π_epi h₁))
    refine cov_mono hcov (fun {W} u ⟨⟨x, hx, g, hg, hact⟩, ⟨g₁, hg₁⟩⟩ => ?_)
    refine ⟨P.act x g₁, actMem_of_witness hx hg₁ rfl, G.mul (G.inv g₁) g, ?_, ?_⟩
    · rw [E.π.map_mul, E.π.map_inv, hg₁, hg, H.res_mul, group_inv_mul_cancel_left]
    · rw [P.act_mul, group_mul_inv_cancel_left, hact]

private lemma quotAct_res {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U W : C.Obj}
    (u : C.Hom W U) (O : LocalOrbit E P U) (h : H.toSheaf.sec U) :
    LocalOrbit.res u (quotAct E P O h) = quotAct E P (LocalOrbit.res u O) (H.toSheaf.res u h) := by
  apply LocalOrbit.ext
  intro V f y
  change actMem E P O h (C.comp u f) y ↔ actMem E P (LocalOrbit.res u O) (H.toSheaf.res u h) f y
  have heq :
      ({ mem := fun {Z} w =>
          ∃ x : P.total.sec Z, O.mem (C.comp (C.comp u f) w) x ∧
            ∃ g : G.toSheaf.sec Z, E.π.map g = H.toSheaf.res (C.comp (C.comp u f) w) h ∧
              P.act x g = P.total.res w y
         down := fun {_ _} {w} v ⟨x, hx, g, hg, hact⟩ =>
          ⟨P.total.res v x, C.comp_assoc (C.comp u f) w v ▸ O.down v hx,
            G.toSheaf.res v g,
            by rw [E.π.nat, hg, ← H.toSheaf.res_comp, C.comp_assoc],
            by rw [← P.act_res, hact, ← P.total.res_comp]⟩ } : Sieve C V) =
      { mem := fun {Z} w =>
          ∃ x : P.total.sec Z, (LocalOrbit.res u O).mem (C.comp f w) x ∧
            ∃ g : G.toSheaf.sec Z, E.π.map g = H.toSheaf.res (C.comp f w) (H.toSheaf.res u h) ∧
              P.act x g = P.total.res w y
        down := fun {_ _} {w} v ⟨x, hx, g, hg, hact⟩ =>
          ⟨P.total.res v x, C.comp_assoc f w v ▸ (LocalOrbit.res u O).down v hx,
            G.toSheaf.res v g,
            by rw [E.π.nat, hg, ← H.toSheaf.res_comp, C.comp_assoc],
            by rw [← P.act_res, hact, ← P.total.res_comp]⟩ } := by
    apply sieve_ext
    intro Z w
    change (∃ x, O.mem (C.comp (C.comp u f) w) x ∧
        ∃ g, E.π.map g = H.toSheaf.res (C.comp (C.comp u f) w) h ∧ P.act x g = P.total.res w y) ↔
      (∃ x, O.mem (C.comp u (C.comp f w)) x ∧
        ∃ g, E.π.map g = H.toSheaf.res (C.comp f w) (H.toSheaf.res u h) ∧ P.act x g = P.total.res w y)
    rw [C.comp_assoc, H.toSheaf.res_comp]
  exact Iff.of_eq (congrArg (J.cov V) heq)

private lemma quotAct_simply_trans {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) {U : C.Obj} (O₁ O₂ : LocalOrbit E P U) :
    ∃ h : H.toSheaf.sec U,
      quotAct E P O₁ h = O₂ ∧ ∀ h' : H.toSheaf.sec U, quotAct E P O₁ h' = O₂ → h' = h := by
  let S := interSieve O₁.inhSieve O₂.inhSieve
  have hS : J.cov U S := cov_inter O₁.loc_inh O₂.loc_inh
  -- For every `f ∈ S`, pick sections `x_f ∈ O₁(f)` and `y_f ∈ O₂(f)` and define `h_f = π(g_f)`.
  have hex : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f →
      ∃ h_f : H.toSheaf.sec V,
        ∀ (x y : P.total.sec V) (g : G.toSheaf.sec V),
          O₁.mem f x → O₂.mem f y → P.act x g = y → E.π.map g = h_f := by
    intro V f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    obtain ⟨g₀, hg₀, _⟩ := P.simply_trans x₀ y₀ rfl
    refine ⟨E.π.map g₀, fun x y g hx hy hact => ?_⟩
    obtain ⟨a, ha⟩ := (O₁.orbit f hx₀).mp hx
    obtain ⟨b, hb⟩ := (O₂.orbit f hy₀).mp hy
    have heq : P.act x₀ (G.mul (E.ι.map a) g) = P.act x₀ (G.mul g₀ (E.ι.map b)) := by
      rw [← P.act_mul, ha, hact, ← hb, ← hg₀, P.act_mul]
    have hg_eq : G.mul (E.ι.map a) g = G.mul g₀ (E.ι.map b) := torsor_act_cancel_left P heq
    have hπ := congrArg E.π.map hg_eq
    rw [E.π.map_mul, E.π.map_mul, π_map_ι E a, π_map_ι E b, H.one_mul, H.mul_one] at hπ
    exact hπ
  let hloc : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → H.toSheaf.sec V :=
    fun f hf => Classical.choose (hex f hf)
  have hloc_spec : ∀ {V : C.Obj} (f : C.Hom V U) (hf : S.mem f)
      (x y : P.total.sec V) (g : G.toSheaf.sec V),
      O₁.mem f x → O₂.mem f y → P.act x g = y → E.π.map g = hloc f hf :=
    fun f hf => Classical.choose_spec (hex f hf)
  have hmatch : ∀ {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f) (u : C.Hom W V),
      H.toSheaf.res u (hloc f hf) = hloc (C.comp f u) (S.down u hf) := by
    intro V W f hf u
    obtain ⟨x, hx⟩ := hf.1
    obtain ⟨y, hy⟩ := hf.2
    obtain ⟨g, hg, _⟩ := P.simply_trans x y rfl
    have h1 := hloc_spec f hf x y g hx hy hg
    have h2 := hloc_spec (C.comp f u) (S.down u hf) (P.total.res u x) (P.total.res u y)
      (G.toSheaf.res u g) (O₁.down u hx) (O₂.down u hy) (by rw [← P.act_res, hg])
    rw [← h1, ← E.π.nat, h2]
  obtain ⟨h, hh, _⟩ := H.toSheaf.glue S hS hloc hmatch
  have hact_eq : quotAct E P O₁ h = O₂ := by
    apply LocalOrbit.ext
    intro V f y
    constructor
    · intro hy
      apply O₂.local_mem f y (interSieve (actSieve E P O₁ h f y) (pullbackSieve C S f))
        (cov_inter hy (J.cov_pullback f hS))
      intro W u ⟨⟨x, hx, g, hg, hact⟩, hfu⟩
      obtain ⟨y₀, hy₀⟩ := hfu.2
      obtain ⟨g₀, hg₀, _⟩ := P.simply_trans x y₀ rfl
      have hπ0 : E.π.map g₀ = H.toSheaf.res (C.comp f u) h := by
        rw [hloc_spec (C.comp f u) hfu x y₀ g₀ hx hy₀ hg₀, ← hh (C.comp f u) hfu]
      have hdiff : E.π.map (G.mul (G.inv g₀) g) = H.one W := by
        rw [E.π.map_mul, E.π.map_inv, hπ0, hg, H.inv_mul]
      obtain ⟨a, ha⟩ := (E.exact _).mp hdiff
      have hy_eq : P.act y₀ (E.ι.map a) = P.total.res u y := by
        rw [ha, ← hg₀, P.act_mul, group_mul_inv_cancel_left, hact]
      exact (O₂.orbit (C.comp f u) hy₀).mpr ⟨a, hy_eq⟩
    · intro hy
      refine cov_mono (J.cov_pullback f hS) (fun {W} u hu => ?_)
      obtain ⟨x, hx⟩ := hu.1
      obtain ⟨g, hg, _⟩ := P.simply_trans x (P.total.res u y) rfl
      refine ⟨x, hx, g, ?_, hg⟩
      rw [hloc_spec (C.comp f u) hu x (P.total.res u y) g hx (O₂.down u hy) hg,
        ← hh (C.comp f u) hu]
  refine ⟨h, hact_eq, fun h' hh' => ?_⟩
  apply sheaf_sep H.toSheaf hS
  intro V f hf
  obtain ⟨x, hx⟩ := hf.1
  obtain ⟨y, hy⟩ := hf.2
  have hy' : actMem E P O₁ h' f y := by
    have : (quotAct E P O₁ h').mem f y := hh'.symm ▸ hy
    exact this
  apply sheaf_sep H.toSheaf hy'
  intro W u ⟨x₁, hx₁, g₁, hg₁, hact₁⟩
  rw [← H.toSheaf.res_comp, ← H.toSheaf.res_comp, ← hg₁]
  rw [hloc_spec (C.comp f u) (S.down u hf) x₁ (P.total.res u y) g₁ hx₁ (O₂.down u hy) hact₁,
    ← hh (C.comp f u) (S.down u hf)]

private def quotientTorsor {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) : TorsorOver H (terminalSheaf J) where
  total := quotientSheaf E P
  proj := { map := fun _ => PUnit.unit, nat := fun _ _ => rfl }
  act O h := quotAct E P O h
  act_one O := quotAct_one E P O
  act_mul O h₁ h₂ := quotAct_mul E P O h₁ h₂
  act_res f O h := quotAct_res E P f O h
  proj_act _ _ := rfl
  simply_trans O₁ O₂ _ := quotAct_simply_trans E P O₁ O₂
  locally_split {U} z := by
    refine cov_mono (P.locally_split z) (fun {V} f ⟨x, _⟩ => ?_)
    exact ⟨orbitOf E P x, rfl⟩

/-! ## Section 4: `F`-torsor structure on `P` over `Q = P / F` -/

private def fiberTorsor {C : SiteCat.{u}} {J : GrothendieckTopology C}
    {F G H : GroupSheaf J} (E : ShortExactGroupSheaves F G H)
    (P : TorsorOver G (terminalSheaf J)) :
    TorsorOver F (quotientTorsor E P).total where
  total := P.total
  proj := quotProj E P
  act x a := P.act x (E.ι.map a)
  act_one x := by rw [E.ι.map_one, P.act_one]
  act_mul x a b := by rw [E.ι.map_mul, P.act_mul]
  act_res f x a := by rw [P.act_res, E.ι.nat]
  proj_act x a := by
    apply LocalOrbit.ext
    intro V f y
    change (∃ b, P.act (P.total.res f (P.act x (E.ι.map a))) (E.ι.map b) = y) ↔
      (∃ c, P.act (P.total.res f x) (E.ι.map c) = y)
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨F.mul (F.toSheaf.res f a) b, ?_⟩
      rw [P.act_res, ← E.ι.nat, P.act_mul, E.ι.map_mul]
    · rintro ⟨c, rfl⟩
      refine ⟨F.mul (F.inv (F.toSheaf.res f a)) c, ?_⟩
      rw [P.act_res, ← E.ι.nat, P.act_mul, E.ι.map_mul, E.ι.map_inv, group_mul_inv_cancel_left]
  simply_trans {U} x y hxy := by
    have hy_mem : (orbitOf E P x).mem (C.id U) y := by
      have : (orbitOf E P y).mem (C.id U) y := ⟨F.one U, by rw [P.total.res_id, E.ι.map_one, P.act_one]⟩
      change orbitOf E P x = orbitOf E P y at hxy
      exact hxy.symm ▸ this
    obtain ⟨a, ha⟩ := hy_mem
    rw [P.total.res_id] at ha
    refine ⟨a, ha, fun a' ha' => ?_⟩
    exact E.ι_inj a' a (torsor_act_cancel_left P (ha'.trans ha.symm))
  locally_split {U} O := by
    refine cov_mono O.loc_inh (fun {V} f ⟨x, hx⟩ => ?_)
    exact ⟨x, orbitOf_eq_of_mem O f x hx⟩

end OMA.P_mo_301412

/-! ## Section 5: Main theorem assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_301412.main := by
  intro C J F G H E hH hF P
  open OMA.S_mo_301412 OMA.P_mo_301412 in
  let Q : TorsorOver H (terminalSheaf J) := quotientTorsor E P
  obtain ⟨T, ⟨hT⟩⟩ := hH Q
  exact hF Q T hT (fiberTorsor E P)
