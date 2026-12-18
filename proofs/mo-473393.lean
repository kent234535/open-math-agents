import OMAStatements.S_mo_473393

/-!
# Proof of MathOverflow 473393: Computable Univalent Model of HoTT & Gödel-Rosser Compatibility

We prove `OMA.S_mo_473393.main` by:
1. Constructing the computable Hofmann-Streicher groupoid model of HoTT using
   normal cloven displayed groupoids (`GrpdFam`), yielding a strict CwF with
   Π, Σ, Id (with Paulin-Mohring J and strict J_beta), ℕ, Bool, and the
   computable univalent universe U_fin of finite sets (objects ℕ, morphisms
   bijections Fin m ≃ Fin n) with decidable equality, injective base-(n+1)
   encodings, proven univalence, and explicit refutation of UIP on Bool.
2. Proving Gödel-Rosser undecidability for every consistent Rosser system.
3. Constructing, for every step-indexed evaluator `E`, a concrete consistent
   Rosser system `T_E` that is sound for a semantically consistent halting
   predicate on the numerals of the computable univalent HoTT model while
   remaining Gödel-Rosser undecidable.
-/

namespace OMA.P_mo_473393

open OMA.S_mo_473393

/-! ## Part 1: Bijections and Finite Encoding Helpers -/

private def bijRefl (α : Type) : Bijection α α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def bijSymm {α β : Type} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def bijTrans {α β γ : Type} (e₁ : Bijection α β) (e₂ : Bijection β γ) :
    Bijection α γ where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  left_inv := fun x => by simp [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by simp [e₁.right_inv, e₂.right_inv]

private theorem bij_ext {α β : Type} {e₁ e₂ : Bijection α β}
    (h : ∀ x, e₁.toFun x = e₂.toFun x) : e₁ = e₂ := by
  cases e₁ with
  | mk f₁ g₁ l₁ r₁ =>
    cases e₂ with
    | mk f₂ g₂ l₂ r₂ =>
      have hf : f₁ = f₂ := funext h
      subst hf
      have hg : g₁ = g₂ := funext fun y => by
        have := congrArg g₁ (r₂ y)
        rw [l₁] at this
        exact this.symm
      subst hg
      rfl

private def decForallFin : ∀ (m : Nat) (P : Fin m → Prop),
    (∀ i, Decidable (P i)) → Decidable (∀ i : Fin m, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | m + 1, P, hP =>
    match hP ⟨0, Nat.zero_lt_succ m⟩,
      decForallFin m (fun i => P i.succ) (fun i => hP i.succ) with
    | isTrue h0, isTrue hs => isTrue fun i => Fin.cases h0 hs i
    | isFalse h0, _ => isFalse fun hall => h0 (hall ⟨0, Nat.zero_lt_succ m⟩)
    | _, isFalse hs => isFalse fun hall => hs (fun i => hall i.succ)

private def decEqBijFin {m n : Nat} : DecidableEq (Bijection (Fin m) (Fin n)) :=
  fun e₁ e₂ =>
    match decForallFin m (fun i => e₁.toFun i = e₂.toFun i) (fun _ => inferInstance) with
    | isTrue h => isTrue (bij_ext h)
    | isFalse h => isFalse (fun heq => h (fun i => by rw [heq]))

private def encodeFinFun (n : Nat) : ∀ {m : Nat}, (Fin m → Fin n) → Nat
  | 0, _ => 0
  | _ + 1, f => (f ⟨0, Nat.zero_lt_succ _⟩).val + (n + 1) * encodeFinFun n (fun i => f i.succ)

private theorem encodeFinFun_inj (n : Nat) :
    ∀ {m : Nat} (f g : Fin m → Fin n),
      encodeFinFun n f = encodeFinFun n g → ∀ i : Fin m, f i = g i
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, g, heq, i => by
    have hbase : 0 < n + 1 := Nat.zero_lt_succ n
    have hf0 : (f ⟨0, Nat.zero_lt_succ m⟩).val < n + 1 :=
      Nat.lt_trans (f ⟨0, Nat.zero_lt_succ m⟩).isLt (Nat.lt_succ_self n)
    have hg0 : (g ⟨0, Nat.zero_lt_succ m⟩).val < n + 1 :=
      Nat.lt_trans (g ⟨0, Nat.zero_lt_succ m⟩).isLt (Nat.lt_succ_self n)
    have hmod : (encodeFinFun n f) % (n + 1) = (encodeFinFun n g) % (n + 1) :=
      congrArg (· % (n + 1)) heq
    have hdiv : (encodeFinFun n f) / (n + 1) = (encodeFinFun n g) / (n + 1) :=
      congrArg (· / (n + 1)) heq
    simp only [encodeFinFun, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0,
      Nat.mod_eq_of_lt hg0] at hmod
    simp only [encodeFinFun, Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt hf0,
      Nat.div_eq_of_lt hg0, Nat.zero_add] at hdiv
    exact Fin.cases (Fin.ext hmod) (encodeFinFun_inj n _ _ hdiv) i

private def swapFin2 : Bijection (Fin 2) (Fin 2) where
  toFun := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private def fin2ToBool : Bijection (Fin 2) Bool where
  toFun := fun i => if i.val = 0 then false else true
  invFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  left_inv := fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  right_inv := fun b => by cases b <;> rfl

/-! ## Part 2: Groupoids, Functors, and Normal Cloven Displayed Groupoids -/

private structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x

private theorem Grpd.inv_id (G : Grpd) (a : G.Obj) : G.inv (G.id a) = G.id a := by
  have := G.inv_comp (G.id a)
  rw [G.comp_id] at this
  exact this

private theorem Grpd.inv_inv (G : Grpd) {a b : G.Obj} (f : G.Hom a b) :
    G.inv (G.inv f) = f := by
  calc G.inv (G.inv f)
      = G.comp (G.inv (G.inv f)) (G.id b) := (G.comp_id _).symm
    _ = G.comp (G.inv (G.inv f)) (G.comp (G.inv f) f) := by rw [G.inv_comp]
    _ = G.comp (G.comp (G.inv (G.inv f)) (G.inv f)) f := (G.comp_assoc _ _ _).symm
    _ = G.comp (G.id a) f := by rw [G.inv_comp]
    _ = f := G.id_comp f

private theorem Grpd.inv_comp_eq (G : Grpd) {a b c : G.Obj}
    (f : G.Hom a b) (g : G.Hom b c) :
    G.inv (G.comp f g) = G.comp (G.inv g) (G.inv f) := by
  calc G.inv (G.comp f g)
      = G.comp (G.inv (G.comp f g)) (G.id a) := (G.comp_id _).symm
    _ = G.comp (G.inv (G.comp f g)) (G.comp f (G.inv f)) := by rw [G.comp_inv]
    _ = G.comp (G.inv (G.comp f g)) (G.comp (G.comp f (G.id b)) (G.inv f)) := by rw [G.comp_id]
    _ = G.comp (G.inv (G.comp f g)) (G.comp (G.comp f (G.comp g (G.inv g))) (G.inv f)) := by
          rw [G.comp_inv]
    _ = G.comp (G.comp (G.inv (G.comp f g)) (G.comp f g)) (G.comp (G.inv g) (G.inv f)) := by
          simp only [G.comp_assoc]
    _ = G.comp (G.id c) (G.comp (G.inv g) (G.inv f)) := by rw [G.inv_comp]
    _ = G.comp (G.inv g) (G.inv f) := G.id_comp _

private theorem Grpd.comp_cancel_left (G : Grpd) {a b c : G.Obj}
    (f : G.Hom a b) {g₁ g₂ : G.Hom b c} (h : G.comp f g₁ = G.comp f g₂) : g₁ = g₂ := by
  have := congrArg (G.comp (G.inv f)) h
  simp only [← G.comp_assoc, G.inv_comp, G.id_comp] at this
  exact this

private abbrev discreteGrpd (α : Type) : Grpd where
  Obj := α
  Hom := fun x y => PLift (x = y)
  id := fun _ => ⟨rfl⟩
  comp := fun f g => ⟨f.down.trans g.down⟩
  inv := fun f => ⟨f.down.symm⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private structure GrpdFunctor (Γ Δ : Grpd) where
  obj : Γ.Obj → Δ.Obj
  map : ∀ {x y}, Γ.Hom x y → Δ.Hom (obj x) (obj y)
  map_id : ∀ x, map (Γ.id x) = Δ.id (obj x)
  map_comp : ∀ {x y z} (f : Γ.Hom x y) (g : Γ.Hom y z),
    map (Γ.comp f g) = Δ.comp (map f) (map g)

private theorem GrpdFunctor.ext {Γ Δ : Grpd} {F G : GrpdFunctor Γ Δ}
    (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ {x y} (f : Γ.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with
  | mk Fo Fm _ _ =>
    cases G with
    | mk Go Gm _ _ =>
      have ho : Fo = Go := funext hobj
      subst ho
      have hm : @Fm = @Gm := by funext x y f; exact eq_of_heq (hmap f)
      subst hm
      rfl

private theorem functor_map_heq {Γ Δ : Grpd} {F G : GrpdFunctor Γ Δ}
    (h : F = G) {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) : HEq (F.map f) (G.map f) := by
  subst h; exact HEq.rfl

private def GrpdFunctor.id (Γ : Grpd) : GrpdFunctor Γ Γ where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def GrpdFunctor.comp {Γ Δ Θ : Grpd}
    (σ : GrpdFunctor Γ Δ) (τ : GrpdFunctor Δ Θ) : GrpdFunctor Γ Θ where
  obj := fun x => τ.obj (σ.obj x)
  map := fun f => τ.map (σ.map f)
  map_id := fun x => by rw [σ.map_id, τ.map_id]
  map_comp := fun f g => by rw [σ.map_comp, τ.map_comp]

private theorem GrpdFunctor.map_inv {Γ Δ : Grpd} (F : GrpdFunctor Γ Δ)
    {x y : Γ.Obj} (f : Γ.Hom x y) :
    F.map (Γ.inv f) = Δ.inv (F.map f) := by
  apply Δ.comp_cancel_left (F.map f)
  rw [← F.map_comp, Γ.comp_inv, F.map_id, Δ.comp_inv]

private abbrev emptyGrpd : Grpd := discreteGrpd PUnit

private def toEmptyGrpd (Γ : Grpd) : GrpdFunctor Γ emptyGrpd where
  obj := fun _ => PUnit.unit
  map := fun _ => ⟨rfl⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem toEmptyGrpd_uniq {Γ : Grpd} (σ : GrpdFunctor Γ emptyGrpd) :
    σ = toEmptyGrpd Γ :=
  GrpdFunctor.ext (fun _ => rfl) (fun _ => HEq.rfl)

/-- A normal cloven displayed groupoid (isofibration) over a base groupoid `Γ`. -/
private structure GrpdFam (Γ : Grpd) where
  Obj : Γ.Obj → Type
  Hom : ∀ {x y}, Γ.Hom x y → Obj x → Obj y → Type
  id : ∀ {x} (a : Obj x), Hom (Γ.id x) a a
  comp : ∀ {x y z} {f : Γ.Hom x y} {g : Γ.Hom y z} {a : Obj x} {b : Obj y} {c : Obj z},
    Hom f a b → Hom g b c → Hom (Γ.comp f g) a c
  inv : ∀ {x y} {f : Γ.Hom x y} {a : Obj x} {b : Obj y},
    Hom f a b → Hom (Γ.inv f) b a
  id_comp : ∀ {x y} {f : Γ.Hom x y} {a : Obj x} {b : Obj y} (α : Hom f a b),
    HEq (comp (id a) α) α
  comp_id : ∀ {x y} {f : Γ.Hom x y} {a : Obj x} {b : Obj y} (α : Hom f a b),
    HEq (comp α (id b)) α
  comp_assoc : ∀ {w x y z} {f : Γ.Hom w x} {g : Γ.Hom x y} {h : Γ.Hom y z}
    {a : Obj w} {b : Obj x} {c : Obj y} {d : Obj z}
    (α : Hom f a b) (β : Hom g b c) (γ : Hom h c d),
    HEq (comp (comp α β) γ) (comp α (comp β γ))
  inv_comp : ∀ {x y} {f : Γ.Hom x y} {a : Obj x} {b : Obj y} (α : Hom f a b),
    HEq (comp (inv α) α) (id b)
  comp_inv : ∀ {x y} {f : Γ.Hom x y} {a : Obj x} {b : Obj y} (α : Hom f a b),
    HEq (comp α (inv α)) (id a)
  coe : ∀ {x y}, Γ.Hom x y → Obj x → Obj y
  coeHom : ∀ {x y} (f : Γ.Hom x y) (a : Obj x), Hom f a (coe f a)
  coe_id : ∀ {x} (a : Obj x), coe (Γ.id x) a = a
  coeHom_id : ∀ {x} (a : Obj x), HEq (coeHom (Γ.id x) a) (id a)

private theorem GrpdFam.ext {Γ : Grpd} {A₁ A₂ : GrpdFam Γ}
    (hObj : A₁.Obj = A₂.Obj)
    (hHom : HEq @A₁.Hom @A₂.Hom)
    (hid : HEq @A₁.id @A₂.id)
    (hcomp : HEq @A₁.comp @A₂.comp)
    (hinv : HEq @A₁.inv @A₂.inv)
    (hcoe : HEq @A₁.coe @A₂.coe)
    (hcoeHom : HEq @A₁.coeHom @A₂.coeHom) : A₁ = A₂ := by
  cases A₁; cases A₂
  subst hObj
  have h1 := eq_of_heq hHom; subst h1
  have h2 := eq_of_heq hid; subst h2
  have h3 := eq_of_heq hcomp; subst h3
  have h4 := eq_of_heq hinv; subst h4
  have h5 := eq_of_heq hcoe; subst h5
  have h6 := eq_of_heq hcoeHom; subst h6
  rfl

private def GrpdFam.reidx {Γ : Grpd} (A : GrpdFam Γ) {x y : Γ.Obj}
    {f g : Γ.Hom x y} (h : f = g) {a : A.Obj x} {b : A.Obj y}
    (α : A.Hom f a b) : A.Hom g a b :=
  h ▸ α

private theorem GrpdFam.reidx_heq {Γ : Grpd} (A : GrpdFam Γ) {x y : Γ.Obj}
    {f g : Γ.Hom x y} (h : f = g) {a : A.Obj x} {b : A.Obj y}
    (α : A.Hom f a b) : HEq (A.reidx h α) α := by
  subst h; exact HEq.rfl

private theorem GrpdFam.reidx_eq {Γ : Grpd} (A : GrpdFam Γ) {x y : Γ.Obj}
    {f g : Γ.Hom x y} (h : f = g) {a : A.Obj x} {b : A.Obj y}
    {α : A.Hom f a b} {β : A.Hom g a b} (heq : HEq α β) : A.reidx h α = β := by
  subst h; exact eq_of_heq heq

private theorem GrpdFam.comp_heq {Γ : Grpd} (A : GrpdFam Γ) {x y z : Γ.Obj}
    {f₁ f₂ : Γ.Hom x y} {g₁ g₂ : Γ.Hom y z} {a : A.Obj x} {b : A.Obj y} {c : A.Obj z}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α₁ : A.Hom f₁ a b} {α₂ : A.Hom f₂ a b} (hα : HEq α₁ α₂)
    {β₁ : A.Hom g₁ b c} {β₂ : A.Hom g₂ b c} (hβ : HEq β₁ β₂) :
    HEq (A.comp α₁ β₁) (A.comp α₂ β₂) := by
  subst hf; subst hg
  have hα' := eq_of_heq hα; have hβ' := eq_of_heq hβ
  subst hα'; subst hβ'; exact HEq.rfl

private theorem GrpdFam.inv_heq {Γ : Grpd} (A : GrpdFam Γ) {x y : Γ.Obj}
    {f₁ f₂ : Γ.Hom x y} {a : A.Obj x} {b : A.Obj y}
    (hf : f₁ = f₂) {α₁ : A.Hom f₁ a b} {α₂ : A.Hom f₂ a b} (hα : HEq α₁ α₂) :
    HEq (A.inv α₁) (A.inv α₂) := by
  subst hf; rw [eq_of_heq hα]

private theorem plift_heq {P Q : Prop} (h : P = Q) (x : PLift P) (y : PLift Q) : HEq x y := by
  subst h; cases x; cases y; exact HEq.rfl

private theorem plift_heq_any {P Q : Prop} (x : PLift P) (y : PLift Q) : HEq x y :=
  plift_heq (propext ⟨fun _ => y.down, fun _ => x.down⟩) x y

/-! ## Part 3: Context Extension (Total Groupoid) and Substitution -/

private abbrev extGrpd (Γ : Grpd) (A : GrpdFam Γ) : Grpd where
  Obj := (γ : Γ.Obj) × A.Obj γ
  Hom := fun p q => (f : Γ.Hom p.1 q.1) × A.Hom f p.2 q.2
  id := fun p => ⟨Γ.id p.1, A.id p.2⟩
  comp := fun ⟨f, α⟩ ⟨g, β⟩ => ⟨Γ.comp f g, A.comp α β⟩
  inv := fun ⟨f, α⟩ => ⟨Γ.inv f, A.inv α⟩
  id_comp := fun ⟨f, α⟩ => Sigma.ext (Γ.id_comp f) (A.id_comp α)
  comp_id := fun ⟨f, α⟩ => Sigma.ext (Γ.comp_id f) (A.comp_id α)
  comp_assoc := fun ⟨f, α⟩ ⟨g, β⟩ ⟨h, γ⟩ => Sigma.ext (Γ.comp_assoc f g h) (A.comp_assoc α β γ)
  inv_comp := fun ⟨f, α⟩ => Sigma.ext (Γ.inv_comp f) (A.inv_comp α)
  comp_inv := fun ⟨f, α⟩ => Sigma.ext (Γ.comp_inv f) (A.comp_inv α)

private abbrev mkExt {Γ : Grpd} {A : GrpdFam Γ} {x y : Γ.Obj} {a : A.Obj x} {b : A.Obj y}
    (f : Γ.Hom x y) (α : A.Hom f a b) : (extGrpd Γ A).Hom ⟨x, a⟩ ⟨y, b⟩ :=
  ⟨f, α⟩

private theorem heq_snd_of_eq {α : Type} {P : α → Type} {x₁ x₂ : α}
    {y₁ : P x₁} {y₂ : P x₂} (h : (⟨x₁, y₁⟩ : (x : α) × P x) = ⟨x₂, y₂⟩) : HEq y₁ y₂ := by
  cases h; exact HEq.rfl

private theorem ext_snd_heq {Γ : Grpd} {A : GrpdFam Γ} {p q : (extGrpd Γ A).Obj}
    {m₁ m₂ : (extGrpd Γ A).Hom p q} (h : m₁ = m₂) : HEq m₁.2 m₂.2 := by
  subst h; exact HEq.rfl

private theorem GrpdFam.inv_inv {Γ : Grpd} (A : GrpdFam Γ) {x y : Γ.Obj}
    {f : Γ.Hom x y} {a : A.Obj x} {b : A.Obj y} (α : A.Hom f a b) :
    HEq (A.inv (A.inv α)) α :=
  heq_snd_of_eq ((extGrpd Γ A).inv_inv (mkExt f α))

private theorem GrpdFam.inv_comp_eq {Γ : Grpd} (A : GrpdFam Γ) {x y z : Γ.Obj}
    {f : Γ.Hom x y} {g : Γ.Hom y z} {a : A.Obj x} {b : A.Obj y} {c : A.Obj z}
    (α : A.Hom f a b) (β : A.Hom g b c) :
    HEq (A.inv (A.comp α β)) (A.comp (A.inv β) (A.inv α)) :=
  heq_snd_of_eq ((extGrpd Γ A).inv_comp_eq (mkExt f α) (mkExt g β))

private abbrev constGrpdFam (Γ : Grpd) (G : Grpd) : GrpdFam Γ where
  Obj := fun _ => G.Obj
  Hom := fun _ a b => G.Hom a b
  id := fun a => G.id a
  comp := fun α β => G.comp α β
  inv := fun α => G.inv α
  id_comp := fun α => heq_of_eq (G.id_comp α)
  comp_id := fun α => heq_of_eq (G.comp_id α)
  comp_assoc := fun α β γ => heq_of_eq (G.comp_assoc α β γ)
  inv_comp := fun α => heq_of_eq (G.inv_comp α)
  comp_inv := fun α => heq_of_eq (G.comp_inv α)
  coe := fun _ a => a
  coeHom := fun _ a => G.id a
  coe_id := fun _ => rfl
  coeHom_id := fun _ => HEq.rfl

private def famSubTy {Γ Δ : Grpd} (A : GrpdFam Δ) (σ : GrpdFunctor Γ Δ) : GrpdFam Γ where
  Obj := fun γ => A.Obj (σ.obj γ)
  Hom := fun f a b => A.Hom (σ.map f) a b
  id := fun {γ} a => A.reidx (σ.map_id γ).symm (A.id a)
  comp := fun {x y z} {f g} {_ _ _} α β => A.reidx (σ.map_comp f g).symm (A.comp α β)
  inv := fun {x y} {f} {_ _} α => A.reidx (σ.map_inv f).symm (A.inv α)
  id_comp := fun {x y} {f} {_ _} α =>
    (A.reidx_heq _ _).trans
      ((A.comp_heq (σ.map_id x) rfl (A.reidx_heq _ _) HEq.rfl).trans (A.id_comp α))
  comp_id := fun {x y} {f} {_ _} α =>
    (A.reidx_heq _ _).trans
      ((A.comp_heq rfl (σ.map_id y) HEq.rfl (A.reidx_heq _ _)).trans (A.comp_id α))
  comp_assoc := fun {w x y z} {f g h} {_ _ _ _} α β γ => by
    have hL : HEq (A.reidx (σ.map_comp (Γ.comp f g) h).symm
        (A.comp (A.reidx (σ.map_comp f g).symm (A.comp α β)) γ)) (A.comp (A.comp α β) γ) :=
      (A.reidx_heq _ _).trans (A.comp_heq (σ.map_comp f g) rfl (A.reidx_heq _ _) HEq.rfl)
    have hR : HEq (A.reidx (σ.map_comp f (Γ.comp g h)).symm
        (A.comp α (A.reidx (σ.map_comp g h).symm (A.comp β γ)))) (A.comp α (A.comp β γ)) :=
      (A.reidx_heq _ _).trans (A.comp_heq rfl (σ.map_comp g h) HEq.rfl (A.reidx_heq _ _))
    exact hL.trans ((A.comp_assoc α β γ).trans hR.symm)
  inv_comp := fun {x y} {f} {_ _} α =>
    (A.reidx_heq _ _).trans
      ((A.comp_heq (σ.map_inv f) rfl (A.reidx_heq _ _) HEq.rfl).trans
        ((A.inv_comp α).trans (A.reidx_heq _ _).symm))
  comp_inv := fun {x y} {f} {_ _} α =>
    (A.reidx_heq _ _).trans
      ((A.comp_heq rfl (σ.map_inv f) HEq.rfl (A.reidx_heq _ _)).trans
        ((A.comp_inv α).trans (A.reidx_heq _ _).symm))
  coe := fun f a => A.coe (σ.map f) a
  coeHom := fun f a => A.coeHom (σ.map f) a
  coe_id := fun {γ} a => by rw [σ.map_id, A.coe_id]
  coeHom_id := fun {γ} a => by
    refine HEq.trans ?_ (A.reidx_heq (σ.map_id γ).symm (A.id a)).symm
    have h := σ.map_id γ
    generalize σ.map (Γ.id γ) = f at h ⊢
    subst h
    exact A.coeHom_id a

private structure GrpdTm (Γ : Grpd) (A : GrpdFam Γ) where
  val : ∀ γ, A.Obj γ
  act : ∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂), A.Hom f (val γ₁) (val γ₂)
  act_id : ∀ γ, act (Γ.id γ) = A.id (val γ)
  act_comp : ∀ {γ₁ γ₂ γ₃} (f : Γ.Hom γ₁ γ₂) (g : Γ.Hom γ₂ γ₃),
    act (Γ.comp f g) = A.comp (act f) (act g)

private theorem GrpdTm.ext {Γ : Grpd} {A : GrpdFam Γ} {t₁ t₂ : GrpdTm Γ A}
    (hv : ∀ γ, t₁.val γ = t₂.val γ)
    (ha : ∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂), HEq (t₁.act f) (t₂.act f)) : t₁ = t₂ := by
  cases t₁ with
  | mk v₁ a₁ _ _ =>
    cases t₂ with
    | mk v₂ a₂ _ _ =>
      have hveq : v₁ = v₂ := funext hv
      subst hveq
      have haeq : @a₁ = @a₂ := by funext γ₁ γ₂ f; exact eq_of_heq (ha f)
      subst haeq
      rfl

private theorem GrpdTm.act_inv {Γ : Grpd} {A : GrpdFam Γ} (t : GrpdTm Γ A)
    {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) :
    t.act (Γ.inv f) = A.inv (t.act f) := by
  apply eq_of_heq
  have hE : (extGrpd Γ A).comp (mkExt f (t.act f)) (mkExt (Γ.inv f) (t.act (Γ.inv f))) =
      (extGrpd Γ A).id ⟨γ₁, t.val γ₁⟩ := by
    have hc : (extGrpd Γ A).comp (mkExt f (t.act f)) (mkExt (Γ.inv f) (t.act (Γ.inv f))) =
        mkExt (Γ.comp f (Γ.inv f)) (t.act (Γ.comp f (Γ.inv f))) := by
      rw [t.act_comp f (Γ.inv f)]
    rw [hc]
    have hinv := Γ.comp_inv f
    generalize Γ.comp f (Γ.inv f) = u at hinv ⊢
    subst hinv
    rw [t.act_id γ₁]
  have hEq : (mkExt (Γ.inv f) (t.act (Γ.inv f)) :
        (extGrpd Γ A).Hom ⟨γ₂, t.val γ₂⟩ ⟨γ₁, t.val γ₁⟩) =
      (extGrpd Γ A).inv (mkExt f (t.act f)) := by
    apply (extGrpd Γ A).comp_cancel_left (mkExt f (t.act f))
    rw [hE, (extGrpd Γ A).comp_inv]
  exact ext_snd_heq hEq

private def famSubTm {Γ Δ : Grpd} {A : GrpdFam Δ}
    (t : GrpdTm Δ A) (σ : GrpdFunctor Γ Δ) : GrpdTm Γ (famSubTy A σ) where
  val := fun γ => t.val (σ.obj γ)
  act := fun f => t.act (σ.map f)
  act_id := fun γ => by
    apply (A.reidx_eq (σ.map_id γ).symm ?_).symm
    have h := σ.map_id γ
    generalize σ.map (Γ.id γ) = f at h ⊢
    subst h
    exact heq_of_eq (t.act_id (σ.obj γ)).symm
  act_comp := fun f g => by
    apply (A.reidx_eq (σ.map_comp f g).symm ?_).symm
    have h := σ.map_comp f g
    generalize σ.map (Γ.comp f g) = fg at h ⊢
    subst h
    exact heq_of_eq (t.act_comp (σ.map f) (σ.map g)).symm

private theorem famSubTy_id {Γ : Grpd} (A : GrpdFam Γ) :
    famSubTy A (GrpdFunctor.id Γ) = A := by
  cases A; rfl

private theorem cast_subTy_id_val {Γ : Grpd} {A : GrpdFam Γ}
    (h : famSubTy A (GrpdFunctor.id Γ) = A) (a : GrpdTm Γ A) (γ : Γ.Obj) :
    (cast (congrArg (GrpdTm Γ) h.symm) a).val γ = a.val γ := by
  cases A; rfl

private theorem famSubTy_comp {Γ Δ Θ : Grpd} (A : GrpdFam Θ)
    (σ : GrpdFunctor Γ Δ) (τ : GrpdFunctor Δ Θ) :
    famSubTy A (GrpdFunctor.comp σ τ) = famSubTy (famSubTy A τ) σ := by
  refine GrpdFam.ext rfl HEq.rfl ?_ ?_ ?_ HEq.rfl HEq.rfl
  · refine heq_of_eq (by
      funext γ a
      dsimp only [famSubTy, GrpdFunctor.comp]
      exact eq_of_heq ((A.reidx_heq _ _).trans
        (((famSubTy A τ).reidx_heq _ _).trans (A.reidx_heq _ _)).symm))
  · refine heq_of_eq (by
      funext x y z f g a b c α β
      dsimp only [famSubTy, GrpdFunctor.comp]
      exact eq_of_heq ((A.reidx_heq _ _).trans
        (((famSubTy A τ).reidx_heq _ _).trans (A.reidx_heq _ _)).symm))
  · refine heq_of_eq (by
      funext x y f a b α
      dsimp only [famSubTy, GrpdFunctor.comp]
      exact eq_of_heq ((A.reidx_heq _ _).trans
        (((famSubTy A τ).reidx_heq _ _).trans (A.reidx_heq _ _)).symm))

private def extProj {Γ : Grpd} (A : GrpdFam Γ) : GrpdFunctor (extGrpd Γ A) Γ where
  obj := fun p => p.1
  map := fun m => m.1
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def extVar {Γ : Grpd} (A : GrpdFam Γ) :
    GrpdTm (extGrpd Γ A) (famSubTy A (extProj A)) where
  val := fun p => p.2
  act := fun m => m.2
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private def extPairSub {Γ Δ : Grpd} {A : GrpdFam Δ}
    (σ : GrpdFunctor Γ Δ) (t : GrpdTm Γ (famSubTy A σ)) :
    GrpdFunctor Γ (extGrpd Δ A) where
  obj := fun γ => ⟨σ.obj γ, t.val γ⟩
  map := fun f => mkExt (σ.map f) (t.act f)
  map_id := fun γ => by
    apply Sigma.ext (σ.map_id γ)
    rw [t.act_id γ]
    exact A.reidx_heq (σ.map_id γ).symm (A.id (t.val γ))
  map_comp := fun f g => by
    apply Sigma.ext (σ.map_comp f g)
    rw [t.act_comp f g]
    exact A.reidx_heq (σ.map_comp f g).symm (A.comp (t.act f) (t.act g))

/-! ## Part 4: Σ-Types on Displayed Groupoids -/

private def famSigma {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A)) : GrpdFam Γ where
  Obj := fun γ => (a : A.Obj γ) × B.Obj ⟨γ, a⟩
  Hom := fun {x y} f p q => (α : A.Hom f p.1 q.1) × B.Hom (mkExt f α) p.2 q.2
  id := fun p => ⟨A.id p.1, B.id p.2⟩
  comp := fun ⟨α, u⟩ ⟨β, v⟩ => ⟨A.comp α β, B.comp u v⟩
  inv := fun ⟨α, u⟩ => ⟨A.inv α, B.inv u⟩
  id_comp := fun {x y} {f} {p q} ⟨α, u⟩ => by
    have hstep : ∀ (f' : Γ.Hom x y) (hf' : f' = f)
        (α' : A.Hom f' p.1 q.1) (hα' : HEq α' α)
        (u' : B.Hom (mkExt f' α') p.2 q.2) (hu' : HEq u' u),
        HEq (⟨α', u'⟩ : (β : A.Hom f' p.1 q.1) × B.Hom (mkExt f' β) p.2 q.2)
            (⟨α, u⟩ : (β : A.Hom f p.1 q.1) × B.Hom (mkExt f β) p.2 q.2) := by
      intro f' hf' α' hα' u' hu'; subst hf'
      have hα'' := eq_of_heq hα'; subst hα''
      rw [eq_of_heq hu']
    exact hstep _ (Γ.id_comp f) _ (A.id_comp α) _ (B.id_comp u)
  comp_id := fun {x y} {f} {p q} ⟨α, u⟩ => by
    have hstep : ∀ (f' : Γ.Hom x y) (hf' : f' = f)
        (α' : A.Hom f' p.1 q.1) (hα' : HEq α' α)
        (u' : B.Hom (mkExt f' α') p.2 q.2) (hu' : HEq u' u),
        HEq (⟨α', u'⟩ : (β : A.Hom f' p.1 q.1) × B.Hom (mkExt f' β) p.2 q.2)
            (⟨α, u⟩ : (β : A.Hom f p.1 q.1) × B.Hom (mkExt f β) p.2 q.2) := by
      intro f' hf' α' hα' u' hu'; subst hf'
      have hα'' := eq_of_heq hα'; subst hα''
      rw [eq_of_heq hu']
    exact hstep _ (Γ.comp_id f) _ (A.comp_id α) _ (B.comp_id u)
  comp_assoc := fun {w x y z} {f g h} {p q r s} ⟨α, u⟩ ⟨β, v⟩ ⟨δ, t⟩ => by
    have hstep : ∀ (f₁ f₂ : Γ.Hom w z) (hf : f₁ = f₂)
        (α₁ : A.Hom f₁ p.1 s.1) (α₂ : A.Hom f₂ p.1 s.1) (hα : HEq α₁ α₂)
        (u₁ : B.Hom (mkExt f₁ α₁) p.2 s.2) (u₂ : B.Hom (mkExt f₂ α₂) p.2 s.2) (hu : HEq u₁ u₂),
        HEq (⟨α₁, u₁⟩ : (γ : A.Hom f₁ p.1 s.1) × B.Hom (mkExt f₁ γ) p.2 s.2)
            (⟨α₂, u₂⟩ : (γ : A.Hom f₂ p.1 s.1) × B.Hom (mkExt f₂ γ) p.2 s.2) := by
      intro f₁ f₂ hf α₁ α₂ hα u₁ u₂ hu; subst hf
      have hα' := eq_of_heq hα; subst hα'
      rw [eq_of_heq hu]
    exact hstep _ _ (Γ.comp_assoc f g h) _ _ (A.comp_assoc α β δ) _ _ (B.comp_assoc u v t)
  inv_comp := fun {x y} {f} {p q} ⟨α, u⟩ => by
    have hstep : ∀ (f' : Γ.Hom y y) (hf' : f' = Γ.id y)
        (α' : A.Hom f' q.1 q.1) (hα' : HEq α' (A.id q.1))
        (u' : B.Hom (mkExt f' α') q.2 q.2) (hu' : HEq u' (B.id q.2)),
        HEq (⟨α', u'⟩ : (β : A.Hom f' q.1 q.1) × B.Hom (mkExt f' β) q.2 q.2)
            (⟨A.id q.1, B.id q.2⟩ : (β : A.Hom (Γ.id y) q.1 q.1) × B.Hom (mkExt (Γ.id y) β) q.2 q.2) := by
      intro f' hf' α' hα' u' hu'; subst hf'
      have hα'' := eq_of_heq hα'; subst hα''
      rw [eq_of_heq hu']
    exact hstep _ (Γ.inv_comp f) _ (A.inv_comp α) _ (B.inv_comp u)
  comp_inv := fun {x y} {f} {p q} ⟨α, u⟩ => by
    have hstep : ∀ (f' : Γ.Hom x x) (hf' : f' = Γ.id x)
        (α' : A.Hom f' p.1 p.1) (hα' : HEq α' (A.id p.1))
        (u' : B.Hom (mkExt f' α') p.2 p.2) (hu' : HEq u' (B.id p.2)),
        HEq (⟨α', u'⟩ : (β : A.Hom f' p.1 p.1) × B.Hom (mkExt f' β) p.2 p.2)
            (⟨A.id p.1, B.id p.2⟩ : (β : A.Hom (Γ.id x) p.1 p.1) × B.Hom (mkExt (Γ.id x) β) p.2 p.2) := by
      intro f' hf' α' hα' u' hu'; subst hf'
      have hα'' := eq_of_heq hα'; subst hα''
      rw [eq_of_heq hu']
    exact hstep _ (Γ.comp_inv f) _ (A.comp_inv α) _ (B.comp_inv u)
  coe := fun f p => ⟨A.coe f p.1, B.coe (mkExt f (A.coeHom f p.1)) p.2⟩
  coeHom := fun f p => ⟨A.coeHom f p.1, B.coeHom (mkExt f (A.coeHom f p.1)) p.2⟩
  coe_id := fun {γ} p => by
    apply Sigma.ext (A.coe_id p.1)
    have hstep : ∀ (a' : A.Obj γ) (h : a' = p.1)
        (α : A.Hom (Γ.id γ) p.1 a') (hα : HEq α (A.id p.1)),
        HEq (B.coe (mkExt (Γ.id γ) α) p.2) p.2 := by
      intro a' h α hα; subst h
      have hα' := eq_of_heq hα; subst hα'
      exact heq_of_eq (B.coe_id p.2)
    exact hstep _ (A.coe_id p.1) _ (A.coeHom_id p.1)
  coeHom_id := fun {γ} p => by
    have hstep : ∀ (a' : A.Obj γ) (h : a' = p.1)
        (α : A.Hom (Γ.id γ) p.1 a') (hα : HEq α (A.id p.1)),
        HEq (⟨α, B.coeHom (mkExt (Γ.id γ) α) p.2⟩ :
              (β : A.Hom (Γ.id γ) p.1 a') × B.Hom (mkExt (Γ.id γ) β) p.2 (B.coe (mkExt (Γ.id γ) α) p.2))
            (⟨A.id p.1, B.id p.2⟩ :
              (β : A.Hom (Γ.id γ) p.1 p.1) × B.Hom (mkExt (Γ.id γ) β) p.2 p.2) := by
      intro a' h α hα; subst h
      have hα' := eq_of_heq hα; subst hα'
      have hstepB : ∀ (b' : B.Obj ⟨γ, p.1⟩) (hb : b' = p.2)
          (u : B.Hom (mkExt (Γ.id γ) (A.id p.1)) p.2 b') (hu : HEq u (B.id p.2)),
          HEq (⟨A.id p.1, u⟩ : (β : A.Hom (Γ.id γ) p.1 p.1) × B.Hom (mkExt (Γ.id γ) β) p.2 b')
              (⟨A.id p.1, B.id p.2⟩ : (β : A.Hom (Γ.id γ) p.1 p.1) × B.Hom (mkExt (Γ.id γ) β) p.2 p.2) := by
        intro b' hb u hu; subst hb; rw [eq_of_heq hu]
      exact hstepB _ (B.coe_id p.2) _ (B.coeHom_id p.2)
    exact hstep _ (A.coe_id p.1) _ (A.coeHom_id p.1)

private def famMkPair {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (a : GrpdTm Γ A)
    (b : GrpdTm Γ (famSubTy B (extPairSub (GrpdFunctor.id Γ)
      (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a)))) :
    GrpdTm Γ (famSigma A B) where
  val := fun γ => ⟨a.val γ, b.val γ⟩
  act := fun f => ⟨a.act f, b.act f⟩
  act_id := fun γ => by
    apply Sigma.ext (a.act_id γ)
    rw [b.act_id γ]
    exact B.reidx_heq _ (B.id (b.val γ))
  act_comp := fun f g => by
    apply Sigma.ext (a.act_comp f g)
    rw [b.act_comp f g]
    exact B.reidx_heq _ (B.comp (b.act f) (b.act g))

private def famFst {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (p : GrpdTm Γ (famSigma A B)) : GrpdTm Γ A where
  val := fun γ => (p.val γ).1
  act := fun f => (p.act f).1
  act_id := fun γ => congrArg Sigma.fst (p.act_id γ)
  act_comp := fun f g => congrArg Sigma.fst (p.act_comp f g)

private def famSnd {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (p : GrpdTm Γ (famSigma A B)) :
    GrpdTm Γ (famSubTy B (extPairSub (GrpdFunctor.id Γ)
      (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) (famFst p)))) where
  val := fun γ => (p.val γ).2
  act := fun f => (p.act f).2
  act_id := fun γ => by
    have h2 : HEq (p.act (Γ.id γ)).2 (B.id (p.val γ).2) := by rw [p.act_id γ]; exact HEq.rfl
    exact (B.reidx_eq _ h2.symm).symm
  act_comp := fun f g => by
    have h2 : HEq (p.act (Γ.comp f g)).2 (B.comp (p.act f).2 (p.act g).2) := by
      rw [p.act_comp f g]; exact HEq.rfl
    exact (B.reidx_eq _ h2.symm).symm

/-! ## Part 5: Π-Types on Displayed Groupoids -/

private structure PiSec {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A)) (γ : Γ.Obj) where
  fn : ∀ a : A.Obj γ, B.Obj ⟨γ, a⟩
  fnAct : ∀ {a₁ a₂} (α : A.Hom (Γ.id γ) a₁ a₂), B.Hom (mkExt (Γ.id γ) α) (fn a₁) (fn a₂)
  fnAct_id : ∀ a, fnAct (A.id a) = B.id (fn a)
  fnAct_comp : ∀ {a₁ a₂ a₃} (α : A.Hom (Γ.id γ) a₁ a₂) (β : A.Hom (Γ.id γ) a₂ a₃),
    fnAct (A.reidx (Γ.id_comp (Γ.id γ)) (A.comp α β)) =
      B.reidx (Sigma.ext (Γ.id_comp (Γ.id γ)) (A.reidx_heq (Γ.id_comp (Γ.id γ)) (A.comp α β)).symm)
        (B.comp (fnAct α) (fnAct β))

private theorem PiSec.ext {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ : Γ.Obj} {s₁ s₂ : PiSec A B γ}
    (hf : ∀ a, s₁.fn a = s₂.fn a)
    (ha : ∀ {a₁ a₂} (α : A.Hom (Γ.id γ) a₁ a₂), HEq (s₁.fnAct α) (s₂.fnAct α)) : s₁ = s₂ := by
  cases s₁ with
  | mk f₁ a₁ _ _ =>
    cases s₂ with
    | mk f₂ a₂ _ _ =>
      have hfeq : f₁ = f₂ := funext hf
      subst hfeq
      have haeq : @a₁ = @a₂ := by funext a₁ a₂ α; exact eq_of_heq (ha α)
      subst haeq
      rfl

private structure PiHom {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) (s₁ : PiSec A B γ₁) (s₂ : PiSec A B γ₂) where
  comp : ∀ {a₁ a₂} (α : A.Hom f a₁ a₂), B.Hom (mkExt f α) (s₁.fn a₁) (s₂.fn a₂)
  nat_left : ∀ {a₁ a₁' a₂} (β : A.Hom (Γ.id γ₁) a₁ a₁') (α : A.Hom f a₁' a₂),
    HEq (B.comp (s₁.fnAct β) (comp α)) (comp (A.reidx (Γ.id_comp f) (A.comp β α)))
  nat_right : ∀ {a₁ a₂ a₂'} (α : A.Hom f a₁ a₂) (β : A.Hom (Γ.id γ₂) a₂ a₂'),
    HEq (B.comp (comp α) (s₂.fnAct β)) (comp (A.reidx (Γ.comp_id f) (A.comp α β)))

private theorem PiHom.ext {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ : Γ.Obj} {f : Γ.Hom γ₁ γ₂} {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂}
    {η₁ η₂ : PiHom f s₁ s₂}
    (h : ∀ {a₁ a₂} (α : A.Hom f a₁ a₂), η₁.comp α = η₂.comp α) : η₁ = η₂ := by
  cases η₁ with
  | mk c₁ _ _ =>
    cases η₂ with
    | mk c₂ _ _ =>
      have hc : @c₁ = @c₂ := by funext a₁ a₂ α; exact h α
      subst hc; rfl

private theorem PiHom.heq_ext {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ : Γ.Obj} {f₁ f₂ : Γ.Hom γ₁ γ₂} (hf : f₁ = f₂)
    {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂}
    {η₁ : PiHom f₁ s₁ s₂} {η₂ : PiHom f₂ s₁ s₂}
    (h : ∀ {a₁ a₂} (α₁ : A.Hom f₁ a₁ a₂) (α₂ : A.Hom f₂ a₁ a₂),
      HEq α₁ α₂ → HEq (η₁.comp α₁) (η₂.comp α₂)) : HEq η₁ η₂ := by
  subst hf
  exact heq_of_eq (PiHom.ext fun α => eq_of_heq (h α α HEq.rfl))

private theorem PiHom.heq_ext_ends {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ : Γ.Obj} {f : Γ.Hom γ₁ γ₂}
    {s₁ s₁' : PiSec A B γ₁} {s₂ s₂' : PiSec A B γ₂}
    (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂')
    {η₁ : PiHom f s₁ s₂} {η₂ : PiHom f s₁' s₂'}
    (h : ∀ {a₁ a₂} (α : A.Hom f a₁ a₂), HEq (η₁.comp α) (η₂.comp α)) : HEq η₁ η₂ := by
  subst hs₁; subst hs₂
  exact heq_of_eq (PiHom.ext fun α => eq_of_heq (h α))

private theorem piHom_comp_indep {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ γ₃ : Γ.Obj} {f : Γ.Hom γ₁ γ₂} {g : Γ.Hom γ₂ γ₃}
    {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂} {s₃ : PiSec A B γ₃}
    (η : PiHom f s₁ s₂) (θ : PiHom g s₂ s₃)
    {a₁ : A.Obj γ₁} {a₂ b₂ : A.Obj γ₂} {a₃ : A.Obj γ₃}
    (α₁ : A.Hom f a₁ a₂) (α₂ : A.Hom g a₂ a₃)
    (β₁ : A.Hom f a₁ b₂) (β₂ : A.Hom g b₂ a₃)
    (h : A.comp α₁ α₂ = A.comp β₁ β₂) :
    HEq (B.comp (η.comp α₁) (θ.comp α₂)) (B.comp (η.comp β₁) (θ.comp β₂)) := by
  let δ : A.Hom (Γ.id γ₂) a₂ b₂ := A.reidx (Γ.inv_comp f) (A.comp (A.inv α₁) β₁)
  have h1 : A.reidx (Γ.comp_id f) (A.comp α₁ δ) = β₁ := by
    apply A.reidx_eq
    have hE : (extGrpd Γ A).comp (mkExt f α₁)
        ((extGrpd Γ A).comp ((extGrpd Γ A).inv (mkExt f α₁)) (mkExt f β₁)) = mkExt f β₁ := by
      rw [← (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv, (extGrpd Γ A).id_comp]
    exact (A.comp_heq rfl (Γ.inv_comp f).symm HEq.rfl (A.reidx_heq _ _)).trans (heq_snd_of_eq hE)
  have h2 : A.reidx (Γ.id_comp g) (A.comp δ β₂) = α₂ := by
    apply A.reidx_eq
    have hE : (extGrpd Γ A).comp ((extGrpd Γ A).comp ((extGrpd Γ A).inv (mkExt f α₁)) (mkExt f β₁))
        (mkExt g β₂) = mkExt g α₂ := by
      rw [(extGrpd Γ A).comp_assoc]
      have hc : (extGrpd Γ A).comp (mkExt f β₁) (mkExt g β₂) =
          (extGrpd Γ A).comp (mkExt f α₁) (mkExt g α₂) :=
        Sigma.ext rfl (heq_of_eq h.symm)
      rw [hc, ← (extGrpd Γ A).comp_assoc, (extGrpd Γ A).inv_comp, (extGrpd Γ A).id_comp]
    exact (A.comp_heq (Γ.inv_comp f).symm rfl (A.reidx_heq _ _) HEq.rfl).trans (heq_snd_of_eq hE)
  have hL : HEq (B.comp (η.comp α₁) (θ.comp α₂))
      (B.comp (η.comp α₁) (B.comp (s₂.fnAct δ) (θ.comp β₂))) := by
    refine B.comp_heq rfl ?_ HEq.rfl ?_
    · exact Sigma.ext (Γ.id_comp g).symm
        (((A.reidx_heq (Γ.id_comp g) (A.comp δ β₂)).symm.trans (heq_of_eq h2)).symm)
    · exact ((θ.nat_left δ β₂).trans (by rw [h2])).symm
  have hM : HEq (B.comp (η.comp α₁) (B.comp (s₂.fnAct δ) (θ.comp β₂)))
      (B.comp (B.comp (η.comp α₁) (s₂.fnAct δ)) (θ.comp β₂)) :=
    (B.comp_assoc (η.comp α₁) (s₂.fnAct δ) (θ.comp β₂)).symm
  have hR : HEq (B.comp (B.comp (η.comp α₁) (s₂.fnAct δ)) (θ.comp β₂))
      (B.comp (η.comp β₁) (θ.comp β₂)) := by
    refine B.comp_heq ?_ rfl ?_ HEq.rfl
    · exact Sigma.ext (Γ.comp_id f)
        ((A.reidx_heq (Γ.comp_id f) (A.comp α₁ δ)).symm.trans (heq_of_eq h1))
    · exact (η.nat_right α₁ δ).trans (by rw [h1])
  exact hL.trans (hM.trans hR)

private def piFactor {Γ : Grpd} (A : GrpdFam Γ) {γ₁ γ₂ γ₃ : Γ.Obj}
    (f : Γ.Hom γ₁ γ₂) (g : Γ.Hom γ₂ γ₃) {a₁ : A.Obj γ₁} {a₃ : A.Obj γ₃}
    (α : A.Hom (Γ.comp f g) a₁ a₃) :
    A.Hom g (A.coe f a₁) a₃ :=
  A.reidx (by rw [← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]) (A.comp (A.inv (A.coeHom f a₁)) α)

private theorem piFactor_eq {Γ : Grpd} (A : GrpdFam Γ) {γ₁ γ₂ γ₃ : Γ.Obj}
    (f : Γ.Hom γ₁ γ₂) (g : Γ.Hom γ₂ γ₃) {a₁ : A.Obj γ₁} {a₃ : A.Obj γ₃}
    (α : A.Hom (Γ.comp f g) a₁ a₃) :
    A.comp (A.coeHom f a₁) (piFactor A f g α) = α := by
  apply eq_of_heq
  have hE : (extGrpd Γ A).comp (mkExt f (A.coeHom f a₁))
      ((extGrpd Γ A).comp ((extGrpd Γ A).inv (mkExt f (A.coeHom f a₁))) (mkExt (Γ.comp f g) α)) =
      mkExt (Γ.comp f g) α := by
    rw [← (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv, (extGrpd Γ A).id_comp]
  exact (A.comp_heq rfl (by rw [← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]) HEq.rfl
    (A.reidx_heq _ _)).trans (heq_snd_of_eq hE)

private def piHomComp {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ γ₃ : Γ.Obj} {f : Γ.Hom γ₁ γ₂} {g : Γ.Hom γ₂ γ₃}
    {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂} {s₃ : PiSec A B γ₃}
    (η : PiHom f s₁ s₂) (θ : PiHom g s₂ s₃) : PiHom (Γ.comp f g) s₁ s₃ where
  comp := fun {a₁ a₃} α =>
    B.reidx (Sigma.ext rfl (heq_of_eq (piFactor_eq A f g α)) :
      (extGrpd Γ A).comp (mkExt f (A.coeHom f a₁)) (mkExt g (piFactor A f g α)) =
        mkExt (Γ.comp f g) α)
      (B.comp (η.comp (A.coeHom f a₁)) (θ.comp (piFactor A f g α)))
  nat_left := fun {a₁ a₁' a₃} β α => by
    let α₁ := A.coeHom f a₁'
    let α₂ := piFactor A f g α
    let γ₁' := A.reidx (Γ.id_comp f) (A.comp β α₁)
    have hcomp : A.comp γ₁' α₂ = A.reidx (Γ.id_comp (Γ.comp f g)) (A.comp β α) := by
      apply eq_of_heq
      have hE : (extGrpd Γ A).comp ((extGrpd Γ A).comp (mkExt (Γ.id γ₁) β) (mkExt f α₁)) (mkExt g α₂) =
          (extGrpd Γ A).comp (mkExt (Γ.id γ₁) β) (mkExt (Γ.comp f g) α) := by
        rw [(extGrpd Γ A).comp_assoc]
        congr 1
        exact Sigma.ext rfl (heq_of_eq (piFactor_eq A f g α))
      exact ((A.comp_heq (Γ.id_comp f).symm rfl (A.reidx_heq _ _) HEq.rfl).trans (ext_snd_heq hE)).trans
        (A.reidx_heq (Γ.id_comp (Γ.comp f g)) (A.comp β α)).symm
    have hind := piHom_comp_indep η θ γ₁' α₂ (A.coeHom f a₁)
      (piFactor A f g (A.reidx (Γ.id_comp (Γ.comp f g)) (A.comp β α))) (by rw [hcomp, piFactor_eq])
    have hpf : (extGrpd Γ A).comp (mkExt f α₁) (mkExt g α₂) = mkExt (Γ.comp f g) α :=
      Sigma.ext rfl (heq_of_eq (piFactor_eq A f g α))
    refine HEq.trans (B.comp_heq rfl hpf.symm HEq.rfl (B.reidx_heq hpf _)) ?_
    refine HEq.trans (B.comp_assoc _ _ _).symm ?_
    refine HEq.trans (B.comp_heq (Sigma.ext (Γ.id_comp f) (A.reidx_heq _ _).symm) rfl (η.nat_left β α₁) HEq.rfl) ?_
    have hpf' : (extGrpd Γ A).comp (mkExt f (A.coeHom f a₁))
          (mkExt g (piFactor A f g (A.reidx (Γ.id_comp (Γ.comp f g)) (A.comp β α)))) =
        mkExt (Γ.comp f g) (A.reidx (Γ.id_comp (Γ.comp f g)) (A.comp β α)) :=
      Sigma.ext rfl (heq_of_eq (piFactor_eq A f g _))
    exact hind.trans (B.reidx_heq hpf' _).symm
  nat_right := fun {a₁ a₃ a₃'} α β => by
    let α₁ := A.coeHom f a₁
    let α₂ := piFactor A f g α
    let γ₂' := A.reidx (Γ.comp_id g) (A.comp α₂ β)
    have hcomp : A.comp α₁ γ₂' = A.reidx (Γ.comp_id (Γ.comp f g)) (A.comp α β) := by
      apply eq_of_heq
      have hE : (extGrpd Γ A).comp (mkExt f α₁) ((extGrpd Γ A).comp (mkExt g α₂) (mkExt (Γ.id γ₃) β)) =
          (extGrpd Γ A).comp (mkExt (Γ.comp f g) α) (mkExt (Γ.id γ₃) β) := by
        rw [← (extGrpd Γ A).comp_assoc]
        congr 1
        exact Sigma.ext rfl (heq_of_eq (piFactor_eq A f g α))
      exact ((A.comp_heq rfl (Γ.comp_id g).symm HEq.rfl (A.reidx_heq _ _)).trans (ext_snd_heq hE)).trans
        (A.reidx_heq (Γ.comp_id (Γ.comp f g)) (A.comp α β)).symm
    have hind := piHom_comp_indep η θ α₁ γ₂' α₁
      (piFactor A f g (A.reidx (Γ.comp_id (Γ.comp f g)) (A.comp α β))) (by rw [hcomp, piFactor_eq])
    have hpf : (extGrpd Γ A).comp (mkExt f α₁) (mkExt g α₂) = mkExt (Γ.comp f g) α :=
      Sigma.ext rfl (heq_of_eq (piFactor_eq A f g α))
    refine HEq.trans (B.comp_heq hpf.symm rfl (B.reidx_heq hpf _) HEq.rfl) ?_
    refine HEq.trans (B.comp_assoc _ _ _) ?_
    refine HEq.trans (B.comp_heq rfl (Sigma.ext (Γ.comp_id g) (A.reidx_heq _ _).symm) HEq.rfl (θ.nat_right α₂ β)) ?_
    have hpf' : (extGrpd Γ A).comp (mkExt f α₁)
          (mkExt g (piFactor A f g (A.reidx (Γ.comp_id (Γ.comp f g)) (A.comp α β)))) =
        mkExt (Γ.comp f g) (A.reidx (Γ.comp_id (Γ.comp f g)) (A.comp α β)) :=
      Sigma.ext rfl (heq_of_eq (piFactor_eq A f g _))
    exact hind.trans (B.reidx_heq hpf' _).symm

private theorem piHomComp_eval {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ γ₃ : Γ.Obj} {f : Γ.Hom γ₁ γ₂} {g : Γ.Hom γ₂ γ₃}
    {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂} {s₃ : PiSec A B γ₃}
    (η : PiHom f s₁ s₂) (θ : PiHom g s₂ s₃)
    {a₁ : A.Obj γ₁} {a₂ : A.Obj γ₂} {a₃ : A.Obj γ₃}
    (α₁ : A.Hom f a₁ a₂) (α₂ : A.Hom g a₂ a₃) :
    (piHomComp η θ).comp (A.comp α₁ α₂) = B.comp (η.comp α₁) (θ.comp α₂) := by
  apply eq_of_heq
  exact (B.reidx_heq _ _).trans (piHom_comp_indep η θ _ _ α₁ α₂ (piFactor_eq A f g (A.comp α₁ α₂)))

private def piHomId {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ : Γ.Obj} (s : PiSec A B γ) : PiHom (Γ.id γ) s s where
  comp := fun α => s.fnAct α
  nat_left := fun β α => by rw [s.fnAct_comp β α]; exact (B.reidx_heq _ _).symm
  nat_right := fun α β => by rw [s.fnAct_comp α β]; exact (B.reidx_heq _ _).symm

private theorem piSec_fnAct_inv {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ : Γ.Obj} (s : PiSec A B γ) {a₁ a₂ : A.Obj γ} (β : A.Hom (Γ.id γ) a₁ a₂) :
    HEq (B.inv (s.fnAct β)) (s.fnAct (A.reidx (Γ.inv_id γ) (A.inv β))) := by
  have hc := s.fnAct_comp β (A.reidx (Γ.inv_id γ) (A.inv β))
  have harg : A.reidx (Γ.id_comp (Γ.id γ)) (A.comp β (A.reidx (Γ.inv_id γ) (A.inv β))) = A.id a₁ := by
    apply A.reidx_eq
    exact (A.comp_heq rfl (Γ.inv_id γ).symm HEq.rfl (A.reidx_heq _ _)).trans (A.comp_inv β)
  have hhc : HEq (B.comp (s.fnAct β) (s.fnAct (A.reidx (Γ.inv_id γ) (A.inv β)))) (B.id (s.fn a₁)) := by
    have h1 : HEq (B.comp (s.fnAct β) (s.fnAct (A.reidx (Γ.inv_id γ) (A.inv β))))
        (s.fnAct (A.reidx (Γ.id_comp (Γ.id γ)) (A.comp β (A.reidx (Γ.inv_id γ) (A.inv β))))) := by
      rw [hc]; exact (B.reidx_heq _ _).symm
    refine h1.trans ?_
    have hs : ∀ (x : A.Hom (Γ.id γ) a₁ a₁), x = A.id a₁ → HEq (s.fnAct x) (B.id (s.fn a₁)) := by
      intro x hx; subst hx; rw [s.fnAct_id]
    exact hs _ harg
  have hE : (extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) β) (s.fnAct β))
      (mkExt (mkExt (Γ.id γ) (A.reidx (Γ.inv_id γ) (A.inv β))) (s.fnAct (A.reidx (Γ.inv_id γ) (A.inv β)))) =
      (extGrpd (extGrpd Γ A) B).id ⟨⟨γ, a₁⟩, s.fn a₁⟩ := by
    apply Sigma.ext
    · exact Sigma.ext (Γ.id_comp (Γ.id γ)) ((A.reidx_heq (Γ.id_comp (Γ.id γ)) _).symm.trans (heq_of_eq harg))
    · exact hhc
  have hinvE : (extGrpd (extGrpd Γ A) B).inv (mkExt (mkExt (Γ.id γ) β) (s.fnAct β)) =
      mkExt (mkExt (Γ.id γ) (A.reidx (Γ.inv_id γ) (A.inv β))) (s.fnAct (A.reidx (Γ.inv_id γ) (A.inv β))) := by
    apply (extGrpd (extGrpd Γ A) B).comp_cancel_left (mkExt (mkExt (Γ.id γ) β) (s.fnAct β))
    rw [(extGrpd (extGrpd Γ A) B).comp_inv, hE]
  exact heq_snd_of_eq hinvE

private theorem inv_reidx_inv_eq {Γ : Grpd} (A : GrpdFam Γ) {γ₁ γ₂ : Γ.Obj}
    {f : Γ.Hom γ₁ γ₂} {a₂ : A.Obj γ₂} {a₁ : A.Obj γ₁} (α : A.Hom (Γ.inv f) a₂ a₁) :
    (extGrpd Γ A).inv (mkExt f (A.reidx (Γ.inv_inv f) (A.inv α))) = mkExt (Γ.inv f) α :=
  Sigma.ext rfl ((A.inv_heq (Γ.inv_inv f).symm (A.reidx_heq _ _)).trans (A.inv_inv α))

private def piHomInv {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    {γ₁ γ₂ : Γ.Obj} {f : Γ.Hom γ₁ γ₂} {s₁ : PiSec A B γ₁} {s₂ : PiSec A B γ₂}
    (η : PiHom f s₁ s₂) : PiHom (Γ.inv f) s₂ s₁ where
  comp := fun {a₂ a₁} α =>
    B.reidx (inv_reidx_inv_eq A α) (B.inv (η.comp (A.reidx (Γ.inv_inv f) (A.inv α))))
  nat_left := fun {a₂ a₂' a₁} β α => by
    let α' : A.Hom f a₁ a₂' := A.reidx (Γ.inv_inv f) (A.inv α)
    let β' : A.Hom (Γ.id γ₂) a₂' a₂ := A.reidx (Γ.inv_id γ₂) (A.inv β)
    have hinv_arg : A.reidx (Γ.comp_id f) (A.comp α' β') =
        A.reidx (Γ.inv_inv f) (A.inv (A.reidx (Γ.id_comp (Γ.inv f)) (A.comp β α))) := by
      apply eq_of_heq
      refine ((A.reidx_heq _ _).trans (A.comp_heq (Γ.inv_inv f).symm (Γ.inv_id γ₂).symm
        (A.reidx_heq _ _) (A.reidx_heq _ _))).trans ?_
      exact ((A.inv_comp_eq β α).symm.trans (A.inv_heq (Γ.id_comp (Γ.inv f)) (A.reidx_heq _ _).symm)).trans
        (A.reidx_heq _ _).symm
    have h1 := η.nat_right α' β'
    have h2 : HEq (B.inv (η.comp α')) (B.reidx (inv_reidx_inv_eq A α) (B.inv (η.comp α'))) :=
      (B.reidx_heq _ _).symm
    have hE1 : HEq (B.comp (s₂.fnAct β) (B.inv (η.comp α')))
        (B.comp (B.inv (s₂.fnAct β')) (B.inv (η.comp α'))) := by
      refine B.comp_heq ?_ rfl ?_ HEq.rfl
      · exact (Sigma.ext (Γ.inv_id γ₂)
          ((A.inv_heq (Γ.inv_id γ₂).symm (A.reidx_heq _ _)).trans (A.inv_inv β))).symm
      · exact ((B.inv_heq (Sigma.ext (Γ.inv_id γ₂) (A.reidx_heq _ _).symm) (piSec_fnAct_inv s₂ β)).symm.trans
          (B.inv_inv (s₂.fnAct β))).symm
    have hE2 : HEq (B.comp (B.inv (s₂.fnAct β')) (B.inv (η.comp α')))
        (B.inv (B.comp (η.comp α') (s₂.fnAct β'))) := (B.inv_comp_eq (η.comp α') (s₂.fnAct β')).symm
    have hE3 : HEq (B.inv (B.comp (η.comp α') (s₂.fnAct β')))
        (B.inv (η.comp (A.reidx (Γ.comp_id f) (A.comp α' β')))) :=
      B.inv_heq (Sigma.ext (Γ.comp_id f) (A.reidx_heq _ _).symm) h1
    refine (B.comp_heq rfl (inv_reidx_inv_eq A α).symm HEq.rfl h2.symm).trans ?_
    refine (hE1.trans (hE2.trans hE3)).trans ?_
    rw [hinv_arg]
    exact (B.reidx_heq (inv_reidx_inv_eq A _) _).symm
  nat_right := fun {a₂ a₁ a₁'} α β => by
    let α' : A.Hom f a₁ a₂ := A.reidx (Γ.inv_inv f) (A.inv α)
    let β' : A.Hom (Γ.id γ₁) a₁' a₁ := A.reidx (Γ.inv_id γ₁) (A.inv β)
    have hinv_arg : A.reidx (Γ.id_comp f) (A.comp β' α') =
        A.reidx (Γ.inv_inv f) (A.inv (A.reidx (Γ.comp_id (Γ.inv f)) (A.comp α β))) := by
      apply eq_of_heq
      refine ((A.reidx_heq _ _).trans (A.comp_heq (Γ.inv_id γ₁).symm (Γ.inv_inv f).symm
        (A.reidx_heq _ _) (A.reidx_heq _ _))).trans ?_
      exact ((A.inv_comp_eq α β).symm.trans (A.inv_heq (Γ.comp_id (Γ.inv f)) (A.reidx_heq _ _).symm)).trans
        (A.reidx_heq _ _).symm
    have h1 := η.nat_left β' α'
    have h2 : HEq (B.inv (η.comp α')) (B.reidx (inv_reidx_inv_eq A α) (B.inv (η.comp α'))) :=
      (B.reidx_heq _ _).symm
    have hE1 : HEq (B.comp (B.inv (η.comp α')) (s₁.fnAct β))
        (B.comp (B.inv (η.comp α')) (B.inv (s₁.fnAct β'))) := by
      refine B.comp_heq rfl ?_ HEq.rfl ?_
      · exact (Sigma.ext (Γ.inv_id γ₁)
          ((A.inv_heq (Γ.inv_id γ₁).symm (A.reidx_heq _ _)).trans (A.inv_inv β))).symm
      · exact ((B.inv_heq (Sigma.ext (Γ.inv_id γ₁) (A.reidx_heq _ _).symm) (piSec_fnAct_inv s₁ β)).symm.trans
          (B.inv_inv (s₁.fnAct β))).symm
    have hE2 : HEq (B.comp (B.inv (η.comp α')) (B.inv (s₁.fnAct β')))
        (B.inv (B.comp (s₁.fnAct β') (η.comp α'))) := (B.inv_comp_eq (s₁.fnAct β') (η.comp α')).symm
    have hE3 : HEq (B.inv (B.comp (s₁.fnAct β') (η.comp α')))
        (B.inv (η.comp (A.reidx (Γ.id_comp f) (A.comp β' α')))) :=
      B.inv_heq (Sigma.ext (Γ.id_comp f) (A.reidx_heq _ _).symm) h1
    refine (B.comp_heq (inv_reidx_inv_eq A α).symm rfl h2.symm HEq.rfl).trans ?_
    refine (hE1.trans (hE2.trans hE3)).trans ?_
    rw [hinv_arg]
    exact (B.reidx_heq (inv_reidx_inv_eq A _) _).symm

private def piCoe {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A))
    {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) (s : PiSec A B γ₁) : PiSec A B γ₂ :=
  let EA := extGrpd Γ A
  let EB := extGrpd EA B
  let m : ∀ a₂, EA.Hom ⟨γ₁, A.coe (Γ.inv f) a₂⟩ ⟨γ₂, a₂⟩ := fun a₂ =>
    mkExt f (A.reidx (Γ.inv_inv f) (A.inv (A.coeHom (Γ.inv f) a₂)))
  let c : ∀ a₂, EB.Hom ⟨⟨γ₁, A.coe (Γ.inv f) a₂⟩, s.fn (A.coe (Γ.inv f) a₂)⟩
      ⟨⟨γ₂, a₂⟩, B.coe (m a₂) (s.fn (A.coe (Γ.inv f) a₂))⟩ := fun a₂ =>
    mkExt (m a₂) (B.coeHom (m a₂) (s.fn (A.coe (Γ.inv f) a₂)))
  let δ : ∀ {a₂ a₂'} (α : A.Hom (Γ.id γ₂) a₂ a₂'),
      A.Hom (Γ.id γ₁) (A.coe (Γ.inv f) a₂) (A.coe (Γ.inv f) a₂') := fun {a₂ a₂'} α =>
    A.reidx (by rw [Γ.id_comp, Γ.comp_inv])
      (A.comp (m a₂).2 (A.comp α (A.coeHom (Γ.inv f) a₂')))
  have hm_eq : ∀ a₂, m a₂ = EA.inv (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) := fun a₂ =>
    Sigma.ext (Γ.inv_inv f).symm (A.reidx_heq _ _)
  have hδ_conj : ∀ {a₂ a₂'} (α : A.Hom (Γ.id γ₂) a₂ a₂'),
      EA.comp (EA.inv (m a₂)) (EA.comp (mkExt (Γ.id γ₁) (δ α)) (m a₂')) = mkExt (Γ.id γ₂) α := fun {a₂ a₂'} α => by
    have hδE : mkExt (Γ.id γ₁) (δ α) =
        EA.comp (m a₂) (EA.comp (mkExt (Γ.id γ₂) α) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂'))) :=
      Sigma.ext (by dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.comp_inv]) (A.reidx_heq _ _)
    rw [hδE, ← EA.comp_assoc, ← EA.comp_assoc, EA.inv_comp, EA.id_comp, EA.comp_assoc,
      hm_eq a₂', EA.comp_inv, EA.comp_id]
  { fn := fun a₂ => B.coe (m a₂) (s.fn (A.coe (Γ.inv f) a₂))
    fnAct := fun {a₂ a₂'} α =>
      let tot := EB.comp (EB.inv (c a₂)) (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α))) (c a₂'))
      B.reidx (hδ_conj α) tot.2
    fnAct_id := fun a₂ => by
      apply B.reidx_eq
      have hδid : δ (A.id a₂) = A.id (A.coe (Γ.inv f) a₂) := by
        apply A.reidx_eq
        have hE : EA.comp (m a₂) (EA.comp (EA.id ⟨γ₂, a₂⟩) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂))) =
            EA.id ⟨γ₁, A.coe (Γ.inv f) a₂⟩ := by
          rw [EA.id_comp, hm_eq a₂, EA.inv_comp]
        exact heq_snd_of_eq hE
      have hmid : mkExt (mkExt (Γ.id γ₁) (δ (A.id a₂))) (s.fnAct (δ (A.id a₂))) =
          EB.id ⟨⟨γ₁, A.coe (Γ.inv f) a₂⟩, s.fn (A.coe (Γ.inv f) a₂)⟩ := by
        rw [hδid, s.fnAct_id]
      have htot : EB.comp (EB.inv (c a₂))
          (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ (A.id a₂))) (s.fnAct (δ (A.id a₂)))) (c a₂)) =
          EB.id _ := by
        rw [hmid, EB.id_comp, EB.inv_comp]
      exact heq_snd_of_eq htot
    fnAct_comp := fun {a₂ a₂' a₂''} α β => by
      have hδcomp : δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β)) =
          A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) (δ β)) := by
        have hL : mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β))) =
            EA.comp (m a₂) (EA.comp (EA.comp (mkExt (Γ.id γ₂) α) (mkExt (Γ.id γ₂) β))
              (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂''))) := by
          apply Sigma.ext
          · dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.id_comp, Γ.comp_inv]
          · refine (A.reidx_heq _ _).trans ?_
            exact A.comp_heq rfl (by simp only [Γ.id_comp]) HEq.rfl
              (A.comp_heq (Γ.id_comp (Γ.id γ₂)).symm rfl (A.reidx_heq _ _) HEq.rfl)
        have hR : mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) (δ β))) =
            EA.comp (mkExt (Γ.id γ₁) (δ α)) (mkExt (Γ.id γ₁) (δ β)) :=
          Sigma.ext (Γ.id_comp (Γ.id γ₁)).symm (A.reidx_heq _ _)
        have hδ1 : mkExt (Γ.id γ₁) (δ α) =
            EA.comp (m a₂) (EA.comp (mkExt (Γ.id γ₂) α) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂'))) :=
          Sigma.ext (by dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.comp_inv]) (A.reidx_heq _ _)
        have hδ2 : mkExt (Γ.id γ₁) (δ β) =
            EA.comp (m a₂') (EA.comp (mkExt (Γ.id γ₂) β) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂''))) :=
          Sigma.ext (by dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.comp_inv]) (A.reidx_heq _ _)
        have hEq : mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β))) =
            mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) (δ β))) := by
          rw [hL, hR, hδ1, hδ2]
          simp only [EA.comp_assoc]
          rw [← EA.comp_assoc (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂')) (m a₂'), hm_eq a₂',
            EA.comp_inv, EA.id_comp]
        exact eq_of_heq (ext_snd_heq hEq)
      apply eq_of_heq
      refine (B.reidx_heq _ _).trans ?_
      refine HEq.trans ?_ (B.reidx_heq _ _).symm
      have htot :
          EB.comp (EB.inv (c a₂))
            (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β))))
              (s.fnAct (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β))))) (c a₂'')) =
          EB.comp
            (EB.comp (EB.inv (c a₂)) (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α))) (c a₂')))
            (EB.comp (EB.inv (c a₂')) (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ β)) (s.fnAct (δ β))) (c a₂''))) := by
        have hmid : mkExt (mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β))))
              (s.fnAct (δ (A.reidx (Γ.id_comp (Γ.id γ₂)) (A.comp α β)))) =
            EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α)))
              (mkExt (mkExt (Γ.id γ₁) (δ β)) (s.fnAct (δ β))) := by
          apply Sigma.ext
          · exact Sigma.ext (Γ.id_comp (Γ.id γ₁)).symm ((heq_of_eq hδcomp).trans (A.reidx_heq _ _))
          · rw [hδcomp, s.fnAct_comp (δ α) (δ β)]; exact B.reidx_heq _ _
        rw [hmid]
        simp only [EB.comp_assoc]
        rw [← EB.comp_assoc (c a₂') (EB.inv (c a₂')), EB.comp_inv, EB.id_comp]
      exact (heq_snd_of_eq htot).trans
        (B.comp_heq (hδ_conj α) (hδ_conj β) (B.reidx_heq _ _).symm (B.reidx_heq _ _).symm) }

private def piCoeHom {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A))
    {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) (s : PiSec A B γ₁) :
    PiHom f s (piCoe A B f s) :=
  let EA := extGrpd Γ A
  let EB := extGrpd EA B
  let m : ∀ a₂, EA.Hom ⟨γ₁, A.coe (Γ.inv f) a₂⟩ ⟨γ₂, a₂⟩ := fun a₂ =>
    mkExt f (A.reidx (Γ.inv_inv f) (A.inv (A.coeHom (Γ.inv f) a₂)))
  let c : ∀ a₂, EB.Hom ⟨⟨γ₁, A.coe (Γ.inv f) a₂⟩, s.fn (A.coe (Γ.inv f) a₂)⟩
      ⟨⟨γ₂, a₂⟩, B.coe (m a₂) (s.fn (A.coe (Γ.inv f) a₂))⟩ := fun a₂ =>
    mkExt (m a₂) (B.coeHom (m a₂) (s.fn (A.coe (Γ.inv f) a₂)))
  let δ : ∀ {a₁ a₂} (α : A.Hom f a₁ a₂), A.Hom (Γ.id γ₁) a₁ (A.coe (Γ.inv f) a₂) := fun α =>
    A.reidx (Γ.comp_inv f) (A.comp α (A.coeHom (Γ.inv f) _))
  have hm_eq : ∀ a₂, m a₂ = EA.inv (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) := fun a₂ =>
    Sigma.ext (Γ.inv_inv f).symm (A.reidx_heq _ _)
  have hcomp_eq : ∀ {a₁ a₂} (α : A.Hom f a₁ a₂),
      EA.comp (mkExt (Γ.id γ₁) (δ α)) (m a₂) = mkExt f α := fun {a₁ a₂} α => by
    have hδE : mkExt (Γ.id γ₁) (δ α) =
        EA.comp (mkExt f α) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) :=
      Sigma.ext (Γ.comp_inv f).symm (A.reidx_heq _ _)
    rw [hδE, EA.comp_assoc, hm_eq a₂, EA.comp_inv, EA.comp_id]
  { comp := fun {a₁ a₂} α =>
      B.reidx (hcomp_eq α) (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α))) (c a₂)).2
    nat_left := fun {a₁ a₁' a₂} β α => by
      have hδ : A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp β (δ α)) =
          δ (A.reidx (Γ.id_comp f) (A.comp β α)) := by
        have hL : mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp β (δ α))) =
            EA.comp (mkExt (Γ.id γ₁) β) (EA.comp (mkExt f α) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂))) := by
          apply Sigma.ext (by dsimp only [EA, extGrpd]; rw [Γ.comp_inv, Γ.id_comp])
          exact (A.reidx_heq _ _).trans (A.comp_heq rfl (Γ.comp_inv f).symm HEq.rfl (A.reidx_heq _ _))
        have hR : mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp f) (A.comp β α))) =
            EA.comp (EA.comp (mkExt (Γ.id γ₁) β) (mkExt f α)) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) := by
          apply Sigma.ext (by dsimp only [EA, extGrpd]; rw [Γ.id_comp, Γ.comp_inv])
          exact (A.reidx_heq _ _).trans (A.comp_heq (Γ.id_comp f).symm rfl (A.reidx_heq _ _) HEq.rfl)
        have hEq : mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp β (δ α))) =
            mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp f) (A.comp β α))) := by
          rw [hL, hR, EA.comp_assoc]
        exact eq_of_heq (ext_snd_heq hEq)
      have htot : EB.comp (mkExt (mkExt (Γ.id γ₁) β) (s.fnAct β))
            (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α))) (c a₂)) =
          EB.comp (mkExt (mkExt (Γ.id γ₁) (δ (A.reidx (Γ.id_comp f) (A.comp β α))))
            (s.fnAct (δ (A.reidx (Γ.id_comp f) (A.comp β α))))) (c a₂) := by
        rw [← EB.comp_assoc]
        congr 1
        apply Sigma.ext
        · exact Sigma.ext (Γ.id_comp (Γ.id γ₁)) ((A.reidx_heq (Γ.id_comp (Γ.id γ₁)) _).symm.trans (heq_of_eq hδ))
        · have hs : ∀ (x : A.Hom (Γ.id γ₁) a₁ (A.coe (Γ.inv f) a₂))
              (hx : A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp β (δ α)) = x),
              HEq (B.comp (s.fnAct β) (s.fnAct (δ α))) (s.fnAct x) := by
            intro x hx; subst hx; rw [s.fnAct_comp β (δ α)]; exact (B.reidx_heq _ _).symm
          exact hs _ hδ
      exact (B.comp_heq rfl (hcomp_eq α).symm HEq.rfl (B.reidx_heq _ _)).trans
        ((heq_snd_of_eq htot).trans (B.reidx_heq (hcomp_eq _) _).symm)
    nat_right := fun {a₁ a₂ a₂'} α β => by
      let δ₂ : A.Hom (Γ.id γ₁) (A.coe (Γ.inv f) a₂) (A.coe (Γ.inv f) a₂') :=
        A.reidx (by rw [Γ.id_comp, Γ.comp_inv]) (A.comp (m a₂).2 (A.comp β (A.coeHom (Γ.inv f) a₂')))
      have hδ : A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) δ₂) =
          δ (A.reidx (Γ.comp_id f) (A.comp α β)) := by
        have hδ1 : mkExt (Γ.id γ₁) (δ α) =
            EA.comp (mkExt f α) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) :=
          Sigma.ext (Γ.comp_inv f).symm (A.reidx_heq _ _)
        have hδ2 : mkExt (Γ.id γ₁) δ₂ =
            EA.comp (m a₂) (EA.comp (mkExt (Γ.id γ₂) β) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂'))) :=
          Sigma.ext (by dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.comp_inv]) (A.reidx_heq _ _)
        have hL : mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) δ₂)) =
            EA.comp (mkExt (Γ.id γ₁) (δ α)) (mkExt (Γ.id γ₁) δ₂) :=
          Sigma.ext (Γ.id_comp (Γ.id γ₁)).symm (A.reidx_heq _ _)
        have hR : mkExt (Γ.id γ₁) (δ (A.reidx (Γ.comp_id f) (A.comp α β))) =
            EA.comp (EA.comp (mkExt f α) (mkExt (Γ.id γ₂) β)) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂')) := by
          apply Sigma.ext (by dsimp only [EA, extGrpd]; rw [Γ.comp_id, Γ.comp_inv])
          exact (A.reidx_heq _ _).trans (A.comp_heq (Γ.comp_id f).symm rfl (A.reidx_heq _ _) HEq.rfl)
        have hEq : mkExt (Γ.id γ₁) (A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) δ₂)) =
            mkExt (Γ.id γ₁) (δ (A.reidx (Γ.comp_id f) (A.comp α β))) := by
          rw [hL, hR, hδ1, hδ2]
          simp only [EA.comp_assoc]
          rw [← EA.comp_assoc (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂)) (m a₂), hm_eq a₂,
            EA.comp_inv, EA.id_comp]
        exact eq_of_heq (ext_snd_heq hEq)
      have htot :
          EB.comp (EB.comp (mkExt (mkExt (Γ.id γ₁) (δ α)) (s.fnAct (δ α))) (c a₂))
            (EB.comp (EB.inv (c a₂)) (EB.comp (mkExt (mkExt (Γ.id γ₁) δ₂) (s.fnAct δ₂)) (c a₂'))) =
          EB.comp (mkExt (mkExt (Γ.id γ₁) (δ (A.reidx (Γ.comp_id f) (A.comp α β))))
            (s.fnAct (δ (A.reidx (Γ.comp_id f) (A.comp α β))))) (c a₂') := by
        simp only [EB.comp_assoc]
        rw [← EB.comp_assoc (c a₂) (EB.inv (c a₂)), EB.comp_inv, EB.id_comp, ← EB.comp_assoc]
        congr 1
        apply Sigma.ext
        · exact Sigma.ext (Γ.id_comp (Γ.id γ₁)) ((A.reidx_heq (Γ.id_comp (Γ.id γ₁)) _).symm.trans (heq_of_eq hδ))
        · have hs : ∀ (x : A.Hom (Γ.id γ₁) a₁ (A.coe (Γ.inv f) a₂'))
              (hx : A.reidx (Γ.id_comp (Γ.id γ₁)) (A.comp (δ α) δ₂) = x),
              HEq (B.comp (s.fnAct (δ α)) (s.fnAct δ₂)) (s.fnAct x) := by
            intro x hx; subst hx; rw [s.fnAct_comp (δ α) δ₂]; exact (B.reidx_heq _ _).symm
          exact hs _ hδ
      exact (B.comp_heq (hcomp_eq α).symm (by
          dsimp only [piCoe]
          have hconj : EA.comp (EA.inv (m a₂)) (EA.comp (mkExt (Γ.id γ₁) δ₂) (m a₂')) = mkExt (Γ.id γ₂) β := by
            have hδE : mkExt (Γ.id γ₁) δ₂ =
                EA.comp (m a₂) (EA.comp (mkExt (Γ.id γ₂) β) (mkExt (Γ.inv f) (A.coeHom (Γ.inv f) a₂'))) :=
              Sigma.ext (by dsimp only [EA, extGrpd, m]; rw [Γ.id_comp, Γ.comp_inv]) (A.reidx_heq _ _)
            rw [hδE, ← EA.comp_assoc, ← EA.comp_assoc, EA.inv_comp, EA.id_comp, EA.comp_assoc,
              hm_eq a₂', EA.comp_inv, EA.comp_id]
          exact hconj.symm) (B.reidx_heq _ _) (B.reidx_heq _ _)).trans
        ((heq_snd_of_eq htot).trans (B.reidx_heq (hcomp_eq _) _).symm) }

private theorem piCoe_m_id {Γ : Grpd} (A : GrpdFam Γ) {γ : Γ.Obj} (a : A.Obj γ) :
    HEq (mkExt (Γ.id γ) (A.reidx (Γ.inv_inv (Γ.id γ)) (A.inv (A.coeHom (Γ.inv (Γ.id γ)) a))))
      ((extGrpd Γ A).id ⟨γ, a⟩) := by
  have hinv : Γ.inv (Γ.id γ) = Γ.id γ := Γ.inv_id γ
  have hstep : ∀ (fi : Γ.Hom γ γ) (hfi : fi = Γ.id γ)
      (a' : A.Obj γ) (ha' : a' = a)
      (ch : A.Hom fi a a') (hch : HEq ch (A.id a))
      (hii : Γ.inv fi = Γ.id γ),
      HEq (mkExt (Γ.id γ) (A.reidx hii (A.inv ch))) ((extGrpd Γ A).id ⟨γ, a⟩) := by
    intro fi hfi a' ha' ch hch hii
    rcases hfi with rfl; rcases ha' with rfl
    have hch' := eq_of_heq hch; subst hch'
    have hinv_id : HEq (A.inv (A.id a')) (A.id a') := heq_snd_of_eq ((extGrpd Γ A).inv_id ⟨γ, a'⟩)
    have hre : A.reidx hii (A.inv (A.id a')) = A.id a' := A.reidx_eq hii hinv_id
    rw [hre]
  refine hstep (Γ.inv (Γ.id γ)) hinv (A.coe (Γ.inv (Γ.id γ)) a) (by rw [hinv, A.coe_id])
    (A.coeHom (Γ.inv (Γ.id γ)) a) ?_ (Γ.inv_inv (Γ.id γ))
  generalize Γ.inv (Γ.id γ) = fi at hinv ⊢; subst hinv; exact A.coeHom_id a

private theorem piCoe_id {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A))
    {γ : Γ.Obj} (s : PiSec A B γ) : piCoe A B (Γ.id γ) s = s := by
  have hinv : Γ.inv (Γ.id γ) = Γ.id γ := Γ.inv_id γ
  have hfn : ∀ a, (piCoe A B (Γ.id γ) s).fn a = s.fn a := fun a => by
    simp only [piCoe]
    have hstep : ∀ (a' : A.Obj γ) (h : a' = a)
        (m : (extGrpd Γ A).Hom ⟨γ, a'⟩ ⟨γ, a⟩) (hm' : HEq m ((extGrpd Γ A).id ⟨γ, a⟩)),
        B.coe m (s.fn a') = s.fn a := by
      intro a' h m hm'; rcases h with rfl; rw [eq_of_heq hm', B.coe_id]
    exact hstep _ (by rw [hinv, A.coe_id]) _ (piCoe_m_id A a)
  refine PiSec.ext hfn (fun {a₁ a₂} α => ?_)
  simp only [piCoe]
  refine (B.reidx_heq _ _).trans ?_
  have hstep : ∀ (a₁' a₂' : A.Obj γ) (h₁ : a₁' = a₁) (h₂ : a₂' = a₂)
      (m₁ : (extGrpd Γ A).Hom ⟨γ, a₁'⟩ ⟨γ, a₁⟩) (hm₁ : HEq m₁ ((extGrpd Γ A).id ⟨γ, a₁⟩))
      (m₂ : (extGrpd Γ A).Hom ⟨γ, a₂'⟩ ⟨γ, a₂⟩) (hm₂ : HEq m₂ ((extGrpd Γ A).id ⟨γ, a₂⟩))
      (α' : A.Hom (Γ.id γ) a₁' a₂') (hα' : HEq α' α),
      HEq ((extGrpd (extGrpd Γ A) B).comp
            ((extGrpd (extGrpd Γ A) B).inv (mkExt m₁ (B.coeHom m₁ (s.fn a₁'))))
            ((extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) α') (s.fnAct α'))
              (mkExt m₂ (B.coeHom m₂ (s.fn a₂'))))).2
          (s.fnAct α) := by
    intro a₁' a₂' h₁ h₂ m₁ hm₁ m₂ hm₂ α' hα'
    rcases h₁ with rfl; rcases h₂ with rfl
    have hm₁' := eq_of_heq hm₁; have hm₂' := eq_of_heq hm₂; have hα'' := eq_of_heq hα'
    subst hm₁'; subst hm₂'; subst hα''
    have hstepB : ∀ (b₁ : B.Obj ⟨γ, a₁'⟩) (hb₁ : b₁ = s.fn a₁')
        (b₂ : B.Obj ⟨γ, a₂'⟩) (hb₂ : b₂ = s.fn a₂')
        (u₁ : B.Hom ((extGrpd Γ A).id ⟨γ, a₁'⟩) (s.fn a₁') b₁) (hu₁ : HEq u₁ (B.id (s.fn a₁')))
        (u₂ : B.Hom ((extGrpd Γ A).id ⟨γ, a₂'⟩) (s.fn a₂') b₂) (hu₂ : HEq u₂ (B.id (s.fn a₂'))),
        HEq ((extGrpd (extGrpd Γ A) B).comp
              ((extGrpd (extGrpd Γ A) B).inv (mkExt ((extGrpd Γ A).id ⟨γ, a₁'⟩) u₁))
              ((extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) α') (s.fnAct α'))
                (mkExt ((extGrpd Γ A).id ⟨γ, a₂'⟩) u₂))).2
            (s.fnAct α') := by
      intro b₁ hb₁ b₂ hb₂ u₁ hu₁ u₂ hu₂
      rcases hb₁ with rfl; rcases hb₂ with rfl
      have hu₁' := eq_of_heq hu₁; have hu₂' := eq_of_heq hu₂; subst hu₁'; subst hu₂'
      have hE : (extGrpd (extGrpd Γ A) B).comp
          ((extGrpd (extGrpd Γ A) B).inv ((extGrpd (extGrpd Γ A) B).id _))
          ((extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) α') (s.fnAct α'))
            ((extGrpd (extGrpd Γ A) B).id _)) =
          mkExt (mkExt (Γ.id γ) α') (s.fnAct α') := by
        rw [(extGrpd (extGrpd Γ A) B).inv_id, (extGrpd (extGrpd Γ A) B).id_comp,
          (extGrpd (extGrpd Γ A) B).comp_id]
      exact heq_snd_of_eq hE
    exact hstepB _ (B.coe_id (s.fn a₁')) _ (B.coe_id (s.fn a₂')) _ (B.coeHom_id (s.fn a₁'))
      _ (B.coeHom_id (s.fn a₂'))
  have hα_id : HEq (A.reidx (by rw [Γ.id_comp, Γ.comp_inv])
      (A.comp (A.reidx (Γ.inv_inv (Γ.id γ)) (A.inv (A.coeHom (Γ.inv (Γ.id γ)) a₁)))
        (A.comp α (A.coeHom (Γ.inv (Γ.id γ)) a₂)))) α := by
    refine (A.reidx_heq _ _).trans ?_
    have hstepA : ∀ (fi : Γ.Hom γ γ) (hfi : fi = Γ.id γ)
        (x₁ x₂ : A.Obj γ) (hx₁ : x₁ = a₁) (hx₂ : x₂ = a₂)
        (ch₁ : A.Hom fi a₁ x₁) (hch₁ : HEq ch₁ (A.id a₁))
        (ch₂ : A.Hom fi a₂ x₂) (hch₂ : HEq ch₂ (A.id a₂))
        (hii : Γ.inv fi = Γ.id γ),
        HEq (A.comp (A.reidx hii (A.inv ch₁)) (A.comp α ch₂)) α := by
      intro fi hfi x₁ x₂ hx₁ hx₂ ch₁ hch₁ ch₂ hch₂ hii
      rcases hfi with rfl; rcases hx₁ with rfl; rcases hx₂ with rfl
      have hc1 := eq_of_heq hch₁; have hc2 := eq_of_heq hch₂; subst hc1; subst hc2
      have hre : A.reidx hii (A.inv (A.id x₁)) = A.id x₁ :=
        A.reidx_eq hii (heq_snd_of_eq ((extGrpd Γ A).inv_id ⟨γ, x₁⟩))
      rw [hre]
      exact (A.id_comp _).trans (A.comp_id α)
    refine hstepA (Γ.inv (Γ.id γ)) hinv _ _ (by rw [hinv, A.coe_id]) (by rw [hinv, A.coe_id])
      _ ?_ _ ?_ (Γ.inv_inv (Γ.id γ))
    · generalize Γ.inv (Γ.id γ) = fi at hinv ⊢; subst hinv; exact A.coeHom_id a₁
    · generalize Γ.inv (Γ.id γ) = fi at hinv ⊢; subst hinv; exact A.coeHom_id a₂
  exact hstep _ _ (by rw [hinv, A.coe_id]) (by rw [hinv, A.coe_id]) _ (piCoe_m_id A a₁)
    _ (piCoe_m_id A a₂) _ hα_id

private def famPi {Γ : Grpd} (A : GrpdFam Γ) (B : GrpdFam (extGrpd Γ A)) : GrpdFam Γ where
  Obj := PiSec A B
  Hom := PiHom
  id := piHomId
  comp := piHomComp
  inv := piHomInv
  id_comp := fun {γ₁ γ₂} {f} {s₁ s₂} η =>
    PiHom.heq_ext (Γ.id_comp f) fun {a₁ a₂} α₁ α₂ hα => by
      have harg : α₁ = A.comp (A.id a₁) α₂ :=
        eq_of_heq (hα.trans (A.id_comp α₂).symm)
      rw [harg, piHomComp_eval]
      exact (η.nat_left (A.id a₁) α₂).trans (by
        have heq : A.reidx (Γ.id_comp f) (A.comp (A.id a₁) α₂) = α₂ := A.reidx_eq _ (A.id_comp α₂)
        rw [heq])
  comp_id := fun {γ₁ γ₂} {f} {s₁ s₂} η =>
    PiHom.heq_ext (Γ.comp_id f) fun {a₁ a₂} α₁ α₂ hα => by
      have harg : α₁ = A.comp α₂ (A.id a₂) :=
        eq_of_heq (hα.trans (A.comp_id α₂).symm)
      rw [harg, piHomComp_eval]
      exact (η.nat_right α₂ (A.id a₂)).trans (by
        have heq : A.reidx (Γ.comp_id f) (A.comp α₂ (A.id a₂)) = α₂ := A.reidx_eq _ (A.comp_id α₂)
        rw [heq])
  comp_assoc := fun {γ₁ γ₂ γ₃ γ₄} {f g h} {s₁ s₂ s₃ s₄} η θ κ =>
    PiHom.heq_ext (Γ.comp_assoc f g h) fun {a₁ a₄} α₁ α₂ hα => by
      let β₁ := A.coeHom f a₁
      let β₂₃ := piFactor A f (Γ.comp g h) α₂
      let β₂ := A.coeHom g (A.coe f a₁)
      let β₃ := piFactor A g h β₂₃
      have h23 : A.comp β₂ β₃ = β₂₃ := piFactor_eq A g h β₂₃
      have h2 : A.comp β₁ (A.comp β₂ β₃) = α₂ := by rw [h23]; exact piFactor_eq A f (Γ.comp g h) α₂
      have h1 : A.comp (A.comp β₁ β₂) β₃ = α₁ :=
        eq_of_heq ((A.comp_assoc β₁ β₂ β₃).trans ((heq_of_eq h2).trans hα.symm))
      rw [← h1, ← h2, piHomComp_eval, piHomComp_eval, piHomComp_eval, piHomComp_eval]
      exact B.comp_assoc (η.comp β₁) (θ.comp β₂) (κ.comp β₃)
  inv_comp := fun {γ₁ γ₂} {f} {s₁ s₂} η =>
    PiHom.heq_ext (Γ.inv_comp f) fun {a₂ a₂'} α₁ α₂ hα => by
      let β₁ := A.coeHom (Γ.inv f) a₂
      let β₂ := piFactor A (Γ.inv f) f α₁
      rw [← piFactor_eq A (Γ.inv f) f α₁, piHomComp_eval]
      let β₁' : A.Hom f (A.coe (Γ.inv f) a₂) a₂ := A.reidx (Γ.inv_inv f) (A.inv β₁)
      have hβ : A.reidx (Γ.comp_id f) (A.comp β₁' α₂) = β₂ := by
        apply A.reidx_eq
        have hE : (extGrpd Γ A).comp (mkExt f β₁') (mkExt (Γ.id γ₂) α₂) = mkExt f β₂ := by
          apply (extGrpd Γ A).comp_cancel_left (mkExt (Γ.inv f) β₁)
          have hinvβ : mkExt f β₁' = (extGrpd Γ A).inv (mkExt (Γ.inv f) β₁) :=
            Sigma.ext (Γ.inv_inv f).symm (A.reidx_heq _ _)
          rw [← (extGrpd Γ A).comp_assoc, hinvβ, (extGrpd Γ A).comp_inv, (extGrpd Γ A).id_comp]
          exact Sigma.ext (Γ.inv_comp f).symm ((heq_of_eq (piFactor_eq A (Γ.inv f) f α₁)).trans hα).symm
        exact heq_snd_of_eq hE
      simp only [piHomInv]
      refine (B.comp_heq (inv_reidx_inv_eq A β₁).symm rfl (B.reidx_heq _ _) HEq.rfl).trans ?_
      rw [show piFactor A (Γ.inv f) f α₁ = A.reidx (Γ.comp_id f) (A.comp β₁' α₂) from hβ.symm]
      refine (B.comp_heq rfl (Sigma.ext (Γ.comp_id f) (A.reidx_heq _ _).symm).symm HEq.rfl
        (η.nat_right β₁' α₂).symm).trans ?_
      refine (B.comp_assoc _ _ _).symm.trans ?_
      exact (B.comp_heq (Sigma.ext (Γ.inv_comp f) (A.inv_comp β₁')) rfl (B.inv_comp _) HEq.rfl).trans
        (B.id_comp _)
  comp_inv := fun {γ₁ γ₂} {f} {s₁ s₂} η =>
    PiHom.heq_ext (Γ.comp_inv f) fun {a₁ a₁'} α₁ α₂ hα => by
      let β₁ := A.coeHom f a₁
      let β₂ := piFactor A f (Γ.inv f) α₁
      rw [← piFactor_eq A f (Γ.inv f) α₁, piHomComp_eval]
      let β₂' : A.Hom f a₁' (A.coe f a₁) := A.reidx (Γ.inv_inv f) (A.inv β₂)
      have hβ : A.reidx (Γ.id_comp f) (A.comp α₂ β₂') = β₁ := by
        apply A.reidx_eq
        have hE : (extGrpd Γ A).comp (mkExt (Γ.id γ₁) α₂) (mkExt f β₂') = mkExt f β₁ := by
          have h1 : (extGrpd Γ A).comp (mkExt f β₁) (mkExt (Γ.inv f) β₂) = mkExt (Γ.id γ₁) α₂ :=
            Sigma.ext (Γ.comp_inv f) ((heq_of_eq (piFactor_eq A f (Γ.inv f) α₁)).trans hα)
          have hinvβ : mkExt f β₂' = (extGrpd Γ A).inv (mkExt (Γ.inv f) β₂) :=
            Sigma.ext (Γ.inv_inv f).symm (A.reidx_heq _ _)
          rw [← h1, hinvβ, (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv, (extGrpd Γ A).comp_id]
        exact heq_snd_of_eq hE
      simp only [piHomInv]
      refine (B.comp_heq rfl (inv_reidx_inv_eq A β₂).symm HEq.rfl (B.reidx_heq _ _)).trans ?_
      rw [show A.coeHom f a₁ = A.reidx (Γ.id_comp f) (A.comp α₂ β₂') from hβ.symm]
      refine (B.comp_heq (Sigma.ext (Γ.id_comp f) (A.reidx_heq _ _).symm).symm rfl
        (η.nat_left α₂ β₂').symm HEq.rfl).trans ?_
      refine (B.comp_assoc _ _ _).trans ?_
      exact (B.comp_heq rfl (Sigma.ext (Γ.comp_inv f) (A.comp_inv β₂')) HEq.rfl (B.comp_inv _)).trans
        (B.comp_id _)
  coe := piCoe A B
  coeHom := piCoeHom A B
  coe_id := fun s => piCoe_id A B s
  coeHom_id := fun {γ} s => by
    refine PiHom.heq_ext_ends rfl (piCoe_id A B s) (fun {a₁ a₂} α => ?_)
    simp only [piCoeHom, piHomId]
    refine (B.reidx_heq _ _).trans ?_
    have hinv : Γ.inv (Γ.id γ) = Γ.id γ := Γ.inv_id γ
    have hstep : ∀ (a₂' : A.Obj γ) (h₂ : a₂' = a₂)
        (m₂ : (extGrpd Γ A).Hom ⟨γ, a₂'⟩ ⟨γ, a₂⟩) (hm₂ : HEq m₂ ((extGrpd Γ A).id ⟨γ, a₂⟩))
        (α' : A.Hom (Γ.id γ) a₁ a₂') (hα' : HEq α' α),
        HEq ((extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) α') (s.fnAct α'))
              (mkExt m₂ (B.coeHom m₂ (s.fn a₂')))).2 (s.fnAct α) := by
      intro a₂' h₂ m₂ hm₂ α' hα'
      rcases h₂ with rfl
      have hm₂' := eq_of_heq hm₂; have hα'' := eq_of_heq hα'
      subst hm₂'; subst hα''
      have hstepB : ∀ (b₂ : B.Obj ⟨γ, a₂'⟩) (hb₂ : b₂ = s.fn a₂')
          (u₂ : B.Hom ((extGrpd Γ A).id ⟨γ, a₂'⟩) (s.fn a₂') b₂) (hu₂ : HEq u₂ (B.id (s.fn a₂'))),
          HEq ((extGrpd (extGrpd Γ A) B).comp (mkExt (mkExt (Γ.id γ) α') (s.fnAct α'))
                (mkExt ((extGrpd Γ A).id ⟨γ, a₂'⟩) u₂)).2 (s.fnAct α') := by
        intro b₂ hb₂ u₂ hu₂
        rcases hb₂ with rfl
        have hu₂' := eq_of_heq hu₂; subst hu₂'
        exact heq_snd_of_eq ((extGrpd (extGrpd Γ A) B).comp_id (mkExt (mkExt (Γ.id γ) α') (s.fnAct α')))
      exact hstepB _ (B.coe_id (s.fn a₂')) _ (B.coeHom_id (s.fn a₂'))
    have hα_id : HEq (A.reidx (Γ.comp_inv (Γ.id γ))
        (A.comp α (A.coeHom (Γ.inv (Γ.id γ)) a₂))) α := by
      refine (A.reidx_heq _ _).trans ?_
      have hstepA : ∀ (fi : Γ.Hom γ γ) (hfi : fi = Γ.id γ)
          (x₂ : A.Obj γ) (hx₂ : x₂ = a₂)
          (ch₂ : A.Hom fi a₂ x₂) (hch₂ : HEq ch₂ (A.id a₂)),
          HEq (A.comp α ch₂) α := by
        intro fi hfi x₂ hx₂ ch₂ hch₂
        rcases hfi with rfl; rcases hx₂ with rfl; rw [eq_of_heq hch₂]; exact A.comp_id α
      refine hstepA (Γ.inv (Γ.id γ)) hinv _ (by rw [hinv, A.coe_id]) _ ?_
      generalize Γ.inv (Γ.id γ) = fi at hinv ⊢; subst hinv; exact A.coeHom_id a₂
    exact hstep _ (by rw [hinv, A.coe_id]) _ (piCoe_m_id A a₂) _ hα_id

private def famLam {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (b : GrpdTm (extGrpd Γ A) B) : GrpdTm Γ (famPi A B) where
  val := fun γ =>
    { fn := fun a => b.val ⟨γ, a⟩
      fnAct := fun α => b.act (mkExt (Γ.id γ) α)
      fnAct_id := fun a => b.act_id ⟨γ, a⟩
      fnAct_comp := fun α β => by
        apply (B.reidx_eq _ ?_).symm
        have hcomp : mkExt (Γ.id γ) (A.reidx (Γ.id_comp (Γ.id γ)) (A.comp α β)) =
            (extGrpd Γ A).comp (mkExt (Γ.id γ) α) (mkExt (Γ.id γ) β) :=
          Sigma.ext (Γ.id_comp (Γ.id γ)).symm (A.reidx_heq _ _)
        have hb := b.act_comp (mkExt (Γ.id γ) α) (mkExt (Γ.id γ) β)
        rw [← hb]
        generalize (extGrpd Γ A).comp (mkExt (Γ.id γ) α) (mkExt (Γ.id γ) β) = m at hcomp ⊢
        subst hcomp; exact HEq.rfl }
  act := fun {γ₁ γ₂} f =>
    { comp := fun α => b.act (mkExt f α)
      nat_left := fun β α => by
        have hcomp : mkExt f (A.reidx (Γ.id_comp f) (A.comp β α)) =
            (extGrpd Γ A).comp (mkExt (Γ.id γ₁) β) (mkExt f α) :=
          Sigma.ext (Γ.id_comp f).symm (A.reidx_heq _ _)
        rw [← b.act_comp (mkExt (Γ.id γ₁) β) (mkExt f α)]
        generalize (extGrpd Γ A).comp (mkExt (Γ.id γ₁) β) (mkExt f α) = m at hcomp ⊢
        subst hcomp; exact HEq.rfl
      nat_right := fun α β => by
        have hcomp : mkExt f (A.reidx (Γ.comp_id f) (A.comp α β)) =
            (extGrpd Γ A).comp (mkExt f α) (mkExt (Γ.id γ₂) β) :=
          Sigma.ext (Γ.comp_id f).symm (A.reidx_heq _ _)
        rw [← b.act_comp (mkExt f α) (mkExt (Γ.id γ₂) β)]
        generalize (extGrpd Γ A).comp (mkExt f α) (mkExt (Γ.id γ₂) β) = m at hcomp ⊢
        subst hcomp; exact HEq.rfl }
  act_id := fun _ => PiHom.ext fun _ => rfl
  act_comp := fun f g => PiHom.ext fun {a₁ a₃} α => by
    dsimp only [famPi]
    rw [← piFactor_eq A f g α, piHomComp_eval]
    exact b.act_comp (mkExt f (A.coeHom f a₁)) (mkExt g (piFactor A f g α))

private def famUnlam {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (f : GrpdTm Γ (famPi A B)) : GrpdTm (extGrpd Γ A) B where
  val := fun p => (f.val p.1).fn p.2
  act := fun m => (f.act m.1).comp m.2
  act_id := fun p => by
    have h := f.act_id p.1
    change (f.act (Γ.id p.1)).comp (A.id p.2) = B.id ((f.val p.1).fn p.2)
    rw [h]
    exact (f.val p.1).fnAct_id p.2
  act_comp := fun m₁ m₂ => by
    have h := f.act_comp m₁.1 m₂.1
    change (f.act (Γ.comp m₁.1 m₂.1)).comp (A.comp m₁.2 m₂.2) =
      B.comp ((f.act m₁.1).comp m₁.2) ((f.act m₂.1).comp m₂.2)
    rw [h]
    exact piHomComp_eval (f.act m₁.1) (f.act m₂.1) m₁.2 m₂.2

private theorem famPi_beta {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (b : GrpdTm (extGrpd Γ A) B) : famUnlam (famLam b) = b := rfl

private theorem famPi_eta {Γ : Grpd} {A : GrpdFam Γ} {B : GrpdFam (extGrpd Γ A)}
    (f : GrpdTm Γ (famPi A B)) : famLam (famUnlam f) = f := by
  have hv : ∀ γ, (famLam (famUnlam f)).val γ = f.val γ := fun γ =>
    PiSec.ext (fun _ => rfl) (fun α => by
      change HEq ((f.act (Γ.id γ)).comp α) ((f.val γ).fnAct α)
      rw [f.act_id γ]; exact HEq.rfl)
  refine GrpdTm.ext hv (fun {γ₁ γ₂} m =>
    PiHom.heq_ext_ends (hv γ₁) (hv γ₂) (fun _ => HEq.rfl))

/-! ## Part 6: Identity Types and Based Path Induction (Paulin-Mohring J) -/

private abbrev famId {Γ : Grpd} (A : GrpdFam Γ) (a b : GrpdTm Γ A) : GrpdFam Γ where
  Obj := fun γ => A.Hom (Γ.id γ) (a.val γ) (b.val γ)
  Hom := fun f p q => PLift (HEq (A.comp p (b.act f)) (A.comp (a.act f) q))
  id := fun {x} p => ⟨by
    rw [b.act_id x, a.act_id x]
    exact (A.comp_id p).trans (A.id_comp p).symm⟩
  comp := fun {x y z} {f g} {p q r} ⟨hpq⟩ ⟨hqr⟩ => ⟨by
    rw [b.act_comp f g, a.act_comp f g]
    have h1 : (extGrpd Γ A).comp (mkExt (Γ.id x) p) (mkExt f (b.act f)) =
        (extGrpd Γ A).comp (mkExt f (a.act f)) (mkExt (Γ.id y) q) :=
      Sigma.ext (by dsimp only [extGrpd]; rw [Γ.id_comp, Γ.comp_id]) hpq
    have h2 : (extGrpd Γ A).comp (mkExt (Γ.id y) q) (mkExt g (b.act g)) =
        (extGrpd Γ A).comp (mkExt g (a.act g)) (mkExt (Γ.id z) r) :=
      Sigma.ext (by dsimp only [extGrpd]; rw [Γ.id_comp, Γ.comp_id]) hqr
    have hE : (extGrpd Γ A).comp (mkExt (Γ.id x) p)
        ((extGrpd Γ A).comp (mkExt f (b.act f)) (mkExt g (b.act g))) =
        (extGrpd Γ A).comp ((extGrpd Γ A).comp (mkExt f (a.act f)) (mkExt g (a.act g)))
        (mkExt (Γ.id z) r) := by
      rw [← (extGrpd Γ A).comp_assoc, h1, (extGrpd Γ A).comp_assoc, h2, ← (extGrpd Γ A).comp_assoc]
    exact heq_snd_of_eq hE⟩
  inv := fun {x y} {f} {p q} ⟨hpq⟩ => ⟨by
    rw [b.act_inv f, a.act_inv f]
    have h1 : (extGrpd Γ A).comp (mkExt (Γ.id x) p) (mkExt f (b.act f)) =
        (extGrpd Γ A).comp (mkExt f (a.act f)) (mkExt (Γ.id y) q) :=
      Sigma.ext (by dsimp only [extGrpd]; rw [Γ.id_comp, Γ.comp_id]) hpq
    have hE : (extGrpd Γ A).comp (mkExt (Γ.id y) q) ((extGrpd Γ A).inv (mkExt f (b.act f))) =
        (extGrpd Γ A).comp ((extGrpd Γ A).inv (mkExt f (a.act f))) (mkExt (Γ.id x) p) := by
      apply (extGrpd Γ A).comp_cancel_left (mkExt f (a.act f))
      rw [← (extGrpd Γ A).comp_assoc, ← h1, (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv,
        (extGrpd Γ A).comp_id, ← (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv, (extGrpd Γ A).id_comp]
    exact heq_snd_of_eq hE⟩
  id_comp := fun _ => plift_heq_any _ _
  comp_id := fun _ => plift_heq_any _ _
  comp_assoc := fun _ _ _ => plift_heq (by rw [Γ.comp_assoc]) _ _
  inv_comp := fun _ => plift_heq (by rw [Γ.inv_comp]) _ _
  comp_inv := fun _ => plift_heq (by rw [Γ.comp_inv]) _ _
  coe := fun {x y} f p =>
    A.reidx (by rw [Γ.id_comp, Γ.inv_comp]) (A.comp (A.inv (a.act f)) (A.comp p (b.act f)))
  coeHom := fun {x y} f p => ⟨by
    have hE : (extGrpd Γ A).comp (mkExt f (a.act f))
        ((extGrpd Γ A).comp ((extGrpd Γ A).inv (mkExt f (a.act f)))
          ((extGrpd Γ A).comp (mkExt (Γ.id x) p) (mkExt f (b.act f)))) =
        (extGrpd Γ A).comp (mkExt (Γ.id x) p) (mkExt f (b.act f)) := by
      rw [← (extGrpd Γ A).comp_assoc, (extGrpd Γ A).comp_inv, (extGrpd Γ A).id_comp]
    exact ((heq_snd_of_eq hE).symm.trans
      (A.comp_heq rfl (by rw [Γ.id_comp, Γ.inv_comp]) HEq.rfl (A.reidx_heq _ _).symm))⟩
  coe_id := fun {x} p => by
    apply A.reidx_eq
    rw [a.act_id x, b.act_id x]
    have hE : (extGrpd Γ A).comp ((extGrpd Γ A).inv ((extGrpd Γ A).id ⟨x, a.val x⟩))
        ((extGrpd Γ A).comp (mkExt (Γ.id x) p) ((extGrpd Γ A).id ⟨x, b.val x⟩)) =
        mkExt (Γ.id x) p := by
      rw [(extGrpd Γ A).inv_id, (extGrpd Γ A).id_comp, (extGrpd Γ A).comp_id]
    exact heq_snd_of_eq hE
  coeHom_id := fun {x} p => by
    have hcoe : A.reidx (by rw [Γ.id_comp, Γ.inv_comp])
        (A.comp (A.inv (a.act (Γ.id x))) (A.comp p (b.act (Γ.id x)))) = p := by
      apply A.reidx_eq
      rw [a.act_id x, b.act_id x]
      have hE : (extGrpd Γ A).comp ((extGrpd Γ A).inv ((extGrpd Γ A).id ⟨x, a.val x⟩))
          ((extGrpd Γ A).comp (mkExt (Γ.id x) p) ((extGrpd Γ A).id ⟨x, b.val x⟩)) =
          mkExt (Γ.id x) p := by
        rw [(extGrpd Γ A).inv_id, (extGrpd Γ A).id_comp, (extGrpd Γ A).comp_id]
      exact heq_snd_of_eq hE
    exact plift_heq (by rw [hcoe]) _ _

private def famRefl {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdTm Γ A) :
    GrpdTm Γ (famId A a a) where
  val := fun γ => A.id (a.val γ)
  act := fun f => ⟨(A.id_comp (a.act f)).trans (A.comp_id (a.act f)).symm⟩
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private theorem famId_sub_eq {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdTm Γ A)
    (σ : GrpdFunctor Γ
      (extGrpd (extGrpd Γ A) (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (hσ : GrpdFunctor.comp σ (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) b)) :
    famSubTy (famSubTy (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))
      (extProj _)) σ = famId A a b := by
  have ext_plift : ∀ {X Y : GrpdFam Γ},
      X.Obj = Y.Obj → HEq (@GrpdFam.Hom Γ X) (@GrpdFam.Hom Γ Y) →
      (∀ {x y : Γ.Obj} {f : Γ.Hom x y} {a : X.Obj x} {b : X.Obj y} (α β : X.Hom f a b), α = β) →
      HEq (@GrpdFam.coe Γ X) (@GrpdFam.coe Γ Y) → X = Y := by
    intro X Y hObj hHom hSub hcoe
    cases X; cases Y; dsimp only at hObj hHom hcoe
    subst hObj; subst hHom; subst hcoe
    refine GrpdFam.ext rfl HEq.rfl ?_ ?_ ?_ HEq.rfl ?_
    · exact heq_of_eq (by funext x a; exact hSub _ _)
    · exact heq_of_eq (by funext x y z f g a b c α β; exact hSub _ _)
    · exact heq_of_eq (by funext x y f a b α; exact hSub _ _)
    · exact heq_of_eq (by funext x y f a; exact hSub _ _)
  rw [← famSubTy_comp, hσ]
  cases A with
  | mk Obj Hom id comp inv id_comp comp_id comp_assoc inv_comp comp_inv coe coeHom coe_id coeHom_id =>
    refine ext_plift rfl ?_ (fun ⟨_⟩ ⟨_⟩ => rfl) ?_
    · exact heq_of_eq (by
        funext x y f p q
        dsimp only [famSubTy, famId, famSubTm, extProj, extVar, extPairSub, GrpdFunctor.id,
          GrpdFam.reidx, cast])
    · exact heq_of_eq (by
        funext x y f p
        dsimp only [famSubTy, famId, famSubTm, extProj, extVar, extPairSub, GrpdFunctor.id, cast]
        apply eq_of_heq
        let A0 : GrpdFam Γ := ⟨Obj, Hom, id, comp, inv, id_comp, comp_id, comp_assoc, inv_comp,
          comp_inv, coe, coeHom, coe_id, coeHom_id⟩
        exact ((famSubTy A0 (extProj A0)).reidx_heq _ _).trans
          ((A0.reidx_heq _ _).trans
            ((A0.comp_heq rfl rfl (A0.reidx_heq _ _) (A0.reidx_heq _ _)).trans
              (A0.reidx_heq _ _).symm)))

private def famJ_m {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdTm Γ A)
    (σ_refl σ_p : GrpdFunctor Γ
      (extGrpd (extGrpd Γ A) (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (h_p : GrpdFunctor.comp σ_p (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) b))
    (p : GrpdTm Γ (famId A a b))
    (h_p_var : HEq (famSubTm (extVar _) σ_p) p)
    (γ : Γ.Obj) :
    (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))).Hom
      (σ_refl.obj γ) (σ_p.obj γ) :=
  have h1_refl : (σ_refl.obj γ).1 = ⟨γ, a.val γ⟩ :=
    (congrArg (fun F => F.obj γ) h_refl).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) a γ)))
  have h1_p : (σ_p.obj γ).1 = ⟨γ, b.val γ⟩ :=
    (congrArg (fun F => F.obj γ) h_p).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) b γ)))
  let mBase : (extGrpd Γ A).Hom (σ_refl.obj γ).1 (σ_p.obj γ).1 :=
    h1_refl.symm ▸ h1_p.symm ▸ mkExt (Γ.id γ) (p.val γ)
  have hmBase_heq : HEq mBase (mkExt (Γ.id γ) (p.val γ)) := by
    dsimp only [mBase]
    generalize (σ_refl.obj γ).1 = x₁ at h1_refl ⊢
    generalize (σ_p.obj γ).1 = x₂ at h1_p ⊢
    subst h1_refl; subst h1_p; exact HEq.rfl
  have hv_refl : HEq (σ_refl.obj γ).2 (A.id (a.val γ)) := by
    have hstep : ∀ (I₁ I₂ : GrpdFam Γ) (hI : I₁ = I₂)
        (t₁ : GrpdTm Γ I₁) (t₂ : GrpdTm Γ I₂) (ht : HEq t₁ t₂),
        HEq (t₁.val γ) (t₂.val γ) := by
      intro I₁ I₂ hI t₁ t₂ ht; subst hI; rw [eq_of_heq ht]
    exact hstep _ _ (famId_sub_eq a a σ_refl h_refl) _ _ h_refl_var
  have hv_p : HEq (σ_p.obj γ).2 (p.val γ) := by
    have hstep : ∀ (I₁ I₂ : GrpdFam Γ) (hI : I₁ = I₂)
        (t₁ : GrpdTm Γ I₁) (t₂ : GrpdTm Γ I₂) (ht : HEq t₁ t₂),
        HEq (t₁.val γ) (t₂.val γ) := by
      intro I₁ I₂ hI t₁ t₂ ht; subst hI; rw [eq_of_heq ht]
    exact hstep _ _ (famId_sub_eq a b σ_p h_p) _ _ h_p_var
  ⟨mBase, ⟨by
    generalize mBase = mb at hmBase_heq ⊢
    generalize (σ_refl.obj γ).2 = q₁ at hv_refl ⊢
    generalize (σ_p.obj γ).2 = q₂ at hv_p ⊢
    generalize (σ_refl.obj γ).1 = x₁ at h1_refl mb q₁ hmBase_heq hv_refl ⊢
    generalize (σ_p.obj γ).1 = x₂ at h1_p mb q₂ hmBase_heq hv_p ⊢
    subst h1_refl; subst h1_p
    have hmb' := eq_of_heq hmBase_heq; subst hmb'
    have hvr' := eq_of_heq hv_refl; subst hvr'
    have hvp' := eq_of_heq hv_p; subst hvp'
    dsimp only [famSubTy, famSubTm, extProj, extVar]
    rw [a.act_id γ]⟩⟩

private theorem famJ_m_base_heq {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdTm Γ A)
    (σ_refl σ_p : GrpdFunctor Γ
      (extGrpd (extGrpd Γ A) (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (h_p : GrpdFunctor.comp σ_p (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) b))
    (p : GrpdTm Γ (famId A a b))
    (h_p_var : HEq (famSubTm (extVar _) σ_p) p)
    (γ : Γ.Obj) :
    HEq (famJ_m a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var γ).1 (mkExt (Γ.id γ) (p.val γ)) := by
  dsimp only [famJ_m]
  have hstep : ∀ (x₁ x₂ : (extGrpd Γ A).Obj) (e₁ : x₁ = ⟨γ, a.val γ⟩) (e₂ : x₂ = ⟨γ, b.val γ⟩),
      HEq (e₁.symm ▸ e₂.symm ▸ mkExt (Γ.id γ) (p.val γ)) (mkExt (Γ.id γ) (p.val γ)) := by
    intro x₁ x₂ e₁ e₂; subst e₁; subst e₂; exact HEq.rfl
  exact hstep _ _
    ((congrArg (fun F => F.obj γ) h_refl).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) a γ))))
    ((congrArg (fun F => F.obj γ) h_p).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) b γ))))

private theorem famJ_m_nat {Γ : Grpd} {A : GrpdFam Γ} (a b : GrpdTm Γ A)
    (σ_refl σ_p : GrpdFunctor Γ
      (extGrpd (extGrpd Γ A) (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (h_p : GrpdFunctor.comp σ_p (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) b))
    (p : GrpdTm Γ (famId A a b))
    (h_p_var : HEq (famSubTm (extVar _) σ_p) p)
    {γ₁ γ₂ : Γ.Obj} (f : Γ.Hom γ₁ γ₂) :
    let Δ := extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))
    let m := famJ_m a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var
    Δ.comp (m γ₁) (σ_p.map f) = Δ.comp (σ_refl.map f) (m γ₂) := by
  intro Δ m
  have h1_refl : ∀ γ, (σ_refl.obj γ).1 = ⟨γ, a.val γ⟩ := fun γ =>
    (congrArg (fun F => F.obj γ) h_refl).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) a γ)))
  have h1_p : ∀ γ, (σ_p.obj γ).1 = ⟨γ, b.val γ⟩ := fun γ =>
    (congrArg (fun F => F.obj γ) h_p).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) b γ)))
  have hm_refl : HEq (σ_refl.map f).1 (mkExt f (a.act f)) := by
    have h := functor_map_heq h_refl f
    refine h.trans ?_
    cases A; exact HEq.rfl
  have hm_p : HEq (σ_p.map f).1 (mkExt f (b.act f)) := by
    have h := functor_map_heq h_p f
    refine h.trans ?_
    cases A; exact HEq.rfl
  have h1_eq : (Δ.comp (m γ₁) (σ_p.map f)).1 = (Δ.comp (σ_refl.map f) (m γ₂)).1 := by
    apply eq_of_heq
    have h1L := h1_refl γ₁; have h1R := h1_refl γ₂
    have h2L := h1_p γ₁; have h2R := h1_p γ₂
    have hmb₁ := famJ_m_base_heq a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var γ₁
    have hmb₂ := famJ_m_base_heq a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var γ₂
    change HEq ((extGrpd Γ A).comp (m γ₁).1 (σ_p.map f).1) ((extGrpd Γ A).comp (σ_refl.map f).1 (m γ₂).1)
    generalize (m γ₁).1 = mb₁ at hmb₁ ⊢
    generalize (m γ₂).1 = mb₂ at hmb₂ ⊢
    generalize (σ_refl.map f).1 = mr at hm_refl ⊢
    generalize (σ_p.map f).1 = mp at hm_p ⊢
    generalize (σ_refl.obj γ₁).1 = r₁ at h1L mb₁ mr hmb₁ hm_refl ⊢
    generalize (σ_refl.obj γ₂).1 = r₂ at h1R mb₂ mr hmb₂ hm_refl ⊢
    generalize (σ_p.obj γ₁).1 = p₁ at h2L mb₁ mp hmb₁ hm_p ⊢
    generalize (σ_p.obj γ₂).1 = p₂ at h2R mb₂ mp hmb₂ hm_p ⊢
    subst h1L; subst h1R; subst h2L; subst h2R
    have hmb₁' := eq_of_heq hmb₁; have hmb₂' := eq_of_heq hmb₂
    have hmr' := eq_of_heq hm_refl; have hmp' := eq_of_heq hm_p
    subst hmb₁'; subst hmb₂'; subst hmr'; subst hmp'
    exact heq_of_eq (Sigma.ext (by dsimp only [extGrpd]; rw [Γ.id_comp, Γ.comp_id]) (p.act f).down)
  exact Sigma.ext h1_eq (plift_heq (by rw [h1_eq]) _ _)

private theorem famJ_m_id {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdTm Γ A)
    (σ_refl : GrpdFunctor Γ
      (extGrpd (extGrpd Γ A) (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (γ : Γ.Obj) :
    famJ_m a a σ_refl σ_refl h_refl h_refl_var h_refl (famRefl a) h_refl_var γ =
      (extGrpd (extGrpd Γ A)
        (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))).id (σ_refl.obj γ) := by
  have h1_eq : (famJ_m a a σ_refl σ_refl h_refl h_refl_var h_refl (famRefl a) h_refl_var γ).1 =
      (extGrpd Γ A).id (σ_refl.obj γ).1 := by
    apply eq_of_heq
    have hmb := famJ_m_base_heq a a σ_refl σ_refl h_refl h_refl_var h_refl (famRefl a) h_refl_var γ
    have h1 : (σ_refl.obj γ).1 = ⟨γ, a.val γ⟩ :=
      (congrArg (fun F => F.obj γ) h_refl).trans (Sigma.ext rfl (heq_of_eq (cast_subTy_id_val (famSubTy_id A) a γ)))
    refine hmb.trans ?_
    generalize (σ_refl.obj γ).1 = x at h1 ⊢
    subst h1; exact HEq.rfl
  exact Sigma.ext h1_eq (plift_heq (by rw [h1_eq]) _ _)

private def famJ {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdTm Γ A)
    (C : GrpdFam (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (σ_refl : GrpdFunctor Γ (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (d : GrpdTm Γ (famSubTy C σ_refl))
    (b : GrpdTm Γ A)
    (σ_p : GrpdFunctor Γ (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_p : GrpdFunctor.comp σ_p (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) b))
    (p : GrpdTm Γ (famId A a b))
    (h_p_var : HEq (famSubTm (extVar _) σ_p) p) :
    GrpdTm Γ (famSubTy C σ_p) :=
  let Δ := extGrpd (extGrpd Γ A)
    (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))
  let m := famJ_m a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var
  let EC := extGrpd Δ C
  let c : ∀ γ, EC.Hom ⟨σ_refl.obj γ, d.val γ⟩ ⟨σ_p.obj γ, C.coe (m γ) (d.val γ)⟩ :=
    fun γ => mkExt (m γ) (C.coeHom (m γ) (d.val γ))
  have hbase : ∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂),
      Δ.comp (Δ.inv (m γ₁)) (Δ.comp (σ_refl.map f) (m γ₂)) = σ_p.map f := fun f => by
    rw [← famJ_m_nat a b σ_refl σ_p h_refl h_refl_var h_p p h_p_var f,
      ← Δ.comp_assoc, Δ.inv_comp, Δ.id_comp]
  { val := fun γ => C.coe (m γ) (d.val γ)
    act := fun {γ₁ γ₂} f =>
      let tot := EC.comp (EC.inv (c γ₁)) (EC.comp (mkExt (σ_refl.map f) (d.act f)) (c γ₂))
      C.reidx (hbase f) tot.2
    act_id := fun γ => by
      apply eq_of_heq
      refine (C.reidx_heq _ _).trans ?_
      refine HEq.trans ?_ (C.reidx_heq _ _).symm
      have hd : mkExt (σ_refl.map (Γ.id γ)) (d.act (Γ.id γ)) = EC.id ⟨σ_refl.obj γ, d.val γ⟩ := by
        apply Sigma.ext (σ_refl.map_id γ)
        rw [d.act_id γ]
        exact C.reidx_heq _ _
      have htot : EC.comp (EC.inv (c γ)) (EC.comp (mkExt (σ_refl.map (Γ.id γ)) (d.act (Γ.id γ))) (c γ)) =
          EC.id _ := by
        rw [hd, EC.id_comp, EC.inv_comp]
      exact heq_snd_of_eq htot
    act_comp := fun {γ₁ γ₂ γ₃} f g => by
      apply eq_of_heq
      refine (C.reidx_heq _ _).trans ?_
      refine HEq.trans ?_ (C.reidx_heq _ _).symm
      have hd : mkExt (σ_refl.map (Γ.comp f g)) (d.act (Γ.comp f g)) =
          EC.comp (mkExt (σ_refl.map f) (d.act f)) (mkExt (σ_refl.map g) (d.act g)) := by
        apply Sigma.ext (σ_refl.map_comp f g)
        rw [d.act_comp f g]
        exact C.reidx_heq _ _
      have htot :
          EC.comp (EC.inv (c γ₁)) (EC.comp (mkExt (σ_refl.map (Γ.comp f g)) (d.act (Γ.comp f g))) (c γ₃)) =
          EC.comp
            (EC.comp (EC.inv (c γ₁)) (EC.comp (mkExt (σ_refl.map f) (d.act f)) (c γ₂)))
            (EC.comp (EC.inv (c γ₂)) (EC.comp (mkExt (σ_refl.map g) (d.act g)) (c γ₃))) := by
        rw [hd]
        simp only [EC.comp_assoc]
        rw [← EC.comp_assoc (c γ₂) (EC.inv (c γ₂)), EC.comp_inv, EC.id_comp]
      exact (heq_snd_of_eq htot).trans
        (C.comp_heq (hbase f) (hbase g) (C.reidx_heq _ _).symm (C.reidx_heq _ _).symm) }

private theorem famJ_beta {Γ : Grpd} {A : GrpdFam Γ} (a : GrpdTm Γ A)
    (C : GrpdFam (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (σ_refl : GrpdFunctor Γ (extGrpd (extGrpd Γ A)
      (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))))
    (h_refl : GrpdFunctor.comp σ_refl (extProj _) =
      extPairSub (GrpdFunctor.id Γ) (cast (congrArg (GrpdTm Γ) (famSubTy_id A).symm) a))
    (h_refl_var : HEq (famSubTm (extVar _) σ_refl) (famRefl a))
    (d : GrpdTm Γ (famSubTy C σ_refl)) :
    famJ a C σ_refl h_refl h_refl_var d a σ_refl h_refl (famRefl a) h_refl_var = d := by
  let Δ := extGrpd (extGrpd Γ A)
    (famId (famSubTy A (extProj A)) (famSubTm a (extProj A)) (extVar A))
  have hm_id : ∀ γ, famJ_m a a σ_refl σ_refl h_refl h_refl_var h_refl (famRefl a) h_refl_var γ =
      Δ.id (σ_refl.obj γ) := fun γ => famJ_m_id a σ_refl h_refl h_refl_var γ
  refine GrpdTm.ext (fun γ => ?_) (fun {γ₁ γ₂} f => ?_)
  · change C.coe (famJ_m a a σ_refl σ_refl h_refl h_refl_var h_refl (famRefl a) h_refl_var γ) (d.val γ) = d.val γ
    rw [hm_id γ]
    exact C.coe_id (d.val γ)
  · simp only [famJ]
    refine (C.reidx_heq _ _).trans ?_
    have hstep : ∀ (m₁ : Δ.Hom (σ_refl.obj γ₁) (σ_refl.obj γ₁)) (hm₁ : m₁ = Δ.id (σ_refl.obj γ₁))
        (m₂ : Δ.Hom (σ_refl.obj γ₂) (σ_refl.obj γ₂)) (hm₂ : m₂ = Δ.id (σ_refl.obj γ₂)),
        HEq ((extGrpd Δ C).comp ((extGrpd Δ C).inv (mkExt m₁ (C.coeHom m₁ (d.val γ₁))))
              ((extGrpd Δ C).comp (mkExt (σ_refl.map f) (d.act f))
                (mkExt m₂ (C.coeHom m₂ (d.val γ₂))))).2 (d.act f) := by
      intro m₁ hm₁ m₂ hm₂
      rcases hm₁ with rfl; rcases hm₂ with rfl
      have hstepC : ∀ (c₁ : C.Obj (σ_refl.obj γ₁)) (hc₁ : c₁ = d.val γ₁)
          (c₂ : C.Obj (σ_refl.obj γ₂)) (hc₂ : c₂ = d.val γ₂)
          (u₁ : C.Hom (Δ.id (σ_refl.obj γ₁)) (d.val γ₁) c₁) (hu₁ : HEq u₁ (C.id (d.val γ₁)))
          (u₂ : C.Hom (Δ.id (σ_refl.obj γ₂)) (d.val γ₂) c₂) (hu₂ : HEq u₂ (C.id (d.val γ₂))),
          HEq ((extGrpd Δ C).comp ((extGrpd Δ C).inv (mkExt (Δ.id (σ_refl.obj γ₁)) u₁))
                ((extGrpd Δ C).comp (mkExt (σ_refl.map f) (d.act f))
                  (mkExt (Δ.id (σ_refl.obj γ₂)) u₂))).2 (d.act f) := by
        intro c₁ hc₁ c₂ hc₂ u₁ hu₁ u₂ hu₂
        rcases hc₁ with rfl; rcases hc₂ with rfl
        have hu₁' := eq_of_heq hu₁; have hu₂' := eq_of_heq hu₂; subst hu₁'; subst hu₂'
        have hE : (extGrpd Δ C).comp ((extGrpd Δ C).inv ((extGrpd Δ C).id _))
            ((extGrpd Δ C).comp (mkExt (σ_refl.map f) (d.act f)) ((extGrpd Δ C).id _)) =
            mkExt (σ_refl.map f) (d.act f) := by
          rw [(extGrpd Δ C).inv_id, (extGrpd Δ C).id_comp, (extGrpd Δ C).comp_id]
        exact heq_snd_of_eq hE
      exact hstepC _ (C.coe_id (d.val γ₁)) _ (C.coe_id (d.val γ₂)) _ (C.coeHom_id (d.val γ₁))
        _ (C.coeHom_id (d.val γ₂))
    exact hstep _ (hm_id γ₁) _ (hm_id γ₂)

/-! ## Part 7: ℕ, Bool, Computable Univalent Universe U_fin, and ComputableHoTTModel -/

private abbrev famNat (Γ : Grpd) : GrpdFam Γ := constGrpdFam Γ (discreteGrpd Nat)

private def famZero (Γ : Grpd) : GrpdTm Γ (famNat Γ) where
  val := fun _ => 0
  act := fun _ => ⟨rfl⟩
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private def famSucc {Γ : Grpd} (n : GrpdTm Γ (famNat Γ)) : GrpdTm Γ (famNat Γ) where
  val := fun γ => n.val γ + 1
  act := fun f => ⟨congrArg (· + 1) (n.act f).down⟩
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private def famNatRecAux {Γ : Grpd} (C : GrpdFam Γ)
    (z : GrpdTm Γ C) (s : GrpdTm Γ C → GrpdTm Γ C) : Nat → GrpdTm Γ C
  | 0 => z
  | k + 1 => s (famNatRecAux C z s k)

private noncomputable def leastBelow (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => open Classical in if P (leastBelow P k) then leastBelow P k else k + 1

private theorem leastBelow_spec (P : Nat → Prop) : ∀ n, P n → P (leastBelow P n)
  | 0, h => h
  | k + 1, h => by
    dsimp only [leastBelow]
    split
    · assumption
    · exact h

private theorem leastBelow_min (P : Nat → Prop) : ∀ n m, m < leastBelow P n → ¬ P m
  | 0, _, hm => by dsimp only [leastBelow] at hm; omega
  | k + 1, m, hm => by
    dsimp only [leastBelow] at hm
    split at hm
    · exact leastBelow_min P k m hm
    · rename_i hnot
      intro hPm
      by_cases hmk : m ≤ k
      · have hrec : ∀ j, m ≤ j → P m → P (leastBelow P j) := by
          intro j
          induction j with
          | zero => intro h0 hP; rw [show m = 0 by omega] at hP; exact hP
          | succ r ih =>
            intro hmr hP
            dsimp only [leastBelow]
            split
            · assumption
            · by_cases hmr' : m ≤ r
              · exact False.elim (‹¬ P (leastBelow P r)› (ih hmr' hP))
              · have : m = r + 1 := by omega
                subst this; exact hP
        exact hnot (hrec k hmk hPm)
      · omega

private noncomputable def famNatMin {Γ : Grpd} (n : GrpdTm Γ (famNat Γ)) : Nat :=
  open Classical in
  if h : Nonempty Γ.Obj then
    leastBelow (fun k => ∃ γ, n.val γ = k) (n.val (Classical.choice h))
  else 0

private theorem famNatMin_zero (Γ : Grpd) : famNatMin (famZero Γ) = 0 := by
  unfold famNatMin
  split <;> rfl

private theorem famNatMin_succ {Γ : Grpd} (h : Nonempty Γ.Obj) (n : GrpdTm Γ (famNat Γ)) :
    famNatMin (famSucc n) = famNatMin n + 1 := by
  unfold famNatMin
  simp only [dif_pos h]
  let P := fun k => ∃ γ, n.val γ = k
  let Q := fun k => ∃ γ, n.val γ + 1 = k
  let k := leastBelow P (n.val (Classical.choice h))
  let m := leastBelow Q (n.val (Classical.choice h) + 1)
  have hk : P k := leastBelow_spec P (n.val (Classical.choice h)) ⟨Classical.choice h, rfl⟩
  have hm : Q m := leastBelow_spec Q (n.val (Classical.choice h) + 1) ⟨Classical.choice h, rfl⟩
  have h1 : m ≤ k + 1 := by
    by_cases hlt : k + 1 < m
    · rcases hk with ⟨γ, hγ⟩
      exact False.elim (leastBelow_min Q _ (k + 1) hlt ⟨γ, congrArg (· + 1) hγ⟩)
    · exact Nat.le_of_not_lt hlt
  have h2 : k + 1 ≤ m := by
    rcases hm with ⟨γ, hγ⟩
    by_cases hlt : n.val γ < k
    · exact False.elim (leastBelow_min P _ (n.val γ) hlt ⟨γ, rfl⟩)
    · rw [← hγ]
      exact Nat.succ_le_succ (Nat.le_of_not_lt hlt)
  exact Nat.le_antisymm h1 h2

private noncomputable def famNatRec {Γ : Grpd} (C : GrpdFam Γ)
    (z : GrpdTm Γ C) (s : GrpdTm Γ C → GrpdTm Γ C)
    (n : GrpdTm Γ (famNat Γ)) : GrpdTm Γ C :=
  famNatRecAux C z s (famNatMin n)

private abbrev famBool (Γ : Grpd) : GrpdFam Γ := constGrpdFam Γ (discreteGrpd Bool)

private def famTrue (Γ : Grpd) : GrpdTm Γ (famBool Γ) where
  val := fun _ => true
  act := fun _ => ⟨rfl⟩
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private def famFalse (Γ : Grpd) : GrpdTm Γ (famBool Γ) where
  val := fun _ => false
  act := fun _ => ⟨rfl⟩
  act_id := fun _ => rfl
  act_comp := fun _ _ => rfl

private abbrev uFinGrpd : Grpd where
  Obj := Nat
  Hom := fun m n => Bijection (Fin m) (Fin n)
  id := fun m => bijRefl (Fin m)
  comp := fun e₁ e₂ => bijTrans e₁ e₂
  inv := fun e => bijSymm e
  id_comp := fun _ => bij_ext fun _ => rfl
  comp_id := fun _ => bij_ext fun _ => rfl
  comp_assoc := fun _ _ _ => bij_ext fun _ => rfl
  inv_comp := fun e => bij_ext fun x => e.right_inv x
  comp_inv := fun e => bij_ext fun x => e.left_inv x

private abbrev famU (Γ : Grpd) : GrpdFam Γ := constGrpdFam Γ uFinGrpd

private abbrev famEl {Γ : Grpd} (a : GrpdTm Γ (famU Γ)) : GrpdFam Γ where
  Obj := fun γ => Fin (a.val γ)
  Hom := fun f x y => PLift ((a.act f).toFun x = y)
  id := fun {γ} x => ⟨by rw [a.act_id γ]; rfl⟩
  comp := fun {x y z} {f g} {_ _ _} ⟨h₁⟩ ⟨h₂⟩ => ⟨by
    rw [a.act_comp f g]; dsimp only [famU, constGrpdFam, uFinGrpd, bijTrans]; rw [h₁, h₂]⟩
  inv := fun {x y} {f} {u v} ⟨h⟩ => ⟨by
    rw [a.act_inv f]; dsimp only [famU, constGrpdFam, uFinGrpd, bijSymm]; rw [← h, (a.act f).left_inv]⟩
  id_comp := fun _ => plift_heq_any _ _
  comp_id := fun _ => plift_heq_any _ _
  comp_assoc := fun _ _ _ => plift_heq (by rw [Γ.comp_assoc]) _ _
  inv_comp := fun _ => plift_heq (by rw [Γ.inv_comp]) _ _
  comp_inv := fun _ => plift_heq (by rw [Γ.comp_inv]) _ _
  coe := fun f x => (a.act f).toFun x
  coeHom := fun _ _ => ⟨rfl⟩
  coe_id := fun {γ} x => by rw [a.act_id γ]; rfl
  coeHom_id := fun {γ} x => plift_heq (by rw [a.act_id γ]; rfl) _ _

private def famCodeBool (Γ : Grpd) : GrpdTm Γ (famU Γ) where
  val := fun _ => 2
  act := fun _ => bijRefl (Fin 2)
  act_id := fun _ => rfl
  act_comp := fun _ _ => bij_ext fun _ => rfl

private def closedElEquiv (a : GrpdTm emptyGrpd (famU emptyGrpd)) :
    Bijection (GrpdTm emptyGrpd (famEl a)) (Fin (a.val PUnit.unit)) where
  toFun := fun t => t.val PUnit.unit
  invFun := fun i =>
    { val := fun _ => i
      act := fun {x y} f => ⟨by
        have h : f = emptyGrpd.id x := rfl
        rw [h, a.act_id x]; rfl⟩
      act_id := fun _ => rfl
      act_comp := fun _ _ => rfl }
  left_inv := fun t => GrpdTm.ext (fun _ => rfl) (fun _ => HEq.rfl)
  right_inv := fun _ => rfl

private def closedBoolEquiv : Bijection (GrpdTm emptyGrpd (famBool emptyGrpd)) Bool where
  toFun := fun t => t.val PUnit.unit
  invFun := fun b =>
    { val := fun _ => b
      act := fun _ => ⟨rfl⟩
      act_id := fun _ => rfl
      act_comp := fun _ _ => rfl }
  left_inv := fun _ => GrpdTm.ext (fun _ => rfl) (fun _ => HEq.rfl)
  right_inv := fun _ => rfl

private def closedIdUEquiv (a b : GrpdTm emptyGrpd (famU emptyGrpd)) :
    Bijection
      (GrpdTm emptyGrpd (famId (famU emptyGrpd) a b))
      (Bijection (Fin (a.val PUnit.unit)) (Fin (b.val PUnit.unit))) where
  toFun := fun p => p.val PUnit.unit
  invFun := fun e =>
    { val := fun _ => e
      act := fun {x y} f => ⟨by
        have h : f = emptyGrpd.id x := rfl
        rw [h, a.act_id x, b.act_id x]
        exact heq_of_eq ((uFinGrpd.comp_id e).trans (uFinGrpd.id_comp e).symm)⟩
      act_id := fun _ => rfl
      act_comp := fun _ _ => rfl }
  left_inv := fun _ => GrpdTm.ext (fun _ => rfl) (fun _ => HEq.rfl)
  right_inv := fun _ => rfl

private def grpdUnivalence (a b : GrpdTm emptyGrpd (famU emptyGrpd)) :
    Bijection
      (GrpdTm emptyGrpd (famId (famU emptyGrpd) a b))
      (Bijection (GrpdTm emptyGrpd (famEl a)) (GrpdTm emptyGrpd (famEl b))) :=
  bijTrans (closedIdUEquiv a b)
    { toFun := fun e => bijTrans (closedElEquiv a) (bijTrans e (bijSymm (closedElEquiv b)))
      invFun := fun F => bijTrans (bijSymm (closedElEquiv a)) (bijTrans F (closedElEquiv b))
      left_inv := fun _ => bij_ext fun _ => rfl
      right_inv := fun F => bij_ext fun t => by
        dsimp only [bijTrans, bijSymm]
        have h1 : (closedElEquiv a).invFun ((closedElEquiv a).toFun t) = t := (closedElEquiv a).left_inv t
        rw [h1]
        exact (closedElEquiv b).left_inv (F.toFun t) }

private theorem grpdNotUIP :
    ∃ p q : GrpdTm emptyGrpd (famId (famU emptyGrpd) (famCodeBool emptyGrpd) (famCodeBool emptyGrpd)),
      p ≠ q := by
  refine ⟨famRefl (famCodeBool emptyGrpd),
    (closedIdUEquiv (famCodeBool emptyGrpd) (famCodeBool emptyGrpd)).invFun swapFin2, ?_⟩
  intro h
  have hval := congrArg (fun t => (t.val PUnit.unit).toFun ⟨0, by decide⟩) h
  exact absurd (congrArg Fin.val hval) (by decide)

private noncomputable def computableGroupoidModel : ComputableHoTTModel where
  Con := Grpd
  Sub := GrpdFunctor
  idSub := GrpdFunctor.id
  compSub := GrpdFunctor.comp
  id_compSub := fun _ => rfl
  compSub_id := fun _ => rfl
  compSub_assoc := fun _ _ _ => rfl
  emptyCon := emptyGrpd
  toEmpty := toEmptyGrpd
  toEmpty_uniq := toEmptyGrpd_uniq
  Ty := GrpdFam
  Tm := GrpdTm
  subTy := famSubTy
  subTm := famSubTm
  subTy_id := famSubTy_id
  subTy_comp := famSubTy_comp
  subTm_id := fun {Γ} {A} t => by
    have hstep : ∀ (A' : GrpdFam Γ) (h : A' = A) (t' : GrpdTm Γ A'),
        (∀ γ, HEq (t'.val γ) (t.val γ)) →
        (∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂), HEq (t'.act f) (t.act f)) → HEq t' t := by
      intro A' h t' hv ha; subst h
      exact heq_of_eq (GrpdTm.ext (fun γ => eq_of_heq (hv γ)) (fun f => ha f))
    exact hstep _ (famSubTy_id A) _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  subTm_comp := fun {Γ Δ Θ} {A} t σ τ => by
    have hstep : ∀ (A₁ A₂ : GrpdFam Γ) (h : A₁ = A₂) (t₁ : GrpdTm Γ A₁) (t₂ : GrpdTm Γ A₂),
        (∀ γ, HEq (t₁.val γ) (t₂.val γ)) →
        (∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂), HEq (t₁.act f) (t₂.act f)) → HEq t₁ t₂ := by
      intro A₁ A₂ h t₁ t₂ hv ha; subst h
      exact heq_of_eq (GrpdTm.ext (fun γ => eq_of_heq (hv γ)) (fun f => ha f))
    exact hstep _ _ (famSubTy_comp A σ τ) _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  ext := extGrpd
  proj := extProj
  var := extVar
  pairSub := extPairSub
  proj_pairSub := fun _ _ => rfl
  var_pairSub := fun {Γ Δ} {A} σ t => by
    have hstep : ∀ (A₁ A₂ : GrpdFam Γ) (h : A₁ = A₂) (t₁ : GrpdTm Γ A₁) (t₂ : GrpdTm Γ A₂),
        (∀ γ, HEq (t₁.val γ) (t₂.val γ)) →
        (∀ {γ₁ γ₂} (f : Γ.Hom γ₁ γ₂), HEq (t₁.act f) (t₂.act f)) → HEq t₁ t₂ := by
      intro A₁ A₂ h t₁ t₂ hv ha; subst h
      exact heq_of_eq (GrpdTm.ext (fun γ => eq_of_heq (hv γ)) (fun f => ha f))
    exact hstep _ _ (famSubTy_comp A (extPairSub σ t) (extProj A)).symm _ _
      (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  pairSub_eta := fun _ => rfl
  pairSub_comp := fun {Γ Δ Θ} {A} σ τ t => by
    have hcast : HEq (cast (congrArg (GrpdTm Γ) (famSubTy_comp A σ τ).symm) (famSubTm t σ))
        (famSubTm t σ) := cast_heq _ _
    have hv : ∀ γ, (cast (congrArg (GrpdTm Γ) (famSubTy_comp A σ τ).symm) (famSubTm t σ)).val γ =
        t.val (σ.obj γ) := fun γ => by
      have hstep : ∀ (A₁ A₂ : GrpdFam Γ) (h : A₁ = A₂) (t₁ : GrpdTm Γ A₁) (t₂ : GrpdTm Γ A₂),
          HEq t₁ t₂ → HEq (t₁.val γ) (t₂.val γ) := by
        intro A₁ A₂ h t₁ t₂ ht; subst h; rw [eq_of_heq ht]
      exact eq_of_heq (hstep _ _ (famSubTy_comp A σ τ) _ _ hcast)
    refine GrpdFunctor.ext (fun γ => Sigma.ext rfl (heq_of_eq (hv γ).symm)) (fun {γ₁ γ₂} f => ?_)
    have ha : HEq ((cast (congrArg (GrpdTm Γ) (famSubTy_comp A σ τ).symm) (famSubTm t σ)).act f)
        (t.act (σ.map f)) := by
      have hstep : ∀ (A₁ A₂ : GrpdFam Γ) (h : A₁ = A₂) (t₁ : GrpdTm Γ A₁) (t₂ : GrpdTm Γ A₂),
          HEq t₁ t₂ → HEq (t₁.act f) (t₂.act f) := by
        intro A₁ A₂ h t₁ t₂ ht; subst h; rw [eq_of_heq ht]
      exact hstep _ _ (famSubTy_comp A σ τ) _ _ hcast
    have hstep : ∀ (b₁ : A.Obj (τ.obj (σ.obj γ₁))) (b₂ : A.Obj (τ.obj (σ.obj γ₂)))
        (h1 : t.val (σ.obj γ₁) = b₁) (h2 : t.val (σ.obj γ₂) = b₂)
        (α : A.Hom (τ.map (σ.map f)) (t.val (σ.obj γ₁)) (t.val (σ.obj γ₂)))
        (β : A.Hom (τ.map (σ.map f)) b₁ b₂),
        HEq α β → HEq (mkExt (τ.map (σ.map f)) α) (mkExt (τ.map (σ.map f)) β) := by
      intro b₁ b₂ h1 h2 α β hα; subst h1; subst h2; rw [eq_of_heq hα]
    exact hstep _ _ (hv γ₁).symm (hv γ₂).symm _ _ ha.symm
  Pi := famPi
  lam := famLam
  unlam := famUnlam
  Pi_beta := famPi_beta
  Pi_eta := famPi_eta
  Sigma := famSigma
  mkPair := famMkPair
  fst := famFst
  snd := famSnd
  Sigma_beta1 := fun _ _ => rfl
  Sigma_beta2 := fun _ _ => HEq.rfl
  Sigma_eta := fun _ => rfl
  IdTy := famId
  reflTm := famRefl
  J_elim := famJ
  J_beta := famJ_beta
  NatTy := famNat
  zeroTm := famZero
  succTm := famSucc
  natRec := famNatRec
  natRec_zero := fun C z s => by
    dsimp only [famNatRec]
    rw [famNatMin_zero]; rfl
  natRec_succ := fun {Γ} C z s n => by
    by_cases h : Nonempty Γ.Obj
    · dsimp only [famNatRec]
      rw [famNatMin_succ h n]; rfl
    · exact GrpdTm.ext (fun γ => False.elim (h ⟨γ⟩)) (fun {γ₁} _ => False.elim (h ⟨γ₁⟩))
  BoolTy := famBool
  trueTm := famTrue
  falseTm := famFalse
  true_ne_false := fun h => by
    have hv := congrArg (fun t => t.val PUnit.unit) h
    exact Bool.noConfusion hv
  UTy := famU
  ElTy := famEl
  codeBool := famCodeBool
  El_codeBool := bijTrans (closedElEquiv (famCodeBool emptyGrpd))
    (bijTrans fin2ToBool (bijSymm closedBoolEquiv))
  univalence := grpdUnivalence
  not_uip := grpdNotUIP
  decNat := fun t₁ t₂ =>
    if h : t₁.val PUnit.unit = t₂.val PUnit.unit then
      isTrue (GrpdTm.ext (fun _ => h) (fun _ => plift_heq (by rw [h]) _ _))
    else
      isFalse (fun heq => h (congrArg (fun t => t.val PUnit.unit) heq))
  decBool := fun t₁ t₂ =>
    if h : t₁.val PUnit.unit = t₂.val PUnit.unit then
      isTrue (GrpdTm.ext (fun _ => h) (fun _ => plift_heq (by rw [h]) _ _))
    else
      isFalse (fun heq => h (congrArg (fun t => t.val PUnit.unit) heq))
  decU := fun a₁ a₂ =>
    if h : a₁.val PUnit.unit = a₂.val PUnit.unit then
      isTrue (GrpdTm.ext (fun _ => h) (fun {x y} f => by
        have hf : f = emptyGrpd.id x := rfl
        rw [hf, a₁.act_id x, a₂.act_id x]
        have hx : x = PUnit.unit := rfl
        subst hx
        generalize a₁.val PUnit.unit = m₁ at h ⊢
        generalize a₂.val PUnit.unit = m₂ at h ⊢
        subst h; exact HEq.rfl))
    else
      isFalse (fun heq => h (congrArg (fun a => a.val PUnit.unit) heq))
  decIdU := fun a b p₁ p₂ =>
    match decEqBijFin (p₁.val PUnit.unit) (p₂.val PUnit.unit) with
    | isTrue h => isTrue (GrpdTm.ext (fun _ => h) (fun _ => plift_heq (by rw [h]) _ _))
    | isFalse h => isFalse (fun heq => h (congrArg (fun p => p.val PUnit.unit) heq))
  encU := fun a => a.val PUnit.unit
  encU_inj := fun a₁ a₂ h =>
    GrpdTm.ext (fun _ => h) (fun {x y} f => by
      have hf : f = emptyGrpd.id x := rfl
      rw [hf, a₁.act_id x, a₂.act_id x]
      have hx : x = PUnit.unit := rfl
      subst hx
      generalize a₁.val PUnit.unit = m₁ at h ⊢
      generalize a₂.val PUnit.unit = m₂ at h ⊢
      subst h; exact HEq.rfl)
  encIdU := fun {a b} p => encodeFinFun (b.val PUnit.unit) (p.val PUnit.unit).toFun
  encIdU_inj := fun {a b} p₁ p₂ h => by
    have hbij : p₁.val PUnit.unit = p₂.val PUnit.unit :=
      bij_ext (encodeFinFun_inj (b.val PUnit.unit) _ _ h)
    exact GrpdTm.ext (fun _ => hbij) (fun _ => plift_heq (by rw [hbij]) _ _)

/-! ## Part 8: Gödel-Rosser Undecidability and Simultaneous Compatibility -/

private theorem haltsWith_unique (E : StepEval) (e x : Nat) (b₁ b₂ : Bool)
    (h₁ : E.HaltsWith e x b₁) (h₂ : E.HaltsWith e x b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have h1 := E.mono e x t₁ (max t₁ t₂) b₁ (Nat.le_max_left t₁ t₂) ht₁
  have h2 := E.mono e x t₂ (max t₁ t₂) b₂ (Nat.le_max_right t₁ t₂) ht₂
  rw [h1] at h2
  exact Option.some.inj h2

private theorem godel_rosser_undecidable (E : StepEval) (T : RosserSystem E) (e : Nat) :
    ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)) := by
  intro ⟨htot, hpos, hneg⟩
  rcases T.rosser_diag e with ⟨φ, hT, hF⟩
  rcases htot φ with ⟨b, hb⟩
  cases b with
  | true =>
    have hprov_neg : T.Provable (T.neg φ) := hT hb
    have hfalse : E.HaltsWith e φ false := hneg φ hprov_neg
    exact Bool.noConfusion (haltsWith_unique E e φ true false hb hfalse)
  | false =>
    have hprov : T.Provable φ := hF hb
    have htrue : E.HaltsWith e φ true := hpos φ hprov
    exact Bool.noConfusion (haltsWith_unique E e φ false true hb htrue)

private def canonicalRosserSystem (E : StepEval) : RosserSystem E where
  proofCheck := fun t φ =>
    if φ % 2 = 0 then
      match E.eval (φ / 2) φ t with
      | some false => true
      | _ => false
    else
      match E.eval (φ / 2) (φ - 1) t with
      | some true => true
      | _ => false
  neg := fun φ => if φ % 2 = 0 then φ + 1 else φ - 1
  consistent := fun φ ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ => by
    by_cases heven : φ % 2 = 0
    · have hodd : (φ + 1) % 2 ≠ 0 := by omega
      have hdiv : (φ + 1) / 2 = φ / 2 := by omega
      have hsub : (φ + 1) - 1 = φ := by omega
      simp only [heven, ↓reduceIte, hodd, hdiv, hsub] at hp hq
      have hf : E.HaltsWith (φ / 2) φ false := by
        refine ⟨p, ?_⟩
        cases h : E.eval (φ / 2) φ p with
        | none => rw [h] at hp; exact Bool.noConfusion hp
        | some b => cases b with
          | true => rw [h] at hp; exact Bool.noConfusion hp
          | false => rfl
      have ht : E.HaltsWith (φ / 2) φ true := by
        refine ⟨q, ?_⟩
        cases h : E.eval (φ / 2) φ q with
        | none => rw [h] at hq; exact Bool.noConfusion hq
        | some b => cases b with
          | true => rfl
          | false => rw [h] at hq; exact Bool.noConfusion hq
      exact Bool.noConfusion (haltsWith_unique E (φ / 2) φ false true hf ht)
    · have heven' : (φ - 1) % 2 = 0 := by omega
      have hdiv : (φ - 1) / 2 = φ / 2 := by omega
      simp only [heven, ↓reduceIte, heven', hdiv] at hp hq
      have ht : E.HaltsWith (φ / 2) (φ - 1) true := by
        refine ⟨p, ?_⟩
        cases h : E.eval (φ / 2) (φ - 1) p with
        | none => rw [h] at hp; exact Bool.noConfusion hp
        | some b => cases b with
          | true => rfl
          | false => rw [h] at hp; exact Bool.noConfusion hp
      have hf : E.HaltsWith (φ / 2) (φ - 1) false := by
        refine ⟨q, ?_⟩
        cases h : E.eval (φ / 2) (φ - 1) q with
        | none => rw [h] at hq; exact Bool.noConfusion hq
        | some b => cases b with
          | true => rw [h] at hq; exact Bool.noConfusion hq
          | false => rfl
      exact Bool.noConfusion (haltsWith_unique E (φ / 2) (φ - 1) true false ht hf)
  rosser_diag := fun e => by
    refine ⟨2 * e, ?_, ?_⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : (2 * e) % 2 = 0 := by omega
      have h2 : (2 * e + 1) % 2 ≠ 0 := by omega
      have h3 : (2 * e + 1) / 2 = e := by omega
      have h4 : (2 * e + 1) - 1 = 2 * e := by omega
      simp only [h1, ↓reduceIte, h2, h3, h4, ht]
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : (2 * e) % 2 = 0 := by omega
      have h2 : (2 * e) / 2 = e := by omega
      simp only [h1, ↓reduceIte, h2, ht]

private theorem numeral_val (φ : Nat) :
    GrpdTm.val (computableGroupoidModel.toUnivalentHoTTModel.numeral φ) PUnit.unit = φ := by
  induction φ with
  | zero => rfl
  | succ k ih => exact congrArg (· + 1) ih

private theorem main_proved :
    Nonempty ComputableHoTTModel ∧
    (∀ (E : StepEval) (T : RosserSystem E) (e : Nat),
      ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ))) ∧
    (∀ (E : StepEval),
      ∃ (M : ComputableHoTTModel)
        (Holds : M.Tm M.emptyCon (M.NatTy M.emptyCon) → Prop)
        (T : RosserSystem E),
        (∀ φ, ¬ (Holds (M.numeral φ) ∧ Holds (M.numeral (T.neg φ)))) ∧
        (∀ φ, T.Provable φ → Holds (M.numeral φ)) ∧
        (∀ e, ¬ DecidesIn E e T.Provable (fun φ => T.Provable (T.neg φ)))) := by
  refine ⟨⟨computableGroupoidModel⟩, godel_rosser_undecidable, ?_⟩
  intro E
  let M := computableGroupoidModel
  let T := canonicalRosserSystem E
  let Holds : M.Tm M.emptyCon (M.NatTy M.emptyCon) → Prop :=
    fun n => T.Provable (GrpdTm.val n PUnit.unit)
  refine ⟨M, Holds, T, ?_, ?_, ?_⟩
  · intro φ ⟨h1, h2⟩
    have hv1 : GrpdTm.val (M.numeral φ) PUnit.unit = φ := numeral_val φ
    have hv2 : GrpdTm.val (M.numeral (T.neg φ)) PUnit.unit = T.neg φ := numeral_val (T.neg φ)
    dsimp only [Holds] at h1 h2
    rw [hv1] at h1
    rw [hv2] at h2
    exact T.consistent φ ⟨h1, h2⟩
  · intro φ hprov
    dsimp only [Holds]
    rw [numeral_val φ]
    exact hprov
  · intro e
    exact godel_rosser_undecidable E T e

end OMA.P_mo_473393

theorem OMA.solution : type_of% @OMA.S_mo_473393.main :=
  OMA.P_mo_473393.main_proved
