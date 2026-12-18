import OMAStatements.S_mo_390450

/-!
# Proof of Non-Equivalence `O ≄ A₂ ⊗_BV A₂` in `Grpd` (MathOverflow 390450)

Constructive (zero `Classical.choice`) proof of `OMA.S_mo_390450.main`:
1. Explicit Eckmann-Hilton comparison functor `ehToO : A2TensorA2Alg X → OGrpdAlg X`
   with natural isomorphism `ehPhi : alg1 ≅ alg2`.
2. Full classification and rigidity on deloopings `deloopGrpd G`: every `O`-algebra
   forces `G` to be abelian, and every `(A₂ ⊗_BV A₂)`-algebra forces all four unit
   homotopies to be trivial, yielding Mac Lane pentagon and symmetry involution.
3. Explicit non-pentagon `O`-algebra `nonPentagonOAlg` on `B(ℤ)` and proof that
   no `(A₂ ⊗_BV A₂)`-algebra on `B(ℤ)` induces an `O`-algebra monoidally isomorphic
   to it.
-/

namespace OMA.S_mo_390450

/-! ## Section 1: Groupoid Transport and Inverse Naturality Helpers -/

private def grpdEqR {X : Grpd} {a b c : X.Obj} (h : b = c) (f : X.Hom a b) : X.Hom a c :=
  h ▸ f

private def grpdEqL {X : Grpd} {a b c : X.Obj} (h : a = b) (f : X.Hom a c) : X.Hom b c :=
  h ▸ f

private theorem grpdEqL_grpdEqR {X : Grpd} {a a' b b' : X.Obj}
    (ha : a = a') (hb : b = b') (f : X.Hom a b) :
    grpdEqL ha (grpdEqR hb f) = hb ▸ (ha ▸ f) := by
  cases ha
  cases hb
  rfl

private theorem grpd_inv_nat {X : Grpd} {a b c d : X.Obj}
    (g : X.Hom b d) (f : X.Hom a c) (u : X.Hom a b) (v : X.Hom c d)
    (h : X.comp g u = X.comp v f) :
    X.comp (X.inv v) g = X.comp f (X.inv u) := by
  calc X.comp (X.inv v) g
      = X.comp (X.inv v) (X.comp g (X.id b)) := by rw [X.comp_id]
    _ = X.comp (X.inv v) (X.comp g (X.comp u (X.inv u))) := by rw [X.comp_inv]
    _ = X.comp (X.inv v) (X.comp (X.comp g u) (X.inv u)) := by rw [X.comp_assoc]
    _ = X.comp (X.inv v) (X.comp (X.comp v f) (X.inv u)) := by rw [h]
    _ = X.comp (X.comp (X.inv v) v) (X.comp f (X.inv u)) := by
        simp only [X.comp_assoc]
    _ = X.comp (X.id c) (X.comp f (X.inv u)) := by rw [X.inv_comp]
    _ = X.comp f (X.inv u) := X.id_comp _

private theorem grpd_inv_nat_symm {X : Grpd} {a b c d : X.Obj}
    (g : X.Hom b d) (f : X.Hom a c) (u : X.Hom a b) (v : X.Hom c d)
    (h : X.comp v f = X.comp g u) :
    X.comp f (X.inv u) = X.comp (X.inv v) g :=
  (grpd_inv_nat g f u v h.symm).symm

private theorem lUnit_inv_nat {X : Grpd} (A : A2GrpdAlg X) {x y : X.Obj} (f : X.Hom x y) :
    X.comp (A.onHom (X.id A.e) f) (X.inv (A.lUnit x)) =
      X.comp (X.inv (A.lUnit y)) f :=
  grpd_inv_nat_symm f (A.onHom (X.id A.e) f) (A.lUnit x) (A.lUnit y) (A.lUnit_nat f).symm

private theorem rUnit_inv_nat {X : Grpd} (A : A2GrpdAlg X) {x y : X.Obj} (f : X.Hom x y) :
    X.comp (A.onHom f (X.id A.e)) (X.inv (A.rUnit x)) =
      X.comp (X.inv (A.rUnit y)) f :=
  grpd_inv_nat_symm f (A.onHom f (X.id A.e)) (A.rUnit x) (A.rUnit y) (A.rUnit_nat f).symm

private def lUnit_e2 {X : Grpd} (T : A2TensorA2Alg X) (x : X.Obj) :
    X.Hom (T.alg1.onObj T.alg2.e x) x :=
  grpdEqL (congrArg (fun u => T.alg1.onObj u x) T.unit_eq) (T.alg1.lUnit x)

private def rUnit_e2 {X : Grpd} (T : A2TensorA2Alg X) (x : X.Obj) :
    X.Hom (T.alg1.onObj x T.alg2.e) x :=
  grpdEqL (congrArg (fun u => T.alg1.onObj x u) T.unit_eq) (T.alg1.rUnit x)

private theorem lUnit_e2_nat {X : Grpd} (T : A2TensorA2Alg X) {x y : X.Obj} (f : X.Hom x y) :
    X.comp f (lUnit_e2 T x) =
      X.comp (lUnit_e2 T y) (T.alg1.onHom (X.id T.alg2.e) f) := by
  unfold lUnit_e2
  have aux : ∀ {u : X.Obj} (h : T.alg1.e = u),
      X.comp f (grpdEqL (congrArg (fun v => T.alg1.onObj v x) h) (T.alg1.lUnit x)) =
        X.comp (grpdEqL (congrArg (fun v => T.alg1.onObj v y) h) (T.alg1.lUnit y))
          (T.alg1.onHom (X.id u) f) := by
    intro u h; cases h; exact T.alg1.lUnit_nat f
  exact aux T.unit_eq

private theorem rUnit_e2_nat {X : Grpd} (T : A2TensorA2Alg X) {x y : X.Obj} (f : X.Hom x y) :
    X.comp f (rUnit_e2 T x) =
      X.comp (rUnit_e2 T y) (T.alg1.onHom f (X.id T.alg2.e)) := by
  unfold rUnit_e2
  have aux : ∀ {u : X.Obj} (h : T.alg1.e = u),
      X.comp f (grpdEqL (congrArg (fun v => T.alg1.onObj x v) h) (T.alg1.rUnit x)) =
        X.comp (grpdEqL (congrArg (fun v => T.alg1.onObj y v) h) (T.alg1.rUnit y))
          (T.alg1.onHom f (X.id u)) := by
    intro u h; cases h; exact T.alg1.rUnit_nat f
  exact aux T.unit_eq

private theorem interchange_nat {X : Grpd} (T : A2TensorA2Alg X)
    {a a' b b' c c' d d' : X.Obj}
    (fa : X.Hom a a') (fb : X.Hom b b') (fc : X.Hom c c') (fd : X.Hom d d') :
    X.comp (T.alg2.onHom (T.alg1.onHom fa fc) (T.alg1.onHom fb fd))
      (grpdEqR (T.interchange_obj a b c d) (X.id (T.alg1.onObj (T.alg2.onObj a b) (T.alg2.onObj c d)))) =
    X.comp (grpdEqR (T.interchange_obj a' b' c' d') (X.id (T.alg1.onObj (T.alg2.onObj a' b') (T.alg2.onObj c' d'))))
      (T.alg1.onHom (T.alg2.onHom fa fb) (T.alg2.onHom fc fd)) := by
  have h := T.interchange_hom fa fb fc fd
  rw [← grpdEqL_grpdEqR] at h
  rw [← h]
  have aux : ∀ {u u' v v' : X.Obj} (h1 : u = v) (h2 : u' = v') (m : X.Hom u u'),
      X.comp (grpdEqL h1 (grpdEqR h2 m)) (grpdEqR h1 (X.id u)) =
        X.comp (grpdEqR h2 (X.id u')) m := by
    intro u u' v v' h1 h2 m
    cases h1; cases h2
    simp only [grpdEqL, grpdEqR]
    rw [X.comp_id, X.id_comp]
  exact aux (T.interchange_obj a b c d) (T.interchange_obj a' b' c' d')
    (T.alg1.onHom (T.alg2.onHom fa fb) (T.alg2.onHom fc fd))

/-! ## Section 2: Explicit Eckmann-Hilton Comparison `ehToO` (Pillar 1) -/

/-- Natural Eckmann-Hilton isomorphism `alg1(x, y) ≅ alg2(x, y)`. -/
private def ehPhi {X : Grpd} (T : A2TensorA2Alg X) (x y : X.Obj) :
    X.Hom (T.alg1.onObj x y) (T.alg2.onObj x y) :=
  X.comp (T.alg2.onHom (rUnit_e2 T x) (lUnit_e2 T y))
    (X.comp (grpdEqR (T.interchange_obj x T.alg2.e T.alg2.e y)
        (X.id (T.alg1.onObj (T.alg2.onObj x T.alg2.e) (T.alg2.onObj T.alg2.e y))))
      (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y))))

private theorem ehPhi_nat {X : Grpd} (T : A2TensorA2Alg X)
    {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y') :
    X.comp (T.alg2.onHom fx fy) (ehPhi T x y) =
      X.comp (ehPhi T x' y') (T.alg1.onHom fx fy) := by
  unfold ehPhi
  calc X.comp (T.alg2.onHom fx fy)
        (X.comp (T.alg2.onHom (rUnit_e2 T x) (lUnit_e2 T y))
          (X.comp (grpdEqR (T.interchange_obj x T.alg2.e T.alg2.e y) (X.id _))
            (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y)))))
      = X.comp (T.alg2.onHom (X.comp fx (rUnit_e2 T x)) (X.comp fy (lUnit_e2 T y)))
          (X.comp (grpdEqR (T.interchange_obj x T.alg2.e T.alg2.e y) (X.id _))
            (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y)))) := by
          rw [← X.comp_assoc, ← T.alg2.map_comp]
    _ = X.comp (T.alg2.onHom (rUnit_e2 T x') (lUnit_e2 T y'))
          (X.comp
            (X.comp (T.alg2.onHom (T.alg1.onHom fx (X.id T.alg2.e)) (T.alg1.onHom (X.id T.alg2.e) fy))
              (grpdEqR (T.interchange_obj x T.alg2.e T.alg2.e y) (X.id _)))
            (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y)))) := by
          rw [rUnit_e2_nat T fx, lUnit_e2_nat T fy, T.alg2.map_comp]
          simp only [X.comp_assoc]
    _ = X.comp (T.alg2.onHom (rUnit_e2 T x') (lUnit_e2 T y'))
          (X.comp (grpdEqR (T.interchange_obj x' T.alg2.e T.alg2.e y') (X.id _))
            (X.comp (T.alg1.onHom (T.alg2.onHom fx (X.id T.alg2.e)) (T.alg2.onHom (X.id T.alg2.e) fy))
              (T.alg1.onHom (X.inv (T.alg2.rUnit x)) (X.inv (T.alg2.lUnit y))))) := by
          rw [interchange_nat T fx (X.id T.alg2.e) (X.id T.alg2.e) fy]
          simp only [X.comp_assoc]
    _ = X.comp (T.alg2.onHom (rUnit_e2 T x') (lUnit_e2 T y'))
          (X.comp (grpdEqR (T.interchange_obj x' T.alg2.e T.alg2.e y') (X.id _))
            (T.alg1.onHom (X.comp (X.inv (T.alg2.rUnit x')) fx) (X.comp (X.inv (T.alg2.lUnit y')) fy))) := by
          rw [← T.alg1.map_comp, rUnit_inv_nat T.alg2 fx, lUnit_inv_nat T.alg2 fy]
    _ = X.comp (T.alg2.onHom (rUnit_e2 T x') (lUnit_e2 T y'))
          (X.comp (grpdEqR (T.interchange_obj x' T.alg2.e T.alg2.e y') (X.id _))
            (X.comp (T.alg1.onHom (X.inv (T.alg2.rUnit x')) (X.inv (T.alg2.lUnit y')))
              (T.alg1.onHom fx fy))) := by
          rw [T.alg1.map_comp]
    _ = X.comp
          (X.comp (T.alg2.onHom (rUnit_e2 T x') (lUnit_e2 T y'))
            (X.comp (grpdEqR (T.interchange_obj x' T.alg2.e T.alg2.e y') (X.id _))
              (T.alg1.onHom (X.inv (T.alg2.rUnit x')) (X.inv (T.alg2.lUnit y')))))
          (T.alg1.onHom fx fy) := by
          simp only [X.comp_assoc]

private theorem ehPhi_inv_nat {X : Grpd} (T : A2TensorA2Alg X)
    {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y') :
    X.comp (T.alg1.onHom fx fy) (X.inv (ehPhi T x y)) =
      X.comp (X.inv (ehPhi T x' y')) (T.alg2.onHom fx fy) :=
  grpd_inv_nat_symm (T.alg2.onHom fx fy) (T.alg1.onHom fx fy) (ehPhi T x y) (ehPhi T x' y')
    (ehPhi_nat T fx fy).symm

/-- Explicit Eckmann-Hilton commutativity `alg1(x, y) ≅ alg1(y, x)`. -/
private def ehComm {X : Grpd} (T : A2TensorA2Alg X) (x y : X.Obj) :
    X.Hom (T.alg1.onObj x y) (T.alg1.onObj y x) :=
  X.comp (X.inv (ehPhi T y x))
    (X.comp (T.alg2.onHom (lUnit_e2 T y) (rUnit_e2 T x))
      (X.comp (grpdEqR (T.interchange_obj T.alg2.e x y T.alg2.e) (X.id _))
        (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y)))))

private theorem ehComm_nat {X : Grpd} (T : A2TensorA2Alg X)
    {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y') :
    X.comp (T.alg1.onHom fy fx) (ehComm T x y) =
      X.comp (ehComm T x' y') (T.alg1.onHom fx fy) := by
  unfold ehComm
  calc X.comp (T.alg1.onHom fy fx)
        (X.comp (X.inv (ehPhi T y x))
          (X.comp (T.alg2.onHom (lUnit_e2 T y) (rUnit_e2 T x))
            (X.comp (grpdEqR (T.interchange_obj T.alg2.e x y T.alg2.e) (X.id _))
              (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y))))))
      = X.comp (X.inv (ehPhi T y' x'))
          (X.comp (T.alg2.onHom (X.comp fy (lUnit_e2 T y)) (X.comp fx (rUnit_e2 T x)))
            (X.comp (grpdEqR (T.interchange_obj T.alg2.e x y T.alg2.e) (X.id _))
              (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y))))) := by
          rw [← X.comp_assoc, ehPhi_inv_nat T fy fx, X.comp_assoc, ← X.comp_assoc (T.alg2.onHom fy fx),
              ← T.alg2.map_comp]
    _ = X.comp (X.inv (ehPhi T y' x'))
          (X.comp (T.alg2.onHom (lUnit_e2 T y') (rUnit_e2 T x'))
            (X.comp
              (X.comp (T.alg2.onHom (T.alg1.onHom (X.id T.alg2.e) fy) (T.alg1.onHom fx (X.id T.alg2.e)))
                (grpdEqR (T.interchange_obj T.alg2.e x y T.alg2.e) (X.id _)))
              (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y))))) := by
          rw [lUnit_e2_nat T fy, rUnit_e2_nat T fx, T.alg2.map_comp]
          simp only [X.comp_assoc]
    _ = X.comp (X.inv (ehPhi T y' x'))
          (X.comp (T.alg2.onHom (lUnit_e2 T y') (rUnit_e2 T x'))
            (X.comp (grpdEqR (T.interchange_obj T.alg2.e x' y' T.alg2.e) (X.id _))
              (X.comp (T.alg1.onHom (T.alg2.onHom (X.id T.alg2.e) fx) (T.alg2.onHom fy (X.id T.alg2.e)))
                (T.alg1.onHom (X.inv (T.alg2.lUnit x)) (X.inv (T.alg2.rUnit y)))))) := by
          rw [interchange_nat T (X.id T.alg2.e) fx fy (X.id T.alg2.e)]
          simp only [X.comp_assoc]
    _ = X.comp (X.inv (ehPhi T y' x'))
          (X.comp (T.alg2.onHom (lUnit_e2 T y') (rUnit_e2 T x'))
            (X.comp (grpdEqR (T.interchange_obj T.alg2.e x' y' T.alg2.e) (X.id _))
              (T.alg1.onHom (X.comp (X.inv (T.alg2.lUnit x')) fx) (X.comp (X.inv (T.alg2.rUnit y')) fy)))) := by
          rw [← T.alg1.map_comp, lUnit_inv_nat T.alg2 fx, rUnit_inv_nat T.alg2 fy]
    _ = X.comp
          (X.comp (X.inv (ehPhi T y' x'))
            (X.comp (T.alg2.onHom (lUnit_e2 T y') (rUnit_e2 T x'))
              (X.comp (grpdEqR (T.interchange_obj T.alg2.e x' y' T.alg2.e) (X.id _))
                (T.alg1.onHom (X.inv (T.alg2.lUnit x')) (X.inv (T.alg2.rUnit y'))))))
          (T.alg1.onHom fx fy) := by
          rw [T.alg1.map_comp]
          simp only [X.comp_assoc]

/-- Explicit Eckmann-Hilton associator `alg1(alg1(x, y), z) ≅ alg1(x, alg1(y, z))`. -/
private def ehAssoc {X : Grpd} (T : A2TensorA2Alg X) (x y z : X.Obj) :
    X.Hom (T.alg1.onObj (T.alg1.onObj x y) z) (T.alg1.onObj x (T.alg1.onObj y z)) :=
  X.comp (X.inv (ehPhi T x (T.alg1.onObj y z)))
    (X.comp (T.alg2.onHom (rUnit_e2 T x) (X.id (T.alg1.onObj y z)))
      (X.comp (grpdEqR (T.interchange_obj x y T.alg2.e z) (X.id _))
        (T.alg1.onHom (ehPhi T x y) (X.inv (T.alg2.lUnit z)))))

private theorem ehAssoc_nat {X : Grpd} (T : A2TensorA2Alg X)
    {x x' y y' z z' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y') (fz : X.Hom z z') :
    X.comp (T.alg1.onHom fx (T.alg1.onHom fy fz)) (ehAssoc T x y z) =
      X.comp (ehAssoc T x' y' z') (T.alg1.onHom (T.alg1.onHom fx fy) fz) := by
  unfold ehAssoc
  calc X.comp (T.alg1.onHom fx (T.alg1.onHom fy fz))
        (X.comp (X.inv (ehPhi T x (T.alg1.onObj y z)))
          (X.comp (T.alg2.onHom (rUnit_e2 T x) (X.id (T.alg1.onObj y z)))
            (X.comp (grpdEqR (T.interchange_obj x y T.alg2.e z) (X.id _))
              (T.alg1.onHom (ehPhi T x y) (X.inv (T.alg2.lUnit z))))))
      = X.comp (X.inv (ehPhi T x' (T.alg1.onObj y' z')))
          (X.comp (T.alg2.onHom (X.comp fx (rUnit_e2 T x)) (X.comp (T.alg1.onHom fy fz) (X.id (T.alg1.onObj y z))))
            (X.comp (grpdEqR (T.interchange_obj x y T.alg2.e z) (X.id _))
              (T.alg1.onHom (ehPhi T x y) (X.inv (T.alg2.lUnit z))))) := by
          rw [← X.comp_assoc, ehPhi_inv_nat T fx (T.alg1.onHom fy fz), X.comp_assoc,
              ← X.comp_assoc (T.alg2.onHom fx _), ← T.alg2.map_comp]
    _ = X.comp (X.inv (ehPhi T x' (T.alg1.onObj y' z')))
          (X.comp (T.alg2.onHom (rUnit_e2 T x') (X.id (T.alg1.onObj y' z')))
            (X.comp
              (X.comp (T.alg2.onHom (T.alg1.onHom fx (X.id T.alg2.e)) (T.alg1.onHom fy fz))
                (grpdEqR (T.interchange_obj x y T.alg2.e z) (X.id _)))
              (T.alg1.onHom (ehPhi T x y) (X.inv (T.alg2.lUnit z))))) := by
          rw [rUnit_e2_nat T fx, X.comp_id]
          have h2 : T.alg2.onHom (X.comp (rUnit_e2 T x') (T.alg1.onHom fx (X.id T.alg2.e)))
              (T.alg1.onHom fy fz) =
            X.comp (T.alg2.onHom (rUnit_e2 T x') (X.id (T.alg1.onObj y' z')))
              (T.alg2.onHom (T.alg1.onHom fx (X.id T.alg2.e)) (T.alg1.onHom fy fz)) := by
            rw [← T.alg2.map_comp, X.id_comp]
          rw [h2]
          simp only [X.comp_assoc]
    _ = X.comp (X.inv (ehPhi T x' (T.alg1.onObj y' z')))
          (X.comp (T.alg2.onHom (rUnit_e2 T x') (X.id (T.alg1.onObj y' z')))
            (X.comp (grpdEqR (T.interchange_obj x' y' T.alg2.e z') (X.id _))
              (X.comp (T.alg1.onHom (T.alg2.onHom fx fy) (T.alg2.onHom (X.id T.alg2.e) fz))
                (T.alg1.onHom (ehPhi T x y) (X.inv (T.alg2.lUnit z)))))) := by
          rw [interchange_nat T fx fy (X.id T.alg2.e) fz]
          simp only [X.comp_assoc]
    _ = X.comp (X.inv (ehPhi T x' (T.alg1.onObj y' z')))
          (X.comp (T.alg2.onHom (rUnit_e2 T x') (X.id (T.alg1.onObj y' z')))
            (X.comp (grpdEqR (T.interchange_obj x' y' T.alg2.e z') (X.id _))
              (T.alg1.onHom (X.comp (ehPhi T x' y') (T.alg1.onHom fx fy))
                (X.comp (X.inv (T.alg2.lUnit z')) fz)))) := by
          rw [← T.alg1.map_comp, ehPhi_nat T fx fy, lUnit_inv_nat T.alg2 fz]
    _ = X.comp
          (X.comp (X.inv (ehPhi T x' (T.alg1.onObj y' z')))
            (X.comp (T.alg2.onHom (rUnit_e2 T x') (X.id (T.alg1.onObj y' z')))
              (X.comp (grpdEqR (T.interchange_obj x' y' T.alg2.e z') (X.id _))
                (T.alg1.onHom (ehPhi T x' y') (X.inv (T.alg2.lUnit z'))))))
          (T.alg1.onHom (T.alg1.onHom fx fy) fz) := by
          rw [T.alg1.map_comp]
          simp only [X.comp_assoc]

/-- Canonical Eckmann-Hilton functor `A2TensorA2Alg X → OGrpdAlg X`. -/
private def ehToO {X : Grpd} (T : A2TensorA2Alg X) : OGrpdAlg X where
  toA2GrpdAlg := T.alg1
  assoc := ehAssoc T
  assoc_nat := ehAssoc_nat T
  comm := ehComm T
  comm_nat := ehComm_nat T

/-! ## Section 3: Delooping Classification and Rigidity on `B G` (Pillar 2) -/

private theorem group_cancel_left (G : GroupData) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  calc b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.inv_mul]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.inv_mul]
    _ = c := G.one_mul c

private theorem group_idempotent_eq_one (G : GroupData) {a : G.Carrier}
    (h : a = G.mul a a) : a = G.one := by
  have h1 : G.mul a G.one = G.mul a a := (G.mul_one a).trans h
  exact (group_cancel_left G h1).symm

private theorem group_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h : G.mul (G.inv G.one) G.one = G.one := G.inv_mul G.one
  rw [G.mul_one] at h
  exact h

private theorem deloop_a2_left_conj (G : GroupData) (A : A2GrpdAlg (deloopGrpd G))
    (f : G.Carrier) :
    A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one f =
      G.mul (G.inv (A.lUnit ())) (G.mul f (A.lUnit ())) := by
  have hnat : G.mul f (A.lUnit ()) = G.mul (A.lUnit ()) (A.onHom G.one f) := A.lUnit_nat f
  calc A.onHom G.one f
      = G.mul G.one (A.onHom G.one f) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (A.lUnit ())) (A.lUnit ())) (A.onHom G.one f) := by rw [G.inv_mul]
    _ = G.mul (G.inv (A.lUnit ())) (G.mul (A.lUnit ()) (A.onHom G.one f)) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (A.lUnit ())) (G.mul f (A.lUnit ())) := by rw [← hnat]

private theorem deloop_a2_right_conj (G : GroupData) (A : A2GrpdAlg (deloopGrpd G))
    (g : G.Carrier) :
    A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g G.one =
      G.mul (G.inv (A.rUnit ())) (G.mul g (A.rUnit ())) := by
  have hnat : G.mul g (A.rUnit ()) = G.mul (A.rUnit ()) (A.onHom g G.one) := A.rUnit_nat g
  calc A.onHom g G.one
      = G.mul G.one (A.onHom g G.one) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (A.rUnit ())) (A.rUnit ())) (A.onHom g G.one) := by rw [G.inv_mul]
    _ = G.mul (G.inv (A.rUnit ())) (G.mul (A.rUnit ()) (A.onHom g G.one)) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (A.rUnit ())) (G.mul g (A.rUnit ())) := by rw [← hnat]

private theorem deloop_a2_abelian (G : GroupData) (A : A2GrpdAlg (deloopGrpd G))
    (g h : G.Carrier) : G.mul g h = G.mul h g := by
  let g' := G.mul (A.rUnit ()) (G.mul g (G.inv (A.rUnit ())))
  let h' := G.mul (A.lUnit ()) (G.mul h (G.inv (A.lUnit ())))
  have hg : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' G.one = g := by
    rw [deloop_a2_right_conj G A g']
    dsimp only [g']
    simp only [G.mul_assoc]
    rw [G.inv_mul, G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul]
  have hh : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h' = h := by
    rw [deloop_a2_left_conj G A h']
    dsimp only [h']
    simp only [G.mul_assoc]
    rw [G.inv_mul, G.mul_one, ← G.mul_assoc, G.inv_mul, G.one_mul]
  have h1 : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' h' =
      G.mul (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' G.one)
            (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h') := by
    have hm := A.map_comp (a1 := ()) (a2 := ()) (a3 := ()) (b1 := ()) (b2 := ()) (b3 := ())
      g' G.one G.one h'
    change A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) (G.mul g' G.one) (G.mul G.one h') =
      G.mul (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' G.one)
            (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h') at hm
    rw [G.mul_one, G.one_mul] at hm
    exact hm
  have h2 : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' h' =
      G.mul (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h')
            (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' G.one) := by
    have hm := A.map_comp (a1 := ()) (a2 := ()) (a3 := ()) (b1 := ()) (b2 := ()) (b3 := ())
      G.one g' h' G.one
    change A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) (G.mul G.one g') (G.mul h' G.one) =
      G.mul (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h')
            (A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g' G.one) at hm
    rw [G.one_mul, G.mul_one] at hm
    exact hm
  rw [← hg, ← hh, ← h1, h2]

private theorem deloop_a2_onHom_eq_mul (G : GroupData) (A : A2GrpdAlg (deloopGrpd G))
    {a a' b b' : (deloopGrpd G).Obj}
    (g : (deloopGrpd G).Hom a a') (h : (deloopGrpd G).Hom b b') :
    A.onHom g h = G.mul g h := by
  cases a; cases a'; cases b; cases b'
  have hcomm := deloop_a2_abelian G A
  have hg : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) g G.one = g := by
    rw [deloop_a2_right_conj G A g, hcomm g (A.rUnit ()), ← G.mul_assoc, G.inv_mul, G.one_mul]
  have hh : A.onHom (a := ()) (a' := ()) (b := ()) (b' := ()) G.one h = h := by
    rw [deloop_a2_left_conj G A h, hcomm h (A.lUnit ()), ← G.mul_assoc, G.inv_mul, G.one_mul]
  have hm := A.map_comp (a1 := ()) (a2 := ()) (a3 := ()) (b1 := ()) (b2 := ()) (b3 := ())
    g G.one G.one h
  change A.onHom (G.mul g G.one) (G.mul G.one h) =
    G.mul (A.onHom g G.one) (A.onHom G.one h) at hm
  rw [G.mul_one, G.one_mul, hg, hh] at hm
  exact hm

private theorem deloop_tensor_units_trivial (G : GroupData)
    (T : A2TensorA2Alg (deloopGrpd G)) :
    T.alg1.lUnit () = G.one ∧ T.alg1.rUnit () = G.one ∧
    T.alg2.lUnit () = G.one ∧ T.alg2.rUnit () = G.one := by
  have hl1 : T.alg1.lUnit () = G.mul (T.alg1.lUnit ()) (T.alg1.lUnit ()) := by
    have h := T.lUnit1_interchange () ()
    rw [deloop_a2_onHom_eq_mul G T.alg2] at h
    exact h
  have hr1 : T.alg1.rUnit () = G.mul (T.alg1.rUnit ()) (T.alg1.rUnit ()) := by
    have h := T.rUnit1_interchange () ()
    rw [deloop_a2_onHom_eq_mul G T.alg2] at h
    exact h
  have hl2 : T.alg2.lUnit () = G.mul (T.alg2.lUnit ()) (T.alg2.lUnit ()) := by
    have h := T.lUnit2_interchange () ()
    rw [deloop_a2_onHom_eq_mul G T.alg1] at h
    exact h
  have hr2 : T.alg2.rUnit () = G.mul (T.alg2.rUnit ()) (T.alg2.rUnit ()) := by
    have h := T.rUnit2_interchange () ()
    rw [deloop_a2_onHom_eq_mul G T.alg1] at h
    exact h
  exact ⟨group_idempotent_eq_one G hl1, group_idempotent_eq_one G hr1,
    group_idempotent_eq_one G hl2, group_idempotent_eq_one G hr2⟩

private theorem deloop_ehPhi_eq_one (G : GroupData) (T : A2TensorA2Alg (deloopGrpd G)) :
    ehPhi T () () = G.one := by
  rcases deloop_tensor_units_trivial G T with ⟨hl1, hr1, hl2, hr2⟩
  unfold ehPhi lUnit_e2 rUnit_e2
  change G.mul (T.alg2.onHom (T.alg1.rUnit ()) (T.alg1.lUnit ()))
    (G.mul G.one (T.alg1.onHom (G.inv (T.alg2.rUnit ())) (G.inv (T.alg2.lUnit ())))) = G.one
  rw [deloop_a2_onHom_eq_mul G T.alg2, deloop_a2_onHom_eq_mul G T.alg1,
      hl1, hr1, hl2, hr2, group_inv_one G]; simp only [G.one_mul]

private theorem deloop_ehAssoc_eq_one (G : GroupData) (T : A2TensorA2Alg (deloopGrpd G)) :
    ehAssoc T () () () = G.one := by
  rcases deloop_tensor_units_trivial G T with ⟨_, hr1, hl2, _⟩
  have hphi := deloop_ehPhi_eq_one G T
  unfold ehAssoc rUnit_e2
  change G.mul (G.inv (ehPhi T () ()))
    (G.mul (T.alg2.onHom (T.alg1.rUnit ()) G.one)
      (G.mul G.one (T.alg1.onHom (ehPhi T () ()) (G.inv (T.alg2.lUnit ()))))) = G.one
  rw [hphi, deloop_a2_onHom_eq_mul G T.alg2, deloop_a2_onHom_eq_mul G T.alg1,
      hr1, hl2, group_inv_one G]; simp only [G.one_mul]

private theorem deloop_ehComm_eq_one (G : GroupData) (T : A2TensorA2Alg (deloopGrpd G)) :
    ehComm T () () = G.one := by
  rcases deloop_tensor_units_trivial G T with ⟨hl1, hr1, hl2, hr2⟩
  have hphi := deloop_ehPhi_eq_one G T
  unfold ehComm lUnit_e2 rUnit_e2
  change G.mul (G.inv (ehPhi T () ()))
    (G.mul (T.alg2.onHom (T.alg1.lUnit ()) (T.alg1.rUnit ()))
      (G.mul G.one (T.alg1.onHom (G.inv (T.alg2.lUnit ())) (G.inv (T.alg2.rUnit ()))))) = G.one
  rw [hphi, deloop_a2_onHom_eq_mul G T.alg2, deloop_a2_onHom_eq_mul G T.alg1,
      hl1, hr1, hl2, hr2, group_inv_one G]; simp only [G.one_mul]

private theorem deloop_tensor_rigid (G : GroupData) (T : A2TensorA2Alg (deloopGrpd G)) :
    pentagonHolds (ehToO T) ∧ symmInvolutionHolds (ehToO T) := by
  have ha := deloop_ehAssoc_eq_one G T
  have hc := deloop_ehComm_eq_one G T
  constructor
  · intro w x y z
    cases w; cases x; cases y; cases z
    change G.mul (ehAssoc T () () ()) (ehAssoc T () () ()) =
      G.mul (T.alg1.onHom G.one (ehAssoc T () () ()))
        (G.mul (ehAssoc T () () ()) (T.alg1.onHom (ehAssoc T () () ()) G.one))
    rw [ha, deloop_a2_onHom_eq_mul G T.alg1]; simp only [G.one_mul]
  · intro x y
    cases x; cases y
    change G.mul (ehComm T () ()) (ehComm T () ()) = G.one
    rw [hc, G.one_mul]

/-! ## Section 4: Non-Pentagon `O`-Algebra on `B(ℤ)` & Refutation of `O ≃ A₂ ⊗_BV A₂` (Pillar 3) -/

/-- Explicit `O`-algebra on `B(ℤ)` with nontrivial associator `1` and braiding `1`. -/
private def nonPentagonOAlg : OGrpdAlg (deloopGrpd intAddGroup) where
  e := ()
  onObj := fun _ _ => ()
  onHom := fun g f => Int.add g f
  map_id := fun _ _ => rfl
  map_comp := fun f2 f1 g2 g1 => by
    change Int at f2 f1 g2 g1
    change (f2 + f1) + (g2 + g1) = (f2 + g2) + (f1 + g1)
    rw [Int.add_assoc, ← Int.add_assoc f1 g2 g1, Int.add_comm f1 g2,
        Int.add_assoc g2 f1 g1, ← Int.add_assoc]
  lUnit := fun _ => (0 : Int)
  lUnit_nat := fun f => by
    change Int at f
    change f + 0 = 0 + (0 + f)
    rw [Int.add_zero, Int.zero_add, Int.zero_add]
  rUnit := fun _ => (0 : Int)
  rUnit_nat := fun f => by
    change Int at f
    change f + 0 = 0 + (f + 0)
    rw [Int.add_zero, Int.zero_add]
  assoc := fun _ _ _ => (1 : Int)
  assoc_nat := fun fx fy fz => by
    change Int at fx fy fz
    change (fx + (fy + fz)) + 1 = 1 + ((fx + fy) + fz)
    rw [Int.add_comm (fx + (fy + fz)) (1 : Int), Int.add_assoc fx fy fz]
  comm := fun _ _ => (1 : Int)
  comm_nat := fun fx fy => by
    change Int at fx fy
    change (fy + fx) + 1 = 1 + (fx + fy)
    rw [Int.add_comm fy fx, Int.add_comm _ (1 : Int)]

private theorem nonPentagonOAlg_fails_pentagon : ¬ pentagonHolds nonPentagonOAlg := by
  intro h
  have h0 := h () () () ()
  dsimp only [nonPentagonOAlg, deloopGrpd, intAddGroup] at h0
  have hne : Int.add (1 : Int) 1 ≠ Int.add (Int.add 0 1) (Int.add 1 (Int.add 1 0)) := by decide
  exact hne h0

private theorem nonPentagonOAlg_fails_symm : ¬ symmInvolutionHolds nonPentagonOAlg := by
  intro h
  have h0 := h () ()
  dsimp only [nonPentagonOAlg, deloopGrpd, intAddGroup] at h0
  have hne : Int.add (1 : Int) 1 ≠ (0 : Int) := by decide
  exact hne h0

private theorem no_tensor_iso_nonPentagon (T : A2TensorA2Alg (deloopGrpd intAddGroup)) :
    ¬ Nonempty (OAlgIso (ehToO T) nonPentagonOAlg) := by
  rintro ⟨iso⟩
  have hcompat := iso.assoc_compat () () ()
  have ha : (ehToO T).assoc () () () = (0 : Int) := deloop_ehAssoc_eq_one intAddGroup T
  have hid : iso.onHom (x := ()) (y := ()) (0 : Int) = (0 : Int) := iso.map_id ()
  let c : Int := iso.mulCoh () ()
  have hcompat' : Int.add (iso.onHom (x := ()) (y := ()) ((ehToO T).assoc () () ()))
      (Int.add c (Int.add c (0 : Int))) =
    Int.add c (Int.add (Int.add (0 : Int) c) (1 : Int)) := by
    simpa [c, nonPentagonOAlg, deloopGrpd, intAddGroup] using hcompat
  rw [ha, hid] at hcompat'
  change (0 : Int) + (c + (c + 0)) = c + ((0 + c) + 1) at hcompat'
  rw [Int.zero_add, Int.add_zero, Int.zero_add, ← Int.add_assoc] at hcompat'
  have h01 : (0 : Int) = (1 : Int) := by
    have hc := group_cancel_left intAddGroup (a := Int.add c c) (b := (0 : Int)) (c := (1 : Int))
    apply hc
    change (c + c) + 0 = (c + c) + 1
    rw [Int.add_zero]
    exact hcompat'
  have hne : (0 : Int) ≠ (1 : Int) := by decide
  exact hne h01

end OMA.S_mo_390450

theorem OMA.solution : type_of% @OMA.S_mo_390450.main := by
  refine ⟨@OMA.S_mo_390450.ehToO, ?_, ?_, ?_, ?_, ?_⟩
  · intro X T
    rfl
  · intro X T
    exact ⟨OMA.S_mo_390450.ehPhi T, fun fx fy => OMA.S_mo_390450.ehPhi_nat T fx fy⟩
  · intro G A g h
    exact OMA.S_mo_390450.deloop_a2_abelian G A.toA2GrpdAlg g h
  · intro G T
    exact OMA.S_mo_390450.deloop_tensor_rigid G T
  · exact ⟨OMA.S_mo_390450.nonPentagonOAlg,
      OMA.S_mo_390450.nonPentagonOAlg_fails_pentagon,
      OMA.S_mo_390450.nonPentagonOAlg_fails_symm,
      OMA.S_mo_390450.no_tensor_iso_nonPentagon⟩
