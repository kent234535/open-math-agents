import OMAStatements.S_mo_268684

namespace OMA.S_mo_268684

/-! ### Section 1: Elementary Group & Word-Group Helpers -/

private theorem group_mul_left_cancel (G : GroupObj) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem group_inv_unique (G : GroupObj) {a b : G.Carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply group_mul_left_cancel G (a := a)
  rw [h, G.mul_right_inv]

private theorem group_inv_one (G : GroupObj) : G.inv G.one = G.one :=
  (group_inv_unique G (G.one_mul G.one)).symm

private theorem group_inv_inv (G : GroupObj) (a : G.Carrier) : G.inv (G.inv a) = a :=
  (group_inv_unique G (G.mul_left_inv a)).symm

private theorem group_inv_mul (G : GroupObj) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply group_inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_right_inv, G.one_mul, G.mul_right_inv]

private theorem group_hom_map_inv {G H : GroupObj} (f : GroupHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply group_inv_unique H
  rw [← f.map_mul, G.mul_right_inv, f.map_one]

private def groupHomComp {G H K : GroupObj} (g : GroupHom H K) (f : GroupHom G H) :
    GroupHom G K where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

private def groupHomId (G : GroupObj) : GroupHom G G where
  toFun := fun x => x
  map_one := rfl
  map_mul := fun _ _ => rfl

private def groupIsoSymm {G H : GroupObj} (e : GroupIso G H) : GroupIso H G where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def groupIsoTrans {G H K : GroupObj} (e₁ : GroupIso G H) (e₂ : GroupIso H K) :
    GroupIso G K where
  toHom := groupHomComp e₂.toHom e₁.toHom
  invHom := groupHomComp e₁.invHom e₂.invHom
  left_inv := fun x => by dsimp [groupHomComp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by dsimp [groupHomComp]; rw [e₁.right_inv, e₂.right_inv]

private def evalWord {α : Type} (G : GroupObj) (f : α → G.Carrier) :
    List (SignedGen α) → G.Carrier
  | [] => G.one
  | SignedGen.pos a :: rest => G.mul (f a) (evalWord G f rest)
  | SignedGen.neg a :: rest => G.mul (G.inv (f a)) (evalWord G f rest)

private theorem evalWord_append {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) :
    evalWord G f (u ++ v) = G.mul (evalWord G f u) (evalWord G f v) := by
  induction u with
  | nil =>
    change evalWord G f v = G.mul G.one (evalWord G f v)
    rw [G.one_mul]
  | cons g rest ih =>
    cases g with
    | pos a =>
      change G.mul (f a) (evalWord G f (rest ++ v)) =
        G.mul (G.mul (f a) (evalWord G f rest)) (evalWord G f v)
      rw [ih, G.mul_assoc]
    | neg a =>
      change G.mul (G.inv (f a)) (evalWord G f (rest ++ v)) =
        G.mul (G.mul (G.inv (f a)) (evalWord G f rest)) (evalWord G f v)
      rw [ih, G.mul_assoc]

private theorem evalWord_cancel_pos_neg {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) (a : α) :
    evalWord G f (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) = evalWord G f (u ++ v) := by
  rw [evalWord_append, evalWord_append, evalWord_append]
  change G.mul (G.mul (evalWord G f u) (G.mul (f a) (G.mul (G.inv (f a)) G.one)))
    (evalWord G f v) = G.mul (evalWord G f u) (evalWord G f v)
  rw [G.mul_one, G.mul_right_inv, G.mul_one]

private theorem evalWord_cancel_neg_pos {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) (a : α) :
    evalWord G f (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) = evalWord G f (u ++ v) := by
  rw [evalWord_append, evalWord_append, evalWord_append]
  change G.mul (G.mul (evalWord G f u) (G.mul (G.inv (f a)) (G.mul (f a) G.one)))
    (evalWord G f v) = G.mul (evalWord G f u) (evalWord G f v)
  rw [G.mul_one, G.mul_left_inv, G.mul_one]

private def exactIsoRefl (E : ExactCat) (X : E.Obj) : ExactIso E X X where
  fwd := E.id X
  bwd := E.id X
  fwd_bwd := E.id_comp _
  bwd_fwd := E.id_comp _

private def exactIsoSymm {E : ExactCat} {X Y : E.Obj} (e : ExactIso E X Y) : ExactIso E Y X where
  fwd := e.bwd
  bwd := e.fwd
  fwd_bwd := e.bwd_fwd
  bwd_fwd := e.fwd_bwd

private def exactIsoTrans {E : ExactCat} {X Y Z : E.Obj}
    (e₁ : ExactIso E X Y) (e₂ : ExactIso E Y Z) : ExactIso E X Z where
  fwd := E.comp e₁.fwd e₂.fwd
  bwd := E.comp e₂.bwd e₁.bwd
  fwd_bwd := by
    rw [E.comp_assoc, ← E.comp_assoc e₂.fwd, e₂.fwd_bwd, E.id_comp, e₁.fwd_bwd]
  bwd_fwd := by
    rw [E.comp_assoc, ← E.comp_assoc e₁.bwd, e₁.bwd_fwd, E.id_comp, e₂.bwd_fwd]

/-! ### Section 2: Part 1 — Quillen's Q-Construction & K_0(E) ≅ π_1(BQ(E), 0) -/

private theorem pi0Q_connected (E : ExactCat) : ∀ x y : pi0Q E, x = y := by
  have hzero : ∀ x : pi0Q E, Quot.mk (Pi0QRel E) E.zero = x := by
    intro x
    induction x using Quot.ind with | _ X =>
    exact Quot.sound (Pi0QRel.edge (QSpan.treeMono E X))
  intro x y
  exact (hzero x).symm.trans (hzero y)

private theorem k0_ofObj_zero (E : ExactCat) : K0.ofObj E.zero = (K0 E).one :=
  Quot.sound (K0Rel.zero_rel (E := E) [] [])

private theorem k0_ofObj_iso {E : ExactCat} {X Y : E.Obj} (iso : ExactIso E X Y) :
    K0.ofObj X = K0.ofObj Y :=
  Quot.sound (K0Rel.iso_rel (E := E) [] [] iso)

private theorem k0_ofObj_ses {E : ExactCat} {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z}
    (hses : E.SES i p) :
    (K0 E).mul (K0.ofObj X) (K0.ofObj Z) = K0.ofObj Y :=
  Quot.sound (K0Rel.ses_rel (E := E) [] [] hses)

private theorem k0_ofObj_comm (E : ExactCat) (X Y : E.Obj) :
    (K0 E).mul (K0.ofObj X) (K0.ofObj Y) = (K0 E).mul (K0.ofObj Y) (K0.ofObj X) := by
  rcases E.biprod_ses_left X Y with ⟨i₁, p₁, h₁⟩
  rcases E.biprod_ses_right X Y with ⟨i₂, p₂, h₂⟩
  exact (k0_ofObj_ses h₁).trans (k0_ofObj_ses h₂).symm

private def k0Word (E : ExactCat) (w : List (SignedGen E.Obj)) : (K0 E).Carrier :=
  Quot.mk (K0Rel E) w

private def pi1Word (E : ExactCat) (w : List (SignedGen (QSpan E))) : (pi1Q E).Carrier :=
  Quot.mk (Pi1QRel E) w

private theorem k0_comm (E : ExactCat) :
    ∀ a b : (K0 E).Carrier, (K0 E).mul a b = (K0 E).mul b a := by
  have hgen_comm : ∀ (X : E.Obj) (b : (K0 E).Carrier),
      (K0 E).mul (K0.ofObj X) b = (K0 E).mul b (K0.ofObj X) := by
    intro X b
    induction b using Quot.ind with | _ w =>
    change (K0 E).mul (K0.ofObj X) (k0Word E w) = (K0 E).mul (k0Word E w) (K0.ofObj X)
    induction w with
    | nil =>
      change (K0 E).mul (K0.ofObj X) (K0 E).one = (K0 E).mul (K0 E).one (K0.ofObj X)
      rw [(K0 E).mul_one, (K0 E).one_mul]
    | cons g rest ih =>
      have hsplit : k0Word E (g :: rest) = (K0 E).mul (k0Word E [g]) (k0Word E rest) := rfl
      rw [hsplit]
      cases g with
      | pos Y =>
        change (K0 E).mul (K0.ofObj X) ((K0 E).mul (K0.ofObj Y) (k0Word E rest)) =
          (K0 E).mul ((K0 E).mul (K0.ofObj Y) (k0Word E rest)) (K0.ofObj X)
        rw [← (K0 E).mul_assoc, k0_ofObj_comm E X Y, (K0 E).mul_assoc, ih, ← (K0 E).mul_assoc]
      | neg Y =>
        have hneg : k0Word E [SignedGen.neg Y] = (K0 E).inv (K0.ofObj Y) := rfl
        rw [hneg]
        have hinv_comm : (K0 E).mul (K0.ofObj X) ((K0 E).inv (K0.ofObj Y)) =
            (K0 E).mul ((K0 E).inv (K0.ofObj Y)) (K0.ofObj X) := by
          apply group_mul_left_cancel (K0 E) (a := K0.ofObj Y)
          rw [← (K0 E).mul_assoc, k0_ofObj_comm E Y X, (K0 E).mul_assoc,
              (K0 E).mul_right_inv, (K0 E).mul_one, ← (K0 E).mul_assoc,
              (K0 E).mul_right_inv, (K0 E).one_mul]
        rw [← (K0 E).mul_assoc, hinv_comm, (K0 E).mul_assoc, ih, ← (K0 E).mul_assoc]
  intro a b
  induction a using Quot.ind with | _ w =>
  change (K0 E).mul (k0Word E w) b = (K0 E).mul b (k0Word E w)
  induction w with
  | nil =>
    change (K0 E).mul (K0 E).one b = (K0 E).mul b (K0 E).one
    rw [(K0 E).one_mul, (K0 E).mul_one]
  | cons g rest ih =>
    have hsplit : k0Word E (g :: rest) = (K0 E).mul (k0Word E [g]) (k0Word E rest) := rfl
    rw [hsplit]
    cases g with
    | pos X =>
      have hpos : k0Word E [SignedGen.pos X] = K0.ofObj X := rfl
      rw [hpos, (K0 E).mul_assoc, ih, ← (K0 E).mul_assoc, hgen_comm X b, (K0 E).mul_assoc]
    | neg X =>
      have hneg : k0Word E [SignedGen.neg X] = (K0 E).inv (K0.ofObj X) := rfl
      rw [hneg]
      have hinv_comm : (K0 E).mul ((K0 E).inv (K0.ofObj X)) b =
          (K0 E).mul b ((K0 E).inv (K0.ofObj X)) := by
        apply group_mul_left_cancel (K0 E) (a := K0.ofObj X)
        rw [← (K0 E).mul_assoc, (K0 E).mul_right_inv, (K0 E).one_mul,
            ← (K0 E).mul_assoc, hgen_comm X b, (K0 E).mul_assoc,
            (K0 E).mul_right_inv, (K0 E).mul_one]
      rw [(K0 E).mul_assoc, ih, ← (K0 E).mul_assoc, hinv_comm, (K0 E).mul_assoc]

private theorem pi1Q_tree_trivial (E : ExactCat) (X : E.Obj) :
    pi1Q.ofSpan (QSpan.treeMono E X) = (pi1Q E).one :=
  Quot.sound (Pi1QRel.tree_trivial (E := E) [] [] X)

private theorem pi1Q_span_iso {E : ExactCat} {u v : QSpan E} (h : QSpanIso E u v) :
    pi1Q.ofSpan u = pi1Q.ofSpan v :=
  Quot.sound (Pi1QRel.span_iso (E := E) [] [] h)

private theorem pi1Q_comp_rel {E : ExactCat} {u v w : QSpan E} (h : QSpanComp E u v w) :
    (pi1Q E).mul (pi1Q.ofSpan v) (pi1Q.ofSpan u) = pi1Q.ofSpan w :=
  Quot.sound (Pi1QRel.comp_rel (E := E) [] [] h)

private def QSpan.pureMono {E : ExactCat} {X Y : E.Obj} (m : E.Hom X Y) (hm : E.IsMono m) :
    QSpan E where
  src := X
  tgt := Y
  mid := X
  epi := E.id X
  mono := m
  isEpi := E.epi_id X
  isMono := hm

private def QSpan.pureEpi {E : ExactCat} {X Y : E.Obj} (p : E.Hom Y X) (hp : E.IsEpi p) :
    QSpan E where
  src := X
  tgt := Y
  mid := Y
  epi := p
  mono := E.id Y
  isEpi := hp
  isMono := E.mono_id Y

private theorem pi1Q_pureMono_trivial {E : ExactCat} {X Y : E.Obj}
    (m : E.Hom X Y) (hm : E.IsMono m) :
    pi1Q.ofSpan (QSpan.pureMono m hm) = (pi1Q E).one := by
  have hcomp : QSpanComp E (QSpan.treeMono E X) (QSpan.pureMono m hm) (QSpan.treeMono E Y) := by
    refine ⟨rfl, rfl, rfl, E.id E.zero, E.fromZero X, E.zero,
      E.fromZero X, E.fromZero E.zero,
      E.epi_id E.zero, E.mono_fromZero X, ?_, E.ses_zero_left X, E.ses_zero_left E.zero,
      ?_, ?_, ?_⟩
    · dsimp [QSpan.treeMono, QSpan.pureMono]
      rw [E.id_comp, E.comp_id]
    · exact E.fromZero_unique _
    · dsimp [QSpan.treeMono]
      rw [E.id_comp]
    · dsimp [QSpan.treeMono, QSpan.pureMono]
      exact (E.fromZero_unique _).symm
  have h := pi1Q_comp_rel hcomp
  rw [pi1Q_tree_trivial, pi1Q_tree_trivial, (pi1Q E).mul_one] at h
  exact h

private theorem pi1Q_span_eq_pureEpi {E : ExactCat} (u : QSpan E) :
    pi1Q.ofSpan u = pi1Q.ofSpan (QSpan.pureEpi u.epi u.isEpi) := by
  have hcomp : QSpanComp E (QSpan.pureEpi u.epi u.isEpi) (QSpan.pureMono u.mono u.isMono) u := by
    refine ⟨rfl, rfl, rfl, E.id u.mid, E.id u.mid, E.zero,
      E.fromZero u.mid, E.fromZero u.mid,
      E.epi_id u.mid, E.mono_id u.mid, ?_, E.ses_zero_left u.mid, E.ses_zero_left u.mid,
      ?_, ?_, ?_⟩
    · rfl
    · dsimp [QSpan.pureMono]
      rw [E.comp_id]
    · dsimp [QSpan.pureEpi]
      rw [E.id_comp]
    · dsimp [QSpan.pureMono]
      rw [E.id_comp]
  have h := pi1Q_comp_rel hcomp
  rw [pi1Q_pureMono_trivial, (pi1Q E).one_mul] at h
  exact h.symm

private theorem pi1Q_pureEpi_eq_epiEdge_ker {E : ExactCat} {K Z X : E.Obj}
    {k : E.Hom K Z} {p : E.Hom Z X} (hses : E.SES k p) :
    pi1Q.ofSpan (QSpan.pureEpi p (E.ses_epi hses)) = pi1Q.ofSpan (QSpan.epiEdge E K) := by
  let w : QSpan E :=
    { src := E.zero
      tgt := Z
      mid := K
      epi := E.toZero K
      mono := k
      isEpi := E.epi_toZero K
      isMono := E.ses_mono hses }
  have hcomp : QSpanComp E (QSpan.treeMono E X) (QSpan.pureEpi p (E.ses_epi hses)) w := by
    refine ⟨rfl, rfl, rfl, E.toZero K, k, K, k, E.id K,
      E.epi_toZero K, E.ses_mono hses, ?_, hses, E.ses_zero_right K,
      ?_, ?_, ?_⟩
    · dsimp [QSpan.treeMono, QSpan.pureEpi]
      exact (E.ses_comp_zero hses).symm
    · exact E.id_comp k
    · dsimp [QSpan.treeMono, w]
      rw [E.comp_id]
    · dsimp [QSpan.pureEpi, w]
      rw [E.comp_id]
  have h1 := pi1Q_comp_rel hcomp
  rw [pi1Q_tree_trivial, (pi1Q E).mul_one] at h1
  have h2 := pi1Q_span_eq_pureEpi w
  exact h1.trans h2

private theorem pi1Q_epiEdge_zero (E : ExactCat) :
    pi1Q.ofSpan (QSpan.epiEdge E E.zero) = (pi1Q E).one := by
  have hiso : QSpanIso E (QSpan.epiEdge E E.zero) (QSpan.treeMono E E.zero) := by
    refine ⟨rfl, rfl, exactIsoRefl E E.zero, ?_, ?_⟩
    · dsimp [QSpan.epiEdge, QSpan.treeMono, exactIsoRefl]
      rw [E.id_comp]
      exact E.toZero_unique _
    · dsimp [QSpan.epiEdge, QSpan.treeMono, exactIsoRefl]
      rw [E.id_comp]
      exact (E.fromZero_unique _).symm
  exact (pi1Q_span_iso hiso).trans (pi1Q_tree_trivial E E.zero)

private theorem pi1Q_epiEdge_ses {E : ExactCat} {X Y Z : E.Obj}
    {i : E.Hom X Y} {p : E.Hom Y Z} (hses : E.SES i p) :
    (pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E X)) (pi1Q.ofSpan (QSpan.epiEdge E Z)) =
      pi1Q.ofSpan (QSpan.epiEdge E Y) := by
  have hcomp : QSpanComp E (QSpan.epiEdge E Z)
      (QSpan.pureEpi p (E.ses_epi hses)) (QSpan.epiEdge E Y) := by
    refine ⟨rfl, rfl, rfl, p, E.id Y, X, i, i,
      E.ses_epi hses, E.mono_id Y, ?_, hses, hses, ?_, ?_, ?_⟩
    · dsimp [QSpan.epiEdge, QSpan.pureEpi]
      rw [E.comp_id, E.id_comp]
    · exact E.comp_id i
    · dsimp [QSpan.epiEdge]
      exact (E.toZero_unique _).symm
    · dsimp [QSpan.epiEdge, QSpan.pureEpi]
      rw [E.id_comp]
  have h1 := pi1Q_comp_rel hcomp
  rw [pi1Q_pureEpi_eq_epiEdge_ker hses] at h1
  exact h1

private theorem pi1Q_epiEdge_iso {E : ExactCat} {X Y : E.Obj} (iso : ExactIso E X Y) :
    pi1Q.ofSpan (QSpan.epiEdge E X) = pi1Q.ofSpan (QSpan.epiEdge E Y) := by
  have hses := E.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd
  have h := pi1Q_epiEdge_ses hses
  rw [pi1Q_epiEdge_zero, (pi1Q E).one_mul] at h
  exact h.symm

private def phiHom (E : ExactCat) : GroupHom (K0 E) (pi1Q E) where
  toFun := fun x =>
    Quot.liftOn (β := (pi1Q E).Carrier) x
      (evalWord (pi1Q E) (fun X => pi1Q.ofSpan (QSpan.epiEdge E X))) (fun w₁ w₂ h => by
        cases h with
        | cancel_pos_neg u v X =>
          exact evalWord_cancel_pos_neg (pi1Q E) _ u v X
        | cancel_neg_pos u v X =>
          exact evalWord_cancel_neg_pos (pi1Q E) _ u v X
        | zero_rel u v =>
          rw [evalWord_append, evalWord_append, evalWord_append]
          change (pi1Q E).mul ((pi1Q E).mul (evalWord (pi1Q E) _ u)
            ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E E.zero)) (pi1Q E).one))
            (evalWord (pi1Q E) _ v) =
            (pi1Q E).mul (evalWord (pi1Q E) _ u) (evalWord (pi1Q E) _ v)
          rw [(pi1Q E).mul_one, pi1Q_epiEdge_zero, (pi1Q E).mul_one]
        | iso_rel u v iso =>
          rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
          change (pi1Q E).mul ((pi1Q E).mul (evalWord (pi1Q E) _ u)
            ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E _)) (pi1Q E).one))
            (evalWord (pi1Q E) _ v) =
            (pi1Q E).mul ((pi1Q E).mul (evalWord (pi1Q E) _ u)
            ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E _)) (pi1Q E).one))
            (evalWord (pi1Q E) _ v)
          rw [pi1Q_epiEdge_iso iso]
        | ses_rel u v hses =>
          rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
          change (pi1Q E).mul ((pi1Q E).mul (evalWord (pi1Q E) _ u)
            ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E _))
              ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E _)) (pi1Q E).one)))
            (evalWord (pi1Q E) _ v) =
            (pi1Q E).mul ((pi1Q E).mul (evalWord (pi1Q E) _ u)
            ((pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E _)) (pi1Q E).one))
            (evalWord (pi1Q E) _ v)
          rw [(pi1Q E).mul_one, (pi1Q E).mul_one, pi1Q_epiEdge_ses hses])
  map_one := rfl
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact evalWord_append (pi1Q E) _ u v

private theorem phiHom_ofObj (E : ExactCat) (X : E.Obj) :
    (phiHom E).toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E X) := by
  change (pi1Q E).mul (pi1Q.ofSpan (QSpan.epiEdge E X)) (pi1Q E).one = _
  rw [(pi1Q E).mul_one]

private theorem k0_ker_eq_of_ses {E : ExactCat} {K Y Z : E.Obj}
    {i : E.Hom K Y} {p : E.Hom Y Z} (hses : E.SES i p) :
    K0.ofObj (E.kerObj p (E.ses_epi hses)) = K0.ofObj K := by
  rcases E.ses_ker_iso (E.ker_ses p (E.ses_epi hses)) hses with ⟨θ, θinv, h1, h2, _⟩
  exact k0_ofObj_iso ⟨θ, θinv, h1, h2⟩

private def psiHom (E : ExactCat) : GroupHom (pi1Q E) (K0 E) where
  toFun := fun x =>
    Quot.liftOn (β := (K0 E).Carrier) x
      (evalWord (K0 E) (fun u => K0.ofObj (E.kerObj u.epi u.isEpi))) (fun w₁ w₂ h => by
        cases h with
        | cancel_pos_neg u v e =>
          exact evalWord_cancel_pos_neg (K0 E) _ u v e
        | cancel_neg_pos u v e =>
          exact evalWord_cancel_neg_pos (K0 E) _ u v e
        | tree_trivial u v X =>
          rw [evalWord_append, evalWord_append, evalWord_append]
          have hker : K0.ofObj (E.kerObj (QSpan.treeMono E X).epi (QSpan.treeMono E X).isEpi) =
              (K0 E).one := by
            have h1 := k0_ker_eq_of_ses (E.ses_zero_left E.zero)
            exact h1.trans (k0_ofObj_zero E)
          change (K0 E).mul ((K0 E).mul (evalWord (K0 E) _ u)
            ((K0 E).mul (K0.ofObj (E.kerObj (QSpan.treeMono E X).epi (QSpan.treeMono E X).isEpi))
              (K0 E).one)) (evalWord (K0 E) _ v) =
            (K0 E).mul (evalWord (K0 E) _ u) (evalWord (K0 E) _ v)
          rw [(K0 E).mul_one, hker, (K0 E).mul_one]
        | @span_iso u v e₁ e₂ hiso =>
          cases e₁ with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
          cases e₂ with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
          rcases hiso with ⟨hsrc, htgt, θ, hepi, hmono⟩
          dsimp at hsrc htgt θ hepi hmono
          subst hsrc
          subst htgt
          dsimp at hepi
          have hses_iso := E.iso_ses θ.fwd θ.bwd θ.fwd_bwd θ.bwd_fwd
          have hker1 : E.SES (E.kerHom ep₁ hep₁) (E.comp θ.fwd ep₂) := by
            rw [hepi]
            exact E.ker_ses ep₁ hep₁
          rcases E.epi_comp_ker_ses hses_iso hker1 (E.ker_ses ep₂ hep₂) with ⟨a, b, hab⟩
          have hkeq : K0.ofObj (E.kerObj ep₁ hep₁) = K0.ofObj (E.kerObj ep₂ hep₂) := by
            have h1 := k0_ofObj_ses hab
            rw [k0_ofObj_zero, (K0 E).one_mul] at h1
            exact h1.symm
          rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
          change (K0 E).mul ((K0 E).mul (evalWord (K0 E) _ u)
            ((K0 E).mul (K0.ofObj (E.kerObj ep₁ hep₁)) (K0 E).one)) (evalWord (K0 E) _ v) =
            (K0 E).mul ((K0 E).mul (evalWord (K0 E) _ u)
            ((K0 E).mul (K0.ofObj (E.kerObj ep₂ hep₂)) (K0 E).one)) (evalWord (K0 E) _ v)
          rw [hkeq]
        | @comp_rel u v e₁ e₂ e₃ hcomp =>
          cases e₁ with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
          cases e₂ with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
          cases e₃ with | mk s₃ t₃ m₃ ep₃ mn₃ hep₃ hmn₃ =>
          rcases hcomp with ⟨hmid, hsrc, htgt, π₁, π₂, K, k, k', hπ₁, hπ₂, hsq, hk, hk', hk2, hepi, hmono⟩
          dsimp at hmid hsrc htgt π₁ π₂ K k k' hπ₁ hπ₂ hsq hk hk' hk2 hepi hmono
          subst hmid
          subst hsrc
          subst htgt
          dsimp at hepi
          have hker3 : E.SES (E.kerHom ep₃ hep₃) (E.comp π₁ ep₁) := by
            rw [← hepi]
            exact E.ker_ses ep₃ hep₃
          rcases E.epi_comp_ker_ses hk' hker3 (E.ker_ses ep₁ hep₁) with ⟨a, b, hab⟩
          have hK_eq : K0.ofObj (E.kerObj ep₂ hep₂) = K0.ofObj K := k0_ker_eq_of_ses hk
          have hmul : (K0 E).mul (K0.ofObj (E.kerObj ep₂ hep₂)) (K0.ofObj (E.kerObj ep₁ hep₁)) =
              K0.ofObj (E.kerObj ep₃ hep₃) := by
            rw [hK_eq]
            exact k0_ofObj_ses hab
          rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
          change (K0 E).mul ((K0 E).mul (evalWord (K0 E) _ u)
            ((K0 E).mul (K0.ofObj (E.kerObj ep₂ hep₂))
              ((K0 E).mul (K0.ofObj (E.kerObj ep₁ hep₁)) (K0 E).one))) (evalWord (K0 E) _ v) =
            (K0 E).mul ((K0 E).mul (evalWord (K0 E) _ u)
            ((K0 E).mul (K0.ofObj (E.kerObj ep₃ hep₃)) (K0 E).one)) (evalWord (K0 E) _ v)
          rw [(K0 E).mul_one, (K0 E).mul_one, hmul])
  map_one := rfl
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact evalWord_append (K0 E) _ u v

private theorem psiHom_ofSpan (E : ExactCat) (u : QSpan E) :
    (psiHom E).toFun (pi1Q.ofSpan u) = K0.ofObj (E.kerObj u.epi u.isEpi) := by
  change (K0 E).mul (K0.ofObj (E.kerObj u.epi u.isEpi)) (K0 E).one = _
  rw [(K0 E).mul_one]

private def k0Pi1Iso (E : ExactCat) : GroupIso (K0 E) (pi1Q E) where
  toHom := phiHom E
  invHom := psiHom E
  left_inv := fun x => by
    induction x using Quot.ind with | _ w =>
    change (psiHom E).toFun ((phiHom E).toFun (k0Word E w)) = k0Word E w
    induction w with
    | nil => rfl
    | cons g rest ih =>
      have hsplit : k0Word E (g :: rest) = (K0 E).mul (k0Word E [g]) (k0Word E rest) := rfl
      rw [hsplit, (phiHom E).map_mul, (psiHom E).map_mul, ih]
      cases g with
      | pos X =>
        change (K0 E).mul ((psiHom E).toFun ((phiHom E).toFun (K0.ofObj X))) _ = _
        rw [phiHom_ofObj, psiHom_ofSpan]
        dsimp [QSpan.epiEdge]
        rw [k0_ker_eq_of_ses (E.ses_zero_right X)]
        rfl
      | neg X =>
        have hneg : k0Word E [SignedGen.neg X] = (K0 E).inv (K0.ofObj X) := rfl
        rw [hneg, group_hom_map_inv, group_hom_map_inv, phiHom_ofObj, psiHom_ofSpan]
        dsimp [QSpan.epiEdge]
        rw [k0_ker_eq_of_ses (E.ses_zero_right X)]
  right_inv := fun y => by
    induction y using Quot.ind with | _ w =>
    change (phiHom E).toFun ((psiHom E).toFun (pi1Word E w)) = pi1Word E w
    induction w with
    | nil => rfl
    | cons g rest ih =>
      have hsplit : pi1Word E (g :: rest) = (pi1Q E).mul (pi1Word E [g]) (pi1Word E rest) := rfl
      rw [hsplit, (psiHom E).map_mul, (phiHom E).map_mul, ih]
      cases g with
      | pos u =>
        change (pi1Q E).mul ((phiHom E).toFun ((psiHom E).toFun (pi1Q.ofSpan u))) _ = _
        rw [psiHom_ofSpan, phiHom_ofObj,
            ← pi1Q_pureEpi_eq_epiEdge_ker (E.ker_ses u.epi u.isEpi),
            ← pi1Q_span_eq_pureEpi u]
        rfl
      | neg u =>
        have hneg : pi1Word E [SignedGen.neg u] = (pi1Q E).inv (pi1Q.ofSpan u) := rfl
        rw [hneg, group_hom_map_inv, group_hom_map_inv, psiHom_ofSpan, phiHom_ofObj,
            ← pi1Q_pureEpi_eq_epiEdge_ker (E.ker_ses u.epi u.isEpi),
            ← pi1Q_span_eq_pureEpi u]

private theorem k0_hom_ext {E : ExactCat} {H : GroupObj} (f g : GroupHom (K0 E) H)
    (hgen : ∀ X : E.Obj, f.toFun (K0.ofObj X) = g.toFun (K0.ofObj X)) :
    ∀ x : (K0 E).Carrier, f.toFun x = g.toFun x := by
  intro x
  induction x using Quot.ind with | _ w =>
  change f.toFun (k0Word E w) = g.toFun (k0Word E w)
  induction w with
  | nil =>
    change f.toFun (K0 E).one = g.toFun (K0 E).one
    rw [f.map_one, g.map_one]
  | cons s rest ih =>
    have hsplit : k0Word E (s :: rest) = (K0 E).mul (k0Word E [s]) (k0Word E rest) := rfl
    rw [hsplit, f.map_mul, g.map_mul, ih]
    cases s with
    | pos X => exact congrArg (fun t => H.mul t _) (hgen X)
    | neg X =>
      have hneg : k0Word E [SignedGen.neg X] = (K0 E).inv (K0.ofObj X) := rfl
      rw [hneg, group_hom_map_inv, group_hom_map_inv, hgen X]

private theorem k0Pi1Iso_natural {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂)
    (hzero : F.obj E₁.zero = E₂.zero)
    (Φ₁ : GroupIso (K0 E₁) (pi1Q E₁)) (Φ₂ : GroupIso (K0 E₂) (pi1Q E₂))
    (h₁ : ∀ X : E₁.Obj, Φ₁.toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E₁ X))
    (h₂ : ∀ Y : E₂.Obj, Φ₂.toHom.toFun (K0.ofObj Y) = pi1Q.ofSpan (QSpan.epiEdge E₂ Y)) :
    ∀ x : (K0 E₁).Carrier,
      (pi1Q.map F hzero).toFun (Φ₁.toHom.toFun x) = Φ₂.toHom.toFun ((K0.map F).toFun x) := by
  apply k0_hom_ext (groupHomComp (pi1Q.map F hzero) Φ₁.toHom)
                   (groupHomComp Φ₂.toHom (K0.map F))
  intro X
  dsimp [groupHomComp]
  rw [h₁ X]
  have hK : (K0.map F).toFun (K0.ofObj X) = K0.ofObj (F.obj X) := rfl
  rw [hK, h₂ (F.obj X)]
  change pi1Q.ofSpan (QSpan.map F (QSpan.epiEdge E₁ X)) = pi1Q.ofSpan (QSpan.epiEdge E₂ (F.obj X))
  apply pi1Q_span_iso
  have aux : ∀ (z : E₂.Obj) (hz : z = E₂.zero) (e : E₂.Hom (F.obj X) z) (m : E₂.Hom (F.obj X) (F.obj X)),
      m = E₂.id (F.obj X) →
      ∃ (hsrc : z = E₂.zero) (htgt : F.obj X = F.obj X) (θ : ExactIso E₂ (F.obj X) (F.obj X)),
        E₂.comp θ.fwd (E₂.toZero (F.obj X)) = hsrc ▸ e ∧
        E₂.comp θ.fwd (E₂.id (F.obj X)) = m := by
    intro z hz e m hm
    subst hz
    refine ⟨rfl, rfl, exactIsoRefl E₂ (F.obj X), ?_, ?_⟩
    · dsimp [exactIsoRefl]
      rw [E₂.id_comp]
      exact (E₂.toZero_unique e).symm
    · dsimp [exactIsoRefl]
      rw [E₂.id_comp, hm]
  exact aux (F.obj E₁.zero) hzero (F.map (E₁.toZero X)) (F.map (E₁.id X)) (F.map_id X)

/-! ### Section 3: Part 2 — Serre Localization & Homotopy Fibration Sequences -/

private theorem k0_serre_comp_trivial (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B) :
    ∀ x : (K0 (serreExactCat A B)).Carrier,
      (K0.map L.s).toFun ((K0.map (serreIncl A B)).toFun x) = (K0 L.quotCat).one := by
  let triv : GroupHom (K0 (serreExactCat A B)) (K0 L.quotCat) :=
    { toFun := fun _ => (K0 L.quotCat).one
      map_one := rfl
      map_mul := fun _ _ => ((K0 L.quotCat).one_mul _).symm }
  apply k0_hom_ext (groupHomComp (K0.map L.s) (K0.map (serreIncl A B))) triv
  intro X
  dsimp [groupHomComp, triv]
  have h1 : (K0.map (serreIncl A B)).toFun (K0.ofObj X) = K0.ofObj X.val := rfl
  have h2 : (K0.map L.s).toFun (K0.ofObj X.val) = K0.ofObj (L.s.obj X.val) := rfl
  rw [h1, h2]
  rcases (L.s_zero_iff X.val).mpr X.property with ⟨iso⟩
  exact (k0_ofObj_iso iso).trans (k0_ofObj_zero L.quotCat)

private theorem pi1_serre_comp_trivial (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B) :
    ∀ x : (pi1Q (serreExactCat A B)).Carrier,
      (pi1Q.map L.s L.s_zero).toFun ((pi1Q.map (serreIncl A B) rfl).toFun x) =
        (pi1Q L.quotCat).one := by
  intro x
  let ΦB := k0Pi1Iso (serreExactCat A B)
  let ΦA := k0Pi1Iso A
  let ΦQ := k0Pi1Iso L.quotCat
  have hx : x = ΦB.toHom.toFun (ΦB.invHom.toFun x) := (ΦB.right_inv x).symm
  rw [hx]
  rw [k0Pi1Iso_natural (serreIncl A B) rfl ΦB ΦA (phiHom_ofObj _) (phiHom_ofObj _)]
  rw [k0Pi1Iso_natural L.s L.s_zero ΦA ΦQ (phiHom_ofObj _) (phiHom_ofObj _)]
  rw [k0_serre_comp_trivial A B L (ΦB.invHom.toFun x)]
  exact ΦQ.toHom.map_one

private theorem k0_serre_surjective (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B) : IsSurjective (K0.map L.s) := by
  intro y
  induction y using Quot.ind with | _ w =>
  induction w with
  | nil => exact ⟨(K0 A).one, (K0.map L.s).map_one⟩
  | cons g rest ih =>
    rcases ih with ⟨xrest, hxrest⟩
    have hsplit : (Quot.mk (K0Rel L.quotCat) (g :: rest) : (K0 L.quotCat).Carrier) =
        (K0 L.quotCat).mul (Quot.mk (K0Rel L.quotCat) [g]) (Quot.mk (K0Rel L.quotCat) rest) := rfl
    rw [hsplit]
    cases g with
    | pos Y =>
      refine ⟨(K0 A).mul (K0.ofObj (L.liftObj Y)) xrest, ?_⟩
      rw [(K0.map L.s).map_mul, hxrest]
      rcases L.liftObj_iso Y with ⟨iso⟩
      exact congrArg (fun t => (K0 L.quotCat).mul t _) (k0_ofObj_iso iso)
    | neg Y =>
      have hneg : (Quot.mk (K0Rel L.quotCat) [SignedGen.neg Y] : (K0 L.quotCat).Carrier) =
          (K0 L.quotCat).inv (K0.ofObj Y) := rfl
      rw [hneg]
      refine ⟨(K0 A).mul ((K0 A).inv (K0.ofObj (L.liftObj Y))) xrest, ?_⟩
      rw [(K0.map L.s).map_mul, group_hom_map_inv, hxrest]
      rcases L.liftObj_iso Y with ⟨iso⟩
      exact congrArg (fun t => (K0 L.quotCat).mul ((K0 L.quotCat).inv t) _) (k0_ofObj_iso iso)

private def InSerreIm (A : ExactCat) (B : SerreSubcat A) (a b : (K0 A).Carrier) : Prop :=
  ∃ x : (K0 (serreExactCat A B)).Carrier,
    (K0 A).mul a ((K0 A).inv b) = (K0.map (serreIncl A B)).toFun x

private theorem inSerreIm_refl (A : ExactCat) (B : SerreSubcat A) (a : (K0 A).Carrier) :
    InSerreIm A B a a :=
  ⟨(K0 (serreExactCat A B)).one, by rw [(K0 A).mul_right_inv, (K0.map (serreIncl A B)).map_one]⟩

private theorem inSerreIm_symm (A : ExactCat) (B : SerreSubcat A) {a b : (K0 A).Carrier}
    (h : InSerreIm A B a b) : InSerreIm A B b a := by
  rcases h with ⟨x, hx⟩
  refine ⟨(K0 (serreExactCat A B)).inv x, ?_⟩
  rw [group_hom_map_inv, ← hx, group_inv_mul, group_inv_inv]

private theorem inSerreIm_trans (A : ExactCat) (B : SerreSubcat A) {a b c : (K0 A).Carrier}
    (h₁ : InSerreIm A B a b) (h₂ : InSerreIm A B b c) : InSerreIm A B a c := by
  rcases h₁ with ⟨x₁, hx₁⟩
  rcases h₂ with ⟨x₂, hx₂⟩
  refine ⟨(K0 (serreExactCat A B)).mul x₁ x₂, ?_⟩
  rw [(K0.map (serreIncl A B)).map_mul, ← hx₁, ← hx₂,
      (K0 A).mul_assoc, ← (K0 A).mul_assoc ((K0 A).inv b), (K0 A).mul_left_inv, (K0 A).one_mul]

private theorem inSerreIm_mul (A : ExactCat) (B : SerreSubcat A) {a₁ a₂ b₁ b₂ : (K0 A).Carrier}
    (h₁ : InSerreIm A B a₁ b₁) (h₂ : InSerreIm A B a₂ b₂) :
    InSerreIm A B ((K0 A).mul a₁ a₂) ((K0 A).mul b₁ b₂) := by
  rcases h₁ with ⟨x₁, hx₁⟩
  rcases h₂ with ⟨x₂, hx₂⟩
  refine ⟨(K0 (serreExactCat A B)).mul x₁ x₂, ?_⟩
  rw [(K0.map (serreIncl A B)).map_mul, ← hx₁, ← hx₂]
  rw [group_inv_mul, (K0 A).mul_assoc, ← (K0 A).mul_assoc a₂,
      k0_comm A a₂ ((K0 A).inv b₂), (K0 A).mul_assoc,
      (K0 A).mul_assoc a₁,
      k0_comm A a₂ ((K0 A).inv b₁), ← (K0 A).mul_assoc ((K0 A).inv b₂),
      k0_comm A ((K0 A).inv b₂) ((K0 A).inv b₁), (K0 A).mul_assoc ((K0 A).inv b₁)]

private def k0ModB (A : ExactCat) (B : SerreSubcat A) : GroupObj where
  Carrier := Quot (InSerreIm A B)
  mul := fun x y =>
    Quot.liftOn (β := Quot (InSerreIm A B)) x
      (fun a => Quot.liftOn (β := Quot (InSerreIm A B)) y
        (fun b => Quot.mk (InSerreIm A B) ((K0 A).mul a b))
        (fun _ _ h => Quot.sound (inSerreIm_mul A B (inSerreIm_refl A B a) h)))
      (fun _ _ h => by
        induction y using Quot.ind with | _ b =>
        exact Quot.sound (inSerreIm_mul A B h (inSerreIm_refl A B b)))
  one := Quot.mk (InSerreIm A B) (K0 A).one
  inv := fun x =>
    Quot.liftOn (β := Quot (InSerreIm A B)) x
      (fun a => Quot.mk (InSerreIm A B) ((K0 A).inv a))
      (fun a b h => by
        apply Quot.sound
        rcases h with ⟨t, ht⟩
        refine ⟨(K0 (serreExactCat A B)).inv t, ?_⟩
        rw [group_hom_map_inv, ← ht, group_inv_inv, group_inv_mul, group_inv_inv, k0_comm A])
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (InSerreIm A B)) ((K0 A).mul_assoc a b c)
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (InSerreIm A B)) ((K0 A).one_mul a)
  mul_one := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (InSerreIm A B)) ((K0 A).mul_one a)
  mul_left_inv := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (InSerreIm A B)) ((K0 A).mul_left_inv a)
  mul_right_inv := fun x => by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (InSerreIm A B)) ((K0 A).mul_right_inv a)

private def k0ModBProj (A : ExactCat) (B : SerreSubcat A) : GroupHom (K0 A) (k0ModB A B) where
  toFun := Quot.mk (InSerreIm A B)
  map_one := rfl
  map_mul := fun _ _ => rfl

private theorem k0ModB_of_mem (A : ExactCat) (B : SerreSubcat A) {X : A.Obj} (hX : B.mem X) :
    (k0ModBProj A B).toFun (K0.ofObj X) = (k0ModB A B).one := by
  apply Quot.sound
  refine ⟨K0.ofObj ⟨X, hX⟩, ?_⟩
  rw [group_inv_one, (K0 A).mul_one]
  rfl

private theorem k0ModB_eq_of_s_iso (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B) {X₁ X₂ : A.Obj}
    (hiso : Nonempty (ExactIso L.quotCat (L.s.obj X₁) (L.s.obj X₂))) :
    (k0ModBProj A B).toFun (K0.ofObj X₁) = (k0ModBProj A B).toFun (K0.ofObj X₂) := by
  rcases L.iso_roof hiso with
    ⟨Z, I₁, I₂, K₁, C₁, K₂, C₂, k₁, q₁, j₁, c₁, k₂, q₂, j₂, c₂,
     hK₁, hC₁, hK₂, hC₂, hses1, hses2, hses3, hses4⟩
  have step : ∀ {K M N : A.Obj} {f : A.Hom K M} {g : A.Hom M N},
      A.SES f g → B.mem K →
      (k0ModBProj A B).toFun (K0.ofObj N) = (k0ModBProj A B).toFun (K0.ofObj M) := by
    intro K M N f g hses hK
    have h1 := congrArg (k0ModBProj A B).toFun (k0_ofObj_ses hses)
    rw [(k0ModBProj A B).map_mul, k0ModB_of_mem A B hK, (k0ModB A B).one_mul] at h1
    exact h1
  have stepR : ∀ {M N C : A.Obj} {f : A.Hom M N} {g : A.Hom N C},
      A.SES f g → B.mem C →
      (k0ModBProj A B).toFun (K0.ofObj M) = (k0ModBProj A B).toFun (K0.ofObj N) := by
    intro M N C f g hses hC
    have h1 := congrArg (k0ModBProj A B).toFun (k0_ofObj_ses hses)
    rw [(k0ModBProj A B).map_mul, k0ModB_of_mem A B hC, (k0ModB A B).mul_one] at h1
    exact h1
  have e1 : (k0ModBProj A B).toFun (K0.ofObj I₁) = (k0ModBProj A B).toFun (K0.ofObj Z) :=
    step hses1 hK₁
  have e2 : (k0ModBProj A B).toFun (K0.ofObj I₁) = (k0ModBProj A B).toFun (K0.ofObj X₁) :=
    stepR hses2 hC₁
  have e3 : (k0ModBProj A B).toFun (K0.ofObj I₂) = (k0ModBProj A B).toFun (K0.ofObj Z) :=
    step hses3 hK₂
  have e4 : (k0ModBProj A B).toFun (K0.ofObj I₂) = (k0ModBProj A B).toFun (K0.ofObj X₂) :=
    stepR hses4 hC₂
  exact e2.symm.trans (e1.trans (e3.symm.trans e4))

private theorem k0_serre_exact (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B) :
    IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) := by
  refine ⟨k0_serre_comp_trivial A B L, ?_⟩
  -- Construct inverse map ψ : K_0(A/B) -> K_0(A) / im(K_0(B))
  let ψ : GroupHom (K0 L.quotCat) (k0ModB A B) :=
    { toFun := fun z =>
        Quot.liftOn (β := (k0ModB A B).Carrier) z
          (evalWord (k0ModB A B) (fun Y => (k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y))))
          (fun w₁ w₂ h => by
            cases h with
            | cancel_pos_neg u v Y =>
              exact evalWord_cancel_pos_neg (k0ModB A B) _ u v Y
            | cancel_neg_pos u v Y =>
              exact evalWord_cancel_neg_pos (k0ModB A B) _ u v Y
            | zero_rel u v =>
              rw [evalWord_append, evalWord_append, evalWord_append]
              have hmem : B.mem (L.liftObj L.quotCat.zero) :=
                (L.s_zero_iff (L.liftObj L.quotCat.zero)).mp (L.liftObj_iso L.quotCat.zero)
              change (k0ModB A B).mul ((k0ModB A B).mul (evalWord (k0ModB A B) _ u)
                ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj L.quotCat.zero)))
                  (k0ModB A B).one)) (evalWord (k0ModB A B) _ v) =
                (k0ModB A B).mul (evalWord (k0ModB A B) _ u) (evalWord (k0ModB A B) _ v)
              rw [(k0ModB A B).mul_one, k0ModB_of_mem A B hmem, (k0ModB A B).mul_one]
            | @iso_rel u v Y₁ Y₂ iso =>
              rcases L.liftObj_iso Y₁ with ⟨i₁⟩
              rcases L.liftObj_iso Y₂ with ⟨i₂⟩
              have hiso : Nonempty (ExactIso L.quotCat
                  (L.s.obj (L.liftObj Y₁)) (L.s.obj (L.liftObj Y₂))) :=
                ⟨exactIsoTrans (exactIsoTrans i₁ iso) (exactIsoSymm i₂)⟩
              have heq := k0ModB_eq_of_s_iso A B L hiso
              rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
              change (k0ModB A B).mul ((k0ModB A B).mul (evalWord (k0ModB A B) _ u)
                ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₁)))
                  (k0ModB A B).one)) (evalWord (k0ModB A B) _ v) =
                (k0ModB A B).mul ((k0ModB A B).mul (evalWord (k0ModB A B) _ u)
                ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₂)))
                  (k0ModB A B).one)) (evalWord (k0ModB A B) _ v)
              rw [heq]
            | @ses_rel u v Y₁ Y₂ Y₃ i p hses =>
              rcases L.lift_ses hses with ⟨X₁, X₂, X₃, iA, pA, hsesA, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩
              rcases L.liftObj_iso Y₁ with ⟨l₁⟩
              rcases L.liftObj_iso Y₂ with ⟨l₂⟩
              rcases L.liftObj_iso Y₃ with ⟨l₃⟩
              have h1 := k0ModB_eq_of_s_iso A B L ⟨exactIsoTrans l₁ (exactIsoSymm e₁)⟩
              have h2 := k0ModB_eq_of_s_iso A B L ⟨exactIsoTrans l₂ (exactIsoSymm e₂)⟩
              have h3 := k0ModB_eq_of_s_iso A B L ⟨exactIsoTrans l₃ (exactIsoSymm e₃)⟩
              have hmul : (k0ModB A B).mul
                  ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₁)))
                  ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₃))) =
                  (k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₂)) := by
                rw [h1, h2, h3, ← (k0ModBProj A B).map_mul, k0_ofObj_ses hsesA]
              rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
              change (k0ModB A B).mul ((k0ModB A B).mul (evalWord (k0ModB A B) _ u)
                ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₁)))
                  ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₃)))
                    (k0ModB A B).one))) (evalWord (k0ModB A B) _ v) =
                (k0ModB A B).mul ((k0ModB A B).mul (evalWord (k0ModB A B) _ u)
                ((k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj Y₂)))
                  (k0ModB A B).one)) (evalWord (k0ModB A B) _ v)
              rw [(k0ModB A B).mul_one, (k0ModB A B).mul_one, hmul])
      map_one := rfl
      map_mul := fun a b => by
        induction a using Quot.ind with | _ u =>
        induction b using Quot.ind with | _ v =>
        exact evalWord_append (k0ModB A B) _ u v }
  have hfactor : ∀ a : (K0 A).Carrier, ψ.toFun ((K0.map L.s).toFun a) = (k0ModBProj A B).toFun a := by
    apply k0_hom_ext (groupHomComp ψ (K0.map L.s)) (k0ModBProj A B)
    intro X
    dsimp [groupHomComp]
    change (k0ModB A B).mul ((k0ModBProj A B).toFun (K0.ofObj (L.liftObj (L.s.obj X))))
      (k0ModB A B).one = (k0ModBProj A B).toFun (K0.ofObj X)
    rw [(k0ModB A B).mul_one]
    exact k0ModB_eq_of_s_iso A B L (L.liftObj_iso (L.s.obj X))
  intro y hy
  have hproj : (k0ModBProj A B).toFun y = (k0ModBProj A B).toFun (K0 A).one := by
    rw [← hfactor y, hy, ψ.map_one]
    rfl
  have hrel : InSerreIm A B y (K0 A).one := by
    let P : Quot (InSerreIm A B) → Prop :=
      Quot.lift (fun a => InSerreIm A B a (K0 A).one) (fun a b hab =>
        propext ⟨fun ha => inSerreIm_trans A B (inSerreIm_symm A B hab) ha,
                 fun hb => inSerreIm_trans A B hab hb⟩)
    have hP1 : P ((k0ModBProj A B).toFun (K0 A).one) := inSerreIm_refl A B (K0 A).one
    have hPy : P ((k0ModBProj A B).toFun y) := hproj.symm ▸ hP1
    exact hPy
  rcases hrel with ⟨x, hx⟩
  rw [group_inv_one, (K0 A).mul_one] at hx
  exact ⟨x, hx.symm⟩

private theorem k0_les_from_fibration (A : ExactCat) (B : SerreSubcat A)
    (L : SerreLocalization A B)
    (F E Q : PointedHomotopyData)
    (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E Q)
    (eF : GroupIso (F.piSucc 0) (pi1Q (serreExactCat A B)))
    (eE : GroupIso (E.piSucc 0) (pi1Q A))
    (eQ : GroupIso (Q.piSucc 0) (pi1Q L.quotCat))
    (hpi0 : F.pi0 = pi0Q (serreExactCat A B))
    (hi : ∀ x, eE.toHom.toFun ((i.mapSucc 0).toFun x) =
      (pi1Q.map (serreIncl A B) rfl).toFun (eF.toHom.toFun x))
    (hp : ∀ y, eQ.toHom.toFun ((p.mapSucc 0).toFun y) =
      (pi1Q.map L.s L.s_zero).toFun (eE.toHom.toFun y))
    (hfib : HomotopyFibrationSeq F E Q i p) :
    ∃ d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)),
      IsExactAt d0 (K0.map (serreIncl A B)) ∧
      IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) ∧
      IsSurjective (K0.map L.s) := by
  let ΦB := k0Pi1Iso (serreExactCat A B)
  let ΦA := k0Pi1Iso A
  let ΦQ := k0Pi1Iso L.quotCat
  let αB : GroupIso (F.piSucc 0) (K0 (serreExactCat A B)) := groupIsoTrans eF (groupIsoSymm ΦB)
  let αA : GroupIso (E.piSucc 0) (K0 A) := groupIsoTrans eE (groupIsoSymm ΦA)
  let αQ : GroupIso (Q.piSucc 0) (K0 L.quotCat) := groupIsoTrans eQ (groupIsoSymm ΦQ)
  have hcomm_i : ∀ x : (F.piSucc 0).Carrier,
      αA.toHom.toFun ((i.mapSucc 0).toFun x) =
        (K0.map (serreIncl A B)).toFun (αB.toHom.toFun x) := by
    intro x
    dsimp [αA, αB, groupIsoTrans, groupIsoSymm, groupHomComp]
    rw [hi x]
    have hnat := k0Pi1Iso_natural (serreIncl A B) rfl ΦB ΦA (phiHom_ofObj _) (phiHom_ofObj _)
      (ΦB.invHom.toFun (eF.toHom.toFun x))
    rw [ΦB.right_inv] at hnat
    rw [hnat, ΦA.left_inv]
  have hcomm_p : ∀ y : (E.piSucc 0).Carrier,
      αQ.toHom.toFun ((p.mapSucc 0).toFun y) =
        (K0.map L.s).toFun (αA.toHom.toFun y) := by
    intro y
    dsimp [αQ, αA, groupIsoTrans, groupIsoSymm, groupHomComp]
    rw [hp y]
    have hnat := k0Pi1Iso_natural L.s L.s_zero ΦA ΦQ (phiHom_ofObj _) (phiHom_ofObj _)
      (ΦA.invHom.toFun (eE.toHom.toFun y))
    rw [ΦA.right_inv] at hnat
    rw [hnat, ΦQ.left_inv]
  let d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)) :=
    groupHomComp αB.toHom (hfib.boundary 0)
  refine ⟨d0, ?_, ?_, ?_⟩
  · -- Exactness at K_0(B): im(d0) = ker(K_0(e))
    refine ⟨?_, ?_⟩
    · intro z
      dsimp [d0, groupHomComp]
      rw [← hcomm_i, (hfib.exact_F 0).1 z, αA.toHom.map_one]
    · intro b hb
      have hb' : (i.mapSucc 0).toFun (αB.invHom.toFun b) = (E.piSucc 0).one := by
        have h1 := hcomm_i (αB.invHom.toFun b)
        rw [αB.right_inv, hb] at h1
        have h2 := congrArg αA.invHom.toFun h1
        rw [αA.left_inv, αA.invHom.map_one] at h2
        exact h2
      rcases (hfib.exact_F 0).2 _ hb' with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      dsimp [d0, groupHomComp]
      rw [hz, αB.right_inv]
  · -- Exactness at K_0(A): im(K_0(e)) = ker(K_0(s))
    refine ⟨?_, ?_⟩
    · intro b
      have hb := hcomm_i (αB.invHom.toFun b)
      rw [αB.right_inv] at hb
      rw [← hb, ← hcomm_p, (hfib.exact_E 0).1, αQ.toHom.map_one]
    · intro a ha
      have ha' : (p.mapSucc 0).toFun (αA.invHom.toFun a) = (Q.piSucc 0).one := by
        have h1 := hcomm_p (αA.invHom.toFun a)
        rw [αA.right_inv, ha] at h1
        have h2 := congrArg αQ.invHom.toFun h1
        rw [αQ.left_inv, αQ.invHom.map_one] at h2
        exact h2
      rcases (hfib.exact_E 0).2 _ ha' with ⟨x, hx⟩
      refine ⟨αB.toHom.toFun x, ?_⟩
      rw [← hcomm_i, hx, αA.right_inv]
  · -- Surjectivity of K_0(s), forced by π_0(BQ(B)) = *
    have hFconn : ∀ u v : F.pi0, u = v := by
      revert hpi0
      cases F with | mk p0 b0 ps =>
      intro hpi0
      dsimp at hpi0 ⊢
      subst hpi0
      exact pi0Q_connected (serreExactCat A B)
    intro q
    have htriv : hfib.boundary0 (αQ.invHom.toFun q) = F.base0 := hFconn _ _
    rcases (hfib.exact_B0 (αQ.invHom.toFun q)).mp htriv with ⟨y, hy⟩
    refine ⟨αA.toHom.toFun y, ?_⟩
    rw [← hcomm_p, hy, αQ.right_inv]

/-! ### Section 4: Part 3 — Strict Strength of Homotopy Fibration Over K_0-Exactness -/

private def trivialGroup : GroupObj where
  Carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_left_inv := fun _ => rfl
  mul_right_inv := fun _ => rfl

private def trivialHom (G H : GroupObj) : GroupHom G H where
  toFun := fun _ => H.one
  map_one := rfl
  map_mul := fun _ _ => (H.one_mul H.one).symm

private theorem strict_strength_counterexample :
    ∃ (F E B : PointedHomotopyData)
      (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E B),
      (∀ x y : F.pi0, x = y) ∧
      (∀ x y : E.pi0, x = y) ∧
      (∀ x y : B.pi0, x = y) ∧
      IsExactAt (i.mapSucc 0) (p.mapSucc 0) ∧
      IsSurjective (p.mapSucc 0) ∧
      ¬ Nonempty (HomotopyFibrationSeq F E B i p) := by
  let F : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun _ => trivialGroup }
  let E : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun _ => intGroup }
  let B : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun n => match n with | 0 => intGroup | _ + 1 => trivialGroup }
  let i : PointedHomotopyMap F E :=
    { map0 := fun _ => ()
      map0_base := rfl
      mapSucc := fun _ => trivialHom trivialGroup intGroup }
  let p : PointedHomotopyMap E B :=
    { map0 := fun _ => ()
      map0_base := rfl
      mapSucc := fun n => match n with
        | 0 => groupHomId intGroup
        | _ + 1 => trivialHom intGroup trivialGroup }
  refine ⟨F, E, B, i, p,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun y hy => ⟨(), hy.symm⟩⟩
  · exact fun y => ⟨y, rfl⟩
  · rintro ⟨hfib⟩
    have hker : (p.mapSucc 1).toFun (1 : Int) = (B.piSucc 1).one := rfl
    rcases (hfib.exact_E 1).2 (1 : Int) hker with ⟨x, hx⟩
    change (0 : Int) = (1 : Int) at hx
    exact Int.zero_ne_one hx

/-! ### Section 5: Part 4 — Concrete Non-Vacuous Realization (Waldhausen PInj × PInj) -/

/-- Partial bijections `Fin n ⇀ Fin m`. -/
private structure PInj (n m : Nat) where
  fn : Fin n → Option (Fin m)
  inj : ∀ i j k, fn i = some k → fn j = some k → i = j

private theorem pinj_ext {n m : Nat} {f g : PInj n m} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  cases f; cases g
  congr
  funext i
  exact h i

private def pinjId (n : Nat) : PInj n n where
  fn := fun i => some i
  inj := fun _ _ _ h1 h2 => Option.some.inj (h1.trans h2.symm)

private def pinjComp {n m p : Nat} (f : PInj n m) (g : PInj m p) : PInj n p where
  fn := fun i => match f.fn i with
    | none => none
    | some j => g.fn j
  inj := fun i₁ i₂ k h1 h2 => by
    cases hf1 : f.fn i₁ with
    | none => simp [hf1] at h1
    | some j₁ =>
      cases hf2 : f.fn i₂ with
      | none => simp [hf2] at h2
      | some j₂ =>
        simp [hf1] at h1
        simp [hf2] at h2
        have hj := g.inj j₁ j₂ k h1 h2
        subst hj
        exact f.inj i₁ i₂ j₁ hf1 hf2

private def pinjToZero (n : Nat) : PInj n 0 where
  fn := fun _ => none
  inj := fun _ _ k _ _ => Fin.elim0 k

private def pinjFromZero (n : Nat) : PInj 0 n where
  fn := fun i => Fin.elim0 i
  inj := fun i _ _ _ _ => Fin.elim0 i

private def pinjIsMono {n m : Nat} (f : PInj n m) : Prop :=
  ∀ i : Fin n, ∃ j : Fin m, f.fn i = some j

private def pinjIsEpi {n m : Nat} (f : PInj n m) : Prop :=
  ∀ j : Fin m, ∃ i : Fin n, f.fn i = some j

private def pinjSES {x y z : Nat} (i : PInj x y) (p : PInj y z) : Prop :=
  pinjIsMono i ∧ pinjIsEpi p ∧
  ∀ b : Fin y, p.fn b = none ↔ ∃ a : Fin x, i.fn a = some b

private theorem list_nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hlt := Nat.lt_of_succ_lt_succ hj
        have hmem : rest[j']'hlt ∈ rest := List.getElem_mem hlt
        change a = rest[j']'hlt at heq
        exact h.1 (heq.symm ▸ hmem)
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hlt := Nat.lt_of_succ_lt_succ hi
        have hmem : rest[i']'hlt ∈ rest := List.getElem_mem hlt
        change rest[i']'hlt = a at heq
        exact h.1 (heq ▸ hmem)
      | succ j' =>
        exact congrArg Nat.succ (ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem list_nodup_finRange (n : Nat) : (List.finRange n).Nodup :=
  List.nodup_finRange n

private theorem list_nodup_filter {α : Type} {p : α → Bool} {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rcases h with ⟨hmem, hrest⟩
    cases hp : p a with
    | true =>
      simp only [List.filter, hp, List.nodup_cons]
      exact ⟨fun hm => hmem (List.mem_filter.mp hm).1, ih hrest⟩
    | false =>
      simp only [List.filter, hp]
      exact ih hrest

private def pinjFindPreimage {n m : Nat} (f : PInj n m) (y : Fin m) : Option (Fin n) :=
  (List.finRange n).find? (fun x => match f.fn x with | some y' => y' == y | none => false)

private theorem pinjFindPreimage_spec {n m : Nat} (f : PInj n m) {y : Fin m} {x : Fin n}
    (hx : f.fn x = some y) : pinjFindPreimage f y = some x := by
  have hpred_x : (match f.fn x with | some y' => y' == y | none => false) = true := by
    simp [hx]
  have hsome : (pinjFindPreimage f y).isSome = true := by
    rw [pinjFindPreimage, List.find?_isSome]
    exact ⟨x, List.mem_finRange x, hpred_x⟩
  cases hfind : pinjFindPreimage f y with
  | none => simp [hfind] at hsome
  | some x' =>
    have hp' := List.find?_some hfind
    cases hfx' : f.fn x' with
    | none => simp [hfx'] at hp'
    | some y' =>
      simp [hfx'] at hp'
      subst hp'
      exact congrArg some (f.inj x' x y' hfx' hx)

private theorem pinjFindPreimage_some {n m : Nat} (f : PInj n m) {y : Fin m} {x : Fin n}
    (h : pinjFindPreimage f y = some x) : f.fn x = some y := by
  have hp := List.find?_some h
  cases hfx : f.fn x with
  | none => simp [hfx] at hp
  | some y' =>
    simp [hfx] at hp
    subst hp
    rfl

private def pinjKerList {y z : Nat} (p : PInj y z) : List (Fin y) :=
  (List.finRange y).filter (fun b => (p.fn b).isNone)

private def pinjKerHom {y z : Nat} (p : PInj y z) : PInj (pinjKerList p).length y where
  fn := fun i => some ((pinjKerList p)[i.val]'i.isLt)
  inj := fun i j k h1 h2 => by
    have hget : (pinjKerList p)[i.val]'i.isLt = (pinjKerList p)[j.val]'j.isLt :=
      Option.some.inj (h1.trans h2.symm)
    have hnd := list_nodup_filter (p := fun b => (p.fn b).isNone) (list_nodup_finRange y)
    exact Fin.ext (list_nodup_getElem_inj hnd i.isLt j.isLt hget)

private theorem pinj_ker_ses {y z : Nat} (p : PInj y z) (hp : pinjIsEpi p) :
    pinjSES (pinjKerHom p) p := by
  refine ⟨fun i => ⟨(pinjKerList p)[i.val]'i.isLt, rfl⟩, hp, fun b => ?_⟩
  constructor
  · intro hb
    have hmem : b ∈ pinjKerList p := by
      rw [pinjKerList, List.mem_filter]
      exact ⟨List.mem_finRange b, by simp [hb]⟩
    rcases List.getElem_of_mem hmem with ⟨idx, hlt, hget⟩
    exact ⟨⟨idx, hlt⟩, by simp [pinjKerHom, hget]⟩
  · rintro ⟨i, hi⟩
    have hb : (pinjKerList p)[i.val]'i.isLt = b := Option.some.inj hi
    have hmem : b ∈ pinjKerList p := hb ▸ List.getElem_mem i.isLt
    rw [pinjKerList, List.mem_filter] at hmem
    cases hpb : p.fn b with
    | none => rfl
    | some _ => simp [hpb] at hmem

private abbrev pinjExactCat : ExactCat where
  Obj := Nat
  Hom := PInj
  id := pinjId
  comp := pinjComp
  id_comp := fun f => pinj_ext (fun _ => rfl)
  comp_id := fun f => pinj_ext (fun i => by
    dsimp [pinjComp, pinjId]
    cases f.fn i <;> rfl)
  comp_assoc := fun f g h => pinj_ext (fun i => by
    dsimp [pinjComp]
    cases f.fn i with
    | none => rfl
    | some j => cases g.fn j <;> rfl)
  zero := 0
  toZero := pinjToZero
  fromZero := pinjFromZero
  toZero_unique := fun f => pinj_ext (fun i => by
    dsimp [pinjToZero]
    cases h : f.fn i with
    | none => rfl
    | some k => exact Fin.elim0 k)
  fromZero_unique := fun f => pinj_ext (fun i => Fin.elim0 i)
  IsMono := pinjIsMono
  IsEpi := pinjIsEpi
  mono_id := fun _ i => ⟨i, rfl⟩
  epi_id := fun _ j => ⟨j, rfl⟩
  mono_fromZero := fun _ i => Fin.elim0 i
  epi_toZero := fun _ j => Fin.elim0 j
  mono_comp := fun {X Y Z} {f g} hf hg i => by
    rcases hf i with ⟨j, hj⟩
    rcases hg j with ⟨k, hk⟩
    exact ⟨k, by simp [pinjComp, hj, hk]⟩
  epi_comp := fun {X Y Z} {f g} hf hg k => by
    rcases hg k with ⟨j, hj⟩
    rcases hf j with ⟨i, hi⟩
    exact ⟨i, by simp [pinjComp, hi, hj]⟩
  SES := pinjSES
  ses_mono := fun h => h.1
  ses_epi := fun h => h.2.1
  ses_comp_zero := fun {X Y Z} {i p} hses => pinj_ext (fun x => by
    rcases hses.1 x with ⟨y, hy⟩
    have hpy : p.fn y = none := (hses.2.2 y).mpr ⟨x, hy⟩
    simp [pinjComp, pinjToZero, hy, hpy])
  ses_zero_left := fun X =>
    ⟨fun i => Fin.elim0 i, fun j => ⟨j, rfl⟩,
     fun b => ⟨fun h => by simp [pinjId] at h, fun ⟨a, _⟩ => Fin.elim0 a⟩⟩
  ses_zero_right := fun X =>
    ⟨fun i => ⟨i, rfl⟩, fun j => Fin.elim0 j,
     fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩
  iso_ses := fun {X Y} f g hfg hgf => by
    have hmono : ∀ i : Fin X, ∃ j : Fin Y, f.fn i = some j := fun i => by
      have h := congrArg (fun u => u.fn i) hfg
      dsimp [pinjComp, pinjId] at h
      cases hfi : f.fn i with
      | none => simp [hfi] at h
      | some j => exact ⟨j, rfl⟩
    have hepi : pinjIsEpi f := fun j => by
      have h := congrArg (fun u => u.fn j) hgf
      dsimp [pinjComp, pinjId] at h
      cases hgj : g.fn j with
      | none => simp [hgj] at h
      | some i =>
        simp [hgj] at h
        exact ⟨i, h⟩
    refine ⟨fun i => Fin.elim0 i, hepi, fun b => ?_⟩
    rcases hmono b with ⟨j, hj⟩
    exact ⟨fun h => by simp [hj] at h, fun ⟨a, _⟩ => Fin.elim0 a⟩
  biproduct := fun X Y => X + Y
  biprod_ses_left := fun X Y => by
    let i : PInj X (X + Y) :=
      { fn := fun x => some ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right X Y)⟩
        inj := fun a b _ h1 h2 => by
          have hv := congrArg Fin.val (Option.some.inj (h1.trans h2.symm))
          exact Fin.ext hv }
    let p : PInj (X + Y) Y :=
      { fn := fun k =>
          if hk : k.val < X then none
          else some ⟨k.val - X, by omega⟩
        inj := fun a b _ h1 h2 => by
          rcases Nat.lt_or_ge a.val X with ha | ha
          · simp [ha] at h1
          · have hna : ¬ (a.val < X) := Nat.not_lt.mpr ha
            rcases Nat.lt_or_ge b.val X with hb | hb
            · simp [hb] at h2
            · have hnb : ¬ (b.val < X) := Nat.not_lt.mpr hb
              simp [hna] at h1
              simp [hnb] at h2
              have hv := congrArg Fin.val (h1.trans h2.symm)
              dsimp at hv
              exact Fin.ext (by omega) }
    refine ⟨i, p, ?_, ?_, ?_⟩
    · exact fun x => ⟨⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right X Y)⟩, rfl⟩
    · intro y
      refine ⟨⟨X + y.val, by omega⟩, ?_⟩
      have hnot : ¬ (X + y.val < X) := by omega
      simp [p, hnot]
    · intro b
      constructor
      · intro hb
        rcases Nat.lt_or_ge b.val X with hlt | hge
        · exact ⟨⟨b.val, hlt⟩, by simp [i]⟩
        · have hnot : ¬ (b.val < X) := Nat.not_lt.mpr hge
          simp [p, hnot] at hb
      · rintro ⟨a, ha⟩
        have hv : a.val = b.val := congrArg Fin.val (Option.some.inj ha)
        have hlt : b.val < X := hv ▸ a.isLt
        simp [p, hlt]
  biprod_ses_right := fun X Y => by
    let i : PInj Y (X + Y) :=
      { fn := fun y => some ⟨X + y.val, by omega⟩
        inj := fun a b _ h1 h2 => by
          have hv := congrArg Fin.val (Option.some.inj (h1.trans h2.symm))
          dsimp at hv
          exact Fin.ext (by omega) }
    let p : PInj (X + Y) X :=
      { fn := fun k =>
          if hk : k.val < X then some ⟨k.val, hk⟩ else none
        inj := fun a b _ h1 h2 => by
          rcases Nat.lt_or_ge a.val X with ha | ha
          · rcases Nat.lt_or_ge b.val X with hb | hb
            · simp [ha] at h1
              simp [hb] at h2
              have hv := congrArg Fin.val (h1.trans h2.symm)
              dsimp at hv
              exact Fin.ext hv
            · have hnb : ¬ (b.val < X) := Nat.not_lt.mpr hb
              simp [hnb] at h2
          · have hna : ¬ (a.val < X) := Nat.not_lt.mpr ha
            simp [hna] at h1 }
    refine ⟨i, p, ?_, ?_, ?_⟩
    · exact fun y => ⟨⟨X + y.val, by omega⟩, rfl⟩
    · intro x
      refine ⟨⟨x.val, by omega⟩, ?_⟩
      simp [p, x.isLt]
    · intro b
      constructor
      · intro hb
        rcases Nat.lt_or_ge b.val X with hlt | hge
        · simp [p, hlt] at hb
        · refine ⟨⟨b.val - X, by omega⟩, ?_⟩
          have heq : X + (b.val - X) = b.val := by omega
          simp [i, heq]
      · rintro ⟨a, ha⟩
        have hv : X + a.val = b.val := congrArg Fin.val (Option.some.inj ha)
        have hnot : ¬ (b.val < X) := by omega
        simp [p, hnot]
  kerObj := fun p _ => (pinjKerList p).length
  kerHom := fun p _ => pinjKerHom p
  ker_ses := fun p hp => pinj_ker_ses p hp
  ses_ker_iso := fun {X₁ X₂ Y Z} {i₁ i₂ p} h₁ h₂ => by
    let θ : PInj X₁ X₂ :=
      { fn := fun x₁ => match i₁.fn x₁ with
          | none => none
          | some y => pinjFindPreimage i₂ y
        inj := fun a b c h1 h2 => by
          cases ha : i₁.fn a with
          | none => simp [ha] at h1
          | some ya =>
            cases hb : i₁.fn b with
            | none => simp [hb] at h2
            | some yb =>
              simp [ha] at h1
              simp [hb] at h2
              have hya := pinjFindPreimage_some i₂ h1
              have hyb := pinjFindPreimage_some i₂ h2
              have hy : ya = yb := Option.some.inj (hya.symm.trans hyb)
              subst hy
              exact i₁.inj a b ya ha hb }
    let θinv : PInj X₂ X₁ :=
      { fn := fun x₂ => match i₂.fn x₂ with
          | none => none
          | some y => pinjFindPreimage i₁ y
        inj := fun a b c h1 h2 => by
          cases ha : i₂.fn a with
          | none => simp [ha] at h1
          | some ya =>
            cases hb : i₂.fn b with
            | none => simp [hb] at h2
            | some yb =>
              simp [ha] at h1
              simp [hb] at h2
              have hya := pinjFindPreimage_some i₁ h1
              have hyb := pinjFindPreimage_some i₁ h2
              have hy : ya = yb := Option.some.inj (hya.symm.trans hyb)
              subst hy
              exact i₂.inj a b ya ha hb }
    refine ⟨θ, θinv, ?_, ?_, ?_⟩
    · apply pinj_ext; intro x₁
      rcases h₁.1 x₁ with ⟨y, hy⟩
      have hpy : p.fn y = none := (h₁.2.2 y).mpr ⟨x₁, hy⟩
      rcases (h₂.2.2 y).mp hpy with ⟨x₂, hx₂⟩
      have hf1 := pinjFindPreimage_spec i₂ hx₂
      have hf2 := pinjFindPreimage_spec i₁ hy
      simp [pinjComp, pinjId, θ, θinv, hy, hf1, hx₂, hf2]
    · apply pinj_ext; intro x₂
      rcases h₂.1 x₂ with ⟨y, hy⟩
      have hpy : p.fn y = none := (h₂.2.2 y).mpr ⟨x₂, hy⟩
      rcases (h₁.2.2 y).mp hpy with ⟨x₁, hx₁⟩
      have hf1 := pinjFindPreimage_spec i₁ hx₁
      have hf2 := pinjFindPreimage_spec i₂ hy
      simp [pinjComp, pinjId, θ, θinv, hy, hf1, hx₁, hf2]
    · apply pinj_ext; intro x₁
      rcases h₁.1 x₁ with ⟨y, hy⟩
      have hpy : p.fn y = none := (h₁.2.2 y).mpr ⟨x₁, hy⟩
      rcases (h₂.2.2 y).mp hpy with ⟨x₂, hx₂⟩
      have hf1 := pinjFindPreimage_spec i₂ hx₂
      simp [pinjComp, θ, hy, hf1, hx₂]
  epi_comp_ker_ses := fun {P Z X K₁ K₁₂ K₂} {π₁ q₁ i₁ i₁₂ i₂} h₁ h₁₂ h₂ => by
    let a : PInj K₁ K₁₂ :=
      { fn := fun k₁ => match i₁.fn k₁ with
          | none => none
          | some p => pinjFindPreimage i₁₂ p
        inj := fun u v w h1 h2 => by
          cases hu : i₁.fn u with
          | none => simp [hu] at h1
          | some pu =>
            cases hv : i₁.fn v with
            | none => simp [hv] at h2
            | some pv =>
              simp [hu] at h1; simp [hv] at h2
              have hpu := pinjFindPreimage_some i₁₂ h1
              have hpv := pinjFindPreimage_some i₁₂ h2
              have hp : pu = pv := Option.some.inj (hpu.symm.trans hpv)
              subst hp
              exact i₁.inj u v pu hu hv }
    let b : PInj K₁₂ K₂ :=
      { fn := fun k₁₂ => match i₁₂.fn k₁₂ with
          | none => none
          | some p => match π₁.fn p with
            | none => none
            | some z => pinjFindPreimage i₂ z
        inj := fun u v w h1 h2 => by
          cases hu : i₁₂.fn u with
          | none => simp [hu] at h1
          | some pu =>
            cases hpu : π₁.fn pu with
            | none => simp [hu, hpu] at h1
            | some zu =>
              cases hv : i₁₂.fn v with
              | none => simp [hv] at h2
              | some pv =>
                cases hpv : π₁.fn pv with
                | none => simp [hv, hpv] at h2
                | some zv =>
                  simp [hu, hpu] at h1; simp [hv, hpv] at h2
                  have hzu := pinjFindPreimage_some i₂ h1
                  have hzv := pinjFindPreimage_some i₂ h2
                  have hz : zu = zv := Option.some.inj (hzu.symm.trans hzv)
                  subst hz
                  have hp : pu = pv := π₁.inj pu pv zu hpu hpv
                  subst hp
                  exact i₁₂.inj u v pu hu hv }
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro k₁
      rcases h₁.1 k₁ with ⟨p, hp⟩
      have hπp : π₁.fn p = none := (h₁.2.2 p).mpr ⟨k₁, hp⟩
      have hcomp : (pinjComp π₁ q₁).fn p = none := by simp [pinjComp, hπp]
      rcases (h₁₂.2.2 p).mp hcomp with ⟨k₁₂, hk₁₂⟩
      exact ⟨k₁₂, by simp [a, hp, pinjFindPreimage_spec i₁₂ hk₁₂]⟩
    · intro k₂
      rcases h₂.1 k₂ with ⟨z, hz⟩
      have hqz : q₁.fn z = none := (h₂.2.2 z).mpr ⟨k₂, hz⟩
      rcases h₁.2.1 z with ⟨p, hp⟩
      have hcomp : (pinjComp π₁ q₁).fn p = none := by simp [pinjComp, hp, hqz]
      rcases (h₁₂.2.2 p).mp hcomp with ⟨k₁₂, hk₁₂⟩
      exact ⟨k₁₂, by simp [b, hk₁₂, hp, pinjFindPreimage_spec i₂ hz]⟩
    · intro k₁₂
      rcases h₁₂.1 k₁₂ with ⟨p, hp⟩
      have hcomp : (pinjComp π₁ q₁).fn p = none := (h₁₂.2.2 p).mpr ⟨k₁₂, hp⟩
      constructor
      · intro hb
        cases hπp : π₁.fn p with
        | none =>
          rcases (h₁.2.2 p).mp hπp with ⟨k₁, hk₁⟩
          exact ⟨k₁, by simp [a, hk₁, pinjFindPreimage_spec i₁₂ hp]⟩
        | some z =>
          have hqz : q₁.fn z = none := by simpa [pinjComp, hπp] using hcomp
          rcases (h₂.2.2 z).mp hqz with ⟨k₂, hk₂⟩
          simp [b, hp, hπp, pinjFindPreimage_spec i₂ hk₂] at hb
      · rintro ⟨k₁, hk₁⟩
        rcases h₁.1 k₁ with ⟨p', hp'⟩
        simp [a, hp'] at hk₁
        have hp'eq := pinjFindPreimage_some i₁₂ hk₁
        have hpeq : p = p' := Option.some.inj (hp.symm.trans hp'eq)
        subst hpeq
        have hπp : π₁.fn p = none := (h₁.2.2 p).mpr ⟨k₁, hp'⟩
        simp [b, hp, hπp]

/-- Cardinality lemma for `PInj` via list counting. -/
private theorem list_length_eq_of_bij {α β : Type} (l₁ : List α) (l₂ : List β)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ a ∈ l₁, f a ∈ l₂)
    (hg : ∀ b ∈ l₂, g b ∈ l₁)
    (hfg : ∀ a ∈ l₁, g (f a) = a)
    (hgf : ∀ b ∈ l₂, f (g b) = b) :
    l₁.length = l₂.length := by
  have hle : ∀ {γ δ : Type} (u : List γ) (v : List δ),
      u.Nodup → (f' : γ → δ) →
      (∀ x ∈ u, f' x ∈ v) →
      (∀ x ∈ u, ∀ y ∈ u, f' x = f' y → x = y) →
      u.length ≤ v.length := by
    intro γ δ u
    induction u with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro v hnd f' hmem hinj
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨ha_not, hrest_nd⟩
      have hfa : f' a ∈ v := hmem a (List.mem_cons_self ..)
      rcases List.append_of_mem hfa with ⟨v₁, v₂, hv⟩
      subst hv
      have hsub : ∀ x ∈ rest, f' x ∈ v₁ ++ v₂ := by
        intro x hx
        have hx' : f' x ∈ v₁ ++ f' a :: v₂ := hmem x (List.mem_cons_of_mem a hx)
        rw [List.mem_append, List.mem_cons] at hx'
        rw [List.mem_append]
        rcases hx' with h | h | h
        · exact Or.inl h
        · exfalso
          have hax := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) h
          exact ha_not (hax ▸ hx)
        · exact Or.inr h
      have hinj' : ∀ x ∈ rest, ∀ y ∈ rest, f' x = f' y → x = y :=
        fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h
      have hih := ih (v₁ ++ v₂) hrest_nd f' hsub hinj'
      simp only [List.length_cons, List.length_append] at hih ⊢
      omega
  have h12 : l₁.length ≤ l₂.length := hle l₁ l₂ h1 f hf (fun x hx y hy hxy => by
    have := congrArg g hxy
    rw [hfg x hx, hfg y hy] at this
    exact this)
  have h21 : l₂.length ≤ l₁.length := hle l₂ l₁ h2 g hg (fun x hx y hy hxy => by
    have := congrArg f hxy
    rw [hgf x hx, hgf y hy] at this
    exact this)
  exact Nat.le_antisymm h12 h21

private theorem list_filter_add_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases hpa : p a with
    | true =>
      simp only [List.filter, hpa, Bool.not_true, List.length_cons]
      omega
    | false =>
      simp only [List.filter, hpa, Bool.not_false, List.length_cons]
      omega

private theorem pinj_iso_eq {x y : Nat} (iso : ExactIso pinjExactCat x y) : x = y := by
  have hses := pinjExactCat.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd
  have hf_tot : ∀ a : Fin x, ∃ b : Fin y, iso.fwd.fn a = some b := fun a => by
    have h := congrArg (fun u => u.fn a) iso.fwd_bwd
    dsimp [pinjExactCat, pinjComp, pinjId] at h
    cases hfa : iso.fwd.fn a with
    | none => simp [hfa] at h
    | some b => exact ⟨b, rfl⟩
  have hg_tot : ∀ b : Fin y, ∃ a : Fin x, iso.bwd.fn b = some a := fun b => by
    have h := congrArg (fun u => u.fn b) iso.bwd_fwd
    dsimp [pinjExactCat, pinjComp, pinjId] at h
    cases hgb : iso.bwd.fn b with
    | none => simp [hgb] at h
    | some a => exact ⟨a, rfl⟩
  have _ := hses
  have hx : (List.finRange x).length = x := List.length_finRange
  have hy : (List.finRange y).length = y := List.length_finRange
  rw [← hx, ← hy]
  -- Handle x = 0 or y = 0 first
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' =>
      rcases hg_tot ⟨0, Nat.zero_lt_succ y'⟩ with ⟨a, _⟩
      exact Fin.elim0 a
  | succ x' =>
    cases y with
    | zero =>
      rcases hf_tot ⟨0, Nat.zero_lt_succ x'⟩ with ⟨b, _⟩
      exact Fin.elim0 b
    | succ y' =>
      let f : Fin (x' + 1) → Fin (y' + 1) := fun a =>
        (iso.fwd.fn a).getD ⟨0, Nat.zero_lt_succ y'⟩
      let g : Fin (y' + 1) → Fin (x' + 1) := fun b =>
        (iso.bwd.fn b).getD ⟨0, Nat.zero_lt_succ x'⟩
      exact list_length_eq_of_bij (List.finRange (x' + 1)) (List.finRange (y' + 1))
        (list_nodup_finRange _) (list_nodup_finRange _) f g
        (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
        (fun a _ => by
          rcases hf_tot a with ⟨b, hb⟩
          have h := congrArg (fun u => u.fn a) iso.fwd_bwd
          dsimp [pinjExactCat, pinjComp, pinjId] at h
          rw [hb] at h
          simp [f, g, hb, h])
        (fun b _ => by
          rcases hg_tot b with ⟨a, ha⟩
          have h := congrArg (fun u => u.fn b) iso.bwd_fwd
          dsimp [pinjExactCat, pinjComp, pinjId] at h
          rw [ha] at h
          simp [f, g, ha, h])

private theorem pinj_ses_add {x y z : Nat} {i : PInj x y} {p : PInj y z}
    (hses : pinjSES i p) : x + z = y := by
  let lker := (List.finRange y).filter (fun b => (p.fn b).isNone)
  let lcoim := (List.finRange y).filter (fun b => !(p.fn b).isNone)
  have hsum : lker.length + lcoim.length = y := by
    have h := list_filter_add_length (fun b => (p.fn b).isNone) (List.finRange y)
    rwa [List.length_finRange] at h
  have hker_eq : x = lker.length := by
    have hx : (List.finRange x).length = x := List.length_finRange
    rw [← hx]
    cases x with
    | zero =>
      symm
      cases hlk : lker with
      | nil => rfl
      | cons b rest =>
        have hmem : b ∈ lker := by rw [hlk]; exact List.mem_cons_self ..
        rw [List.mem_filter] at hmem
        cases hpb : p.fn b with
        | none =>
          rcases (hses.2.2 b).mp hpb with ⟨a, _⟩
          exact Fin.elim0 a
        | some _ => simp [hpb] at hmem
    | succ x' =>
      cases y with
      | zero =>
        rcases hses.1 ⟨0, Nat.zero_lt_succ x'⟩ with ⟨b, _⟩
        exact Fin.elim0 b
      | succ y' =>
        let f : Fin (x' + 1) → Fin (y' + 1) := fun a =>
          (i.fn a).getD ⟨0, Nat.zero_lt_succ y'⟩
        let g : Fin (y' + 1) → Fin (x' + 1) := fun b =>
          (pinjFindPreimage i b).getD ⟨0, Nat.zero_lt_succ x'⟩
        exact list_length_eq_of_bij (List.finRange (x' + 1)) lker
          (list_nodup_finRange _) (list_nodup_filter (list_nodup_finRange _)) f g
          (fun a _ => by
            rcases hses.1 a with ⟨b, hb⟩
            have hpb : p.fn b = none := (hses.2.2 b).mpr ⟨a, hb⟩
            simp only [f, hb, Option.getD_some, lker, List.mem_filter]
            exact ⟨List.mem_finRange b, by simp [hpb]⟩)
          (fun _ _ => List.mem_finRange _)
          (fun a _ => by
            rcases hses.1 a with ⟨b, hb⟩
            simp [f, g, hb, pinjFindPreimage_spec i hb])
          (fun b hb => by
            rw [List.mem_filter] at hb
            cases hpb : p.fn b with
            | some _ => simp [hpb] at hb
            | none =>
              rcases (hses.2.2 b).mp hpb with ⟨a, ha⟩
              simp [f, g, pinjFindPreimage_spec i ha, ha])
  have hcoim_eq : z = lcoim.length := by
    have hz : (List.finRange z).length = z := List.length_finRange
    rw [← hz]
    cases z with
    | zero =>
      symm
      cases hlc : lcoim with
      | nil => rfl
      | cons b rest =>
        have hmem : b ∈ lcoim := by rw [hlc]; exact List.mem_cons_self ..
        rw [List.mem_filter] at hmem
        cases hpb : p.fn b with
        | none => simp [hpb] at hmem
        | some c => exact Fin.elim0 c
    | succ z' =>
      cases y with
      | zero =>
        rcases hses.2.1 ⟨0, Nat.zero_lt_succ z'⟩ with ⟨b, _⟩
        exact Fin.elim0 b
      | succ y' =>
        let f : Fin (z' + 1) → Fin (y' + 1) := fun c =>
          (pinjFindPreimage p c).getD ⟨0, Nat.zero_lt_succ y'⟩
        let g : Fin (y' + 1) → Fin (z' + 1) := fun b =>
          (p.fn b).getD ⟨0, Nat.zero_lt_succ z'⟩
        exact list_length_eq_of_bij (List.finRange (z' + 1)) lcoim
          (list_nodup_finRange _) (list_nodup_filter (list_nodup_finRange _)) f g
          (fun c _ => by
            rcases hses.2.1 c with ⟨b, hb⟩
            simp only [f, pinjFindPreimage_spec p hb, Option.getD_some, lcoim, List.mem_filter]
            exact ⟨List.mem_finRange b, by simp [hb]⟩)
          (fun _ _ => List.mem_finRange _)
          (fun c _ => by
            rcases hses.2.1 c with ⟨b, hb⟩
            simp [f, g, pinjFindPreimage_spec p hb, hb])
          (fun b hb => by
            rw [List.mem_filter] at hb
            cases hpb : p.fn b with
            | none => simp [hpb] at hb
            | some c =>
              simp [f, g, hpb, pinjFindPreimage_spec p hpb])
  omega

/-- Product of two exact categories. -/
private abbrev prodExactCat (E₁ E₂ : ExactCat) : ExactCat where
  Obj := E₁.Obj × E₂.Obj
  Hom := fun X Y => E₁.Hom X.1 Y.1 × E₂.Hom X.2 Y.2
  id := fun X => (E₁.id X.1, E₂.id X.2)
  comp := fun f g => (E₁.comp f.1 g.1, E₂.comp f.2 g.2)
  id_comp := fun f => Prod.ext (E₁.id_comp f.1) (E₂.id_comp f.2)
  comp_id := fun f => Prod.ext (E₁.comp_id f.1) (E₂.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (E₁.comp_assoc f.1 g.1 h.1) (E₂.comp_assoc f.2 g.2 h.2)
  zero := (E₁.zero, E₂.zero)
  toZero := fun X => (E₁.toZero X.1, E₂.toZero X.2)
  fromZero := fun X => (E₁.fromZero X.1, E₂.fromZero X.2)
  toZero_unique := fun f => Prod.ext (E₁.toZero_unique f.1) (E₂.toZero_unique f.2)
  fromZero_unique := fun f => Prod.ext (E₁.fromZero_unique f.1) (E₂.fromZero_unique f.2)
  IsMono := fun f => E₁.IsMono f.1 ∧ E₂.IsMono f.2
  IsEpi := fun f => E₁.IsEpi f.1 ∧ E₂.IsEpi f.2
  mono_id := fun X => ⟨E₁.mono_id X.1, E₂.mono_id X.2⟩
  epi_id := fun X => ⟨E₁.epi_id X.1, E₂.epi_id X.2⟩
  mono_fromZero := fun X => ⟨E₁.mono_fromZero X.1, E₂.mono_fromZero X.2⟩
  epi_toZero := fun X => ⟨E₁.epi_toZero X.1, E₂.epi_toZero X.2⟩
  mono_comp := fun hf hg => ⟨E₁.mono_comp hf.1 hg.1, E₂.mono_comp hf.2 hg.2⟩
  epi_comp := fun hf hg => ⟨E₁.epi_comp hf.1 hg.1, E₂.epi_comp hf.2 hg.2⟩
  SES := fun i p => E₁.SES i.1 p.1 ∧ E₂.SES i.2 p.2
  ses_mono := fun h => ⟨E₁.ses_mono h.1, E₂.ses_mono h.2⟩
  ses_epi := fun h => ⟨E₁.ses_epi h.1, E₂.ses_epi h.2⟩
  ses_comp_zero := fun h => Prod.ext (E₁.ses_comp_zero h.1) (E₂.ses_comp_zero h.2)
  ses_zero_left := fun X => ⟨E₁.ses_zero_left X.1, E₂.ses_zero_left X.2⟩
  ses_zero_right := fun X => ⟨E₁.ses_zero_right X.1, E₂.ses_zero_right X.2⟩
  iso_ses := fun f g h1 h2 =>
    ⟨E₁.iso_ses f.1 g.1 (congrArg Prod.fst h1) (congrArg Prod.fst h2),
     E₂.iso_ses f.2 g.2 (congrArg Prod.snd h1) (congrArg Prod.snd h2)⟩
  biproduct := fun X Y => (E₁.biproduct X.1 Y.1, E₂.biproduct X.2 Y.2)
  biprod_ses_left := fun X Y => by
    rcases E₁.biprod_ses_left X.1 Y.1 with ⟨i₁, p₁, h₁⟩
    rcases E₂.biprod_ses_left X.2 Y.2 with ⟨i₂, p₂, h₂⟩
    exact ⟨(i₁, i₂), (p₁, p₂), h₁, h₂⟩
  biprod_ses_right := fun X Y => by
    rcases E₁.biprod_ses_right X.1 Y.1 with ⟨i₁, p₁, h₁⟩
    rcases E₂.biprod_ses_right X.2 Y.2 with ⟨i₂, p₂, h₂⟩
    exact ⟨(i₁, i₂), (p₁, p₂), h₁, h₂⟩
  kerObj := fun p hp => (E₁.kerObj p.1 hp.1, E₂.kerObj p.2 hp.2)
  kerHom := fun p hp => (E₁.kerHom p.1 hp.1, E₂.kerHom p.2 hp.2)
  ker_ses := fun p hp => ⟨E₁.ker_ses p.1 hp.1, E₂.ker_ses p.2 hp.2⟩
  ses_ker_iso := fun h₁ h₂ => by
    rcases E₁.ses_ker_iso h₁.1 h₂.1 with ⟨θ₁, θ₁inv, a1, b1, c1⟩
    rcases E₂.ses_ker_iso h₁.2 h₂.2 with ⟨θ₂, θ₂inv, a2, b2, c2⟩
    exact ⟨(θ₁, θ₂), (θ₁inv, θ₂inv), Prod.ext a1 a2, Prod.ext b1 b2, Prod.ext c1 c2⟩
  epi_comp_ker_ses := fun h₁ h₁₂ h₂ => by
    rcases E₁.epi_comp_ker_ses h₁.1 h₁₂.1 h₂.1 with ⟨a₁, b₁, hab₁⟩
    rcases E₂.epi_comp_ker_ses h₁.2 h₁₂.2 h₂.2 with ⟨a₂, b₂, hab₂⟩
    exact ⟨(a₁, a₂), (b₁, b₂), hab₁, hab₂⟩

private def asInt (x : intGroup.Carrier) : Int := x

private def natPow (G : GroupObj) (g : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul g (natPow G g n)

private def groupPow (G : GroupObj) (g : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => natPow G g n
  | Int.negSucc n => natPow G (G.inv g) (n + 1)

private theorem groupPow_zero (G : GroupObj) (g : G.Carrier) :
    groupPow G g 0 = G.one := rfl

private theorem groupPow_ofNat_zero (G : GroupObj) (g : G.Carrier) :
    groupPow G g (Int.ofNat 0) = G.one := rfl

private theorem groupPow_negSucc_zero (G : GroupObj) (g : G.Carrier) :
    groupPow G g (Int.negSucc 0) = G.inv g := G.mul_one (G.inv g)

private theorem groupPow_add_one (G : GroupObj) (g : G.Carrier) (k : Int) :
    groupPow G g (k + 1) = G.mul g (groupPow G g k) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change G.one = G.mul g (G.mul (G.inv g) G.one)
      rw [G.mul_one, G.mul_right_inv]
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      change natPow G (G.inv g) (m + 1) = G.mul g (G.mul (G.inv g) (natPow G (G.inv g) (m + 1)))
      rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

private theorem groupPow_sub_one (G : GroupObj) (g : G.Carrier) (k : Int) :
    groupPow G g (k - 1) = G.mul (G.inv g) (groupPow G g k) := by
  have h := groupPow_add_one G g (k - 1)
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at h
  have h2 := congrArg (G.mul (G.inv g)) h
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h2
  exact h2.symm

private theorem groupPow_add (G : GroupObj) (g : G.Carrier) (a b : Int) :
    groupPow G g (a + b) = G.mul (groupPow G g a) (groupPow G g b) := by
  cases a with
  | ofNat n =>
    induction n with
    | zero =>
      change groupPow G g (0 + b) = G.mul G.one (groupPow G g b)
      rw [Int.zero_add, G.one_mul]
    | succ m ih =>
      have h1 : Int.ofNat (m + 1) + b = (Int.ofNat m + b) + 1 := by change (Int.ofNat m + 1) + b = (Int.ofNat m + b) + 1; omega
      rw [h1, groupPow_add_one, ih]
      change G.mul g (G.mul (groupPow G g (Int.ofNat m)) (groupPow G g b)) =
        G.mul (G.mul g (groupPow G g (Int.ofNat m))) (groupPow G g b)
      rw [G.mul_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Int.negSucc 0 + b = b - 1 := by omega
      rw [h1, groupPow_sub_one, groupPow_negSucc_zero]
    | succ m ih =>
      have h1 : Int.negSucc (m + 1) + b = (Int.negSucc m + b) - 1 := by omega
      rw [h1, groupPow_sub_one, ih]
      change G.mul (G.inv g) (G.mul (groupPow G g (Int.negSucc m)) (groupPow G g b)) =
        G.mul (G.mul (G.inv g) (groupPow G g (Int.negSucc m))) (groupPow G g b)
      rw [G.mul_assoc]

private def pinjK0Iso : GroupIso (K0 pinjExactCat) intGroup :=
  let evalObj : pinjExactCat.Obj → intGroup.Carrier := fun n => Int.ofNat n
  let toInt : GroupHom (K0 pinjExactCat) intGroup :=
    { toFun := fun x =>
        Quot.liftOn (β := intGroup.Carrier) x
          (evalWord intGroup evalObj) (fun w₁ w₂ h => by
            cases h with
            | cancel_pos_neg u v n => exact evalWord_cancel_pos_neg intGroup evalObj u v n
            | cancel_neg_pos u v n => exact evalWord_cancel_neg_pos intGroup evalObj u v n
            | zero_rel u v =>
              rw [evalWord_append, evalWord_append, evalWord_append]
              change (asInt (evalWord intGroup evalObj u) + ((0 : Int) + 0)) +
                  asInt (evalWord intGroup evalObj v) =
                asInt (evalWord intGroup evalObj u) + asInt (evalWord intGroup evalObj v)
              omega
            | @iso_rel u v X Y iso =>
              have heq : X = Y := pinj_iso_eq iso
              rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
              subst heq
              rfl
            | @ses_rel u v X Y Z i p hses =>
              have hadd : X + Z = Y := pinj_ses_add hses
              rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
              change (asInt (evalWord intGroup evalObj u) +
                  (Int.ofNat X + (Int.ofNat Z + 0))) +
                  asInt (evalWord intGroup evalObj v) =
                (asInt (evalWord intGroup evalObj u) + (Int.ofNat Y + 0)) +
                  asInt (evalWord intGroup evalObj v)
              have haddZ : Int.ofNat X + Int.ofNat Z = Int.ofNat Y := by
                rw [← hadd]; rfl
              rw [Int.add_zero, Int.add_zero, haddZ])
      map_one := rfl
      map_mul := fun a b => by
        induction a using Quot.ind with | _ u =>
        induction b using Quot.ind with | _ v =>
        exact evalWord_append intGroup evalObj u v }
  let fromInt : GroupHom intGroup (K0 pinjExactCat) :=
    { toFun := fun k => groupPow (K0 pinjExactCat) (K0.ofObj (E := pinjExactCat) 1) k
      map_one := rfl
      map_mul := fun a b => groupPow_add (K0 pinjExactCat) (K0.ofObj (E := pinjExactCat) 1) a b }
  have hofNat : ∀ n : Nat,
      groupPow (K0 pinjExactCat) (K0.ofObj (E := pinjExactCat) 1) (Int.ofNat n) =
        K0.ofObj (E := pinjExactCat) n := by
    intro n
    induction n with
    | zero => exact (k0_ofObj_zero pinjExactCat).symm
    | succ m ih =>
      have h1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [h1, groupPow_add_one, ih]
      rcases pinjExactCat.biprod_ses_left 1 m with ⟨i, p, hses⟩
      have h := k0_ofObj_ses hses
      have h1m : (1 : Nat) + m = m + 1 := Nat.add_comm 1 m
      change (K0 pinjExactCat).mul (K0.ofObj 1) (K0.ofObj m) = K0.ofObj (1 + m) at h
      rw [h1m] at h
      exact h
  { toHom := toInt
    invHom := fromInt
    left_inv := by
      apply k0_hom_ext (groupHomComp fromInt toInt) (groupHomId (K0 pinjExactCat))
      intro n
      dsimp [groupHomComp, groupHomId, fromInt]
      have ht : toInt.toFun (K0.ofObj (E := pinjExactCat) n) = Int.ofNat n :=
        Int.add_zero (Int.ofNat n)
      rw [ht, hofNat n]
    right_inv := fun k => by
      have h1 : asInt (toInt.toFun (K0.ofObj (E := pinjExactCat) 1)) = 1 := rfl
      dsimp [fromInt]
      cases k with
      | ofNat n =>
        rw [hofNat n]
        exact Int.add_zero (Int.ofNat n)
      | negSucc n =>
        induction n with
        | zero =>
          rw [groupPow_negSucc_zero, group_hom_map_inv]
          change -(asInt (toInt.toFun (K0.ofObj (E := pinjExactCat) 1))) = -1
          rw [h1]
        | succ m ih =>
          have hstep : Int.negSucc (m + 1) = Int.negSucc m - 1 := by omega
          rw [hstep, groupPow_sub_one, toInt.map_mul, group_hom_map_inv]
          change -(asInt (toInt.toFun (K0.ofObj (E := pinjExactCat) 1))) +
              asInt (toInt.toFun (groupPow (K0 pinjExactCat) (K0.ofObj 1) (Int.negSucc m))) =
            Int.negSucc m - 1
          have ih' : asInt (toInt.toFun (groupPow (K0 pinjExactCat) (K0.ofObj 1) (Int.negSucc m))) =
              Int.negSucc m := ih
          rw [h1, ih']
          omega }

private theorem pinjK0Iso_ofObj (n : Nat) :
    asInt (pinjK0Iso.toHom.toFun (K0.ofObj (E := pinjExactCat) n)) = Int.ofNat n :=
  Int.add_zero (Int.ofNat n)

private theorem pinj_ses_id_zero : pinjSES (pinjId 0) (pinjId 0) :=
  ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun b => Fin.elim0 b⟩

private theorem concrete_realization :
    ∃ (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B),
      Nonempty (GroupIso (K0 (serreExactCat A B)) intGroup) ∧
      Nonempty (GroupIso (K0 A) (prodGroup intGroup intGroup)) ∧
      Nonempty (GroupIso (K0 L.quotCat) intGroup) := by
  let A : ExactCat := prodExactCat pinjExactCat pinjExactCat
  let B : SerreSubcat A :=
    { mem := fun X => X.2 = 0
      mem_zero := rfl
      mem_iso := fun {X Y} iso hX => by
        have h : X.2 = Y.2 := pinj_iso_eq ⟨iso.fwd.2, iso.bwd.2,
          congrArg Prod.snd iso.fwd_bwd, congrArg Prod.snd iso.bwd_fwd⟩
        exact h.symm.trans hX
      mem_ses := fun {X Y Z} {i p} hses => by
        have h : X.2 + Z.2 = Y.2 := pinj_ses_add hses.2
        exact ⟨fun hy =>
          ⟨Nat.eq_zero_of_add_eq_zero_right (h.trans hy),
           Nat.eq_zero_of_add_eq_zero_left (h.trans hy)⟩,
          fun ⟨hx, hz⟩ => by rw [← h, hx, hz]⟩ }
  let sFun : ExactFunctor A pinjExactCat :=
    { obj := fun X => X.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := exactIsoRefl pinjExactCat 0
      map_mono := fun h => h.2
      map_epi := fun h => h.2
      map_ses := fun h => h.2 }
  let L : SerreLocalization A B :=
    { quotCat := pinjExactCat
      s := sFun
      s_zero := rfl
      s_zero_iff := fun X =>
        ⟨fun ⟨iso⟩ => pinj_iso_eq iso,
         fun hX => ⟨by dsimp [sFun]; rw [hX]; exact exactIsoRefl pinjExactCat 0⟩⟩
      liftObj := fun n => (0, n)
      liftObj_iso := fun n => ⟨exactIsoRefl pinjExactCat n⟩
      lift_ses := fun {Y₁ Y₂ Y₃} {i p} hses =>
        ⟨(0, Y₁), (0, Y₂), (0, Y₃),
         (pinjFromZero 0, i), (pinjId 0, p),
         ⟨pinjExactCat.ses_zero_left 0, hses⟩,
         ⟨exactIsoRefl pinjExactCat Y₁⟩,
         ⟨exactIsoRefl pinjExactCat Y₂⟩,
         ⟨exactIsoRefl pinjExactCat Y₃⟩⟩
      iso_roof := fun {X₁ X₂} ⟨iso⟩ => by
        have h1 : A.SES (X := (0, X₁.2)) (Y := (X₁.1, X₁.2)) (Z := (X₁.1, 0))
            (pinjFromZero X₁.1, pinjId X₁.2) (pinjId X₁.1, pinjToZero X₁.2) :=
          ⟨pinjExactCat.ses_zero_left X₁.1, pinjExactCat.ses_zero_right X₁.2⟩
        have h2 : A.SES (X := (0, X₂.2)) (Y := (X₂.1, X₂.2)) (Z := (X₂.1, 0))
            (pinjFromZero X₂.1, pinjId X₂.2) (pinjId X₂.1, pinjToZero X₂.2) :=
          ⟨pinjExactCat.ses_zero_left X₂.1, pinjExactCat.ses_zero_right X₂.2⟩
        have hiso2 : A.SES (X := (0, 0)) (Y := (0, X₁.2)) (Z := (0, X₂.2))
            (pinjFromZero 0, pinjFromZero X₁.2) (pinjId 0, iso.fwd) :=
          ⟨pinjExactCat.ses_zero_left 0,
           pinjExactCat.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd⟩
        exact ⟨(0, X₁.2), (0, X₁.2), (0, X₂.2), (0, 0), (X₁.1, 0), (0, 0), (X₂.1, 0),
          (pinjFromZero 0, pinjFromZero X₁.2), (pinjId 0, pinjId X₁.2),
          (pinjFromZero X₁.1, pinjId X₁.2), (pinjId X₁.1, pinjToZero X₁.2),
          (pinjFromZero 0, pinjFromZero X₁.2), (pinjId 0, iso.fwd),
          (pinjFromZero X₂.1, pinjId X₂.2), (pinjId X₂.1, pinjToZero X₂.2),
          rfl, rfl, rfl, rfl,
          A.ses_zero_left (0, X₁.2), h1, hiso2, h2⟩ }
  -- Iso K_0(B) ≅ K_0(pinjExactCat) ≅ ℤ
  let bToPinj : ExactFunctor (serreExactCat A B) pinjExactCat :=
    { obj := fun X => X.val.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := exactIsoRefl pinjExactCat 0
      map_mono := fun h => h.1
      map_epi := fun h => h.1
      map_ses := fun h => h.1 }
  let pinjToB : ExactFunctor pinjExactCat (serreExactCat A B) :=
    { obj := fun n => ⟨(n, 0), rfl⟩
      map := fun f => (f, pinjId 0)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := exactIsoRefl (serreExactCat A B) ⟨(0, 0), rfl⟩
      map_mono := fun h => ⟨h, pinjExactCat.mono_id 0⟩
      map_epi := fun h => ⟨h, pinjExactCat.epi_id 0⟩
      map_ses := fun h => ⟨h, pinj_ses_id_zero⟩ }
  let isoB : GroupIso (K0 (serreExactCat A B)) (K0 pinjExactCat) :=
    { toHom := K0.map bToPinj
      invHom := K0.map pinjToB
      left_inv := by
        apply k0_hom_ext (groupHomComp (K0.map pinjToB) (K0.map bToPinj))
          (groupHomId (K0 (serreExactCat A B)))
        intro ⟨⟨a, b⟩, hb⟩
        have hb0 : b = 0 := hb
        subst hb0
        rfl
      right_inv := by
        apply k0_hom_ext (groupHomComp (K0.map bToPinj) (K0.map pinjToB))
          (groupHomId (K0 pinjExactCat))
        intro n
        rfl }
  -- Iso K_0(A) ≅ ℤ × ℤ
  let fstFun : ExactFunctor A pinjExactCat :=
    { obj := fun X => X.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := exactIsoRefl pinjExactCat 0
      map_mono := fun h => h.1
      map_epi := fun h => h.1
      map_ses := fun h => h.1 }
  let toProd : GroupHom (K0 A) (prodGroup intGroup intGroup) :=
    { toFun := fun x =>
        (pinjK0Iso.toHom.toFun ((K0.map fstFun).toFun x),
         pinjK0Iso.toHom.toFun ((K0.map sFun).toFun x))
      map_one := by
        rw [(K0.map fstFun).map_one, (K0.map sFun).map_one, pinjK0Iso.toHom.map_one]
        rfl
      map_mul := fun x y => by
        rw [(K0.map fstFun).map_mul, (K0.map sFun).map_mul,
            pinjK0Iso.toHom.map_mul, pinjK0Iso.toHom.map_mul]
        rfl }
  let fromProd : GroupHom (prodGroup intGroup intGroup) (K0 A) :=
    { toFun := fun xy =>
        (K0 A).mul
          (groupPow (K0 A) (K0.ofObj (E := A) (1, 0)) xy.1)
          (groupPow (K0 A) (K0.ofObj (E := A) (0, 1)) xy.2)
      map_one := by
        dsimp [prodGroup, intGroup]
        rw [groupPow_zero, groupPow_zero]
        exact (K0 A).one_mul (K0 A).one
      map_mul := fun x y => by
        dsimp [prodGroup, intGroup] at x y ⊢
        rcases x with ⟨x₁, x₂⟩
        rcases y with ⟨y₁, y₂⟩
        dsimp
        rw [groupPow_add, groupPow_add]
        rw [(K0 A).mul_assoc, ← (K0 A).mul_assoc (groupPow (K0 A) _ y₁),
            k0_comm A (groupPow (K0 A) _ y₁), (K0 A).mul_assoc, ← (K0 A).mul_assoc] }
  have hpow1 : ∀ n : Nat,
      groupPow (K0 A) (K0.ofObj (E := A) (1, 0)) (n : Int) = K0.ofObj (E := A) (n, 0) := by
    intro n
    induction n with
    | zero =>
      exact (k0_ofObj_zero A).symm
    | succ m ih =>
      have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [h1, groupPow_add_one, ih]
      rcases A.biprod_ses_left (1, 0) (m, 0) with ⟨i, p, hses⟩
      have h := k0_ofObj_ses hses
      have h1m : (1 : Nat) + m = m + 1 := Nat.add_comm 1 m
      change (K0 A).mul (K0.ofObj (E := A) (1, 0)) (K0.ofObj (E := A) (m, 0)) =
        K0.ofObj (E := A) (1 + m, 0 + 0) at h
      rw [h1m] at h
      exact h
  have hpow2 : ∀ n : Nat,
      groupPow (K0 A) (K0.ofObj (E := A) (0, 1)) (n : Int) = K0.ofObj (E := A) (0, n) := by
    intro n
    induction n with
    | zero =>
      exact (k0_ofObj_zero A).symm
    | succ m ih =>
      have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [h1, groupPow_add_one, ih]
      rcases A.biprod_ses_left (0, 1) (0, m) with ⟨i, p, hses⟩
      have h := k0_ofObj_ses hses
      have h1m : (1 : Nat) + m = m + 1 := Nat.add_comm 1 m
      change (K0 A).mul (K0.ofObj (E := A) (0, 1)) (K0.ofObj (E := A) (0, m)) =
        K0.ofObj (E := A) (0 + 0, 1 + m) at h
      rw [h1m] at h
      exact h
  have hprod_hom_pow : ∀ (F : GroupHom (K0 A) intGroup) (g : (K0 A).Carrier) (k : Int),
      asInt (F.toFun (groupPow (K0 A) g k)) = k * asInt (F.toFun g) := by
    intro F g k
    cases k with
    | ofNat n =>
      induction n with
      | zero =>
        rw [groupPow_ofNat_zero, F.map_one]
        change (0 : Int) = (0 : Int) * asInt (F.toFun g)
        rw [Int.zero_mul]
      | succ m ih =>
        have h1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
        rw [h1, groupPow_add_one, F.map_mul]
        change asInt (F.toFun g) + asInt (F.toFun (groupPow (K0 A) g (Int.ofNat m))) =
          (Int.ofNat m + 1) * asInt (F.toFun g)
        rw [ih, Int.add_mul, Int.one_mul, Int.add_comm]
    | negSucc n =>
      induction n with
      | zero =>
        rw [groupPow_negSucc_zero, group_hom_map_inv]
        change -(asInt (F.toFun g)) = (-1 : Int) * asInt (F.toFun g)
        omega
      | succ m ih =>
        have h1 : Int.negSucc (m + 1) = Int.negSucc m - 1 := by omega
        rw [h1, groupPow_sub_one, F.map_mul, group_hom_map_inv]
        change -(asInt (F.toFun g)) + asInt (F.toFun (groupPow (K0 A) g (Int.negSucc m))) =
          (Int.negSucc m - 1) * asInt (F.toFun g)
        rw [ih, Int.sub_mul, Int.one_mul]
        omega
  let isoA : GroupIso (K0 A) (prodGroup intGroup intGroup) :=
    { toHom := toProd
      invHom := fromProd
      left_inv := by
        apply k0_hom_ext (groupHomComp fromProd toProd) (groupHomId (K0 A))
        intro ⟨a, b⟩
        dsimp [groupHomComp, groupHomId, toProd, fromProd]
        have ha : pinjK0Iso.toHom.toFun ((K0.map fstFun).toFun (K0.ofObj (E := A) (a, b))) =
            (a : Int) := pinjK0Iso_ofObj a
        have hb : pinjK0Iso.toHom.toFun ((K0.map sFun).toFun (K0.ofObj (E := A) (a, b))) =
            (b : Int) := pinjK0Iso_ofObj b
        rw [ha, hb, hpow1 a, hpow2 b]
        have hses : A.SES (X := (a, 0)) (Y := (a, b)) (Z := (0, b))
            (pinjId a, pinjFromZero b) (pinjToZero a, pinjId b) :=
          ⟨pinjExactCat.ses_zero_right a, pinjExactCat.ses_zero_left b⟩
        exact k0_ofObj_ses hses
      right_inv := fun xy => by
        dsimp [prodGroup, intGroup] at xy ⊢
        rcases xy with ⟨x, y⟩
        dsimp [toProd, fromProd]
        rw [(K0.map fstFun).map_mul, (K0.map sFun).map_mul,
            pinjK0Iso.toHom.map_mul, pinjK0Iso.toHom.map_mul]
        let f1 := groupHomComp pinjK0Iso.toHom (K0.map fstFun)
        let f2 := groupHomComp pinjK0Iso.toHom (K0.map sFun)
        have hf1_a : asInt (f1.toFun (K0.ofObj (E := A) (1, 0))) = 1 := pinjK0Iso_ofObj 1
        have hf1_b : asInt (f1.toFun (K0.ofObj (E := A) (0, 1))) = 0 := pinjK0Iso_ofObj 0
        have hf2_a : asInt (f2.toFun (K0.ofObj (E := A) (1, 0))) = 0 := pinjK0Iso_ofObj 0
        have hf2_b : asInt (f2.toFun (K0.ofObj (E := A) (0, 1))) = 1 := pinjK0Iso_ofObj 1
        have h1 := hprod_hom_pow f1 (K0.ofObj (E := A) (1, 0)) x
        have h2 := hprod_hom_pow f1 (K0.ofObj (E := A) (0, 1)) y
        have h3 := hprod_hom_pow f2 (K0.ofObj (E := A) (1, 0)) x
        have h4 := hprod_hom_pow f2 (K0.ofObj (E := A) (0, 1)) y
        rw [hf1_a] at h1; rw [hf1_b] at h2; rw [hf2_a] at h3; rw [hf2_b] at h4
        apply Prod.ext
        · change asInt (f1.toFun (groupPow (K0 A) (K0.ofObj (E := A) (1, 0)) x)) +
              asInt (f1.toFun (groupPow (K0 A) (K0.ofObj (E := A) (0, 1)) y)) = x
          rw [h1, h2]; omega
        · change asInt (f2.toFun (groupPow (K0 A) (K0.ofObj (E := A) (1, 0)) x)) +
              asInt (f2.toFun (groupPow (K0 A) (K0.ofObj (E := A) (0, 1)) y)) = y
          rw [h3, h4]; omega }
  exact ⟨A, B, L, ⟨groupIsoTrans isoB pinjK0Iso⟩, ⟨isoA⟩, ⟨pinjK0Iso⟩⟩

/-! ### Section 6: Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_268684.main :=
  ⟨fun E => ⟨pi0Q_connected E, k0_comm E, k0Pi1Iso E, phiHom_ofObj E⟩,
   fun _ _ F hzero Φ₁ Φ₂ h₁ h₂ => k0Pi1Iso_natural F hzero Φ₁ Φ₂ h₁ h₂,
   fun A B L =>
     ⟨pi1_serre_comp_trivial A B L,
      k0_serre_exact A B L,
      k0_serre_surjective A B L,
      fun F E Q i p eF eE eQ hpi0 hi hp hfib =>
        k0_les_from_fibration A B L F E Q i p eF eE eQ hpi0 hi hp hfib⟩,
   strict_strength_counterexample,
   concrete_realization⟩

end OMA.S_mo_268684

theorem OMA.solution : type_of% @OMA.S_mo_268684.main :=
  OMA.S_mo_268684.main_proof
