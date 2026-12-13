import OMAStatements.S_mo_391421

/-!
# Proof of MathOverflow 391421: Principal bundle over associated bundle

We prove `OMA.S_mo_391421.main` completely constructively (zero `Classical.choice`, axioms
`[propext, Quot.sound]`):
1. Basic Lie group and Lie algebra identities (`inv_inv`, `algNeg_add`, `algAdd_four`,
   `algAdd_cancel_right`).
2. Right $H$-action laws and $\pi$-invariance on $P \times_G Q$.
3. Construction of the explicit $G$-basic $\mathfrak{h}$-valued 1-form on $T(P \times Q)$:
   $$\eta(p, q, v_p, v_q) := \omega_Q(q, v_q) + \omega_Q(q, (\omega_P(p, v_p))_Q(q)),$$
   proofs of $G$-invariance (`rawForm_diag`) and $G$-horizontality (`rawForm_orbit`), and descent
   via `Quot.lift` to a principal $H$-connection `inducedConnection` on $P \times_G Q \to P \times_G S$.
4. Uniqueness of the induced principal $H$-connection from agreement with $\omega_Q$ on
   $P$-horizontal vectors via horizontal decomposition along $G$-orbits.
-/

namespace OMA.P_mo_391421

open OMA.S_mo_391421

universe u

/-! ## Section 1: Lie Group and Lie Algebra Helpers -/

private theorem inv_inv (G : LieGroupData.{u}) (g : G.Carrier) :
    G.inv (G.inv g) = g := by
  calc G.inv (G.inv g)
    _ = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.mul_left_inv]
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one g := by rw [G.mul_left_inv]
    _ = g := G.one_mul g

private theorem algAdd_left_neg (G : LieGroupData.{u}) (a : G.Alg) :
    G.algAdd (G.algNeg a) a = G.algZero := by
  rw [G.algAdd_comm, G.algAdd_right_neg]

private theorem algNeg_add (G : LieGroupData.{u}) (a b : G.Alg) :
    G.algNeg (G.algAdd a b) = G.algAdd (G.algNeg a) (G.algNeg b) := by
  have hcancel : G.algAdd (G.algAdd a b) (G.algAdd (G.algNeg a) (G.algNeg b)) = G.algZero := by
    calc G.algAdd (G.algAdd a b) (G.algAdd (G.algNeg a) (G.algNeg b))
      _ = G.algAdd a (G.algAdd b (G.algAdd (G.algNeg a) (G.algNeg b))) := G.algAdd_assoc _ _ _
      _ = G.algAdd a (G.algAdd (G.algAdd b (G.algNeg b)) (G.algNeg a)) := by
            rw [G.algAdd_comm (G.algNeg a) (G.algNeg b), ← G.algAdd_assoc b (G.algNeg b) (G.algNeg a)]
      _ = G.algAdd a (G.algAdd G.algZero (G.algNeg a)) := by rw [G.algAdd_right_neg]
      _ = G.algAdd a (G.algNeg a) := by rw [G.algZero_add]
      _ = G.algZero := G.algAdd_right_neg a
  calc G.algNeg (G.algAdd a b)
    _ = G.algAdd (G.algNeg (G.algAdd a b)) G.algZero := (G.algAdd_zero _).symm
    _ = G.algAdd (G.algNeg (G.algAdd a b))
          (G.algAdd (G.algAdd a b) (G.algAdd (G.algNeg a) (G.algNeg b))) := by rw [hcancel]
    _ = G.algAdd (G.algAdd (G.algNeg (G.algAdd a b)) (G.algAdd a b))
          (G.algAdd (G.algNeg a) (G.algNeg b)) := (G.algAdd_assoc _ _ _).symm
    _ = G.algAdd G.algZero (G.algAdd (G.algNeg a) (G.algNeg b)) := by rw [algAdd_left_neg]
    _ = G.algAdd (G.algNeg a) (G.algNeg b) := G.algZero_add _

private theorem algAdd_four (G : LieGroupData.{u}) (a b c d : G.Alg) :
    G.algAdd (G.algAdd a b) (G.algAdd c d) = G.algAdd (G.algAdd a c) (G.algAdd b d) := by
  calc G.algAdd (G.algAdd a b) (G.algAdd c d)
    _ = G.algAdd a (G.algAdd b (G.algAdd c d)) := G.algAdd_assoc _ _ _
    _ = G.algAdd a (G.algAdd (G.algAdd b c) d) := by rw [G.algAdd_assoc]
    _ = G.algAdd a (G.algAdd (G.algAdd c b) d) := by rw [G.algAdd_comm b c]
    _ = G.algAdd a (G.algAdd c (G.algAdd b d)) := by rw [G.algAdd_assoc]
    _ = G.algAdd (G.algAdd a c) (G.algAdd b d) := (G.algAdd_assoc _ _ _).symm

private theorem algAdd_cancel_right (G : LieGroupData.{u}) (a b c : G.Alg) :
    G.algAdd (G.algAdd a c) (G.algAdd b (G.algNeg c)) = G.algAdd a b := by
  rw [algAdd_four, G.algAdd_right_neg, G.algAdd_zero]

/-! ## Section 2: Right $H$-Action and Projection on $P \times_G Q$ -/

private theorem assocActH_one {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H)
    (x : AssocTotal P EQ) :
    assocActH P EQ x H.one = x := by
  induction x using Quot.ind with
  | _ pq =>
  change Quot.mk (AssocTotalRel P EQ) (pq.1, EQ.Q.act pq.2 H.one) = Quot.mk (AssocTotalRel P EQ) pq
  rw [EQ.Q.act_one]

private theorem assocActH_mul {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H)
    (x : AssocTotal P EQ) (h₁ h₂ : H.Carrier) :
    assocActH P EQ (assocActH P EQ x h₁) h₂ = assocActH P EQ x (H.mul h₁ h₂) := by
  induction x using Quot.ind with
  | _ pq =>
  change Quot.mk (AssocTotalRel P EQ) (pq.1, EQ.Q.act (EQ.Q.act pq.2 h₁) h₂) =
    Quot.mk (AssocTotalRel P EQ) (pq.1, EQ.Q.act pq.2 (H.mul h₁ h₂))
  rw [EQ.Q.act_mul]

private theorem assocProj_actH {G H : LieGroupData.{u}}
    (P : PrincipalBundle G) (EQ : EquivariantPrincipalBundle G H)
    (x : AssocTotal P EQ) (h : H.Carrier) :
    assocProj P EQ (assocActH P EQ x h) = assocProj P EQ x := by
  induction x using Quot.ind with
  | _ pq =>
  change Quot.mk (AssocBaseRel P EQ) (pq.1, EQ.proj (EQ.Q.act pq.2 h)) =
    Quot.mk (AssocBaseRel P EQ) (pq.1, EQ.proj pq.2)
  rw [EQ.proj_actH]

/-! ## Section 3: Explicit $G$-Basic 1-Form and Descent to $P \times_G Q$ -/

private def rawForm {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (r : RawAssocTan P EQ) : H.Alg :=
  H.algAdd (ωQ.form r.q r.vq) (ωQ.form r.q (EQ.fundG r.q (ωP.form r.p r.vp)))

private theorem rawForm_diag {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (hωQ_inv : IsGInvariantConnection EQ ωQ)
    (r : RawAssocTan P EQ) (g : G.Carrier) :
    rawForm ωP ωQ r =
    rawForm ωP ωQ ⟨P.act r.p (G.inv g), EQ.actG g r.q, P.dAct (G.inv g) r.vp, EQ.dActG g r.vq⟩ := by
  unfold rawForm
  dsimp only
  rw [hωQ_inv g r.q r.vq]
  rw [ωP.form_equiv r.p (G.inv g) r.vp, inv_inv G g]
  rw [← EQ.dActG_fundG g r.q (ωP.form r.p r.vp)]
  rw [hωQ_inv g r.q (EQ.fundG r.q (ωP.form r.p r.vp))]

private theorem rawForm_orbit {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (r : RawAssocTan P EQ) (ξ : G.Alg) :
    rawForm ωP ωQ r =
    rawForm ωP ωQ ⟨r.p, r.q,
      P.space.tAdd r.vp (P.space.tNeg (P.fund r.p ξ)),
      EQ.Q.space.tAdd r.vq (EQ.fundG r.q ξ)⟩ := by
  unfold rawForm
  dsimp only
  rw [ωQ.form_add r.q r.vq (EQ.fundG r.q ξ)]
  rw [ωP.form_add r.p r.vp (P.space.tNeg (P.fund r.p ξ))]
  rw [ωP.form_neg r.p (P.fund r.p ξ), ωP.form_fund r.p ξ]
  rw [EQ.fundG_add r.q (ωP.form r.p r.vp) (G.algNeg ξ)]
  rw [EQ.fundG_neg r.q ξ]
  rw [ωQ.form_add r.q (EQ.fundG r.q (ωP.form r.p r.vp)) (EQ.Q.space.tNeg (EQ.fundG r.q ξ))]
  rw [ωQ.form_neg r.q (EQ.fundG r.q ξ)]
  exact (algAdd_cancel_right H
    (ωQ.form r.q r.vq)
    (ωQ.form r.q (EQ.fundG r.q (ωP.form r.p r.vp)))
    (ωQ.form r.q (EQ.fundG r.q ξ))).symm

private def inducedForm {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (hωQ_inv : IsGInvariantConnection EQ ωQ) :
    AssocTan P EQ → H.Alg :=
  Quot.lift (rawForm ωP ωQ) (fun r _ hrel =>
    match hrel with
    | AssocTanRel.diag _ g => rawForm_diag ωP ωQ hωQ_inv r g
    | AssocTanRel.orbit _ ξ => rawForm_orbit ωP ωQ r ξ)

private def inducedConnection {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (hωQ_inv : IsGInvariantConnection EQ ωQ) :
    AssocPrincipalConnection P EQ where
  form := inducedForm ωP ωQ hωQ_inv
  form_zero := fun p q => by
    change rawForm ωP ωQ ⟨p, q, P.space.tZero p, EQ.Q.space.tZero q⟩ = H.algZero
    unfold rawForm
    dsimp only
    rw [ωQ.form_zero, ωP.form_zero, EQ.fundG_zero, ωQ.form_zero, H.algAdd_zero]
  form_add := fun p q vp₁ vp₂ vq₁ vq₂ => by
    change rawForm ωP ωQ ⟨p, q, P.space.tAdd vp₁ vp₂, EQ.Q.space.tAdd vq₁ vq₂⟩ =
      H.algAdd (rawForm ωP ωQ ⟨p, q, vp₁, vq₁⟩) (rawForm ωP ωQ ⟨p, q, vp₂, vq₂⟩)
    unfold rawForm
    dsimp only
    rw [ωQ.form_add, ωP.form_add, EQ.fundG_add, ωQ.form_add]
    exact algAdd_four H _ _ _ _
  form_neg := fun p q vp vq => by
    change rawForm ωP ωQ ⟨p, q, P.space.tNeg vp, EQ.Q.space.tNeg vq⟩ =
      H.algNeg (rawForm ωP ωQ ⟨p, q, vp, vq⟩)
    unfold rawForm
    dsimp only
    rw [ωQ.form_neg, ωP.form_neg, EQ.fundG_neg, ωQ.form_neg]
    exact (algNeg_add H _ _).symm
  form_equiv := fun τ h => by
    induction τ using Quot.ind with
    | _ r =>
    change rawForm ωP ωQ ⟨r.p, EQ.Q.act r.q h, r.vp, EQ.Q.dAct h r.vq⟩ =
      H.Ad (H.inv h) (rawForm ωP ωQ r)
    unfold rawForm
    dsimp only
    rw [ωQ.form_equiv r.q h r.vq]
    rw [← EQ.dActH_fundG h r.q (ωP.form r.p r.vp)]
    rw [ωQ.form_equiv r.q h (EQ.fundG r.q (ωP.form r.p r.vp))]
    rw [H.ad_add]
  form_fund := fun x ζ => by
    induction x using Quot.ind with
  | _ pq =>
    change rawForm ωP ωQ ⟨pq.1, pq.2, P.space.tZero pq.1, EQ.Q.fund pq.2 ζ⟩ = ζ
    unfold rawForm
    dsimp only
    rw [ωQ.form_fund, ωP.form_zero, EQ.fundG_zero, ωQ.form_zero, H.algAdd_zero]

private theorem inducedConnection_horiz {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (hωQ_inv : IsGInvariantConnection EQ ωQ)
    (p : P.space.Pt) (q : EQ.Q.space.Pt) (vp : P.space.Tan p) (vq : EQ.Q.space.Tan q)
    (hhoriz : ωP.form p vp = G.algZero) :
    (inducedConnection ωP ωQ hωQ_inv).form (assocTanMk P EQ p q vp vq) = ωQ.form q vq := by
  change rawForm ωP ωQ ⟨p, q, vp, vq⟩ = ωQ.form q vq
  unfold rawForm
  dsimp only
  rw [hhoriz, EQ.fundG_zero, ωQ.form_zero, H.algAdd_zero]

/-! ## Section 4: Uniqueness via Horizontal Decomposition along $G$-Orbits -/

private theorem assocPrincipalConnection_ext {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    {ω₁ ω₂ : AssocPrincipalConnection P EQ}
    (hform : ∀ τ : AssocTan P EQ, ω₁.form τ = ω₂.form τ) :
    ω₁ = ω₂ := by
  cases ω₁
  cases ω₂
  have hfun : _ = _ := funext hform
  cases hfun
  rfl

private theorem inducedConnection_unique {G H : LieGroupData.{u}}
    {P : PrincipalBundle G} {EQ : EquivariantPrincipalBundle G H}
    (ωP : PrincipalConnection P) (ωQ : PrincipalConnection EQ.Q)
    (hωQ_inv : IsGInvariantConnection EQ ωQ)
    (ω' : AssocPrincipalConnection P EQ)
    (hω'_horiz : ∀ p q vp vq, ωP.form p vp = G.algZero →
      ω'.form (assocTanMk P EQ p q vp vq) = ωQ.form q vq) :
    ω' = inducedConnection ωP ωQ hωQ_inv := by
  apply assocPrincipalConnection_ext
  intro τ
  induction τ using Quot.ind with
  | _ r =>
  let ξ : G.Alg := ωP.form r.p r.vp
  have horbit : assocTanMk P EQ r.p r.q r.vp r.vq =
      assocTanMk P EQ r.p r.q
        (P.space.tAdd r.vp (P.space.tNeg (P.fund r.p ξ)))
        (EQ.Q.space.tAdd r.vq (EQ.fundG r.q ξ)) :=
    Quot.sound (AssocTanRel.orbit r ξ)
  have hP_horiz : ωP.form r.p (P.space.tAdd r.vp (P.space.tNeg (P.fund r.p ξ))) = G.algZero := by
    rw [ωP.form_add, ωP.form_neg, ωP.form_fund]
    exact G.algAdd_right_neg ξ
  change ω'.form (assocTanMk P EQ r.p r.q r.vp r.vq) =
    (inducedConnection ωP ωQ hωQ_inv).form (assocTanMk P EQ r.p r.q r.vp r.vq)
  rw [horbit]
  rw [hω'_horiz _ _ _ _ hP_horiz]
  rw [inducedConnection_horiz ωP ωQ hωQ_inv _ _ _ _ hP_horiz]

end OMA.P_mo_391421

theorem OMA.solution : type_of% @OMA.S_mo_391421.main := by
  intro G H P EQ ωP ωQ hωQ_inv
  refine ⟨OMA.P_mo_391421.assocActH_one P EQ,
    OMA.P_mo_391421.assocActH_mul P EQ,
    OMA.P_mo_391421.assocProj_actH P EQ, ?_⟩
  refine ⟨OMA.P_mo_391421.inducedConnection ωP ωQ hωQ_inv,
    OMA.P_mo_391421.inducedConnection_horiz ωP ωQ hωQ_inv,
    OMA.P_mo_391421.inducedConnection_unique ωP ωQ hωQ_inv⟩
