import OMAStatements.S_mo_487506

open OMA.S_mo_487506

namespace MO487506Proof

section SingleFiber

private lemma conjHom_one {H G : Type*} [Group H] [Group G] (φ : H →* G) :
    conjHom (1 : G) φ = φ := by
  ext h
  change 1 * φ h * 1⁻¹ = φ h
  have h1 : (1 : G)⁻¹ = 1 := by rw [← one_mul (1 : G)⁻¹, mul_inv_cancel]
  rw [one_mul, h1, mul_one]

private lemma conjHom_mul {H G : Type*} [Group H] [Group G] (g₁ g₂ : G) (φ : H →* G) :
    conjHom (g₁ * g₂) φ = conjHom g₁ (conjHom g₂ φ) := by
  ext h
  change (g₁ * g₂) * φ h * (g₁ * g₂)⁻¹ = g₁ * (g₂ * φ h * g₂⁻¹) * g₁⁻¹
  rw [mul_inv_rev]; simp only [mul_assoc]

private lemma isNatIsoBH_iff_conjHom {H G : Type*} [Group H] [Group G]
    (φ₁ φ₂ : H →* G) (g : G) :
    isNatIsoBH φ₁ φ₂ g ↔ conjHom g φ₁ = φ₂ := by
  constructor
  · intro h
    ext x
    change g * φ₁ x * g⁻¹ = φ₂ x
    rw [h x, mul_inv_cancel_right]
  · intro h x
    have hx : g * φ₁ x * g⁻¹ = φ₂ x := congrArg (fun f : H →* G => f x) h
    rw [← hx, inv_mul_cancel_right]

private lemma isNatIsoBH_one {H G : Type*} [Group H] [Group G] (φ : H →* G) :
    isNatIsoBH φ φ 1 := by
  intro h
  rw [one_mul, mul_one]

private lemma isNatIsoBH_comp {H G : Type*} [Group H] [Group G]
    (φ₁ φ₂ φ₃ : H →* G) (g₁ g₂ : G)
    (h₁ : isNatIsoBH φ₁ φ₂ g₁) (h₂ : isNatIsoBH φ₂ φ₃ g₂) :
    isNatIsoBH φ₁ φ₃ (g₂ * g₁) := by
  intro h
  rw [mul_assoc, h₁ h, ← mul_assoc, h₂ h, mul_assoc]

private lemma isNatIsoBH_inv {H G : Type*} [Group H] [Group G]
    (φ₁ φ₂ : H →* G) (g : G) (hg : isNatIsoBH φ₁ φ₂ g) :
    isNatIsoBH φ₂ φ₁ g⁻¹ := by
  intro h
  have h1 : g * φ₁ h = φ₂ h * g := hg h
  calc
    g⁻¹ * φ₂ h = g⁻¹ * (φ₂ h * g) * g⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    _ = g⁻¹ * (g * φ₁ h) * g⁻¹ := by rw [← h1]
    _ = φ₁ h * g⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]

end SingleFiber

section PresheafAndPrestack

private lemma presheafConj_isPresheafHom {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resH : ∀ a b : Obj, Mor a b → H b →* H a)
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (resG_comp : ∀ (a b c : Obj) (f : Mor b c) (u : Mor a b) (x : G c),
      resG a b u (resG b c f x) = resG a c (comp a b c f u) x)
    (T : Obj) (g : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (hΦ : isPresheafHom comp resH resG T Φ) :
    isPresheafHom comp resH resG T (presheafConj resG T g Φ) := by
  intro U V f u h
  change resG V U u (resG U T f g * Φ U f h * (resG U T f g)⁻¹) =
    resG V T (comp V U T f u) g * Φ V (comp V U T f u) (resH V U u h) *
      (resG V T (comp V U T f u) g)⁻¹
  rw [map_mul, map_mul, map_inv, resG_comp V U T f u g, hΦ U V f u h]

private lemma presheafConj_one {Obj : Type*} {Mor : Obj → Obj → Type*}
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) :
    presheafConj resG T 1 Φ = Φ := by
  funext U f
  unfold presheafConj
  rw [map_one, conjHom_one]

private lemma presheafConj_mul {Obj : Type*} {Mor : Obj → Obj → Type*}
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (g₁ g₂ : G T) (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) :
    presheafConj resG T (g₁ * g₂) Φ = presheafConj resG T g₁ (presheafConj resG T g₂ Φ) := by
  funext U f
  unfold presheafConj
  rw [map_mul, conjHom_mul]

private lemma restrictPresheafHom_presheafConj {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (resG_comp : ∀ (a b c : Obj) (f : Mor b c) (u : Mor a b) (x : G c),
      resG a b u (resG b c f x) = resG a c (comp a b c f u) x)
    {T T' : Obj} (v : Mor T' T) (g : G T)
    (Φ : ∀ (U : Obj), Mor U T → (H U →* G U)) :
    restrictPresheafHom comp v (presheafConj resG T g Φ) =
      presheafConj resG T' (resG T' T v g) (restrictPresheafHom comp v Φ) := by
  funext U f
  unfold restrictPresheafHom presheafConj
  rw [resG_comp U T' T v f g]

private lemma prestackMor2_of_presheafConj {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (resG_comp : ∀ (a b c : Obj) (f : Mor b c) (u : Mor a b) (x : G c),
      resG a b u (resG b c f x) = resG a c (comp a b c f u) x)
    (T : Obj) (Φ₁ Φ₂ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (g : G T) (hg : presheafConj resG T g Φ₁ = Φ₂) :
    isPrestackMor2 comp resG T Φ₁ Φ₂ (fun U f => resG U T f g) := by
  refine ⟨?_, ?_⟩
  · intro U V f u
    exact resG_comp V U T f u g
  · intro U f
    rw [isNatIsoBH_iff_conjHom]
    exact congrFun (congrFun hg U) f

private lemma presheafConj_of_prestackMor2 {Obj : Type*} {Mor : Obj → Obj → Type*}
    (idM : ∀ a : Obj, Mor a a)
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    (id_comp : ∀ (a b : Obj) (f : Mor a b), comp a b b (idM b) f = f)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ₁ Φ₂ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (η : ∀ (U : Obj), Mor U T → G U) (hη : isPrestackMor2 comp resG T Φ₁ Φ₂ η) :
    presheafConj resG T (η T (idM T)) Φ₁ = Φ₂ := by
  funext U f
  unfold presheafConj
  have hnat : resG U T f (η T (idM T)) = η U f := by
    rw [hη.1 T U (idM T) f, id_comp U T f]
  rw [hnat]
  exact (isNatIsoBH_iff_conjHom (Φ₁ U f) (Φ₂ U f) (η U f)).mp (hη.2 U f)

private lemma prestackMor2_eval_eq {Obj : Type*} {Mor : Obj → Obj → Type*}
    (idM : ∀ a : Obj, Mor a a)
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    (id_comp : ∀ (a b : Obj) (f : Mor a b), comp a b b (idM b) f = f)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ₁ Φ₂ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (η : ∀ (U : Obj), Mor U T → G U) (hη : isPrestackMor2 comp resG T Φ₁ Φ₂ η)
    (U : Obj) (f : Mor U T) :
    resG U T f (η T (idM T)) = η U f := by
  rw [hη.1 T U (idM T) f, id_comp U T f]

private lemma prestackMor2_comp {Obj : Type*} {Mor : Obj → Obj → Type*}
    (comp : ∀ a b c : Obj, Mor b c → Mor a b → Mor a c)
    {H G : Obj → Type*} [∀ t, Group (H t)] [∀ t, Group (G t)]
    (resG : ∀ a b : Obj, Mor a b → G b →* G a)
    (T : Obj) (Φ₁ Φ₂ Φ₃ : ∀ (U : Obj), Mor U T → (H U →* G U))
    (η₁ η₂ : ∀ (U : Obj), Mor U T → G U)
    (h₁ : isPrestackMor2 comp resG T Φ₁ Φ₂ η₁)
    (h₂ : isPrestackMor2 comp resG T Φ₂ Φ₃ η₂) :
    isPrestackMor2 comp resG T Φ₁ Φ₃ (fun U f => η₂ U f * η₁ U f) := by
  refine ⟨?_, ?_⟩
  · intro U V f u
    rw [map_mul, h₂.1 U V f u, h₁.1 U V f u]
  · intro U f
    exact isNatIsoBH_comp (Φ₁ U f) (Φ₂ U f) (Φ₃ U f) (η₁ U f) (η₂ U f) (h₁.2 U f) (h₂.2 U f)

end PresheafAndPrestack

end MO487506Proof

theorem OMA.solution : type_of% @OMA.S_mo_487506.main := by
  refine ⟨?_, ?_⟩
  · intro H G _ _
    exact ⟨MO487506Proof.conjHom_one,
      MO487506Proof.conjHom_mul,
      MO487506Proof.isNatIsoBH_iff_conjHom,
      MO487506Proof.isNatIsoBH_one,
      MO487506Proof.isNatIsoBH_comp,
      MO487506Proof.isNatIsoBH_inv⟩
  · intro Obj Mor idM comp id_comp H G _ _ resH resG resG_id resG_comp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact MO487506Proof.presheafConj_isPresheafHom comp resH resG resG_comp
    · exact MO487506Proof.presheafConj_one resG
    · exact MO487506Proof.presheafConj_mul resG
    · intro T T' v g Φ
      exact MO487506Proof.restrictPresheafHom_presheafConj comp resG resG_comp v g Φ
    · intro T Φ₁ Φ₂
      exact ⟨MO487506Proof.prestackMor2_of_presheafConj comp resG resG_comp T Φ₁ Φ₂,
        MO487506Proof.presheafConj_of_prestackMor2 idM comp id_comp resG T Φ₁ Φ₂,
        fun g => resG_id T g,
        MO487506Proof.prestackMor2_eval_eq idM comp id_comp resG T Φ₁ Φ₂⟩
    · exact MO487506Proof.prestackMor2_comp comp resG
