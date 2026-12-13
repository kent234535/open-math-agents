import OMAStatements.S_mo_356576

namespace OMA.P_mo_356576

open OMA.S_mo_356576

/-! ## Helper lemmas for Grothendieck topologies and group bundles -/

private lemma cov_of_all {C : Site} {U : C.Obj} {S : ∀ V, C.Hom V U → Prop}
    (h : ∀ V f, S V f) : C.Cov U S := by
  have heq : S = fun _ _ => True := by
    funext V f
    exact propext ⟨fun _ => trivial, fun _ => h V f⟩
  rw [heq]
  exact C.cov_max U

private lemma eq_of_mul_inv_eq_one {C : Site} {P : PSh C} (G : GrpBundle C P)
    {U : C.Obj} {a₁ a₂ : G.toPSh.val U}
    (hb : G.base.app U a₁ = G.base.app U a₂)
    (h : G.mul U a₁ (G.inv U a₂) = G.one U (G.base.app U a₁)) : a₁ = a₂ := by
  have hb_inv : G.base.app U (G.inv U a₂) = G.base.app U a₂ := G.base_inv U a₂
  have h1 : G.mul U (G.mul U a₁ (G.inv U a₂)) a₂ = G.mul U (G.one U (G.base.app U a₁)) a₂ := by
    rw [h]
  rw [G.mul_assoc U a₁ (G.inv U a₂) a₂ (by rw [hb_inv, hb]) hb_inv] at h1
  rw [G.mul_left_inv U a₂] at h1
  rw [← hb, G.mul_one U a₁] at h1
  rw [hb, G.one_mul U a₂] at h1
  exact h1

/-! ## Part 1: Sectionwise weak equivalences and composition closure -/

private lemma secBij_to_locBij {C : Site} {P Q : PSh C} {α : PShHom P Q}
    (h : SecBij α) : LocBij α := by
  refine ⟨?_, ?_⟩
  · intro U y
    exact cov_of_all (fun V f => h.1 V (Q.res f y))
  · intro U x₁ x₂ hx
    have heq := h.2 U x₁ x₂ hx
    exact cov_of_all (fun _ f => by rw [heq])

private lemma fibSecBij_to_fibLocBij {C : Site} {P Q : PSh C}
    {G : GrpBundle C P} {H : GrpBundle C Q} {φ : PShHom P Q}
    {α : GrpBundleHom G H φ} (h : FibSecBij α) : FibLocBij α := by
  refine ⟨?_, ?_⟩
  · intro U x b hb
    exact cov_of_all (fun V f =>
      h.1 V (P.res f x) (H.toPSh.res f b) (by rw [H.base.nat, hb, φ.nat]))
  · intro U a₁ a₂ hb ha
    have heq := h.2 U a₁ a₂ hb ha
    exact cov_of_all (fun _ f => by rw [heq])

private theorem secWeakEquiv_to_locWeakEquiv {C : Site} {X Y : HomotopyData C}
    (f : HomotopyHom X Y) (hf : SecWeakEquiv f) : LocWeakEquiv f :=
  ⟨secBij_to_locBij hf.1, fun k => fibSecBij_to_fibLocBij (hf.2 k)⟩

private lemma locBij_comp {C : Site} {P Q R : PSh C}
    {β : PShHom Q R} {α : PShHom P Q}
    (hβ : LocBij β) (hα : LocBij α) : LocBij (PShHom.comp β α) := by
  refine ⟨?_, ?_⟩
  · intro U z
    apply C.cov_trans _ _ (hβ.1 U z)
    intro V f ⟨y, hy⟩
    apply C.cov_trans _ _ (hα.1 V y)
    intro W g ⟨x, hx⟩
    apply cov_of_all
    intro Z h
    refine ⟨P.res h x, ?_⟩
    change β.app Z (α.app Z (P.res h x)) = R.res (C.comp f (C.comp g h)) z
    rw [α.nat, hx, β.nat, β.nat, hy, ← R.res_comp, ← R.res_comp]
  · intro U x₁ x₂ hx
    apply C.cov_trans _ _ (hβ.2 U (α.app U x₁) (α.app U x₂) hx)
    intro V f hf
    have hαf : α.app V (P.res f x₁) = α.app V (P.res f x₂) := by
      rw [α.nat, α.nat, hf]
    apply C.cov_trans _ _ (hα.2 V (P.res f x₁) (P.res f x₂) hαf)
    intro W g hg
    apply cov_of_all
    intro Z h
    rw [P.res_comp, P.res_comp, P.res_comp, P.res_comp, hg]

private lemma fibLocBij_comp {C : Site} {P Q R : PSh C}
    {G : GrpBundle C P} {H : GrpBundle C Q} {K : GrpBundle C R}
    {φ : PShHom P Q} {ψ : PShHom Q R}
    {β : GrpBundleHom H K ψ} {α : GrpBundleHom G H φ}
    (hβ : FibLocBij β) (hα : FibLocBij α) : FibLocBij (GrpBundleHom.comp β α) := by
  refine ⟨?_, ?_⟩
  · intro U x c hc
    apply C.cov_trans _ _ (hβ.1 U (φ.app U x) c hc)
    intro V f ⟨b, hb_base, hb_app⟩
    have hb_base' : H.base.app V b = φ.app V (P.res f x) := by
      rw [hb_base, φ.nat]
    apply C.cov_trans _ _ (hα.1 V (P.res f x) b hb_base')
    intro W g ⟨a, ha_base, ha_app⟩
    apply cov_of_all
    intro Z h
    refine ⟨G.toPSh.res h a, ?_, ?_⟩
    · rw [G.base.nat, ha_base, P.res_comp, P.res_comp]
    · change β.toPShHom.app Z (α.toPShHom.app Z (G.toPSh.res h a)) =
        K.toPSh.res (C.comp f (C.comp g h)) c
      rw [α.toPShHom.nat, ha_app, β.toPShHom.nat, β.toPShHom.nat, hb_app,
        ← K.toPSh.res_comp, ← K.toPSh.res_comp]
  · intro U a₁ a₂ hb ha
    have hb' : H.base.app U (α.toPShHom.app U a₁) = H.base.app U (α.toPShHom.app U a₂) := by
      rw [α.comm_base, α.comm_base, hb]
    apply C.cov_trans _ _ (hβ.2 U (α.toPShHom.app U a₁) (α.toPShHom.app U a₂) hb' ha)
    intro V f hf
    have hbV : G.base.app V (G.toPSh.res f a₁) = G.base.app V (G.toPSh.res f a₂) := by
      rw [G.base.nat, G.base.nat, hb]
    have hαV : α.toPShHom.app V (G.toPSh.res f a₁) = α.toPShHom.app V (G.toPSh.res f a₂) := by
      rw [α.toPShHom.nat, α.toPShHom.nat, hf]
    apply C.cov_trans _ _ (hα.2 V (G.toPSh.res f a₁) (G.toPSh.res f a₂) hbV hαV)
    intro W g hg
    apply cov_of_all
    intro Z h
    rw [G.toPSh.res_comp, G.toPSh.res_comp, G.toPSh.res_comp, G.toPSh.res_comp, hg]

private theorem locWeakEquiv_comp {C : Site} {X Y Z : HomotopyData C}
    (g : HomotopyHom Y Z) (f : HomotopyHom X Y)
    (hg : LocWeakEquiv g) (hf : LocWeakEquiv f) :
    LocWeakEquiv (HomotopyHom.comp g f) :=
  ⟨locBij_comp hg.1 hf.1, fun k => fibLocBij_comp (hg.2 k) (hf.2 k)⟩

/-! ## Part 2: Local Five Lemma on an arbitrary Grothendieck site -/

private theorem local_five_lemma {C : Site} {P Q : PSh C} {φ : PShHom P Q}
    {A₁ A₂ A₃ A₄ A₅ : GrpBundle C P} {B₁ B₂ B₃ B₄ B₅ : GrpBundle C Q}
    (f₁ : GrpBundleHom A₁ A₂ (PShHom.id P)) (f₂ : GrpBundleHom A₂ A₃ (PShHom.id P))
    (f₃ : GrpBundleHom A₃ A₄ (PShHom.id P)) (f₄ : GrpBundleHom A₄ A₅ (PShHom.id P))
    (g₁ : GrpBundleHom B₁ B₂ (PShHom.id Q)) (g₂ : GrpBundleHom B₂ B₃ (PShHom.id Q))
    (g₃ : GrpBundleHom B₃ B₄ (PShHom.id Q)) (g₄ : GrpBundleHom B₄ B₅ (PShHom.id Q))
    (α₁ : GrpBundleHom A₁ B₁ φ) (α₂ : GrpBundleHom A₂ B₂ φ)
    (α₃ : GrpBundleHom A₃ B₃ φ) (α₄ : GrpBundleHom A₄ B₄ φ)
    (α₅ : GrpBundleHom A₅ B₅ φ)
    (hf12 : ExactAt f₁ f₂) (hf23 : ExactAt f₂ f₃) (hf34 : ExactAt f₃ f₄)
    (hg12 : ExactAt g₁ g₂) (hg23 : ExactAt g₂ g₃) (hg34 : ExactAt g₃ g₄)
    (hsq1 : ∀ U a, α₂.toPShHom.app U (f₁.toPShHom.app U a) = g₁.toPShHom.app U (α₁.toPShHom.app U a))
    (hsq2 : ∀ U a, α₃.toPShHom.app U (f₂.toPShHom.app U a) = g₂.toPShHom.app U (α₂.toPShHom.app U a))
    (hsq3 : ∀ U a, α₄.toPShHom.app U (f₃.toPShHom.app U a) = g₃.toPShHom.app U (α₃.toPShHom.app U a))
    (hsq4 : ∀ U a, α₅.toPShHom.app U (f₄.toPShHom.app U a) = g₄.toPShHom.app U (α₄.toPShHom.app U a))
    (hα₁ : FibLocBij α₁) (hα₂ : FibLocBij α₂) (hα₄ : FibLocBij α₄) (hα₅ : FibLocBij α₅) :
    FibLocBij α₃ := by
  refine ⟨?_, ?_⟩
  · -- Local surjectivity of α₃
    intro U x b₃ hb₃
    have hb₄ : B₄.base.app U (g₃.toPShHom.app U b₃) = φ.app U x := by
      rw [g₃.comm_base, hb₃]; rfl
    apply C.cov_trans _ _ (hα₄.1 U x (g₃.toPShHom.app U b₃) hb₄)
    intro V u ⟨a₄, ha₄_base, ha₄_app⟩
    have hf₄_base : A₅.base.app V (f₄.toPShHom.app V a₄) = A₅.base.app V (A₅.one V (P.res u x)) := by
      rw [f₄.comm_base, A₅.base_one, ha₄_base]; rfl
    have hf₄_α₅ : α₅.toPShHom.app V (f₄.toPShHom.app V a₄) =
        α₅.toPShHom.app V (A₅.one V (P.res u x)) := by
      rw [hsq4, ha₄_app, ← g₃.toPShHom.nat]
      have hg43 : g₄.toPShHom.app V (g₃.toPShHom.app V (B₃.toPSh.res u b₃)) =
          B₅.one V (B₄.base.app V (g₃.toPShHom.app V (B₃.toPSh.res u b₃))) :=
        (hg34 V (g₃.toPShHom.app V (B₃.toPSh.res u b₃))).mpr
          ⟨B₃.toPSh.res u b₃, by rw [g₃.comm_base]; rfl, rfl⟩
      rw [hg43, g₃.comm_base, B₃.base.nat, hb₃, ← φ.nat, α₅.map_one]
      rfl
    apply C.cov_trans _ _ (hα₅.2 V (f₄.toPShHom.app V a₄) (A₅.one V (P.res u x)) hf₄_base hf₄_α₅)
    intro W v hv
    have hf₄_zero : f₄.toPShHom.app W (A₄.toPSh.res v a₄) =
        A₅.one W (A₄.base.app W (A₄.toPSh.res v a₄)) := by
      rw [f₄.toPShHom.nat, hv, A₅.res_one, A₄.base.nat, ha₄_base]
    obtain ⟨a₃, ha₃_base, ha₃_app⟩ := (hf34 W (A₄.toPSh.res v a₄)).mp hf₄_zero
    have ha₃_x : A₃.base.app W a₃ = P.res (C.comp u v) x := by
      rw [ha₃_base, A₄.base.nat, ha₄_base, P.res_comp]
    let b₃W := B₃.toPSh.res (C.comp u v) b₃
    let d := B₃.mul W b₃W (B₃.inv W (α₃.toPShHom.app W a₃))
    have hb₃W_base : B₃.base.app W b₃W = φ.app W (P.res (C.comp u v) x) := by
      change B₃.base.app W (B₃.toPSh.res (C.comp u v) b₃) = _
      rw [B₃.base.nat, hb₃, φ.nat]
    have hαa₃_base : B₃.base.app W (α₃.toPShHom.app W a₃) = φ.app W (P.res (C.comp u v) x) := by
      rw [α₃.comm_base, ha₃_x]
    have hd_base : B₃.base.app W d = φ.app W (P.res (C.comp u v) x) := by
      change B₃.base.app W (B₃.mul W b₃W (B₃.inv W (α₃.toPShHom.app W a₃))) = _
      rw [B₃.base_mul W _ _ (by rw [hb₃W_base, B₃.base_inv, hαa₃_base]), hb₃W_base]
    have hg₃_d : g₃.toPShHom.app W d = B₄.one W (B₃.base.app W d) := by
      change g₃.toPShHom.app W (B₃.mul W b₃W (B₃.inv W (α₃.toPShHom.app W a₃))) = _
      rw [g₃.map_mul W _ _ (by rw [hb₃W_base, B₃.base_inv, hαa₃_base]), g₃.map_inv]
      have h1 : g₃.toPShHom.app W (α₃.toPShHom.app W a₃) = g₃.toPShHom.app W b₃W := by
        rw [← hsq3, ha₃_app, α₄.toPShHom.nat, ha₄_app, ← B₄.toPSh.res_comp, ← g₃.toPShHom.nat]
      rw [h1, B₄.mul_right_inv, g₃.comm_base, hd_base, hb₃W_base]
      rfl
    obtain ⟨b₂, hb₂_base, hb₂_app⟩ := (hg23 W d).mp hg₃_d
    have hb₂_x : B₂.base.app W b₂ = φ.app W (P.res (C.comp u v) x) := by
      rw [hb₂_base, hd_base]
    apply C.cov_trans _ _ (hα₂.1 W (P.res (C.comp u v) x) b₂ hb₂_x)
    intro Z w ⟨a₂, ha₂_base, ha₂_app⟩
    apply cov_of_all
    intro T t
    let a₃_cand := A₃.mul T (f₂.toPShHom.app T (A₂.toPSh.res t a₂))
      (A₃.toPSh.res (C.comp w t) a₃)
    have hbase1 : A₃.base.app T (f₂.toPShHom.app T (A₂.toPSh.res t a₂)) =
        P.res (C.comp u (C.comp v (C.comp w t))) x := by
      rw [f₂.comm_base, A₂.base.nat, ha₂_base, P.res_comp, P.res_comp, P.res_comp, P.res_comp]
      rfl
    have hbase2 : A₃.base.app T (A₃.toPSh.res (C.comp w t) a₃) =
        P.res (C.comp u (C.comp v (C.comp w t))) x := by
      rw [A₃.base.nat, ha₃_x, ← P.res_comp, C.comp_assoc]
    refine ⟨a₃_cand, ?_, ?_⟩
    · change A₃.base.app T (A₃.mul T _ _) = _
      rw [A₃.base_mul T _ _ (hbase1.trans hbase2.symm), hbase1]
    · change α₃.toPShHom.app T (A₃.mul T _ _) = B₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) b₃
      rw [α₃.map_mul T _ _ (hbase1.trans hbase2.symm), hsq2, α₂.toPShHom.nat, ha₂_app,
        g₂.toPShHom.nat, g₂.toPShHom.nat, hb₂_app, α₃.toPShHom.nat, ← B₃.toPSh.res_comp]
      rw [← B₃.res_mul (C.comp w t) d (α₃.toPShHom.app W a₃) (hd_base.trans hαa₃_base.symm)]
      have hmul : B₃.mul W d (α₃.toPShHom.app W a₃) = b₃W := by
        change B₃.mul W (B₃.mul W b₃W (B₃.inv W (α₃.toPShHom.app W a₃))) (α₃.toPShHom.app W a₃) = _
        rw [B₃.mul_assoc W b₃W (B₃.inv W (α₃.toPShHom.app W a₃)) (α₃.toPShHom.app W a₃)
          (by rw [hb₃W_base, B₃.base_inv, hαa₃_base]) (B₃.base_inv W _)]
        rw [B₃.mul_left_inv W (α₃.toPShHom.app W a₃)]
        rw [hαa₃_base, ← hb₃W_base, B₃.mul_one W b₃W]
      rw [hmul]
      change B₃.toPSh.res (C.comp w t) (B₃.toPSh.res (C.comp u v) b₃) = _
      rw [← B₃.toPSh.res_comp, C.comp_assoc]
  · -- Local injectivity of α₃
    intro U a₁ a₂ hb ha
    let a := A₃.mul U a₁ (A₃.inv U a₂)
    have ha_base : A₃.base.app U a = A₃.base.app U a₁ :=
      A₃.base_mul U a₁ (A₃.inv U a₂) (by rw [A₃.base_inv, hb])
    have hα₃_a : α₃.toPShHom.app U a = B₃.one U (φ.app U (A₃.base.app U a₁)) := by
      change α₃.toPShHom.app U (A₃.mul U a₁ (A₃.inv U a₂)) = _
      rw [α₃.map_mul U a₁ (A₃.inv U a₂) (by rw [A₃.base_inv, hb]), α₃.map_inv, ← ha,
        B₃.mul_right_inv, α₃.comm_base]
    have hf₃_base : A₄.base.app U (f₃.toPShHom.app U a) = A₄.base.app U (A₄.one U (A₃.base.app U a₁)) := by
      rw [f₃.comm_base, A₄.base_one, ha_base]; rfl
    have hf₃_α₄ : α₄.toPShHom.app U (f₃.toPShHom.app U a) =
        α₄.toPShHom.app U (A₄.one U (A₃.base.app U a₁)) := by
      rw [hsq3, hα₃_a, g₃.map_one, α₄.map_one]; rfl
    apply C.cov_trans _ _ (hα₄.2 U (f₃.toPShHom.app U a) (A₄.one U (A₃.base.app U a₁)) hf₃_base hf₃_α₄)
    intro V u hu
    have hf₃_zero : f₃.toPShHom.app V (A₃.toPSh.res u a) =
        A₄.one V (A₃.base.app V (A₃.toPSh.res u a)) := by
      rw [f₃.toPShHom.nat, hu, A₄.res_one, A₃.base.nat, ha_base]
    obtain ⟨c₂, hc₂_base, hc₂_app⟩ := (hf23 V (A₃.toPSh.res u a)).mp hf₃_zero
    have hg₂_zero : g₂.toPShHom.app V (α₂.toPShHom.app V c₂) =
        B₃.one V (B₂.base.app V (α₂.toPShHom.app V c₂)) := by
      rw [← hsq2, hc₂_app, α₃.toPShHom.nat, hα₃_a, B₃.res_one, α₂.comm_base,
        hc₂_base, A₃.base.nat, ha_base, φ.nat]
    obtain ⟨b₁, hb₁_base, hb₁_app⟩ := (hg12 V (α₂.toPShHom.app V c₂)).mp hg₂_zero
    have hb₁_base' : B₁.base.app V b₁ = φ.app V (A₂.base.app V c₂) := by
      rw [hb₁_base, α₂.comm_base]
    apply C.cov_trans _ _ (hα₁.1 V (A₂.base.app V c₂) b₁ hb₁_base')
    intro W v ⟨c₁, hc₁_base, hc₁_app⟩
    have hf₁_base : A₂.base.app W (f₁.toPShHom.app W c₁) = A₂.base.app W (A₂.toPSh.res v c₂) := by
      rw [f₁.comm_base, hc₁_base, A₂.base.nat]; rfl
    have hf₁_α₂ : α₂.toPShHom.app W (f₁.toPShHom.app W c₁) =
        α₂.toPShHom.app W (A₂.toPSh.res v c₂) := by
      rw [hsq1, hc₁_app, g₁.toPShHom.nat, hb₁_app, ← α₂.toPShHom.nat]
    apply C.cov_trans _ _ (hα₂.2 W (f₁.toPShHom.app W c₁) (A₂.toPSh.res v c₂) hf₁_base hf₁_α₂)
    intro Z w hw
    apply cov_of_all
    intro T t
    have hcomp_a : A₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) a =
        A₃.one T (A₃.base.app T (A₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)) := by
      rw [A₃.toPSh.res_comp, ← hc₂_app, ← f₂.toPShHom.nat, A₂.toPSh.res_comp,
        A₂.toPSh.res_comp, ← hw, ← A₂.toPSh.res_comp, ← f₁.toPShHom.nat]
      have hf21 : f₂.toPShHom.app T (f₁.toPShHom.app T (A₁.toPSh.res (C.comp w t) c₁)) =
          A₃.one T (A₂.base.app T (f₁.toPShHom.app T (A₁.toPSh.res (C.comp w t) c₁))) :=
        (hf12 T (f₁.toPShHom.app T (A₁.toPSh.res (C.comp w t) c₁))).mpr
          ⟨A₁.toPSh.res (C.comp w t) c₁, by rw [f₁.comm_base]; rfl, rfl⟩
      rw [hf21, f₁.comm_base, A₁.base.nat, hc₁_base, ← P.res_comp, hc₂_base,
        A₃.base.nat, ha_base, ← P.res_comp, ← A₃.base.nat]
      rfl
    have hmul_inv : A₃.mul T (A₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)
        (A₃.inv T (A₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) a₂)) =
        A₃.one T (A₃.base.app T (A₃.toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)) := by
      rw [← A₃.res_inv, ← A₃.res_mul _ a₁ (A₃.inv U a₂) (by rw [A₃.base_inv, hb])]
      exact hcomp_a
    exact eq_of_mul_inv_eq_one A₃ (by rw [A₃.base.nat, A₃.base.nat, hb]) hmul_inv

/-! ## Part 3: Sectionwise Kan fibration sequence => Local homotopy fiber sequence -/

private lemma kanFibSeq_pi0_locBij {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂)
    (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) :
    LocBij M.f.f0 := by
  refine ⟨?_, ?_⟩
  · -- Local surjectivity on pi_0
    intro U x₂
    apply C.cov_trans _ _ (hg.1.1 U (S₂.i.f0.app U x₂))
    intro V u ⟨e₁, he₁⟩
    have hp_eq : M.h.f0.app V (S₁.p.f0.app V e₁) = M.h.f0.app V (B₁.pt0 V) := by
      rw [M.comm_p_f0, he₁, ← S₂.i.f0.nat, S₂.p_comp_i_f0, M.h.map_pt0]
    apply C.cov_trans _ _ (hh.1.2 V (S₁.p.f0.app V e₁) (B₁.pt0 V) hp_eq)
    intro W v hv
    have hpW : S₁.p.f0.app W (E₁.pi0.res v e₁) = B₁.pt0 W := by
      rw [S₁.p.f0.nat, hv, B₁.res_pt0]
    obtain ⟨x₁, hx₁⟩ := (S₁.im_eq_ker W (E₁.pi0.res v e₁)).mp hpW
    have hi₂_eq : S₂.i.f0.app W (M.f.f0.app W x₁) = S₂.i.f0.app W (F₂.pi0.res (C.comp u v) x₂) := by
      rw [← M.comm_i_f0, hx₁, M.g.f0.nat, he₁, ← E₂.pi0.res_comp, S₂.i.f0.nat]
    obtain ⟨γ₂, hγ₂, hact₂⟩ := (S₂.same_im_iff_orbit W _ _).mp hi₂_eq
    have hγ₂' : (B₂.pi 0).base.app W γ₂ = M.h.f0.app W (B₁.pt0 W) := by
      rw [hγ₂, M.h.map_pt0]
    apply C.cov_trans _ _ ((hh.2 0).1 W (B₁.pt0 W) γ₂ hγ₂')
    intro Z w ⟨γ₁, hγ₁_base, hγ₁_app⟩
    apply cov_of_all
    intro T t
    have hγ₁T_base : (B₁.pi 0).base.app T ((B₁.pi 0).toPSh.res t γ₁) = B₁.pt0 T := by
      rw [(B₁.pi 0).base.nat, hγ₁_base, B₁.res_pt0, B₁.res_pt0]
    refine ⟨S₁.act T ((B₁.pi 0).toPSh.res t γ₁) hγ₁T_base (F₁.pi0.res (C.comp w t) x₁), ?_⟩
    rw [M.comm_act]
    have hγ_eq : (M.h.fn 0).toPShHom.app T ((B₁.pi 0).toPSh.res t γ₁) =
        (B₂.pi 0).toPSh.res (C.comp w t) γ₂ := by
      rw [(M.h.fn 0).toPShHom.nat, hγ₁_app, ← (B₂.pi 0).toPSh.res_comp]
    have hact_congr : ∀ {a b : (B₂.pi 0).toPSh.val T} (ha : (B₂.pi 0).base.app T a = B₂.pt0 T)
        (hb : (B₂.pi 0).base.app T b = B₂.pt0 T) (y : F₂.pi0.val T),
        a = b → S₂.act T a ha y = S₂.act T b hb y := by
      rintro a _ ha hb y rfl; rfl
    rw [hact_congr _ (by rw [(B₂.pi 0).base.nat, hγ₂, B₂.res_pt0]) _ hγ_eq,
      M.f.f0.nat, ← S₂.act_nat (C.comp w t) γ₂ hγ₂ (M.f.f0.app W x₁), hact₂,
      ← F₂.pi0.res_comp, C.comp_assoc]
  · -- Local injectivity on pi_0
    intro U x₁ x₂ hx
    have hi_eq : M.g.f0.app U (S₁.i.f0.app U x₁) = M.g.f0.app U (S₁.i.f0.app U x₂) := by
      rw [M.comm_i_f0, M.comm_i_f0, hx]
    apply C.cov_trans _ _ (hg.1.2 U (S₁.i.f0.app U x₁) (S₁.i.f0.app U x₂) hi_eq)
    intro V u hu
    have hiV : S₁.i.f0.app V (F₁.pi0.res u x₁) = S₁.i.f0.app V (F₁.pi0.res u x₂) := by
      rw [S₁.i.f0.nat, S₁.i.f0.nat, hu]
    obtain ⟨γ₁, hγ₁, hact₁⟩ := (S₁.same_im_iff_orbit V _ _).mp hiV
    have hact₂ : S₂.act V ((M.h.fn 0).toPShHom.app V γ₁)
        (by rw [(M.h.fn 0).comm_base, hγ₁, M.h.map_pt0]) (M.f.f0.app V (F₁.pi0.res u x₁)) =
        M.f.f0.app V (F₁.pi0.res u x₁) := by
      rw [← M.comm_act V γ₁ hγ₁, hact₁, M.f.f0.nat, M.f.f0.nat, hx]
    obtain ⟨e₂, he₂_base, he₂_p⟩ := (S₂.stab_eq_im V _ _ _).mp hact₂
    have he₂_base' : (E₂.pi 0).base.app V e₂ = M.g.f0.app V (S₁.i.f0.app V (F₁.pi0.res u x₁)) := by
      rw [he₂_base, M.comm_i_f0]
    apply C.cov_trans _ _ ((hg.2 0).1 V (S₁.i.f0.app V (F₁.pi0.res u x₁)) e₂ he₂_base')
    intro W v ⟨e₁, he₁_base, he₁_app⟩
    have hp_base : (B₁.pi 0).base.app W ((S₁.p.fn 0).toPShHom.app W e₁) =
        (B₁.pi 0).base.app W ((B₁.pi 0).toPSh.res v γ₁) := by
      rw [(S₁.p.fn 0).comm_base, he₁_base, ← S₁.i.f0.nat, S₁.p_comp_i_f0,
        (B₁.pi 0).base.nat, hγ₁, B₁.res_pt0]
    have hp_h : (M.h.fn 0).toPShHom.app W ((S₁.p.fn 0).toPShHom.app W e₁) =
        (M.h.fn 0).toPShHom.app W ((B₁.pi 0).toPSh.res v γ₁) := by
      rw [M.comm_p_fn, he₁_app, (S₂.p.fn 0).toPShHom.nat, he₂_p, (M.h.fn 0).toPShHom.nat]
    apply C.cov_trans _ _ ((hh.2 0).2 W _ _ hp_base hp_h)
    intro Z w hw
    apply cov_of_all
    intro T t
    have hγT_base : (B₁.pi 0).base.app T ((B₁.pi 0).toPSh.res (C.comp v (C.comp w t)) γ₁) = B₁.pt0 T := by
      rw [(B₁.pi 0).base.nat, hγ₁, B₁.res_pt0]
    have hstab : S₁.act T ((B₁.pi 0).toPSh.res (C.comp v (C.comp w t)) γ₁) hγT_base
        (F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x₁) =
        F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x₁ := by
      apply (S₁.stab_eq_im T _ _ _).mpr
      refine ⟨(E₁.pi 0).toPSh.res (C.comp w t) e₁, ?_, ?_⟩
      · rw [(E₁.pi 0).base.nat, he₁_base, ← E₁.pi0.res_comp, S₁.i.f0.nat,
          ← E₁.pi0.res_comp, S₁.i.f0.nat]
      · rw [(S₁.p.fn 0).toPShHom.nat, (B₁.pi 0).toPSh.res_comp, hw,
          ← (B₁.pi 0).toPSh.res_comp, ← (B₁.pi 0).toPSh.res_comp]
    have hactT : F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x₂ =
        S₁.act T ((B₁.pi 0).toPSh.res (C.comp v (C.comp w t)) γ₁) hγT_base
          (F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x₁) := by
      rw [F₁.pi0.res_comp, ← hact₁, S₁.act_nat, ← F₁.pi0.res_comp]
    rw [hactT, hstab]

private lemma kanFibSeq_pin_fibLocBij {C : Site} {F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData C}
    (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂)
    (M : KanFibSeqMap S₁ S₂)
    (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) (k : Nat) :
    FibLocBij (M.f.fn k) := by
  refine ⟨?_, ?_⟩
  · -- Local surjectivity on pi_{k+1}(F)
    intro U x b₃ hb₃
    have he₂_base : (E₂.pi k).base.app U ((S₂.i.fn k).toPShHom.app U b₃) =
        M.g.f0.app U (S₁.i.f0.app U x) := by
      rw [(S₂.i.fn k).comm_base, hb₃, M.comm_i_f0]
    apply C.cov_trans _ _ ((hg.2 k).1 U (S₁.i.f0.app U x) ((S₂.i.fn k).toPShHom.app U b₃) he₂_base)
    intro V u ⟨e₁, he₁_base, he₁_app⟩
    have hp_base : (B₁.pi k).base.app V ((S₁.p.fn k).toPShHom.app V e₁) =
        (B₁.pi k).base.app V ((B₁.pi k).one V (B₁.pt0 V)) := by
      rw [(S₁.p.fn k).comm_base, he₁_base, ← S₁.i.f0.nat, S₁.p_comp_i_f0, (B₁.pi k).base_one]
    have hp_h : (M.h.fn k).toPShHom.app V ((S₁.p.fn k).toPShHom.app V e₁) =
        (M.h.fn k).toPShHom.app V ((B₁.pi k).one V (B₁.pt0 V)) := by
      rw [M.comm_p_fn, he₁_app, ← (S₂.i.fn k).toPShHom.nat]
      have hp₂_zero : (S₂.p.fn k).toPShHom.app V ((S₂.i.fn k).toPShHom.app V ((F₂.pi k).toPSh.res u b₃)) =
          (B₂.pi k).one V (B₂.pt0 V) :=
        (S₂.exact_E k V (M.f.f0.app V (F₁.pi0.res u x)) _
          (by rw [(S₂.i.fn k).comm_base, (F₂.pi k).base.nat, hb₃, M.f.f0.nat])).mpr
          ⟨(F₂.pi k).toPSh.res u b₃, by rw [(F₂.pi k).base.nat, hb₃, M.f.f0.nat], rfl⟩
      rw [hp₂_zero, (M.h.fn k).map_one, M.h.map_pt0]
    apply C.cov_trans _ _ ((hh.2 k).2 V _ _ hp_base hp_h)
    intro W v hv
    have hpW : (S₁.p.fn k).toPShHom.app W ((E₁.pi k).toPSh.res v e₁) =
        (B₁.pi k).one W (B₁.pt0 W) := by
      rw [(S₁.p.fn k).toPShHom.nat, hv, (B₁.pi k).res_one, B₁.res_pt0]
    have he₁W_base : (E₁.pi k).base.app W ((E₁.pi k).toPSh.res v e₁) =
        S₁.i.f0.app W (F₁.pi0.res (C.comp u v) x) := by
      rw [(E₁.pi k).base.nat, he₁_base, ← E₁.pi0.res_comp, S₁.i.f0.nat]
    obtain ⟨a₃, ha₃_base, ha₃_app⟩ := (S₁.exact_E k W _ _ he₁W_base).mp hpW
    let b₃W := (F₂.pi k).toPSh.res (C.comp u v) b₃
    let d := (F₂.pi k).mul W b₃W ((F₂.pi k).inv W ((M.f.fn k).toPShHom.app W a₃))
    have hb₃W_base : (F₂.pi k).base.app W b₃W = M.f.f0.app W (F₁.pi0.res (C.comp u v) x) := by
      change (F₂.pi k).base.app W ((F₂.pi k).toPSh.res (C.comp u v) b₃) = _
      rw [(F₂.pi k).base.nat, hb₃, M.f.f0.nat]
    have hfa₃_base : (F₂.pi k).base.app W ((M.f.fn k).toPShHom.app W a₃) =
        M.f.f0.app W (F₁.pi0.res (C.comp u v) x) := by
      rw [(M.f.fn k).comm_base, ha₃_base]
    have hd_base : (F₂.pi k).base.app W d = M.f.f0.app W (F₁.pi0.res (C.comp u v) x) := by
      change (F₂.pi k).base.app W ((F₂.pi k).mul W b₃W ((F₂.pi k).inv W _)) = _
      rw [(F₂.pi k).base_mul W _ _ (by rw [hb₃W_base, (F₂.pi k).base_inv, hfa₃_base]), hb₃W_base]
    have hi₂_d : (S₂.i.fn k).toPShHom.app W d =
        (E₂.pi k).one W (S₂.i.f0.app W ((F₂.pi k).base.app W d)) := by
      change (S₂.i.fn k).toPShHom.app W ((F₂.pi k).mul W b₃W ((F₂.pi k).inv W _)) = _
      rw [(S₂.i.fn k).map_mul W _ _ (by rw [hb₃W_base, (F₂.pi k).base_inv, hfa₃_base]),
        (S₂.i.fn k).map_inv]
      have h1 : (S₂.i.fn k).toPShHom.app W ((M.f.fn k).toPShHom.app W a₃) =
          (S₂.i.fn k).toPShHom.app W b₃W := by
        rw [← M.comm_i_fn, ha₃_app, (M.g.fn k).toPShHom.nat, he₁_app,
          ← (E₂.pi k).toPSh.res_comp, ← (S₂.i.fn k).toPShHom.nat]
      rw [h1, (E₂.pi k).mul_right_inv, (S₂.i.fn k).comm_base, hd_base, hb₃W_base]
    obtain ⟨b₂, hb₂, hconn₂⟩ := (S₂.exact_F k W d).mp hi₂_d
    have hb₂' : (B₂.pi (k + 1)).base.app W b₂ = M.h.f0.app W (B₁.pt0 W) := by
      rw [hb₂, M.h.map_pt0]
    apply C.cov_trans _ _ ((hh.2 (k + 1)).1 W (B₁.pt0 W) b₂ hb₂')
    intro Z w ⟨b₁, hb₁_base, hb₁_app⟩
    apply cov_of_all
    intro T t
    have hb₁T_base : (B₁.pi (k + 1)).base.app T ((B₁.pi (k + 1)).toPSh.res t b₁) = B₁.pt0 T := by
      rw [(B₁.pi (k + 1)).base.nat, hb₁_base, B₁.res_pt0, B₁.res_pt0]
    let cT := S₁.conn k T (F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x)
      ((B₁.pi (k + 1)).toPSh.res t b₁) hb₁T_base
    let a₃_cand := (F₁.pi k).mul T cT ((F₁.pi k).toPSh.res (C.comp w t) a₃)
    have hcT_base : (F₁.pi k).base.app T cT = F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x :=
      S₁.conn_base k T _ _ _
    have ha₃T_base : (F₁.pi k).base.app T ((F₁.pi k).toPSh.res (C.comp w t) a₃) =
        F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x := by
      rw [(F₁.pi k).base.nat, ha₃_base, ← F₁.pi0.res_comp, C.comp_assoc]
    refine ⟨a₃_cand, ?_, ?_⟩
    · change (F₁.pi k).base.app T ((F₁.pi k).mul T cT _) = _
      rw [(F₁.pi k).base_mul T _ _ (hcT_base.trans ha₃T_base.symm), hcT_base]
    · change (M.f.fn k).toPShHom.app T ((F₁.pi k).mul T cT _) =
        (F₂.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) b₃
      rw [(M.f.fn k).map_mul T _ _ (hcT_base.trans ha₃T_base.symm)]
      have hfcT : (M.f.fn k).toPShHom.app T cT = (F₂.pi k).toPSh.res (C.comp w t) d := by
        change (M.f.fn k).toPShHom.app T (S₁.conn k T _ _ _) = _
        rw [M.comm_conn]
        have hb_eq : (M.h.fn (k + 1)).toPShHom.app T ((B₁.pi (k + 1)).toPSh.res t b₁) =
            (B₂.pi (k + 1)).toPSh.res (C.comp w t) b₂ := by
          rw [(M.h.fn (k + 1)).toPShHom.nat, hb₁_app, ← (B₂.pi (k + 1)).toPSh.res_comp]
        have hfx : M.f.f0.app T (F₁.pi0.res (C.comp u (C.comp v (C.comp w t))) x) =
            F₂.pi0.res (C.comp w t) ((F₂.pi k).base.app W d) := by
          rw [hd_base, ← M.f.f0.nat, ← F₁.pi0.res_comp, C.comp_assoc]
        have hconn_congr : ∀ {x₁ x₂ : F₂.pi0.val T} {a₁ a₂ : (B₂.pi (k + 1)).toPSh.val T}
            (ha₁ : (B₂.pi (k + 1)).base.app T a₁ = B₂.pt0 T)
            (ha₂ : (B₂.pi (k + 1)).base.app T a₂ = B₂.pt0 T),
            x₁ = x₂ → a₁ = a₂ → S₂.conn k T x₁ a₁ ha₁ = S₂.conn k T x₂ a₂ ha₂ := by
          rintro x₁ _ a₁ _ ha₁ ha₂ rfl rfl; rfl
        have hres_conn := S₂.conn_nat k (C.comp w t) ((F₂.pi k).base.app W d) b₂ hb₂
        rw [hconn₂] at hres_conn
        rw [hres_conn]
        exact hconn_congr _ _ hfx hb_eq
      rw [hfcT, (M.f.fn k).toPShHom.nat,
        ← (F₂.pi k).res_mul (C.comp w t) d ((M.f.fn k).toPShHom.app W a₃) (hd_base.trans hfa₃_base.symm)]
      have hmul : (F₂.pi k).mul W d ((M.f.fn k).toPShHom.app W a₃) = b₃W := by
        change (F₂.pi k).mul W ((F₂.pi k).mul W b₃W ((F₂.pi k).inv W _)) _ = _
        rw [(F₂.pi k).mul_assoc W b₃W ((F₂.pi k).inv W _) _
          (by rw [hb₃W_base, (F₂.pi k).base_inv, hfa₃_base]) ((F₂.pi k).base_inv W _)]
        rw [(F₂.pi k).mul_left_inv W _]
        rw [hfa₃_base, ← hb₃W_base, (F₂.pi k).mul_one W b₃W]
      rw [hmul]
      change (F₂.pi k).toPSh.res (C.comp w t) ((F₂.pi k).toPSh.res (C.comp u v) b₃) = _
      rw [← (F₂.pi k).toPSh.res_comp, C.comp_assoc]
  · -- Local injectivity on pi_{k+1}(F)
    intro U a₁ a₂ hb ha
    let a := (F₁.pi k).mul U a₁ ((F₁.pi k).inv U a₂)
    have ha_base : (F₁.pi k).base.app U a = (F₁.pi k).base.app U a₁ :=
      (F₁.pi k).base_mul U a₁ ((F₁.pi k).inv U a₂) (by rw [(F₁.pi k).base_inv, hb])
    have hfa : (M.f.fn k).toPShHom.app U a =
        (F₂.pi k).one U (M.f.f0.app U ((F₁.pi k).base.app U a₁)) := by
      change (M.f.fn k).toPShHom.app U ((F₁.pi k).mul U a₁ ((F₁.pi k).inv U a₂)) = _
      rw [(M.f.fn k).map_mul U a₁ ((F₁.pi k).inv U a₂) (by rw [(F₁.pi k).base_inv, hb]),
        (M.f.fn k).map_inv, ← ha, (F₂.pi k).mul_right_inv, (M.f.fn k).comm_base]
    have hi_base : (E₁.pi k).base.app U ((S₁.i.fn k).toPShHom.app U a) =
        (E₁.pi k).base.app U ((E₁.pi k).one U (S₁.i.f0.app U ((F₁.pi k).base.app U a₁))) := by
      rw [(S₁.i.fn k).comm_base, (E₁.pi k).base_one, ha_base]
    have hi_g : (M.g.fn k).toPShHom.app U ((S₁.i.fn k).toPShHom.app U a) =
        (M.g.fn k).toPShHom.app U ((E₁.pi k).one U (S₁.i.f0.app U ((F₁.pi k).base.app U a₁))) := by
      rw [M.comm_i_fn, hfa, (S₂.i.fn k).map_one, (M.g.fn k).map_one, M.comm_i_f0]
    apply C.cov_trans _ _ ((hg.2 k).2 U _ _ hi_base hi_g)
    intro V u hu
    have hiV : (S₁.i.fn k).toPShHom.app V ((F₁.pi k).toPSh.res u a) =
        (E₁.pi k).one V (S₁.i.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res u a))) := by
      rw [(S₁.i.fn k).toPShHom.nat, hu, (E₁.pi k).res_one, (F₁.pi k).base.nat, ha_base, S₁.i.f0.nat]
    obtain ⟨b₁, hb₁, hconn₁⟩ := (S₁.exact_F k V ((F₁.pi k).toPSh.res u a)).mp hiV
    have hconn₂ : S₂.conn k V (M.f.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res u a)))
        ((M.h.fn (k + 1)).toPShHom.app V b₁)
        (by rw [(M.h.fn (k + 1)).comm_base, hb₁, M.h.map_pt0]) =
        (F₂.pi k).one V (M.f.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res u a))) := by
      rw [← M.comm_conn k V _ b₁ hb₁, hconn₁, (M.f.fn k).toPShHom.nat, hfa, (F₂.pi k).res_one,
        (F₁.pi k).base.nat, ha_base, M.f.f0.nat]
    obtain ⟨e₂, he₂_base, he₂_p⟩ := (S₂.exact_B k V _ _ _).mp hconn₂
    have he₂_base' : (E₂.pi (k + 1)).base.app V e₂ =
        M.g.f0.app V (S₁.i.f0.app V ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res u a))) := by
      rw [he₂_base, M.comm_i_f0]
    apply C.cov_trans _ _ ((hg.2 (k + 1)).1 V _ e₂ he₂_base')
    intro W v ⟨e₁, he₁_base, he₁_app⟩
    have hp_base : (B₁.pi (k + 1)).base.app W ((S₁.p.fn (k + 1)).toPShHom.app W e₁) =
        (B₁.pi (k + 1)).base.app W ((B₁.pi (k + 1)).toPSh.res v b₁) := by
      rw [(S₁.p.fn (k + 1)).comm_base, he₁_base, ← S₁.i.f0.nat, S₁.p_comp_i_f0,
        (B₁.pi (k + 1)).base.nat, hb₁, B₁.res_pt0]
    have hp_h : (M.h.fn (k + 1)).toPShHom.app W ((S₁.p.fn (k + 1)).toPShHom.app W e₁) =
        (M.h.fn (k + 1)).toPShHom.app W ((B₁.pi (k + 1)).toPSh.res v b₁) := by
      rw [M.comm_p_fn, he₁_app, (S₂.p.fn (k + 1)).toPShHom.nat, he₂_p, (M.h.fn (k + 1)).toPShHom.nat]
    apply C.cov_trans _ _ ((hh.2 (k + 1)).2 W _ _ hp_base hp_h)
    intro Z w hw
    apply cov_of_all
    intro T t
    have hb₁T : (B₁.pi (k + 1)).base.app T ((B₁.pi (k + 1)).toPSh.res (C.comp v (C.comp w t)) b₁) =
        B₁.pt0 T := by
      rw [(B₁.pi (k + 1)).base.nat, hb₁, B₁.res_pt0]
    have hcomp_a : (F₁.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) a =
        (F₁.pi k).one T ((F₁.pi k).base.app T ((F₁.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)) := by
      rw [(F₁.pi k).toPSh.res_comp, ← hconn₁, S₁.conn_nat]
      have hzero := (S₁.exact_B k T (F₁.pi0.res (C.comp v (C.comp w t)) ((F₁.pi k).base.app V ((F₁.pi k).toPSh.res u a)))
        ((B₁.pi (k + 1)).toPSh.res (C.comp v (C.comp w t)) b₁) hb₁T).mpr
        ⟨(E₁.pi (k + 1)).toPSh.res (C.comp w t) e₁,
          by rw [(E₁.pi (k + 1)).base.nat, he₁_base, ← E₁.pi0.res_comp, S₁.i.f0.nat],
          by rw [(S₁.p.fn (k + 1)).toPShHom.nat, (B₁.pi (k + 1)).toPSh.res_comp, hw,
            ← (B₁.pi (k + 1)).toPSh.res_comp, ← (B₁.pi (k + 1)).toPSh.res_comp]⟩
      rw [hzero, (F₁.pi k).base.nat, ha_base, ← F₁.pi0.res_comp, ← (F₁.pi k).base.nat]
    have hmul_inv : (F₁.pi k).mul T ((F₁.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)
        ((F₁.pi k).inv T ((F₁.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) a₂)) =
        (F₁.pi k).one T ((F₁.pi k).base.app T ((F₁.pi k).toPSh.res (C.comp u (C.comp v (C.comp w t))) a₁)) := by
      rw [← (F₁.pi k).res_inv, ← (F₁.pi k).res_mul _ a₁ ((F₁.pi k).inv U a₂) (by rw [(F₁.pi k).base_inv, hb])]
      exact hcomp_a
    exact eq_of_mul_inv_eq_one (F₁.pi k) (by rw [(F₁.pi k).base.nat, (F₁.pi k).base.nat, hb]) hmul_inv

private theorem kanFibSeq_local_hofib {C : Site} {F F' E B Ftilde Etilde Btilde : HomotopyData C}
    (S₁ : KanFibSeq F' E B) (S₂ : KanFibSeq Ftilde Etilde Btilde)
    (e : HomotopyHom F F') (M : KanFibSeqMap S₁ S₂)
    (he : SecWeakEquiv e) (hg : LocWeakEquiv M.g) (hh : LocWeakEquiv M.h) :
    LocWeakEquiv M.f ∧ LocWeakEquiv (HomotopyHom.comp M.f e) := by
  have hf : LocWeakEquiv M.f :=
    ⟨kanFibSeq_pi0_locBij S₁ S₂ M hg hh, fun k => kanFibSeq_pin_fibLocBij S₁ S₂ M hg hh k⟩
  exact ⟨hf, locWeakEquiv_comp M.f e hf (secWeakEquiv_to_locWeakEquiv e he)⟩

/-! ## Part 4: Concrete non-vacuity and strict separation witness on `pairSite` -/

/-- Trivial group bundle over any presheaf `P`: fiber over each `x` is a singleton `{x}`. -/
private def trivGrpBundle {C : Site} (P : PSh C) : GrpBundle C P where
  toPSh := P
  base := PShHom.id P
  one _ x := x
  mul _ a _ := a
  inv _ a := a
  base_one _ _ := rfl
  base_mul _ _ _ _ := rfl
  base_inv _ _ := rfl
  mul_assoc _ _ _ _ _ _ := rfl
  one_mul _ _ := rfl
  mul_one _ _ := rfl
  mul_left_inv _ _ := rfl
  mul_right_inv _ _ := rfl
  res_one _ _ := rfl
  res_mul _ _ _ _ := rfl
  res_inv _ _ := rfl

private def trivGrpBundleHom {C : Site} {P Q : PSh C} (φ : PShHom P Q) :
    GrpBundleHom (trivGrpBundle P) (trivGrpBundle Q) φ where
  toPShHom := φ
  comm_base _ _ := rfl
  map_one _ _ := rfl
  map_mul _ _ _ _ := rfl
  map_inv _ _ := rfl

private lemma trivGrpBundleHom_fibLocBij {C : Site} {P Q : PSh C} (φ : PShHom P Q) :
    FibLocBij (trivGrpBundleHom φ) := by
  refine ⟨?_, ?_⟩
  · intro U x b hb
    exact cov_of_all (fun V f => ⟨P.res f x, rfl, by
      change φ.app V (P.res f x) = Q.res f b
      rw [φ.nat, ← hb]
      rfl⟩)
  · intro U a₁ a₂ hb _
    have h12 : a₁ = a₂ := hb
    exact cov_of_all (fun _ f => by rw [h12])

/-- Pointed terminal presheaf on `pairSite`. -/
private def ptPSh : PSh pairSite where
  val _ := Unit
  res _ _ := ()
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

/-- Constant `Bool` presheaf on `pairSite`. -/
private def constBoolPSh : PSh pairSite where
  val _ := Bool
  res _ b := b
  res_id _ _ := rfl
  res_comp _ _ _ := rfl

/-- Carrier family for `openCoverPSh`: `Bool` on opens `0, 1` and `Unit` on `2`. -/
private def openCoverVal : Fin 3 → Type
  | ⟨0, _⟩ => Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Unit

private def openCoverRes : ∀ {U V : Fin 3}, pairSite.Hom V U → openCoverVal U → openCoverVal V
  | ⟨0, _⟩, ⟨0, _⟩, _, x => x
  | ⟨1, _⟩, ⟨1, _⟩, _, x => x
  | ⟨2, _⟩, ⟨0, _⟩, _, _ => false
  | ⟨2, _⟩, ⟨1, _⟩, _, _ => false
  | ⟨2, _⟩, ⟨2, _⟩, _, _ => ()
  | ⟨0, _⟩, ⟨1, _⟩, f, _ => False.elim (by rcases f.down with h | h <;> cases h)
  | ⟨0, _⟩, ⟨2, _⟩, f, _ => False.elim (by rcases f.down with h | h <;> cases h)
  | ⟨1, _⟩, ⟨0, _⟩, f, _ => False.elim (by rcases f.down with h | h <;> cases h)
  | ⟨1, _⟩, ⟨2, _⟩, f, _ => False.elim (by rcases f.down with h | h <;> cases h)

/-- Presheaf on `pairSite` with `Bool` on opens `0, 1` and `Unit` on `2`. -/
private def openCoverPSh : PSh pairSite where
  val := openCoverVal
  res := openCoverRes
  res_id U x := by
    match U with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => cases x; rfl
  res_comp {U V W} f g x := by
    match U, V, W with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨0, _⟩, ⟨2, _⟩, _ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨0, _⟩, _ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨2, _⟩, _ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by rcases g.down with h | h <;> cases h)

private def ptData : HomotopyData pairSite where
  pi0 := ptPSh
  pt0 _ := ()
  res_pt0 _ := rfl
  pi _ := trivGrpBundle ptPSh

private def constBoolData : HomotopyData pairSite where
  pi0 := constBoolPSh
  pt0 _ := false
  res_pt0 _ := rfl
  pi _ := trivGrpBundle constBoolPSh

private def openCoverPt0 : ∀ U : Fin 3, openCoverVal U
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => ()

private def openCoverData : HomotopyData pairSite where
  pi0 := openCoverPSh
  pt0 := openCoverPt0
  res_pt0 {U V} f := by
    match U, V with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
  pi _ := trivGrpBundle openCoverPSh

private def openCoverToBoolApp : ∀ U : Fin 3, openCoverVal U → Bool
  | ⟨0, _⟩, b => b
  | ⟨1, _⟩, b => b
  | ⟨2, _⟩, _ => false

private def openCoverToConstBool0 : PShHom openCoverPSh constBoolPSh where
  app := openCoverToBoolApp
  nat {U V} f x := by
    match U, V with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl
    | ⟨2, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (by rcases f.down with h | h <;> cases h)

private def openCoverToConstBool : HomotopyHom openCoverData constBoolData where
  f0 := openCoverToConstBool0
  map_pt0 U := by
    match U with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  fn _ := trivGrpBundleHom openCoverToConstBool0

private def trivKanFibSeq {C : Site} (X : HomotopyData C)
    (P : HomotopyData C)
    (hXpi : ∀ k U (a : (X.pi k).toPSh.val U), a = (X.pi k).one U ((X.pi k).base.app U a))
    (hPpi : ∀ k U (b : (P.pi k).toPSh.val U), b = (P.pi k).one U (P.pt0 U)) :
    KanFibSeq X X P where
  i := {
    f0 := PShHom.id X.pi0
    map_pt0 := fun _ => rfl
    fn := fun _ => {
      toPShHom := PShHom.id _
      comm_base := fun _ _ => rfl
      map_one := fun _ _ => rfl
      map_mul := fun _ _ _ _ => rfl
      map_inv := fun _ _ => rfl
    }
  }
  p := {
    f0 := {
      app := fun U _ => P.pt0 U
      nat := fun f _ => (P.res_pt0 f).symm
    }
    map_pt0 := fun _ => rfl
    fn := fun k => {
      toPShHom := {
        app := fun U _ => (P.pi k).one U (P.pt0 U)
        nat := fun f _ => by rw [(P.pi k).res_one, P.res_pt0]
      }
      comm_base := fun U _ => (P.pi k).base_one U (P.pt0 U)
      map_one := fun _ _ => rfl
      map_mul := fun U _ _ _ => by
        change (P.pi k).one U (P.pt0 U) =
          (P.pi k).mul U ((P.pi k).one U (P.pt0 U)) ((P.pi k).one U (P.pt0 U))
        have h := (P.pi k).mul_one U ((P.pi k).one U (P.pt0 U))
        rw [(P.pi k).base_one] at h
        exact h.symm
      map_inv := fun U _ => by
        change (P.pi k).one U (P.pt0 U) = (P.pi k).inv U ((P.pi k).one U (P.pt0 U))
        have h := (P.pi k).mul_left_inv U ((P.pi k).one U (P.pt0 U))
        rw [(P.pi k).base_one] at h
        have h2 := (P.pi k).mul_one U ((P.pi k).inv U ((P.pi k).one U (P.pt0 U)))
        rw [(P.pi k).base_inv, (P.pi k).base_one] at h2
        rw [h2] at h
        exact h.symm
    }
  }
  p_comp_i_f0 _ _ := rfl
  conn k U x _ _ := (X.pi k).one U x
  conn_base k U x _ _ := (X.pi k).base_one U x
  conn_nat k {_ _} f x _ _ := (X.pi k).res_one f x
  conn_one _ _ _ := rfl
  conn_mul k U x _ _ _ _ := by
    have h := (X.pi k).mul_one U ((X.pi k).one U x)
    rw [(X.pi k).base_one] at h
    exact h.symm
  conn_inv k U x _ _ := by
    have h := (X.pi k).mul_left_inv U ((X.pi k).one U x)
    rw [(X.pi k).base_one] at h
    have h2 := (X.pi k).mul_one U ((X.pi k).inv U ((X.pi k).one U x))
    rw [(X.pi k).base_inv, (X.pi k).base_one] at h2
    rw [h2] at h
    exact h.symm
  exact_F k U a := by
    constructor
    · intro _
      refine ⟨(P.pi (k + 1)).one U (P.pt0 U), (P.pi (k + 1)).base_one U (P.pt0 U), ?_⟩
      exact (hXpi k U a).symm
    · intro _
      exact hXpi k U a
  exact_E k U x e he := by
    constructor
    · intro _
      exact ⟨e, he, rfl⟩
    · intro _
      rfl
  exact_B k U x b _ := by
    constructor
    · intro _
      refine ⟨(X.pi (k + 1)).one U x, (X.pi (k + 1)).base_one U x, (hPpi (k + 1) U b).symm⟩
    · intro _
      rfl
  act _ _ _ x := x
  act_nat _ _ _ _ := rfl
  im_eq_ker U e := ⟨fun _ => ⟨e, rfl⟩, fun _ => rfl⟩
  same_im_iff_orbit U x₁ x₂ := by
    constructor
    · intro h
      exact ⟨(P.pi 0).one U (P.pt0 U), (P.pi 0).base_one U (P.pt0 U), h⟩
    · intro ⟨_, _, h⟩
      exact h
  stab_eq_im U x γ _ := by
    constructor
    · intro _
      exact ⟨(X.pi 0).one U x, (X.pi 0).base_one U x, (hPpi 0 U γ).symm⟩
    · intro _
      rfl

private theorem concrete_witness :
    ∃ (F₁ E₁ B₁ F₂ E₂ B₂ : HomotopyData pairSite)
      (S₁ : KanFibSeq F₁ E₁ B₁) (S₂ : KanFibSeq F₂ E₂ B₂)
      (M : KanFibSeqMap S₁ S₂),
      LocWeakEquiv M.g ∧ LocWeakEquiv M.h ∧ LocWeakEquiv M.f ∧ ¬SecWeakEquiv M.g := by
  let S₁ := trivKanFibSeq openCoverData ptData (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  let S₂ := trivKanFibSeq constBoolData ptData (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  let idPt : HomotopyHom ptData ptData := {
    f0 := PShHom.id ptPSh
    map_pt0 := fun _ => rfl
    fn := fun _ => trivGrpBundleHom (PShHom.id ptPSh)
  }
  let M : KanFibSeqMap S₁ S₂ := {
    f := openCoverToConstBool
    g := openCoverToConstBool
    h := idPt
    comm_i_f0 := fun _ _ => rfl
    comm_p_f0 := fun _ _ => rfl
    comm_i_fn := fun _ _ _ => rfl
    comm_p_fn := fun _ _ _ => rfl
    comm_conn := fun _ _ _ _ _ => rfl
    comm_act := fun _ _ _ _ => rfl
  }
  have hloc_g : LocWeakEquiv openCoverToConstBool := by
    refine ⟨⟨?_, ?_⟩, fun _ => trivGrpBundleHom_fibLocBij openCoverToConstBool0⟩
    · intro U b
      match U with
      | ⟨0, _⟩ => exact ⟨b, rfl⟩
      | ⟨1, _⟩ => exact ⟨b, rfl⟩
      | ⟨2, _⟩ => exact ⟨⟨b, rfl⟩, ⟨b, rfl⟩⟩
    · intro U x₁ x₂ hx
      match U with
      | ⟨0, _⟩ =>
        have h12 : x₁ = x₂ := hx
        exact cov_of_all (fun _ f => by rw [h12])
      | ⟨1, _⟩ =>
        have h12 : x₁ = x₂ := hx
        exact cov_of_all (fun _ f => by rw [h12])
      | ⟨2, _⟩ =>
        have h12 : x₁ = x₂ := by cases x₁; cases x₂; rfl
        exact cov_of_all (fun _ f => by rw [h12])
  have hloc_h : LocWeakEquiv idPt := by
    refine ⟨⟨?_, ?_⟩, fun _ => trivGrpBundleHom_fibLocBij (PShHom.id ptPSh)⟩
    · intro U _
      exact cov_of_all (fun _ _ => ⟨(), rfl⟩)
    · intro U _ _ _
      exact cov_of_all (fun _ _ => rfl)
  have hnot_sec : ¬SecWeakEquiv openCoverToConstBool := by
    intro hsec
    obtain ⟨x, hx⟩ := hsec.1.1 ⟨2, by omega⟩ true
    cases hx
  exact ⟨openCoverData, openCoverData, ptData, constBoolData, constBoolData, ptData,
    S₁, S₂, M, hloc_g, hloc_h, hloc_g, hnot_sec⟩

/-! ## Assembly of `main` -/

theorem main_proof : type_of% @OMA.S_mo_356576.main :=
  ⟨fun f hf => secWeakEquiv_to_locWeakEquiv f hf,
   fun g f hg hf => locWeakEquiv_comp g f hg hf,
   fun f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
       hf12 hf23 hf34 hg12 hg23 hg34 hsq1 hsq2 hsq3 hsq4 hα₁ hα₂ hα₄ hα₅ =>
     local_five_lemma f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α₁ α₂ α₃ α₄ α₅
       hf12 hf23 hf34 hg12 hg23 hg34 hsq1 hsq2 hsq3 hsq4 hα₁ hα₂ hα₄ hα₅,
   fun S₁ S₂ e M he hg hh => kanFibSeq_local_hofib S₁ S₂ e M he hg hh,
   concrete_witness⟩

end OMA.P_mo_356576

theorem OMA.solution : type_of% @OMA.S_mo_356576.main :=
  OMA.P_mo_356576.main_proof
