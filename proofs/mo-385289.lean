import OMAStatements.S_mo_385289

namespace OMA.S_mo_385289

/-! ## Section 1: Basic Frame and FrameHom Lemmas -/

private lemma le_sup_left (L : Frame.{0}) (a b : L.Carrier) : L.le a (L.sup a b) :=
  L.le_sSup (Or.inl rfl)

private lemma le_sup_right (L : Frame.{0}) (a b : L.Carrier) : L.le b (L.sup a b) :=
  L.le_sSup (Or.inr rfl)

private lemma sup_le (L : Frame.{0}) {a b c : L.Carrier} (ha : L.le a c) (hb : L.le b c) :
    L.le (L.sup a b) c := by
  apply L.sSup_le
  rintro x (rfl | rfl)
  · exact ha
  · exact hb

private lemma sup_mono (L : Frame.{0}) {a1 a2 b1 b2 : L.Carrier}
    (ha : L.le a1 a2) (hb : L.le b1 b2) : L.le (L.sup a1 b1) (L.sup a2 b2) :=
  sup_le L (L.le_trans ha (le_sup_left L a2 b2)) (L.le_trans hb (le_sup_right L a2 b2))

private lemma sup_comm (L : Frame.{0}) (a b : L.Carrier) : L.sup a b = L.sup b a :=
  L.le_antisymm
    (sup_le L (le_sup_right L b a) (le_sup_left L b a))
    (sup_le L (le_sup_right L a b) (le_sup_left L a b))

private lemma sup_assoc (L : Frame.{0}) (a b c : L.Carrier) :
    L.sup (L.sup a b) c = L.sup a (L.sup b c) :=
  L.le_antisymm
    (sup_le L (sup_le L (le_sup_left L a _) (L.le_trans (le_sup_left L b c) (le_sup_right L a _)))
      (L.le_trans (le_sup_right L b c) (le_sup_right L a _)))
    (sup_le L (L.le_trans (le_sup_left L a b) (le_sup_left L _ c))
      (sup_le L (L.le_trans (le_sup_right L a b) (le_sup_left L _ c)) (le_sup_right L _ c)))

private lemma sup_bot_right (L : Frame.{0}) (a : L.Carrier) : L.sup a L.bot = a :=
  L.le_antisymm (sup_le L (L.le_refl a) (L.bot_le a)) (le_sup_left L a L.bot)

private lemma sup_bot_left (L : Frame.{0}) (a : L.Carrier) : L.sup L.bot a = a := by
  rw [sup_comm, sup_bot_right]

private lemma sup_top_right (L : Frame.{0}) (a : L.Carrier) : L.sup a L.top = L.top :=
  L.le_antisymm (L.le_top _) (le_sup_right L a L.top)

private lemma sup_top_left (L : Frame.{0}) (a : L.Carrier) : L.sup L.top a = L.top := by
  rw [sup_comm, sup_top_right]

private lemma inf_comm (L : Frame.{0}) (a b : L.Carrier) : L.inf a b = L.inf b a :=
  L.le_antisymm
    (L.le_inf (L.inf_le_right a b) (L.inf_le_left a b))
    (L.le_inf (L.inf_le_right b a) (L.inf_le_left b a))

private lemma inf_mono (L : Frame.{0}) {a1 a2 b1 b2 : L.Carrier}
    (ha : L.le a1 a2) (hb : L.le b1 b2) : L.le (L.inf a1 b1) (L.inf a2 b2) :=
  L.le_inf (L.le_trans (L.inf_le_left a1 b1) ha) (L.le_trans (L.inf_le_right a1 b1) hb)

private lemma inf_top_right (L : Frame.{0}) (a : L.Carrier) : L.inf a L.top = a :=
  L.le_antisymm (L.inf_le_left a L.top) (L.le_inf (L.le_refl a) (L.le_top a))

private lemma inf_bot_right (L : Frame.{0}) (a : L.Carrier) : L.inf a L.bot = L.bot :=
  L.le_antisymm (L.inf_le_right a L.bot) (L.bot_le _)

private lemma inf_bot_left (L : Frame.{0}) (a : L.Carrier) : L.inf L.bot a = L.bot := by
  rw [inf_comm, inf_bot_right]

private lemma inf_eq_left_of_le (L : Frame.{0}) {a b : L.Carrier} (h : L.le a b) :
    L.inf a b = a :=
  L.le_antisymm (L.inf_le_left a b) (L.le_inf (L.le_refl a) h)

private lemma inf_sup_left (L : Frame.{0}) (a b c : L.Carrier) :
    L.inf a (L.sup b c) = L.sup (L.inf a b) (L.inf a c) := by
  unfold Frame.sup
  rw [L.inf_sSup]
  apply L.le_antisymm
  · apply L.sSup_le
    rintro _ ⟨s, rfl | rfl, rfl⟩
    · exact le_sup_left L _ _
    · exact le_sup_right L _ _
  · apply sup_le L
    · exact L.le_sSup ⟨b, Or.inl rfl, rfl⟩
    · exact L.le_sSup ⟨c, Or.inr rfl, rfl⟩

private lemma inf_sup_right (L : Frame.{0}) (a b c : L.Carrier) :
    L.inf (L.sup a b) c = L.sup (L.inf a c) (L.inf b c) := by
  rw [inf_comm, inf_sup_left, inf_comm L c a, inf_comm L c b]

private lemma listSup_append (L : Frame.{0}) (F G : List L.Carrier) :
    L.listSup (F ++ G) = L.sup (L.listSup F) (L.listSup G) := by
  induction F with
  | nil => simp [Frame.listSup, sup_bot_left]
  | cons a F ih =>
    simp [Frame.listSup, ih, sup_assoc]

private lemma listSup_le (L : Frame.{0}) {F : List L.Carrier} {b : L.Carrier}
    (h : ∀ x ∈ F, L.le x b) : L.le (L.listSup F) b := by
  induction F with
  | nil => exact L.bot_le b
  | cons a F ih =>
    exact sup_le L (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

private lemma inf_listSup (L : Frame.{0}) (a : L.Carrier) (F : List L.Carrier) :
    L.inf a (L.listSup F) = L.listSup (F.map (L.inf a)) := by
  induction F with
  | nil => exact inf_bot_right L a
  | cons b F ih =>
    change L.inf a (L.sup b (L.listSup F)) = L.sup (L.inf a b) (L.listSup (F.map (L.inf a)))
    rw [inf_sup_left, ih]

private lemma frameHom_ext {L M : Frame.{0}} {f g : FrameHom L M}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g
  simp only [FrameHom.mk.injEq]
  exact funext h

private def frameHom_id (L : Frame.{0}) : FrameHom L L where
  toFun := fun x => x
  map_top := rfl
  map_inf := fun _ _ => rfl
  map_sSup := fun S => by
    apply L.le_antisymm
    · apply L.sSup_le
      intro a ha
      exact L.le_sSup ⟨a, ha, rfl⟩
    · apply L.sSup_le
      rintro _ ⟨a, ha, rfl⟩
      exact L.le_sSup ha

private lemma frameHom_map_mono {L M : Frame.{0}} (f : FrameHom L M) {a b : L.Carrier}
    (h : L.le a b) : M.le (f.toFun a) (f.toFun b) := by
  have hinf : L.inf a b = a := inf_eq_left_of_le L h
  have h1 : M.inf (f.toFun a) (f.toFun b) = f.toFun a := by
    rw [← f.map_inf, hinf]
  rw [← h1]
  exact M.inf_le_right _ _

private lemma frameHom_map_bot {L M : Frame.{0}} (f : FrameHom L M) :
    f.toFun L.bot = M.bot := by
  have hbot : L.bot = L.sSup (fun _ => False) :=
    L.le_antisymm (L.bot_le _) (L.sSup_le (fun _ h => False.elim h))
  rw [hbot, f.map_sSup]
  apply M.le_antisymm
  · apply M.sSup_le
    rintro _ ⟨_, h, _⟩
    exact False.elim h
  · exact M.bot_le _

private lemma frameHom_map_sup {L M : Frame.{0}} (f : FrameHom L M) (a b : L.Carrier) :
    f.toFun (L.sup a b) = M.sup (f.toFun a) (f.toFun b) := by
  unfold Frame.sup
  rw [f.map_sSup]
  apply M.le_antisymm
  · apply M.sSup_le
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · exact le_sup_left M _ _
    · exact le_sup_right M _ _
  · apply sup_le M
    · exact M.le_sSup ⟨a, Or.inl rfl, rfl⟩
    · exact M.le_sSup ⟨b, Or.inr rfl, rfl⟩

private lemma frameHom_map_listSup {L M : Frame.{0}} (f : FrameHom L M) (F : List L.Carrier) :
    f.toFun (L.listSup F) = M.listSup (F.map f.toFun) := by
  induction F with
  | nil => exact frameHom_map_bot f
  | cons a F ih =>
    change f.toFun (L.sup a (L.listSup F)) = M.sup (f.toFun a) (M.listSup (F.map f.toFun))
    rw [frameHom_map_sup, ih]

private lemma frameHom_map_ratherBelow {L M : Frame.{0}} (f : FrameHom L M) {a b : L.Carrier}
    (h : L.RatherBelow a b) : M.RatherBelow (f.toFun a) (f.toFun b) := by
  obtain ⟨c, hinf, hsup⟩ := h
  refine ⟨f.toFun c, ?_, ?_⟩
  · rw [← f.map_inf, hinf, frameHom_map_bot]
  · rw [← frameHom_map_sup, hsup, f.map_top]

private lemma frameHom_map_reallyBelow {L M : Frame.{0}} (f : FrameHom L M) {a b : L.Carrier}
    (h : L.ReallyBelow a b) : M.ReallyBelow (f.toFun a) (f.toFun b) := by
  obtain ⟨R, hab, hrb, hint⟩ := h
  refine ⟨fun u v => ∃ x y, R x y ∧ u = f.toFun x ∧ v = f.toFun y,
    ⟨a, b, hab, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    exact frameHom_map_ratherBelow f (hrb x y hxy)
  · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hint x y hxy
    exact ⟨f.toFun z, ⟨x, z, hxz, rfl, rfl⟩, ⟨z, y, hzy, rfl, rfl⟩⟩

/-! ## Section 2: RatherBelow and ReallyBelow Calculus -/

private lemma ratherBelow_le (L : Frame.{0}) {a b : L.Carrier} (h : L.RatherBelow a b) :
    L.le a b := by
  obtain ⟨c, hinf, hsup⟩ := h
  have h1 : a = L.inf a (L.sup b c) := by rw [hsup, inf_top_right]
  rw [h1, inf_sup_left, hinf, sup_bot_right]
  exact L.inf_le_right a b

private lemma ratherBelow_mono (L : Frame.{0}) {a1 a2 b1 b2 : L.Carrier}
    (ha : L.le a1 a2) (hr : L.RatherBelow a2 b1) (hb : L.le b1 b2) :
    L.RatherBelow a1 b2 := by
  obtain ⟨c, hinf, hsup⟩ := hr
  refine ⟨c, ?_, ?_⟩
  · apply L.le_antisymm
    · rw [← hinf]
      exact inf_mono L ha (L.le_refl c)
    · exact L.bot_le _
  · apply L.le_antisymm (L.le_top _)
    rw [← hsup]
    exact sup_mono L hb (L.le_refl c)

private lemma ratherBelow_bot (L : Frame.{0}) (a : L.Carrier) : L.RatherBelow L.bot a :=
  ⟨L.top, inf_bot_left L L.top, sup_top_right L a⟩

private lemma ratherBelow_top (L : Frame.{0}) (a : L.Carrier) : L.RatherBelow a L.top :=
  ⟨L.bot, inf_bot_right L a, sup_top_left L L.bot⟩

private lemma ratherBelow_inf (L : Frame.{0}) {a1 b1 a2 b2 : L.Carrier}
    (h1 : L.RatherBelow a1 b1) (h2 : L.RatherBelow a2 b2) :
    L.RatherBelow (L.inf a1 a2) (L.inf b1 b2) := by
  obtain ⟨c1, hinf1, hsup1⟩ := h1
  obtain ⟨c2, hinf2, hsup2⟩ := h2
  refine ⟨L.sup c1 c2, ?_, ?_⟩
  · rw [inf_sup_left]
    have e1 : L.inf (L.inf a1 a2) c1 = L.bot := by
      apply L.le_antisymm _ (L.bot_le _)
      rw [← hinf1]
      exact inf_mono L (L.inf_le_left a1 a2) (L.le_refl c1)
    have e2 : L.inf (L.inf a1 a2) c2 = L.bot := by
      apply L.le_antisymm _ (L.bot_le _)
      rw [← hinf2]
      exact inf_mono L (L.inf_le_right a1 a2) (L.le_refl c2)
    rw [e1, e2, sup_bot_right]
  · apply L.le_antisymm (L.le_top _)
    have htop : L.inf (L.sup b1 c1) (L.sup b2 c2) = L.top := by
      rw [hsup1, hsup2, inf_top_right]
    rw [← htop, inf_sup_right, inf_sup_left, inf_sup_left]
    refine sup_le L (sup_le L (le_sup_left L _ _) ?_) (sup_le L ?_ ?_)
    · exact L.le_trans (L.inf_le_right b1 c2)
        (L.le_trans (le_sup_right L c1 c2) (le_sup_right L _ _))
    · exact L.le_trans (L.inf_le_left c1 b2)
        (L.le_trans (le_sup_left L c1 c2) (le_sup_right L _ _))
    · exact L.le_trans (L.inf_le_left c1 c2)
        (L.le_trans (le_sup_left L c1 c2) (le_sup_right L _ _))

private lemma ratherBelow_sup (L : Frame.{0}) {a1 b1 a2 b2 : L.Carrier}
    (h1 : L.RatherBelow a1 b1) (h2 : L.RatherBelow a2 b2) :
    L.RatherBelow (L.sup a1 a2) (L.sup b1 b2) := by
  obtain ⟨c1, hinf1, hsup1⟩ := h1
  obtain ⟨c2, hinf2, hsup2⟩ := h2
  refine ⟨L.inf c1 c2, ?_, ?_⟩
  · rw [inf_sup_right]
    have e1 : L.inf a1 (L.inf c1 c2) = L.bot := by
      apply L.le_antisymm _ (L.bot_le _)
      rw [← hinf1]
      exact inf_mono L (L.le_refl a1) (L.inf_le_left c1 c2)
    have e2 : L.inf a2 (L.inf c1 c2) = L.bot := by
      apply L.le_antisymm _ (L.bot_le _)
      rw [← hinf2]
      exact inf_mono L (L.le_refl a2) (L.inf_le_right c1 c2)
    rw [e1, e2, sup_bot_right]
  · apply L.le_antisymm (L.le_top _)
    have htop : L.inf (L.sup b1 c1) (L.sup b2 c2) = L.top := by
      rw [hsup1, hsup2, inf_top_right]
    rw [← htop, inf_sup_right, inf_sup_left, inf_sup_left]
    refine sup_le L (sup_le L ?_ ?_) (sup_le L ?_ ?_)
    · exact L.le_trans (L.inf_le_left b1 b2)
        (L.le_trans (le_sup_left L b1 b2) (le_sup_left L _ _))
    · exact L.le_trans (L.inf_le_left b1 c2)
        (L.le_trans (le_sup_left L b1 b2) (le_sup_left L _ _))
    · exact L.le_trans (L.inf_le_right c1 b2)
        (L.le_trans (le_sup_right L b1 b2) (le_sup_left L _ _))
    · exact le_sup_right L _ _

private lemma reallyBelow_ratherBelow (L : Frame.{0}) {a b : L.Carrier}
    (h : L.ReallyBelow a b) : L.RatherBelow a b := by
  obtain ⟨R, hab, hrb, _⟩ := h
  exact hrb a b hab

private lemma reallyBelow_le (L : Frame.{0}) {a b : L.Carrier}
    (h : L.ReallyBelow a b) : L.le a b :=
  ratherBelow_le L (reallyBelow_ratherBelow L h)

private lemma reallyBelow_interp (L : Frame.{0}) {a b : L.Carrier}
    (h : L.ReallyBelow a b) : ∃ c, L.ReallyBelow a c ∧ L.ReallyBelow c b := by
  obtain ⟨R, hab, hrb, hint⟩ := h
  obtain ⟨c, hac, hcb⟩ := hint a b hab
  exact ⟨c, ⟨R, hac, hrb, hint⟩, ⟨R, hcb, hrb, hint⟩⟩

private lemma reallyBelow_mono (L : Frame.{0}) {a1 a2 b1 b2 : L.Carrier}
    (ha : L.le a1 a2) (hr : L.ReallyBelow a2 b1) (hb : L.le b1 b2) :
    L.ReallyBelow a1 b2 := by
  obtain ⟨R, hab, hrb, hint⟩ := hr
  refine ⟨fun u v => ∃ x y, L.le u x ∧ R x y ∧ L.le y v,
    ⟨a2, b1, ha, hab, hb⟩, ?_, ?_⟩
  · rintro u v ⟨x, y, hux, hxy, hyv⟩
    exact ratherBelow_mono L hux (hrb x y hxy) hyv
  · rintro u v ⟨x, y, hux, hxy, hyv⟩
    obtain ⟨z, hxz, hzy⟩ := hint x y hxy
    exact ⟨z, ⟨x, z, hux, hxz, L.le_refl z⟩, ⟨z, y, L.le_refl z, hzy, hyv⟩⟩

private lemma reallyBelow_bot (L : Frame.{0}) (a : L.Carrier) : L.ReallyBelow L.bot a := by
  refine ⟨fun u v => u = L.bot ∧ (v = L.bot ∨ v = a), ⟨rfl, Or.inr rfl⟩, ?_, ?_⟩
  · rintro u v ⟨rfl, _⟩
    exact ratherBelow_bot L v
  · rintro u v ⟨rfl, hv⟩
    exact ⟨L.bot, ⟨rfl, Or.inl rfl⟩, ⟨rfl, hv⟩⟩

private lemma reallyBelow_top (L : Frame.{0}) (a : L.Carrier) : L.ReallyBelow a L.top := by
  refine ⟨fun u v => (u = a ∨ u = L.top) ∧ v = L.top, ⟨Or.inl rfl, rfl⟩, ?_, ?_⟩
  · rintro u v ⟨_, rfl⟩
    exact ratherBelow_top L u
  · rintro u v ⟨hu, rfl⟩
    exact ⟨L.top, ⟨hu, rfl⟩, ⟨Or.inr rfl, rfl⟩⟩

private lemma reallyBelow_inf (L : Frame.{0}) {a1 b1 a2 b2 : L.Carrier}
    (h1 : L.ReallyBelow a1 b1) (h2 : L.ReallyBelow a2 b2) :
    L.ReallyBelow (L.inf a1 a2) (L.inf b1 b2) := by
  obtain ⟨R1, h1ab, h1rb, h1int⟩ := h1
  obtain ⟨R2, h2ab, h2rb, h2int⟩ := h2
  refine ⟨fun u v => ∃ x1 y1 x2 y2, R1 x1 y1 ∧ R2 x2 y2 ∧ u = L.inf x1 x2 ∧ v = L.inf y1 y2,
    ⟨a1, b1, a2, b2, h1ab, h2ab, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x1, y1, x2, y2, hr1, hr2, rfl, rfl⟩
    exact ratherBelow_inf L (h1rb x1 y1 hr1) (h2rb x2 y2 hr2)
  · rintro _ _ ⟨x1, y1, x2, y2, hr1, hr2, rfl, rfl⟩
    obtain ⟨z1, hx1, hy1⟩ := h1int x1 y1 hr1
    obtain ⟨z2, hx2, hy2⟩ := h2int x2 y2 hr2
    exact ⟨L.inf z1 z2,
      ⟨x1, z1, x2, z2, hx1, hx2, rfl, rfl⟩,
      ⟨z1, y1, z2, y2, hy1, hy2, rfl, rfl⟩⟩

private lemma reallyBelow_sup (L : Frame.{0}) {a1 b1 a2 b2 : L.Carrier}
    (h1 : L.ReallyBelow a1 b1) (h2 : L.ReallyBelow a2 b2) :
    L.ReallyBelow (L.sup a1 a2) (L.sup b1 b2) := by
  obtain ⟨R1, h1ab, h1rb, h1int⟩ := h1
  obtain ⟨R2, h2ab, h2rb, h2int⟩ := h2
  refine ⟨fun u v => ∃ x1 y1 x2 y2, R1 x1 y1 ∧ R2 x2 y2 ∧ u = L.sup x1 x2 ∧ v = L.sup y1 y2,
    ⟨a1, b1, a2, b2, h1ab, h2ab, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x1, y1, x2, y2, hr1, hr2, rfl, rfl⟩
    exact ratherBelow_sup L (h1rb x1 y1 hr1) (h2rb x2 y2 hr2)
  · rintro _ _ ⟨x1, y1, x2, y2, hr1, hr2, rfl, rfl⟩
    obtain ⟨z1, hx1, hy1⟩ := h1int x1 y1 hr1
    obtain ⟨z2, hx2, hy2⟩ := h2int x2 y2 hr2
    exact ⟨L.sup z1 z2,
      ⟨x1, z1, x2, z2, hx1, hx2, rfl, rfl⟩,
      ⟨z1, y1, z2, y2, hy1, hy2, rfl, rfl⟩⟩

/-- Key constructive duality lemma: if `R` is an interpolative subrelation of `RatherBelow`,
and `R x y`, `y ⊓ u = ⊥`, `x ⊔ v = ⊤`, then `u ≺≺ v`. -/
private lemma reallyBelow_of_complement (L : Frame.{0})
    (R : L.Carrier → L.Carrier → Prop)
    (hrb : ∀ x y, R x y → L.RatherBelow x y)
    (hint : ∀ x y, R x y → ∃ z, R x z ∧ R z y)
    {x y u v : L.Carrier} (hxy : R x y) (hinf : L.inf y u = L.bot) (hsup : L.sup x v = L.top) :
    L.ReallyBelow u v := by
  refine ⟨fun p q => ∃ a b, R a b ∧ L.inf b p = L.bot ∧ L.sup a q = L.top,
    ⟨x, y, hxy, hinf, hsup⟩, ?_, ?_⟩
  · rintro p q ⟨a, b, hab, hbp, haq⟩
    refine ⟨a, ?_, ?_⟩
    · apply L.le_antisymm _ (L.bot_le _)
      rw [← hbp, inf_comm L p a]
      exact inf_mono L (ratherBelow_le L (hrb a b hab)) (L.le_refl p)
    · rw [sup_comm, haq]
  · rintro p q ⟨a, b, hab, hbp, haq⟩
    obtain ⟨z1, haz1, hz1b⟩ := hint a b hab
    obtain ⟨z2, hz1z2, hz2b⟩ := hint z1 b hz1b
    obtain ⟨w, hw_inf, hw_sup⟩ := hrb z1 z2 hz1z2
    exact ⟨w, ⟨z2, b, hz2b, hbp, hw_sup⟩, ⟨a, z1, haz1, hw_inf, haq⟩⟩

/-! ## Section 3: Banaschewski-Mulvey Stone-Cech Compactification `betaFrame` -/

private structure CRIdeal (L : Frame.{0}) where
  mem : L.Carrier → Prop
  bot_mem : mem L.bot
  down : ∀ {a b}, L.le a b → mem b → mem a
  sup_mem : ∀ {a b}, mem a → mem b → mem (L.sup a b)
  cr : ∀ a, mem a → ∃ b, mem b ∧ L.ReallyBelow a b

private lemma crIdeal_ext {L : Frame.{0}} {I J : CRIdeal L}
    (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  cases I; cases J
  simp only [CRIdeal.mk.injEq]
  exact funext fun a => propext (h a)

private lemma crIdeal_listSup_mem {L : Frame.{0}} (I : CRIdeal L) (F : List L.Carrier)
    (hF : ∀ a ∈ F, I.mem a) : I.mem (L.listSup F) := by
  induction F with
  | nil => exact I.bot_mem
  | cons a F ih =>
    exact I.sup_mem (hF a (List.Mem.head _)) (ih (fun x hx => hF x (List.Mem.tail _ hx)))

private def betaTop (L : Frame.{0}) : CRIdeal L where
  mem := fun _ => True
  bot_mem := trivial
  down := fun _ _ => trivial
  sup_mem := fun _ _ => trivial
  cr := fun a _ => ⟨L.top, trivial, reallyBelow_top L a⟩

private def betaBot (L : Frame.{0}) : CRIdeal L where
  mem := fun a => a = L.bot
  bot_mem := rfl
  down := fun h hb => L.le_antisymm (hb ▸ h) (L.bot_le _)
  sup_mem := fun ha hb => by rw [ha, hb, sup_bot_right]
  cr := fun a ha => ⟨L.bot, rfl, ha ▸ reallyBelow_bot L L.bot⟩

private def betaInf (L : Frame.{0}) (I J : CRIdeal L) : CRIdeal L where
  mem := fun a => I.mem a ∧ J.mem a
  bot_mem := ⟨I.bot_mem, J.bot_mem⟩
  down := fun h ⟨hi, hj⟩ => ⟨I.down h hi, J.down h hj⟩
  sup_mem := fun ⟨hi1, hj1⟩ ⟨hi2, hj2⟩ => ⟨I.sup_mem hi1 hi2, J.sup_mem hj1 hj2⟩
  cr := fun a ⟨hi, hj⟩ => by
    obtain ⟨b1, hb1, hr1⟩ := I.cr a hi
    obtain ⟨b2, hb2, hr2⟩ := J.cr a hj
    refine ⟨L.inf b1 b2, ⟨I.down (L.inf_le_left b1 b2) hb1, J.down (L.inf_le_right b1 b2) hb2⟩, ?_⟩
    have hinf := reallyBelow_inf L hr1 hr2
    exact reallyBelow_mono L (L.le_inf (L.le_refl a) (L.le_refl a)) hinf (L.le_refl _)

private lemma list_cr_lift (L : Frame.{0}) (S : CRIdeal L → Prop) (F : List L.Carrier)
    (hF : ∀ a ∈ F, ∃ I, S I ∧ I.mem a) :
    ∃ G : List L.Carrier, (∀ b ∈ G, ∃ I, S I ∧ I.mem b) ∧
      L.ReallyBelow (L.listSup F) (L.listSup G) := by
  induction F with
  | nil =>
    exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), reallyBelow_bot L L.bot⟩
  | cons a F ih =>
    obtain ⟨I, hSI, haI⟩ := hF a (List.Mem.head _)
    obtain ⟨b, hbI, hab⟩ := I.cr a haI
    obtain ⟨G, hG, hFG⟩ := ih (fun x hx => hF x (List.Mem.tail _ hx))
    refine ⟨b :: G, ?_, reallyBelow_sup L hab hFG⟩
    intro c hc
    cases hc with
    | head => exact ⟨I, hSI, hbI⟩
    | tail _ hc' => exact hG c hc'

private def betaSup (L : Frame.{0}) (S : CRIdeal L → Prop) : CRIdeal L where
  mem := fun x => ∃ F : List L.Carrier, (∀ a ∈ F, ∃ I, S I ∧ I.mem a) ∧ L.le x (L.listSup F)
  bot_mem := ⟨[], fun _ h => False.elim (List.not_mem_nil h), L.bot_le _⟩
  down := fun h ⟨F, hF, hx⟩ => ⟨F, hF, L.le_trans h hx⟩
  sup_mem := fun ⟨F1, hF1, hx1⟩ ⟨F2, hF2, hx2⟩ => by
    refine ⟨F1 ++ F2, ?_, ?_⟩
    · intro a ha
      cases List.mem_append.mp ha with
      | inl h1 => exact hF1 a h1
      | inr h2 => exact hF2 a h2
    · rw [listSup_append]
      exact sup_mono L hx1 hx2
  cr := fun x ⟨F, hF, hx⟩ => by
    obtain ⟨G, hG, hFG⟩ := list_cr_lift L S F hF
    exact ⟨L.listSup G, ⟨G, hG, L.le_refl _⟩, reallyBelow_mono L hx hFG (L.le_refl _)⟩

private def betaFrame (L : Frame.{0}) : Frame.{0} where
  Carrier := CRIdeal L
  le := fun I J => ∀ a, I.mem a → J.mem a
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 a ha => h2 a (h1 a ha)
  le_antisymm := fun h1 h2 => crIdeal_ext fun a => ⟨h1 a, h2 a⟩
  top := betaTop L
  le_top := fun _ _ _ => trivial
  bot := betaBot L
  bot_le := fun I a ha => ha ▸ I.bot_mem
  inf := betaInf L
  inf_le_left := fun _ _ _ h => h.1
  inf_le_right := fun _ _ _ h => h.2
  le_inf := fun h1 h2 a ha => ⟨h1 a ha, h2 a ha⟩
  sSup := betaSup L
  le_sSup := fun hS a ha =>
    ⟨[a], fun x hx => by
      cases hx with
      | head => exact ⟨_, hS, ha⟩
      | tail _ h' => exact False.elim (List.not_mem_nil h'),
     le_sup_left L a L.bot⟩
  sSup_le := fun {_ J} h a ⟨F, hF, ha⟩ =>
    J.down ha (crIdeal_listSup_mem J F (fun x hx => by
      obtain ⟨I, hSI, hxI⟩ := hF x hx
      exact h I hSI x hxI))
  inf_sSup := fun I S => by
    apply crIdeal_ext
    intro x
    constructor
    · rintro ⟨hxI, F, hF, hxF⟩
      refine ⟨F.map (L.inf x), ?_, ?_⟩
      · intro y hy
        obtain ⟨a, haF, rfl⟩ := List.mem_map.mp hy
        obtain ⟨J, hSJ, haJ⟩ := hF a haF
        exact ⟨betaInf L I J, ⟨J, hSJ, rfl⟩,
          I.down (L.inf_le_left x a) hxI, J.down (L.inf_le_right x a) haJ⟩
      · rw [← inf_listSup L x F]
        exact L.le_inf (L.le_refl x) hxF
    · rintro ⟨F, hF, hxF⟩
      constructor
      · apply I.down hxF
        apply crIdeal_listSup_mem I F
        intro a haF
        obtain ⟨K, ⟨J, _, rfl⟩, haK⟩ := hF a haF
        exact haK.1
      · refine ⟨F, ?_, hxF⟩
        intro a haF
        obtain ⟨K, ⟨J, hSJ, rfl⟩, haK⟩ := hF a haF
        exact ⟨J, hSJ, haK.2⟩

private lemma betaFrame_isCompact (L : Frame.{0}) : (betaFrame L).IsCompact := by
  intro S hS
  have htop : (betaSup L S).mem L.top := by
    change ((betaFrame L).sSup S).mem L.top
    rw [hS]
    trivial
  obtain ⟨F, hF, htopF⟩ := htop
  have hbuild : ∀ G : List L.Carrier, (∀ a ∈ G, ∃ I, S I ∧ I.mem a) →
      ∃ H : List (CRIdeal L), (∀ I ∈ H, S I) ∧ ((betaFrame L).listSup H).mem (L.listSup G) := by
    intro G
    induction G with
    | nil =>
      intro _
      exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | cons a G ih =>
      intro hG
      obtain ⟨I, hSI, haI⟩ := hG a (List.Mem.head _)
      obtain ⟨H, hH, hmemG⟩ := ih (fun x hx => hG x (List.Mem.tail _ hx))
      refine ⟨I :: H, ?_, ?_⟩
      · intro J hJ
        cases hJ with
        | head => exact hSI
        | tail _ hJ' => exact hH J hJ'
      · change ((betaFrame L).sup I ((betaFrame L).listSup H)).mem (L.sup a (L.listSup G))
        have hI : ((betaFrame L).sup I ((betaFrame L).listSup H)).mem a :=
          le_sup_left (betaFrame L) I _ a haI
        have hHG : ((betaFrame L).sup I ((betaFrame L).listSup H)).mem (L.listSup G) :=
          le_sup_right (betaFrame L) I _ (L.listSup G) hmemG
        exact ((betaFrame L).sup I ((betaFrame L).listSup H)).sup_mem hI hHG
  obtain ⟨H, hH, hmemF⟩ := hbuild F hF
  refine ⟨H, hH, ?_⟩
  apply (betaFrame L).le_antisymm ((betaFrame L).le_top _)
  intro x _
  exact ((betaFrame L).listSup H).down (L.le_trans (L.le_top x) htopF) hmemF

private def principalCR (L : Frame.{0}) (a : L.Carrier) : CRIdeal L where
  mem := fun x => L.ReallyBelow x a
  bot_mem := reallyBelow_bot L a
  down := fun h hb => reallyBelow_mono L h hb (L.le_refl a)
  sup_mem := fun ha hb =>
    reallyBelow_mono L (L.le_refl _) (reallyBelow_sup L ha hb) (sup_le L (L.le_refl a) (L.le_refl a))
  cr := fun x hx => by
    obtain ⟨y, hxy, hya⟩ := reallyBelow_interp L hx
    exact ⟨y, hya, hxy⟩

private lemma principalCR_ratherBelow (L : Frame.{0}) {a b : L.Carrier}
    (hab : L.ReallyBelow a b) :
    (betaFrame L).RatherBelow (principalCR L a) (principalCR L b) := by
  obtain ⟨R, hRab, hrb, hint⟩ := hab
  obtain ⟨c1, hac1, hc1b⟩ := hint a b hRab
  obtain ⟨c2, hc1c2, hc2b⟩ := hint c1 b hc1b
  obtain ⟨c3, hc2c3, hc3b⟩ := hint c2 b hc2b
  obtain ⟨v, hv_inf, hv_sup⟩ := hrb a c1 hac1
  obtain ⟨u, hu_inf, hu_sup⟩ := hrb c2 c3 hc2c3
  have huv : L.ReallyBelow u v :=
    reallyBelow_of_complement L R hrb hint hc1c2 hu_inf hv_sup
  let W : CRIdeal L := {
    mem := fun x => ∃ z, L.ReallyBelow x z ∧ L.inf z a = L.bot
    bot_mem := ⟨L.bot, reallyBelow_bot L L.bot, inf_bot_left L a⟩
    down := fun h ⟨z, hxz, hz⟩ => ⟨z, reallyBelow_mono L h hxz (L.le_refl z), hz⟩
    sup_mem := fun ⟨z1, hx1, hz1⟩ ⟨z2, hx2, hz2⟩ =>
      ⟨L.sup z1 z2, reallyBelow_sup L hx1 hx2, by rw [inf_sup_right, hz1, hz2, sup_bot_right]⟩
    cr := fun x ⟨z, hxz, hz⟩ => by
      obtain ⟨w, hxw, hwz⟩ := reallyBelow_interp L hxz
      exact ⟨w, ⟨z, hwz, hz⟩, hxw⟩
  }
  refine ⟨W, ?_, ?_⟩
  · apply crIdeal_ext
    intro x
    constructor
    · rintro ⟨hx_a, z, hxz, hza⟩
      apply L.le_antisymm _ (L.bot_le x)
      rw [← hza]
      exact L.le_inf (reallyBelow_le L hxz) (reallyBelow_le L hx_a)
    · rintro rfl
      exact ⟨reallyBelow_bot L a, W.bot_mem⟩
  · apply (betaFrame L).le_antisymm ((betaFrame L).le_top _)
    intro x _
    have hc3_mem : (principalCR L b).mem c3 := ⟨R, hc3b, hrb, hint⟩
    have hu_mem : W.mem u := ⟨v, huv, by rw [inf_comm]; exact hv_inf⟩
    have htop_mem : ((betaFrame L).sup (principalCR L b) W).mem L.top := by
      rw [← hu_sup]
      exact ((betaFrame L).sup (principalCR L b) W).sup_mem
        (le_sup_left (betaFrame L) (principalCR L b) W c3 hc3_mem)
        (le_sup_right (betaFrame L) (principalCR L b) W u hu_mem)
    exact ((betaFrame L).sup (principalCR L b) W).down (L.le_top x) htop_mem

private lemma principalCR_reallyBelow (L : Frame.{0}) {a b : L.Carrier}
    (hab : L.ReallyBelow a b) :
    (betaFrame L).ReallyBelow (principalCR L a) (principalCR L b) := by
  obtain ⟨R, hRab, hrb, hint⟩ := hab
  refine ⟨fun I J => ∃ x y, R x y ∧ I = principalCR L x ∧ J = principalCR L y,
    ⟨a, b, hRab, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    exact principalCR_ratherBelow L ⟨R, hxy, hrb, hint⟩
  · rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hint x y hxy
    exact ⟨principalCR L z, ⟨x, z, hxz, rfl, rfl⟩, ⟨z, y, hzy, rfl, rfl⟩⟩

private lemma betaFrame_isCompletelyRegular (L : Frame.{0}) :
    (betaFrame L).IsCompletelyRegular := by
  intro I
  apply (betaFrame L).le_antisymm
  · intro x hxI
    obtain ⟨a, haI, hxa⟩ := I.cr x hxI
    obtain ⟨b, hbI, hab⟩ := I.cr a haI
    have hpb_le : (betaFrame L).le (principalCR L b) I :=
      fun z hz => I.down (reallyBelow_le L hz) hbI
    have hpa_rb : (betaFrame L).ReallyBelow (principalCR L a) I :=
      reallyBelow_mono (betaFrame L) ((betaFrame L).le_refl _)
        (principalCR_reallyBelow L hab) hpb_le
    exact (betaFrame L).le_sSup (S := fun J => (betaFrame L).ReallyBelow J I) hpa_rb x hxa
  · apply (betaFrame L).sSup_le
    intro J hJ
    exact reallyBelow_le (betaFrame L) hJ

private def betaMap (L : Frame.{0}) : FrameHom (betaFrame L) L where
  toFun := fun I => L.sSup I.mem
  map_top := L.le_antisymm (L.le_top _) (L.le_sSup trivial)
  map_inf := fun I J => by
    apply L.le_antisymm
    · exact L.le_inf
        (L.sSup_le fun a ha => L.le_sSup ha.1)
        (L.sSup_le fun a ha => L.le_sSup ha.2)
    · rw [L.inf_sSup]
      apply L.sSup_le
      rintro _ ⟨b, hbJ, rfl⟩
      rw [inf_comm, L.inf_sSup]
      apply L.sSup_le
      rintro _ ⟨a, haI, rfl⟩
      exact L.le_sSup ⟨I.down (L.inf_le_right b a) haI, J.down (L.inf_le_left b a) hbJ⟩
  map_sSup := fun S => by
    apply L.le_antisymm
    · apply L.sSup_le
      rintro x ⟨F, hF, hxF⟩
      apply L.le_trans hxF
      apply listSup_le L
      intro a haF
      obtain ⟨I, hSI, haI⟩ := hF a haF
      exact L.le_trans (L.le_sSup haI) (L.le_sSup ⟨I, hSI, rfl⟩)
    · apply L.sSup_le
      rintro _ ⟨I, hSI, rfl⟩
      apply L.sSup_le
      intro a haI
      exact L.le_sSup ((betaFrame L).le_sSup hSI a haI)

private def betaLiftObj (L K : Frame.{0}) (f : FrameHom K L) (k : K.Carrier) : CRIdeal L where
  mem := fun x => ∃ k', K.ReallyBelow k' k ∧ L.le x (f.toFun k')
  bot_mem := ⟨K.bot, reallyBelow_bot K k, L.bot_le _⟩
  down := fun h ⟨k', hk', hx⟩ => ⟨k', hk', L.le_trans h hx⟩
  sup_mem := fun ⟨k1, hk1, hx1⟩ ⟨k2, hk2, hx2⟩ =>
    ⟨K.sup k1 k2,
      reallyBelow_mono K (K.le_refl _) (reallyBelow_sup K hk1 hk2)
        (sup_le K (K.le_refl k) (K.le_refl k)),
      by rw [frameHom_map_sup]; exact sup_mono L hx1 hx2⟩
  cr := fun x ⟨k', hk', hx⟩ => by
    obtain ⟨k'', hk'k'', hk''k⟩ := reallyBelow_interp K hk'
    exact ⟨f.toFun k'', ⟨k'', hk''k, L.le_refl _⟩,
      reallyBelow_mono L hx (frameHom_map_reallyBelow f hk'k'') (L.le_refl _)⟩

private def betaLift (L K : Frame.{0}) (hK : K.IsCompactCompletelyRegular)
    (f : FrameHom K L) : FrameHom K (betaFrame L) where
  toFun := betaLiftObj L K f
  map_top := by
    apply crIdeal_ext
    intro x
    constructor
    · intro _; trivial
    · intro _
      refine ⟨K.top, reallyBelow_top K K.top, ?_⟩
      rw [f.map_top]
      exact L.le_top x
  map_inf := fun a b => by
    apply crIdeal_ext
    intro x
    constructor
    · rintro ⟨k', hk', hx⟩
      exact ⟨⟨k', reallyBelow_mono K (K.le_refl _) hk' (K.inf_le_left a b), hx⟩,
             ⟨k', reallyBelow_mono K (K.le_refl _) hk' (K.inf_le_right a b), hx⟩⟩
    · rintro ⟨⟨k1, hk1, hx1⟩, ⟨k2, hk2, hx2⟩⟩
      refine ⟨K.inf k1 k2, reallyBelow_inf K hk1 hk2, ?_⟩
      rw [f.map_inf]
      exact L.le_inf hx1 hx2
  map_sSup := fun S => by
    apply (betaFrame L).le_antisymm
    · rintro x ⟨k', hk', hx⟩
      obtain ⟨c, hinf_c, hsup_c⟩ := reallyBelow_ratherBelow K hk'
      let T : K.Carrier → Prop := fun y => y = c ∨ ∃ s, S s ∧ K.ReallyBelow y s
      have hT : K.sSup T = K.top := by
        apply K.le_antisymm (K.le_top _)
        rw [← hsup_c]
        apply sup_le K
        · apply K.sSup_le
          intro s hs
          rw [hK.2 s]
          apply K.sSup_le
          intro y hy
          exact K.le_sSup (Or.inr ⟨s, hs, hy⟩)
        · exact K.le_sSup (Or.inl rfl)
      obtain ⟨F, hFT, hFtop⟩ := hK.1 T hT
      have hdecomp : ∀ G : List K.Carrier, (∀ y ∈ G, T y) →
          ∃ H : List L.Carrier,
            (∀ z ∈ H, ∃ I : CRIdeal L, (∃ s, S s ∧ I = betaLiftObj L K f s) ∧ I.mem z) ∧
            L.le (f.toFun (K.inf k' (K.listSup G))) (L.listSup H) := by
        intro G
        induction G with
        | nil =>
          intro _
          refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), ?_⟩
          change L.le (f.toFun (K.inf k' K.bot)) L.bot
          rw [inf_bot_right, frameHom_map_bot]
          exact L.le_refl _
        | cons y G ih =>
          intro hG
          obtain ⟨H, hH, hleG⟩ := ih (fun z hz => hG z (List.Mem.tail _ hz))
          cases hG y (List.Mem.head _) with
          | inl hyc =>
            refine ⟨H, hH, ?_⟩
            change L.le (f.toFun (K.inf k' (K.sup y (K.listSup G)))) (L.listSup H)
            rw [hyc, inf_sup_left, hinf_c, sup_bot_left]
            exact hleG
          | inr hys =>
            obtain ⟨s, hsS, hy_rb⟩ := hys
            refine ⟨f.toFun y :: H, ?_, ?_⟩
            · intro z hz
              cases hz with
              | head => exact ⟨betaLiftObj L K f s, ⟨s, hsS, rfl⟩, ⟨y, hy_rb, L.le_refl _⟩⟩
              | tail _ hz' => exact hH z hz'
            · change L.le (f.toFun (K.inf k' (K.sup y (K.listSup G)))) (L.sup (f.toFun y) (L.listSup H))
              rw [inf_sup_left, frameHom_map_sup]
              exact sup_mono L (frameHom_map_mono f (K.inf_le_right k' y)) hleG
      obtain ⟨H, hH, hleF⟩ := hdecomp F hFT
      refine ⟨H, hH, L.le_trans hx ?_⟩
      have hk'_eq : k' = K.inf k' (K.listSup F) := by
        rw [hFtop, inf_top_right]
      rw [hk'_eq]
      exact hleF
    · apply (betaFrame L).sSup_le
      rintro _ ⟨s, hsS, rfl⟩ x ⟨k', hk', hx⟩
      exact ⟨k', reallyBelow_mono K (K.le_refl _) hk' (K.le_sSup hsS), hx⟩

private lemma betaMap_comp_betaLift (L K : Frame.{0}) (hK : K.IsCompactCompletelyRegular)
    (f : FrameHom K L) :
    FrameHom.comp (betaMap L) (betaLift L K hK f) = f := by
  apply frameHom_ext
  intro k
  change L.sSup (fun x => ∃ k', K.ReallyBelow k' k ∧ L.le x (f.toFun k')) = f.toFun k
  apply L.le_antisymm
  · apply L.sSup_le
    rintro x ⟨k', hk', hx⟩
    exact L.le_trans hx (frameHom_map_mono f (reallyBelow_le K hk'))
  · have hk := hK.2 k
    have hfk : f.toFun k = f.toFun (K.sSup (fun x => K.ReallyBelow x k)) := congrArg f.toFun hk
    rw [hfk, f.map_sSup]
    apply L.sSup_le
    rintro _ ⟨k', hk', rfl⟩
    exact L.le_sSup ⟨k', hk', L.le_refl _⟩

private lemma betaMap_comp_inj (L K : Frame.{0}) (hK : K.IsCompactCompletelyRegular)
    (g1 g2 : FrameHom K (betaFrame L))
    (heq : FrameHom.comp (betaMap L) g1 = FrameHom.comp (betaMap L) g2) :
    g1 = g2 := by
  have hval : ∀ k, L.sSup (g1.toFun k).mem = L.sSup (g2.toFun k).mem :=
    fun k => congrArg (fun h : FrameHom K L => h.toFun k) heq
  have hsub : ∀ (h1 h2 : FrameHom K (betaFrame L)),
      (∀ k, L.sSup (h1.toFun k).mem = L.sSup (h2.toFun k).mem) →
      ∀ k, (betaFrame L).le (h1.toFun k) (h2.toFun k) := by
    intro h1 h2 hval12 k
    have hstep : ∀ k', K.ReallyBelow k' k → (betaFrame L).le (h1.toFun k') (h2.toFun k) := by
      intro k' hk'
      obtain ⟨W, hinfW, hsupW⟩ :=
        frameHom_map_ratherBelow h2 (reallyBelow_ratherBelow K hk')
      have htopW : ((betaFrame L).sup (h2.toFun k) W).mem L.top := by
        rw [hsupW]
        trivial
      obtain ⟨F, hF, htopF⟩ := htopW
      have hsplit : ∀ G : List L.Carrier,
          (∀ a ∈ G, ∃ I : CRIdeal L, (I = h2.toFun k ∨ I = W) ∧ I.mem a) →
          ∃ a w : L.Carrier, (h2.toFun k).mem a ∧ W.mem w ∧ L.le (L.listSup G) (L.sup a w) := by
        intro G
        induction G with
        | nil =>
          intro _
          exact ⟨L.bot, L.bot, (h2.toFun k).bot_mem, W.bot_mem, L.bot_le _⟩
        | cons c G ih =>
          intro hG
          obtain ⟨a, w, ha, hw, hleG⟩ := ih (fun z hz => hG z (List.Mem.tail _ hz))
          obtain ⟨I, rfl | rfl, hcI⟩ := hG c (List.Mem.head _)
          · refine ⟨L.sup c a, w, (h2.toFun k).sup_mem hcI ha, hw, ?_⟩
            change L.le (L.sup c (L.listSup G)) (L.sup (L.sup c a) w)
            rw [sup_assoc]
            exact sup_mono L (L.le_refl c) hleG
          · refine ⟨a, L.sup c w, ha, CRIdeal.sup_mem I hcI hw, ?_⟩
            change L.le (L.sup c (L.listSup G)) (L.sup a (L.sup c w))
            apply sup_le L
            · exact L.le_trans (le_sup_left L c w) (le_sup_right L a _)
            · exact L.le_trans hleG (sup_mono L (L.le_refl a) (le_sup_right L c w))
      obtain ⟨a, w, ha_mem, hw_mem, htop_aw⟩ := hsplit F hF
      have haw_top : L.sup a w = L.top :=
        L.le_antisymm (L.le_top _) (L.le_trans htopF htop_aw)
      have h2_le_a : L.le (L.sSup (h2.toFun k').mem) a := by
        apply L.sSup_le
        intro y hy
        have hyw : L.inf y w = L.bot := by
          have hmem : ((betaFrame L).inf (h2.toFun k') W).mem (L.inf y w) :=
            ⟨(h2.toFun k').down (L.inf_le_left y w) hy, W.down (L.inf_le_right y w) hw_mem⟩
          rw [hinfW] at hmem
          exact hmem
        have hy_eq : y = L.inf y (L.sup a w) := by rw [haw_top, inf_top_right]
        rw [hy_eq, inf_sup_left, hyw, sup_bot_right]
        exact L.inf_le_right y a
      intro x hx1
      have hx_le : L.le x (L.sSup (h2.toFun k').mem) := by
        rw [← hval12 k']
        exact L.le_sSup hx1
      exact (h2.toFun k).down (L.le_trans hx_le h2_le_a) ha_mem
    have hk := hK.2 k
    have h1k : h1.toFun k = h1.toFun (K.sSup (fun x => K.ReallyBelow x k)) :=
      congrArg h1.toFun hk
    rw [h1k, h1.map_sSup]
    apply (betaFrame L).sSup_le
    rintro _ ⟨k', hk', rfl⟩
    exact hstep k' hk'
  apply frameHom_ext
  intro k
  exact (betaFrame L).le_antisymm
    (hsub g1 g2 hval k)
    (hsub g2 g1 (fun x => (hval x).symm) k)

private theorem part1_stoneCech_exists (L : Frame.{0}) :
    ∃ (B : Frame.{0}) (j : FrameHom B L), IsStoneCechCompactification L B j := by
  refine ⟨betaFrame L, betaMap L,
    ⟨betaFrame_isCompact L, betaFrame_isCompletelyRegular L⟩, ?_⟩
  intro K hK
  exact ⟨betaMap_comp_inj L K hK, fun f => ⟨betaLift L K hK f, betaMap_comp_betaLift L K hK f⟩⟩

/-! ## Section 4: Characterization of Beta-Local Localic Topoi -/

private theorem part2_localic_char (K : Frame.{0}) :
    IsBetaLocalFrame K ↔ K.IsCompactCompletelyRegular := by
  constructor
  · intro hbeta
    obtain ⟨B, j, hSC⟩ := part1_stoneCech_exists K
    obtain ⟨_, hsurj⟩ := hbeta K B j hSC
    obtain ⟨s, hs⟩ := hsurj (frameHom_id K)
    have hjs : ∀ a, j.toFun (s.toFun a) = a :=
      fun a => congrArg (fun h : FrameHom K K => h.toFun a) hs
    constructor
    · intro S hS
      have hBS : B.sSup (fun y => ∃ x, S x ∧ y = s.toFun x) = B.top := by
        rw [← s.map_sSup, hS, s.map_top]
      obtain ⟨G, hG, hGtop⟩ := hSC.1.1 _ hBS
      have hback : ∀ H : List B.Carrier, (∀ y ∈ H, ∃ x, S x ∧ y = s.toFun x) →
          ∃ F : List K.Carrier, (∀ x ∈ F, S x) ∧ F.map s.toFun = H := by
        intro H
        induction H with
        | nil => intro _; exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), rfl⟩
        | cons y H ih =>
          intro hH
          obtain ⟨x, hxS, rfl⟩ := hH y (List.Mem.head _)
          obtain ⟨F, hF, hmap⟩ := ih (fun z hz => hH z (List.Mem.tail _ hz))
          refine ⟨x :: F, ?_, by simp [hmap]⟩
          intro a ha
          cases ha with
          | head => exact hxS
          | tail _ ha' => exact hF a ha'
      obtain ⟨F, hF, hmap⟩ := hback G hG
      refine ⟨F, hF, ?_⟩
      have h1 : j.toFun (s.toFun (K.listSup F)) = j.toFun B.top := by
        rw [frameHom_map_listSup, hmap, hGtop]
      rw [hjs, j.map_top] at h1
      exact h1
    · intro a
      apply K.le_antisymm
      · have hsa := hSC.1.2 (s.toFun a)
        have hja : a = j.toFun (B.sSup (fun y => B.ReallyBelow y (s.toFun a))) := by
          rw [← hsa, hjs]
        have hstep : K.le (j.toFun (B.sSup (fun y => B.ReallyBelow y (s.toFun a))))
            (K.sSup (fun x => K.ReallyBelow x a)) := by
          rw [j.map_sSup]
          apply K.sSup_le
          rintro _ ⟨y, hy, rfl⟩
          have hrb : K.ReallyBelow (j.toFun y) a := by
            rw [← hjs a]
            exact frameHom_map_reallyBelow j hy
          exact K.le_sSup (S := fun x => K.ReallyBelow x a) hrb
        exact Eq.mp (congrArg (fun t => K.le t (K.sSup (fun x => K.ReallyBelow x a))) hja.symm) hstep
      · apply K.sSup_le
        intro x hx
        exact reallyBelow_le K hx
  · intro hK S B j hSC
    exact hSC.2 K hK

/-! ## Section 5: Sheaf Helpers, Point Locale, and Sierpinski Refutation of `Set[O]` -/

private lemma sheafHom_ext {L : Frame.{0}} {F G : Sheaf L} {α β : SheafHom F G}
    (h : ∀ U s, α.app U s = β.app U s) : α = β := by
  cases α; cases β
  simp only [SheafHom.mk.injEq]
  exact funext fun U => funext fun s => h U s

private def terminalSheaf (L : Frame.{0}) : Sheaf L where
  Sec := fun _ => PUnit
  res := fun _ _ => PUnit.unit
  res_id := fun _ => rfl
  res_comp := fun _ _ _ => rfl
  glue := fun _ _ _ _ _ _ => PUnit.unit
  glue_res := fun _ _ _ _ _ _ _ => rfl
  glue_unique := fun _ _ _ _ t1 t2 _ => by cases t1; cases t2; rfl

private lemma terminalSheaf_isTerminal (L : Frame.{0}) : IsTerminalSheaf (terminalSheaf L) := by
  intro F
  refine ⟨{ app := fun _ _ => PUnit.unit, natural := fun _ _ => rfl }, ?_⟩
  intro g
  cases g
  rfl

private abbrev repSheaf (L : Frame.{0}) (U : L.Carrier) : Sheaf L where
  Sec := fun V => PLift (L.le V U)
  res := fun hVU s => ⟨L.le_trans hVU s.down⟩
  res_id := fun _ => rfl
  res_comp := fun _ _ _ => rfl
  glue := fun W I cov hcov s _ =>
    ⟨by
      rw [← hcov]
      apply L.sSup_le
      rintro _ ⟨i, rfl⟩
      exact (s i).down⟩
  glue_res := fun _ _ _ _ _ _ _ => rfl
  glue_unique := fun _ _ _ _ t1 t2 _ => by cases t1; cases t2; rfl

private lemma isTerminal_sec_unique {L : Frame.{0}} {T : Sheaf L} (hT : IsTerminalSheaf T)
    (U : L.Carrier) : ∃ x : T.Sec U, ∀ y : T.Sec U, y = x := by
  obtain ⟨e, _⟩ := hT (terminalSheaf L)
  refine ⟨e.app U PUnit.unit, fun y => ?_⟩
  let f1 : SheafHom (repSheaf L U) T := {
    app := fun _ s => T.res s.down y
    natural := fun _ _ => T.res_comp _ _ y
  }
  let f2 : SheafHom (repSheaf L U) T := {
    app := fun _ s => T.res s.down (e.app U PUnit.unit)
    natural := fun _ _ => T.res_comp _ _ (e.app U PUnit.unit)
  }
  obtain ⟨f0, hf0⟩ := hT (repSheaf L U)
  have heq : f1 = f2 := (hf0 f1).trans (hf0 f2).symm
  have happ : f1.app U ⟨L.le_refl U⟩ = f2.app U ⟨L.le_refl U⟩ :=
    congrArg (fun m : SheafHom (repSheaf L U) T => m.app U ⟨L.le_refl U⟩) heq
  change T.res (L.le_refl U) y = T.res (L.le_refl U) (e.app U PUnit.unit) at happ
  rw [T.res_id, T.res_id] at happ
  exact happ

private lemma pointFrame_isCompact : pointFrame.IsCompact := by
  intro S hS
  have ht : ∃ p, S p ∧ p := by
    change pointFrame.sSup S
    rw [hS]
    trivial
  obtain ⟨p, hpS, hp⟩ := ht
  refine ⟨[p], ?_, ?_⟩
  · intro x hx
    cases hx with
    | head => exact hpS
    | tail _ h' => exact False.elim (List.not_mem_nil h')
  · exact propext ⟨fun _ => trivial, fun _ => ⟨p, Or.inl rfl, hp⟩⟩

private lemma pointFrame_isCompletelyRegular : pointFrame.IsCompletelyRegular := by
  intro p
  apply propext
  constructor
  · intro hp
    have hp_eq : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
    refine ⟨True, ?_, trivial⟩
    rw [hp_eq]
    exact reallyBelow_top pointFrame True
  · rintro ⟨x, hx, hxp⟩
    exact reallyBelow_le pointFrame hx hxp

private lemma pointFrame_ccr : pointFrame.IsCompactCompletelyRegular :=
  ⟨pointFrame_isCompact, pointFrame_isCompletelyRegular⟩

private def jSierp : FrameHom pointFrame sierpinskiFrame where
  toFun := fun p => ⟨(p, p), fun h => h⟩
  map_top := rfl
  map_inf := fun _ _ => rfl
  map_sSup := fun S => by
    apply Subtype.ext
    apply Prod.ext
    · exact propext
        ⟨fun ⟨p, hpS, hp⟩ => ⟨⟨(p, p), id⟩, ⟨p, hpS, rfl⟩, hp⟩,
         fun ⟨_, ⟨p, hpS, rfl⟩, hp⟩ => ⟨p, hpS, hp⟩⟩
    · exact propext
        ⟨fun ⟨p, hpS, hp⟩ => ⟨⟨(p, p), id⟩, ⟨p, hpS, rfl⟩, hp⟩,
         fun ⟨_, ⟨p, hpS, rfl⟩, hp⟩ => ⟨p, hpS, hp⟩⟩

private lemma sierp_ratherBelow_imp {u v : sierpinskiFrame.Carrier}
    (h : sierpinskiFrame.RatherBelow u v) : u.1.2 → v.1.1 := by
  obtain ⟨c, hinf, hsup⟩ := h
  intro hu2
  have htop : (sierpinskiFrame.sup v c).1.1 := by
    rw [hsup]
    trivial
  obtain ⟨w, hvw | hwc, hw1⟩ := htop
  · rw [hvw] at hw1
    exact hw1
  · rw [hwc] at hw1
    have hc2 : c.1.2 := c.2 hw1
    have hbot : (sierpinskiFrame.inf u c).1.2 := ⟨hu2, hc2⟩
    rw [hinf] at hbot
    exact False.elim hbot

private lemma jSierp_isStoneCech :
    IsStoneCechCompactification sierpinskiFrame pointFrame jSierp := by
  refine ⟨pointFrame_ccr, fun K hK => ⟨?_, ?_⟩⟩
  · intro f g hfg
    apply frameHom_ext
    intro k
    exact congrArg (fun m : FrameHom K sierpinskiFrame => (m.toFun k).1.1) hfg
  · intro f
    have heq_coords : ∀ k, (f.toFun k).1.1 = (f.toFun k).1.2 := by
      intro k
      apply propext
      constructor
      · exact (f.toFun k).2
      · intro h2
        have hk := hK.2 k
        have hfk : f.toFun k = f.toFun (K.sSup (fun x => K.ReallyBelow x k)) :=
          congrArg f.toFun hk
        rw [hfk, f.map_sSup] at h2
        obtain ⟨_, ⟨x, hx, rfl⟩, hx2⟩ := h2
        exact sierp_ratherBelow_imp
          (frameHom_map_ratherBelow f (reallyBelow_ratherBelow K hx)) hx2
    refine ⟨{
      toFun := fun k => (f.toFun k).1.1
      map_top := congrArg (fun u : sierpinskiFrame.Carrier => u.1.1) f.map_top
      map_inf := fun a b => congrArg (fun u : sierpinskiFrame.Carrier => u.1.1) (f.map_inf a b)
      map_sSup := fun S => by
        have h := congrArg (fun u : sierpinskiFrame.Carrier => u.1.1) (f.map_sSup S)
        rw [h]
        exact propext
          ⟨fun ⟨_, ⟨x, hxS, rfl⟩, hx⟩ => ⟨(f.toFun x).1.1, ⟨x, hxS, rfl⟩, hx⟩,
           fun ⟨_, ⟨x, hxS, rfl⟩, hx⟩ => ⟨f.toFun x, ⟨x, hxS, rfl⟩, hx⟩⟩
    }, ?_⟩
    apply frameHom_ext
    intro k
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact heq_coords k

private def constSheafSierpObj (Q : Sheaf pointFrame) : Sheaf sierpinskiFrame where
  Sec := fun u => Q.Sec u.1.2
  res := fun h s => Q.res h.2 s
  res_id := fun s => Q.res_id s
  res_comp := fun h1 h2 s => Q.res_comp h1.2 h2.2 s
  glue := fun u I cov hcov s hcompat =>
    Q.glue u.1.2 I (fun i => (cov i).1.2)
      (by
        have h := congrArg (fun w : sierpinskiFrame.Carrier => w.1.2) hcov
        rw [← h]
        exact propext
          ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨cov i, ⟨i, rfl⟩, hi⟩,
           fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨(cov i).1.2, ⟨i, rfl⟩, hi⟩⟩)
      s hcompat
  glue_res := fun u I cov hcov s hcompat i =>
    Q.glue_res u.1.2 I (fun i => (cov i).1.2) _ s hcompat i
  glue_unique := fun u I cov hcov t1 t2 h =>
    Q.glue_unique u.1.2 I (fun i => (cov i).1.2)
      (by
        have h' := congrArg (fun w : sierpinskiFrame.Carrier => w.1.2) hcov
        rw [← h']
        exact propext
          ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨cov i, ⟨i, rfl⟩, hi⟩,
           fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨(cov i).1.2, ⟨i, rfl⟩, hi⟩⟩)
      t1 t2 h

private def constSheafSierp : GeometricPullback jSierp where
  obj := constSheafSierpObj
  map := fun α => {
    app := fun u s => α.app u.1.2 s
    natural := fun h s => α.natural h.2 s
  }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  adjTo := fun {F G} α => {
    app := fun p s => α.app ⟨(p, p), id⟩ s
    natural := fun {U V} h s =>
      α.natural (⟨h, h⟩ : sierpinskiFrame.le ⟨(V, V), id⟩ ⟨(U, U), id⟩) s
  }
  adjFrom := fun {F G} β => {
    app := fun u s =>
      G.res (⟨u.2, fun h => h⟩ : sierpinskiFrame.le u (jSierp.toFun u.1.2)) (β.app u.1.2 s)
    natural := fun {u v} h s => by
      let hu : sierpinskiFrame.le u (jSierp.toFun u.1.2) := ⟨u.2, fun h' => h'⟩
      let hv : sierpinskiFrame.le v (jSierp.toFun v.1.2) := ⟨v.2, fun h' => h'⟩
      let x : G.Sec (jSierp.toFun u.1.2) := β.app u.1.2 s
      have h1 : G.res h (G.res hu x) = G.res (sierpinskiFrame.le_trans h hu) x :=
        G.res_comp h hu x
      have hnat : (directImage jSierp G).res h.2 x = β.app v.1.2 (F.res h.2 s) := β.natural h.2 s
      have h2 : G.res hv ((directImage jSierp G).res h.2 x) = G.res hv (β.app v.1.2 (F.res h.2 s)) :=
        congrArg (G.res hv) hnat
      have h3 : G.res hv ((directImage jSierp G).res h.2 x) = G.res (sierpinskiFrame.le_trans h hu) x :=
        G.res_comp hv _ x
      exact h1.trans (h3.symm.trans h2)
  }
  adj_left_inv := fun {F G} α => by
    apply sheafHom_ext
    intro u s
    have h := α.natural (⟨u.2, fun h' => h'⟩ : sierpinskiFrame.le u (jSierp.toFun u.1.2)) s
    exact h.trans (congrArg (α.app u) (F.res_id s))
  adj_right_inv := fun {F G} β => by
    apply sheafHom_ext
    intro p s
    exact G.res_id (β.app p s)
  preservesTerminal := fun T hT => by
    intro G
    obtain ⟨e, _⟩ := hT (terminalSheaf pointFrame)
    refine ⟨{
      app := fun u _ => e.app u.1.2 PUnit.unit
      natural := fun {u v} h _ => e.natural h.2 PUnit.unit
    }, ?_⟩
    intro g
    cases g with
    | mk app nat =>
      congr
      funext u s
      obtain ⟨x0, hx0⟩ := isTerminal_sec_unique hT u.1.2
      exact (hx0 (app u s)).trans (hx0 (e.app u.1.2 PUnit.unit)).symm

private abbrev openPointSheaf : Sheaf sierpinskiFrame where
  Sec := fun u => PLift (¬ u.1.1)
  res := fun h s => ⟨fun h1 => s.down (h.1 h1)⟩
  res_id := fun _ => rfl
  res_comp := fun _ _ _ => rfl
  glue := fun u I cov hcov s _ =>
    ⟨fun hu1 => by
      rw [← hcov] at hu1
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hu1
      exact (s i).down hi⟩
  glue_res := fun _ _ _ _ _ _ _ => rfl
  glue_unique := fun _ _ _ _ t1 t2 _ => by cases t1; cases t2; rfl

private structure BoolRelSec (u : sierpinskiFrame.Carrier) where
  rel : Bool → Prop
  total : u.1.2 → ∃ b, rel b
  unique : ∀ b1 b2, rel b1 → rel b2 → b1 = b2
  support : ∀ b, rel b → u.1.2

private lemma boolRelSec_ext {u : sierpinskiFrame.Carrier} {s1 s2 : BoolRelSec u}
    (h : ∀ b, s1.rel b ↔ s2.rel b) : s1 = s2 := by
  cases s1; cases s2
  simp only [BoolRelSec.mk.injEq]
  exact funext fun b => propext (h b)

private abbrev constTwoSheafSierp : Sheaf sierpinskiFrame where
  Sec := BoolRelSec
  res := fun {u v} h s => {
    rel := fun b => v.1.2 ∧ s.rel b
    total := fun hv2 => by
      obtain ⟨b, hb⟩ := s.total (h.2 hv2)
      exact ⟨b, hv2, hb⟩
    unique := fun _ _ h1 h2 => s.unique _ _ h1.2 h2.2
    support := fun _ hb => hb.1
  }
  res_id := fun s => boolRelSec_ext fun b => ⟨fun h => h.2, fun h => ⟨s.support b h, h⟩⟩
  res_comp := fun h1 _ _ => boolRelSec_ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h1.2 h.1, h.2⟩⟩
  glue := fun u I cov hcov s hcompat => {
    rel := fun b => ∃ i, (s i).rel b
    total := fun hu2 => by
      rw [← hcov] at hu2
      obtain ⟨_, ⟨i, rfl⟩, hi2⟩ := hu2
      obtain ⟨b, hb⟩ := (s i).total hi2
      exact ⟨b, i, hb⟩
    unique := fun b1 b2 ⟨i, hi⟩ ⟨j, hj⟩ => by
      have hij := hcompat i j
      have hi_mem : ((sierpinskiFrame.inf (cov i) (cov j)).1.2) ∧ (s i).rel b1 :=
        ⟨⟨(s i).support b1 hi, (s j).support b2 hj⟩, hi⟩
      have hrel : ((sierpinskiFrame.inf (cov i) (cov j)).1.2 ∧ (s i).rel b1) ↔
                  ((sierpinskiFrame.inf (cov i) (cov j)).1.2 ∧ (s j).rel b1) := by
        have h := congrArg (fun sec : BoolRelSec _ => sec.rel b1) hij
        exact Eq.to_iff h
      exact (s j).unique b1 b2 (hrel.mp hi_mem).2 hj
    support := fun b ⟨i, hi⟩ => by
      rw [← hcov]
      exact ⟨cov i, ⟨i, rfl⟩, (s i).support b hi⟩
  }
  glue_res := fun u I cov hcov s hcompat i => by
    apply boolRelSec_ext
    intro b
    constructor
    · rintro ⟨hi2, j, hj⟩
      have hij := hcompat i j
      have hj_mem : ((sierpinskiFrame.inf (cov i) (cov j)).1.2) ∧ (s j).rel b :=
        ⟨⟨hi2, (s j).support b hj⟩, hj⟩
      have hrel : ((sierpinskiFrame.inf (cov i) (cov j)).1.2 ∧ (s i).rel b) ↔
                  ((sierpinskiFrame.inf (cov i) (cov j)).1.2 ∧ (s j).rel b) := by
        have h := congrArg (fun sec : BoolRelSec _ => sec.rel b) hij
        exact Eq.to_iff h
      exact (hrel.mpr hj_mem).2
    · intro hb
      exact ⟨(s i).support b hb, i, hb⟩
  glue_unique := fun u I cov hcov t1 t2 h => by
    apply boolRelSec_ext
    intro b
    constructor
    · intro hb1
      have hu2 : u.1.2 := t1.support b hb1
      rw [← hcov] at hu2
      obtain ⟨_, ⟨i, rfl⟩, hi2⟩ := hu2
      have hi := congrArg (fun sec : BoolRelSec (cov i) => sec.rel b) (h i)
      exact (hi.mp ⟨hi2, hb1⟩).2
    · intro hb2
      have hu2 : u.1.2 := t2.support b hb2
      rw [← hcov] at hu2
      obtain ⟨_, ⟨i, rfl⟩, hi2⟩ := hu2
      have hi := congrArg (fun sec : BoolRelSec (cov i) => sec.rel b) (h i)
      exact (hi.mpr ⟨hi2, hb2⟩).2

private lemma part3_sierp_not_essSurj (P : GeometricPullback jSierp) :
    ¬ SheafPullbackEssSurj P := by
  intro hess
  obtain ⟨Q, ⟨iso⟩⟩ := hess openPointSheaf
  have hQ_empty : Q.Sec True → False := by
    intro s
    have h := (P.adjTo iso.hom).app True s
    exact h.down trivial
  have hhom_unique : ∀ (α β : SheafHom Q (directImage jSierp constTwoSheafSierp)), α = β := by
    intro α β
    cases α with
    | mk app1 nat1 =>
      cases β with
      | mk app2 nat2 =>
        congr
        funext p s
        exact constTwoSheafSierp.glue_unique (jSierp.toFun p) (PLift p) (fun _ => jSierp.toFun p)
          (by
            apply Subtype.ext
            apply Prod.ext
            · exact propext ⟨fun ⟨_, ⟨⟨hp⟩, rfl⟩, _⟩ => hp, fun hp => ⟨_, ⟨⟨hp⟩, rfl⟩, hp⟩⟩
            · exact propext ⟨fun ⟨_, ⟨⟨hp⟩, rfl⟩, _⟩ => hp, fun hp => ⟨_, ⟨⟨hp⟩, rfl⟩, hp⟩⟩)
          (app1 p s) (app2 p s)
          (fun ⟨hp⟩ => by
            have hp_eq : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
            exact False.elim (hQ_empty (hp_eq ▸ s)))
  let mkConstHom (b0 : Bool) : SheafHom openPointSheaf constTwoSheafSierp := {
    app := fun u _ => {
      rel := fun b => u.1.2 ∧ b = b0
      total := fun hu2 => ⟨b0, hu2, rfl⟩
      unique := fun _ _ h1 h2 => h1.2.trans h2.2.symm
      support := fun _ h => h.1
    }
    natural := fun {u v} h _ => boolRelSec_ext fun b =>
      ⟨fun hb => ⟨hb.1, hb.2.2⟩, fun hb => ⟨hb.1, h.2 hb.1, hb.2⟩⟩
  }
  let gFalse : SheafHom (P.obj Q) constTwoSheafSierp := SheafHom.comp (mkConstHom false) iso.hom
  let gTrue : SheafHom (P.obj Q) constTwoSheafSierp := SheafHom.comp (mkConstHom true) iso.hom
  have hg_eq : gFalse = gTrue := by
    have h1 := P.adj_left_inv gFalse
    have h2 := P.adj_left_inv gTrue
    rw [← h1, ← h2, hhom_unique (P.adjTo gFalse) (P.adjTo gTrue)]
  let m : sierpinskiFrame.Carrier := ⟨(False, True), False.elim⟩
  let s0 : openPointSheaf.Sec m := ⟨False.elim⟩
  have hsec := congrArg (fun f : SheafHom (P.obj Q) constTwoSheafSierp =>
    (f.app m (iso.inv.app m s0)).rel false) hg_eq
  have hL : (gFalse.app m (iso.inv.app m s0)).rel false := ⟨trivial, rfl⟩
  have hR : (gTrue.app m (iso.inv.app m s0)).rel false := hsec ▸ hL
  exact Bool.noConfusion hR.2

/-! ## Section 6: 4-Point Pseudocircle `S^1_4` and `BG` Refutation -/

private def jPt4 : FrameHom pointFrame pseudoCircleFrame where
  toFun := fun p => ⟨fun _ => p, ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩
  map_top := rfl
  map_inf := fun _ _ => rfl
  map_sSup := fun S => by
    apply Subtype.ext
    funext x
    exact propext
      ⟨fun ⟨p, hpS, hp⟩ => ⟨⟨fun _ => p, ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩⟩⟩, ⟨p, hpS, rfl⟩, hp⟩,
       fun ⟨_, ⟨p, hpS, rfl⟩, hp⟩ => ⟨p, hpS, hp⟩⟩

private lemma pt4_ratherBelow_top {U W : pseudoCircleFrame.Carrier}
    (h : pseudoCircleFrame.RatherBelow U W) {x : Pt4} (hx : U.1 x) :
    W = pseudoCircleFrame.top := by
  obtain ⟨C, hinf, hsup⟩ := h
  have hno_b : ∀ (y : Pt4), (y = .a1 ∨ y = .a2) → U.1 y → ¬ C.1 .b1 ∧ ¬ C.1 .b2 := by
    intro y hy hUy
    have hny : ¬ C.1 y := by
      intro hCy
      have hbot : (pseudoCircleFrame.inf U C).1 y := ⟨hUy, hCy⟩
      rw [hinf] at hbot
      exact hbot
    rcases hy with rfl | rfl
    · exact ⟨fun hb1 => hny (C.2.1 hb1).1, fun hb2 => hny (C.2.2 hb2).1⟩
    · exact ⟨fun hb1 => hny (C.2.1 hb1).2, fun hb2 => hny (C.2.2 hb2).2⟩
  have hnb : ¬ C.1 .b1 ∧ ¬ C.1 .b2 := by
    cases x with
    | a1 => exact hno_b .a1 (Or.inl rfl) hx
    | a2 => exact hno_b .a2 (Or.inr rfl) hx
    | b1 => exact hno_b .a1 (Or.inl rfl) (U.2.1 hx).1
    | b2 => exact hno_b .a1 (Or.inl rfl) (U.2.2 hx).1
  have hwb1 : W.1 .b1 := by
    have htop : (pseudoCircleFrame.sup W C).1 .b1 := by rw [hsup]; trivial
    obtain ⟨V, rfl | rfl, hV⟩ := htop
    · exact hV
    · exact False.elim (hnb.1 hV)
  have hwb2 : W.1 .b2 := by
    have htop : (pseudoCircleFrame.sup W C).1 .b2 := by rw [hsup]; trivial
    obtain ⟨V, rfl | rfl, hV⟩ := htop
    · exact hV
    · exact False.elim (hnb.2 hV)
  apply Subtype.ext
  funext y
  exact propext ⟨fun _ => trivial, fun _ => by
    cases y with
    | a1 => exact (W.2.1 hwb1).1
    | a2 => exact (W.2.1 hwb1).2
    | b1 => exact hwb1
    | b2 => exact hwb2⟩

private lemma jPt4_isStoneCech :
    IsStoneCechCompactification pseudoCircleFrame pointFrame jPt4 := by
  refine ⟨pointFrame_ccr, fun K hK => ⟨?_, ?_⟩⟩
  · intro f g hfg
    apply frameHom_ext
    intro k
    exact congrArg (fun m : FrameHom K pseudoCircleFrame => (m.toFun k).1 .a1) hfg
  · intro f
    have hconst : ∀ (k : K.Carrier) (x : Pt4), (f.toFun k).1 x ↔ (f.toFun k).1 .a1 := by
      intro k x
      have himp : ∀ y z : Pt4, (f.toFun k).1 y → (f.toFun k).1 z := by
        intro y z hy
        have hk := hK.2 k
        have hfk : f.toFun k = f.toFun (K.sSup (fun w => K.ReallyBelow w k)) :=
          congrArg f.toFun hk
        rw [hfk, f.map_sSup] at hy
        obtain ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := hy
        have htop : f.toFun k = pseudoCircleFrame.top :=
          pt4_ratherBelow_top (frameHom_map_ratherBelow f (reallyBelow_ratherBelow K hw)) hwy
        rw [htop]
        trivial
      exact ⟨himp x .a1, himp .a1 x⟩
    refine ⟨{
      toFun := fun k => (f.toFun k).1 .a1
      map_top := congrArg (fun U : pseudoCircleFrame.Carrier => U.1 .a1) f.map_top
      map_inf := fun a b => congrArg (fun U : pseudoCircleFrame.Carrier => U.1 .a1) (f.map_inf a b)
      map_sSup := fun S => by
        have h := congrArg (fun U : pseudoCircleFrame.Carrier => U.1 .a1) (f.map_sSup S)
        rw [h]
        exact propext
          ⟨fun ⟨_, ⟨x, hxS, rfl⟩, hx⟩ => ⟨(f.toFun x).1 .a1, ⟨x, hxS, rfl⟩, hx⟩,
           fun ⟨_, ⟨x, hxS, rfl⟩, hx⟩ => ⟨f.toFun x, ⟨x, hxS, rfl⟩, hx⟩⟩
    }, ?_⟩
    apply frameHom_ext
    intro k
    apply Subtype.ext
    funext x
    exact propext (hconst k x).symm

private structure ConstPt4Sec (Q : Sheaf pointFrame) (U : pseudoCircleFrame.Carrier) where
  rel : Pt4 → Q.Sec True → Prop
  total : ∀ x, U.1 x → ∃ q, rel x q
  unique : ∀ x q1 q2, rel x q1 → rel x q2 → q1 = q2
  support : ∀ x q, rel x q → U.1 x
  compat_b1 : ∀ q, rel .b1 q → rel .a1 q ∧ rel .a2 q
  compat_b2 : ∀ q, rel .b2 q → rel .a1 q ∧ rel .a2 q

private lemma constPt4Sec_ext {Q : Sheaf pointFrame} {U : pseudoCircleFrame.Carrier}
    {s1 s2 : ConstPt4Sec Q U} (h : ∀ x q, s1.rel x q ↔ s2.rel x q) : s1 = s2 := by
  cases s1; cases s2
  simp only [ConstPt4Sec.mk.injEq]
  exact funext fun x => funext fun q => propext (h x q)

private abbrev constSheafPt4Obj (Q : Sheaf pointFrame) : Sheaf pseudoCircleFrame where
  Sec := ConstPt4Sec Q
  res := fun {U V} h s => {
    rel := fun x q => V.1 x ∧ s.rel x q
    total := fun x hx => by
      obtain ⟨q, hq⟩ := s.total x (h x hx)
      exact ⟨q, hx, hq⟩
    unique := fun x _ _ h1 h2 => s.unique x _ _ h1.2 h2.2
    support := fun _ _ hxq => hxq.1
    compat_b1 := fun q ⟨hb1, hrel⟩ =>
      ⟨⟨(V.2.1 hb1).1, (s.compat_b1 q hrel).1⟩, ⟨(V.2.1 hb1).2, (s.compat_b1 q hrel).2⟩⟩
    compat_b2 := fun q ⟨hb2, hrel⟩ =>
      ⟨⟨(V.2.2 hb2).1, (s.compat_b2 q hrel).1⟩, ⟨(V.2.2 hb2).2, (s.compat_b2 q hrel).2⟩⟩
  }
  res_id := fun s => constPt4Sec_ext fun x q => ⟨fun h => h.2, fun h => ⟨s.support x q h, h⟩⟩
  res_comp := fun h1 _ _ => constPt4Sec_ext fun x _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h1 x h.1, h.2⟩⟩
  glue := fun U I cov hcov s hcompat => {
    rel := fun x q => ∃ i, (s i).rel x q
    total := fun x hx => by
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      obtain ⟨q, hq⟩ := (s i).total x hi
      exact ⟨q, i, hq⟩
    unique := fun x q1 q2 ⟨i, hi⟩ ⟨j, hj⟩ => by
      have hij := hcompat i j
      have hrel : ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s i).rel x q1) ↔
                  ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s j).rel x q1) :=
        Eq.to_iff (congrArg (fun sec : ConstPt4Sec Q _ => sec.rel x q1) hij)
      have h1 : (pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s i).rel x q1 :=
        ⟨⟨(s i).support x q1 hi, (s j).support x q2 hj⟩, hi⟩
      exact (s j).unique x q1 q2 (hrel.mp h1).2 hj
    support := fun x q ⟨i, hi⟩ => by
      rw [← hcov]
      exact ⟨cov i, ⟨i, rfl⟩, (s i).support x q hi⟩
    compat_b1 := fun q ⟨i, hi⟩ =>
      ⟨⟨i, ((s i).compat_b1 q hi).1⟩, ⟨i, ((s i).compat_b1 q hi).2⟩⟩
    compat_b2 := fun q ⟨i, hi⟩ =>
      ⟨⟨i, ((s i).compat_b2 q hi).1⟩, ⟨i, ((s i).compat_b2 q hi).2⟩⟩
  }
  glue_res := fun U I cov hcov s hcompat i => by
    apply constPt4Sec_ext
    intro x q
    constructor
    · rintro ⟨hi, j, hj⟩
      have hij := hcompat i j
      have hrel : ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s i).rel x q) ↔
                  ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s j).rel x q) :=
        Eq.to_iff (congrArg (fun sec : ConstPt4Sec Q _ => sec.rel x q) hij)
      exact (hrel.mpr ⟨⟨hi, (s j).support x q hj⟩, hj⟩).2
    · intro hq
      exact ⟨(s i).support x q hq, i, hq⟩
  glue_unique := fun U I cov hcov t1 t2 h => by
    apply constPt4Sec_ext
    intro x q
    constructor
    · intro hq1
      have hx : U.1 x := t1.support x q hq1
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      have hrel := Eq.to_iff (congrArg (fun sec : ConstPt4Sec Q (cov i) => sec.rel x q) (h i))
      exact (hrel.mp ⟨hi, hq1⟩).2
    · intro hq2
      have hx : U.1 x := t2.support x q hq2
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      have hrel := Eq.to_iff (congrArg (fun sec : ConstPt4Sec Q (cov i) => sec.rel x q) (h i))
      exact (hrel.mpr ⟨hi, hq2⟩).2

private abbrev constPt4Map {F G : Sheaf pointFrame} (α : SheafHom F G) :
    SheafHom (constSheafPt4Obj F) (constSheafPt4Obj G) where
  app := fun U s => {
    rel := fun x q => ∃ f, s.rel x f ∧ q = α.app True f
    total := fun x hx => by
      obtain ⟨f, hf⟩ := s.total x hx
      exact ⟨α.app True f, f, hf, rfl⟩
    unique := fun x q1 q2 ⟨f1, hf1, h1⟩ ⟨f2, hf2, h2⟩ =>
      h1.trans ((congrArg (α.app True) (s.unique x f1 f2 hf1 hf2)).trans h2.symm)
    support := fun x _ ⟨f, hf, _⟩ => s.support x f hf
    compat_b1 := fun q ⟨f, hf, hq⟩ =>
      ⟨⟨f, (s.compat_b1 f hf).1, hq⟩, ⟨f, (s.compat_b1 f hf).2, hq⟩⟩
    compat_b2 := fun q ⟨f, hf, hq⟩ =>
      ⟨⟨f, (s.compat_b2 f hf).1, hq⟩, ⟨f, (s.compat_b2 f hf).2, hq⟩⟩
  }
  natural := fun _ _ => constPt4Sec_ext fun _ _ =>
    ⟨by rintro ⟨hv, f, hf, hq⟩; exact ⟨f, ⟨hv, hf⟩, hq⟩,
     by rintro ⟨f, ⟨hv, hf⟩, hq⟩; exact ⟨hv, f, hf, hq⟩⟩

private def constPt4OfPoint {Q : Sheaf pointFrame} (p : Prop) (s : Q.Sec p) :
    ConstPt4Sec Q (jPt4.toFun p) where
  rel := fun _ q => p ∧ Q.res (fun (_ : p) => trivial) q = s
  total := fun _ hp => by
    have hp_eq : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
    refine ⟨hp_eq ▸ s, hp, ?_⟩
    cases hp_eq
    exact Q.res_id s
  unique := fun _ q1 q2 ⟨hp, h1⟩ ⟨_, h2⟩ => by
    have hp_eq : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
    cases hp_eq
    have e1 : Q.res (pointFrame.le_refl True) q1 = q1 := Q.res_id q1
    have e2 : Q.res (pointFrame.le_refl True) q2 = q2 := Q.res_id q2
    exact e1.symm.trans (h1.trans (h2.symm.trans e2))
  support := fun _ _ h => h.1
  compat_b1 := fun _ h => ⟨h, h⟩
  compat_b2 := fun _ h => ⟨h, h⟩

private def constPt4Cov {Q : Sheaf pointFrame} {U : pseudoCircleFrame.Carrier}
    (s : ConstPt4Sec Q U) (q : Q.Sec True) : pseudoCircleFrame.Carrier :=
  ⟨fun x => U.1 x ∧ s.rel x q,
    ⟨fun ⟨hb1, hq⟩ => ⟨⟨(U.2.1 hb1).1, (s.compat_b1 q hq).1⟩, ⟨(U.2.1 hb1).2, (s.compat_b1 q hq).2⟩⟩,
     fun ⟨hb2, hq⟩ => ⟨⟨(U.2.2 hb2).1, (s.compat_b2 q hq).1⟩, ⟨(U.2.2 hb2).2, (s.compat_b2 q hq).2⟩⟩⟩⟩

private lemma constPt4Cov_sup {Q : Sheaf pointFrame} {U : pseudoCircleFrame.Carrier}
    (s : ConstPt4Sec Q U) :
    pseudoCircleFrame.sSup (fun V => ∃ q, constPt4Cov s q = V) = U := by
  apply Subtype.ext
  funext x
  exact propext
    ⟨fun ⟨_, ⟨q, rfl⟩, hx, _⟩ => hx,
     fun hx => by
      obtain ⟨q, hq⟩ := s.total x hx
      exact ⟨constPt4Cov s q, ⟨q, rfl⟩, hx, hq⟩⟩

private lemma constPt4AdjFrom_compat {Q : Sheaf pointFrame} {F : Sheaf pseudoCircleFrame}
    (β : SheafHom Q (directImage jPt4 F)) {U : pseudoCircleFrame.Carrier} (s : ConstPt4Sec Q U)
    (q1 q2 : Q.Sec True) :
    F.res (pseudoCircleFrame.inf_le_left (constPt4Cov s q1) (constPt4Cov s q2))
      (F.res (pseudoCircleFrame.le_top (constPt4Cov s q1)) (β.app True q1)) =
    F.res (pseudoCircleFrame.inf_le_right (constPt4Cov s q1) (constPt4Cov s q2))
      (F.res (pseudoCircleFrame.le_top (constPt4Cov s q2)) (β.app True q2)) := by
  let W := pseudoCircleFrame.inf (constPt4Cov s q1) (constPt4Cov s q2)
  exact F.glue_unique W { x : Pt4 // W.1 x } (fun _ => W)
    (by
      apply Subtype.ext
      funext y
      exact propext
        ⟨fun ⟨_, ⟨_, rfl⟩, hy⟩ => hy, fun hy => ⟨W, ⟨⟨y, hy⟩, rfl⟩, hy⟩⟩)
    _ _
    (fun ⟨x, ⟨_, hq1⟩, ⟨_, hq2⟩⟩ => by
      have hq : q1 = q2 := s.unique x q1 q2 hq1 hq2
      cases hq
      rfl)

private def constPt4AdjFrom {Q : Sheaf pointFrame} {F : Sheaf pseudoCircleFrame}
    (β : SheafHom Q (directImage jPt4 F)) : SheafHom (constSheafPt4Obj Q) F where
  app := fun U s =>
    F.glue U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
      (fun q => F.res (pseudoCircleFrame.le_top (constPt4Cov s q)) (β.app True q))
      (constPt4AdjFrom_compat β s)
  natural := fun {U V} h s => by
    let sV : ConstPt4Sec Q V := (constSheafPt4Obj Q).res h s
    apply F.glue_unique V (Q.Sec True) (constPt4Cov sV) (constPt4Cov_sup sV)
    intro q
    have hR := F.glue_res V (Q.Sec True) (constPt4Cov sV) (constPt4Cov_sup sV)
      (fun q' => F.res (pseudoCircleFrame.le_top (constPt4Cov sV q')) (β.app True q'))
      (constPt4AdjFrom_compat β sV) q
    have hle : pseudoCircleFrame.le (constPt4Cov sV q) (constPt4Cov s q) :=
      fun x ⟨hxV, _, hxq⟩ => ⟨h x hxV, hxq⟩
    have hstep := F.glue_res U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
      (fun q' => F.res (pseudoCircleFrame.le_top (constPt4Cov s q')) (β.app True q'))
      (constPt4AdjFrom_compat β s) q
    have hqV : pseudoCircleFrame.le (constPt4Cov sV q) V := fun _ hx => hx.1
    have hqU : pseudoCircleFrame.le (constPt4Cov s q) U := fun _ hx => hx.1
    have hL1 := F.res_comp hqV h
      (F.glue U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
        (fun q' => F.res (pseudoCircleFrame.le_top (constPt4Cov s q')) (β.app True q'))
        (constPt4AdjFrom_compat β s))
    have hL2 := (F.res_comp hle hqU
      (F.glue U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
        (fun q' => F.res (pseudoCircleFrame.le_top (constPt4Cov s q')) (β.app True q'))
        (constPt4AdjFrom_compat β s))).symm
    have hL3 := congrArg (F.res hle) hstep
    have hL4 := F.res_comp hle (pseudoCircleFrame.le_top (constPt4Cov s q)) (β.app True q)
    exact hL1.trans (hL2.trans (hL3.trans (hL4.trans hR.symm)))

private def constSheafPt4 : GeometricPullback jPt4 where
  obj := constSheafPt4Obj
  map := constPt4Map
  map_id := fun F => by
    apply sheafHom_ext
    intro U s
    exact constPt4Sec_ext fun x q =>
      ⟨fun ⟨f, hf, hq⟩ => hq ▸ hf, fun hq => ⟨q, hq, rfl⟩⟩
  map_comp := fun β α => by
    apply sheafHom_ext
    intro U s
    exact constPt4Sec_ext fun x q =>
      ⟨fun ⟨f, hf, hq⟩ => ⟨α.app True f, ⟨f, hf, rfl⟩, hq⟩,
       fun ⟨g, ⟨f, hf, hfg⟩, hq⟩ => ⟨f, hf, hq.trans (congrArg (β.app True) hfg)⟩⟩
  adjTo := fun {Q F} α => {
    app := fun p s => α.app (jPt4.toFun p) (constPt4OfPoint p s)
    natural := fun {p1 p2} h s => by
      have hle : pseudoCircleFrame.le (jPt4.toFun p2) (jPt4.toFun p1) := fun _ hp => h hp
      have hnat : (directImage jPt4 F).res h (α.app (jPt4.toFun p1) (constPt4OfPoint p1 s)) =
          α.app (jPt4.toFun p2) ((constSheafPt4Obj Q).res hle (constPt4OfPoint p1 s)) :=
        α.natural hle (constPt4OfPoint p1 s)
      refine hnat.trans (congrArg (α.app (jPt4.toFun p2)) ?_)
      apply constPt4Sec_ext
      intro x q
      constructor
      · rintro ⟨hp2, _, hres⟩
        refine ⟨hp2, ?_⟩
        rw [← hres]
        exact (Q.res_comp _ _ q).symm
      · rintro ⟨hp2, hres⟩
        refine ⟨hp2, h hp2, ?_⟩
        have hp2_eq : p2 = True := propext ⟨fun _ => trivial, fun _ => hp2⟩
        have hp1_eq : p1 = True := propext ⟨fun _ => trivial, fun _ => h hp2⟩
        cases hp2_eq; cases hp1_eq
        have e1 : Q.res (pointFrame.le_refl True) q = q := Q.res_id q
        have e2 : Q.res (pointFrame.le_refl True) s = s := Q.res_id s
        exact e1.trans ((e1.symm.trans hres).trans e2)
  }
  adjFrom := constPt4AdjFrom
  adj_left_inv := fun {Q F} α => by
    apply sheafHom_ext
    intro U s
    apply F.glue_unique U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
    intro q
    let β : SheafHom Q (directImage jPt4 F) := {
      app := fun p s0 => α.app (jPt4.toFun p) (constPt4OfPoint p s0)
      natural := fun {p1 p2} h s0 => by
        have hle : pseudoCircleFrame.le (jPt4.toFun p2) (jPt4.toFun p1) := fun _ hp => h hp
        have hnat : (directImage jPt4 F).res h (α.app (jPt4.toFun p1) (constPt4OfPoint p1 s0)) =
            α.app (jPt4.toFun p2) ((constSheafPt4Obj Q).res hle (constPt4OfPoint p1 s0)) :=
          α.natural hle (constPt4OfPoint p1 s0)
        refine hnat.trans (congrArg (α.app (jPt4.toFun p2)) (constPt4Sec_ext fun _ q0 => ⟨?_, ?_⟩))
        · rintro ⟨hp2, _, hres⟩
          exact ⟨hp2, by rw [← hres]; exact (Q.res_comp _ _ q0).symm⟩
        · rintro ⟨hp2, hres⟩
          refine ⟨hp2, h hp2, ?_⟩
          have hp2_eq : p2 = True := propext ⟨fun _ => trivial, fun _ => hp2⟩
          have hp1_eq : p1 = True := propext ⟨fun _ => trivial, fun _ => h hp2⟩
          cases hp2_eq; cases hp1_eq
          have e1 : Q.res (pointFrame.le_refl True) q0 = q0 := Q.res_id q0
          have e2 : Q.res (pointFrame.le_refl True) s0 = s0 := Q.res_id s0
          exact e1.trans ((e1.symm.trans hres).trans e2)
    }
    have hL := F.glue_res U (Q.Sec True) (constPt4Cov s) (constPt4Cov_sup s)
      (fun q' => F.res (pseudoCircleFrame.le_top (constPt4Cov s q')) (β.app True q'))
      (constPt4AdjFrom_compat β s) q
    have hnat1 := α.natural (pseudoCircleFrame.le_top (constPt4Cov s q)) (constPt4OfPoint True q)
    have hnat2 := α.natural (constPt4Cov_sup s ▸ pseudoCircleFrame.le_sSup (S := fun W => ∃ k, constPt4Cov s k = W) ⟨q, rfl⟩) s
    refine hL.trans (hnat1.trans ((congrArg (α.app (constPt4Cov s q)) ?_).trans hnat2.symm))
    apply constPt4Sec_ext
    intro x q'
    constructor
    · rintro ⟨⟨hxU, hxq⟩, _, hres⟩
      have e : Q.res (pointFrame.le_refl True) q' = q' := Q.res_id q'
      have eq' : q' = q := e.symm.trans hres
      exact ⟨⟨hxU, hxq⟩, eq' ▸ hxq⟩
    · rintro ⟨⟨hxU, hxq⟩, hxq'⟩
      refine ⟨⟨hxU, hxq⟩, trivial, ?_⟩
      have e : Q.res (pointFrame.le_refl True) q' = q' := Q.res_id q'
      exact e.trans (s.unique x q' q hxq' hxq)
  adj_right_inv := fun {Q F} β => by
    apply sheafHom_ext
    intro p s
    exact F.glue_unique (jPt4.toFun p) (PLift p) (fun _ => jPt4.toFun p)
      (by
        apply Subtype.ext
        funext x
        exact propext ⟨fun ⟨_, ⟨⟨hp⟩, rfl⟩, _⟩ => hp, fun hp => ⟨_, ⟨⟨hp⟩, rfl⟩, hp⟩⟩)
      _ _
      (fun ⟨hp⟩ => by
        have hp_eq : p = True := propext ⟨fun _ => trivial, fun _ => hp⟩
        cases hp_eq
        have hcov_s : constPt4Cov (constPt4OfPoint True s) s = pseudoCircleFrame.top := by
          apply Subtype.ext
          funext x
          exact propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, Q.res_id s⟩⟩
        have hres := F.glue_res pseudoCircleFrame.top (Q.Sec True)
          (constPt4Cov (constPt4OfPoint True s))
          (constPt4Cov_sup (constPt4OfPoint True s))
          (fun q => F.res (pseudoCircleFrame.le_top _) (β.app True q))
          (constPt4AdjFrom_compat β (constPt4OfPoint True s)) s
        have htr : ∀ {X : pseudoCircleFrame.Carrier} (hX : X = pseudoCircleFrame.top)
            (hle : pseudoCircleFrame.le X pseudoCircleFrame.top)
            (t1 t2 : F.Sec pseudoCircleFrame.top),
            F.res hle t1 = F.res hle t2 → t1 = t2 := by
          rintro _ rfl hle t1 t2 h
          rw [F.res_id, F.res_id] at h
          exact h
        have hmid : (constPt4AdjFrom β).app pseudoCircleFrame.top (constPt4OfPoint True s) =
            β.app True s := htr hcov_s _ _ _ hres
        exact congrArg (F.res (pseudoCircleFrame.le_refl pseudoCircleFrame.top)) hmid)
  preservesTerminal := fun T hT => by
    intro G
    obtain ⟨t0, ht0⟩ := isTerminal_sec_unique hT True
    refine ⟨{
      app := fun U _ => {
        rel := fun x q => U.1 x ∧ q = t0
        total := fun x hx => ⟨t0, hx, rfl⟩
        unique := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm
        support := fun _ _ h => h.1
        compat_b1 := fun _ ⟨hb1, hq⟩ => ⟨⟨(U.2.1 hb1).1, hq⟩, ⟨(U.2.1 hb1).2, hq⟩⟩
        compat_b2 := fun _ ⟨hb2, hq⟩ => ⟨⟨(U.2.2 hb2).1, hq⟩, ⟨(U.2.2 hb2).2, hq⟩⟩
      }
      natural := fun {U V} h _ => constPt4Sec_ext fun x q =>
        ⟨fun ⟨hxV, _, hq⟩ => ⟨hxV, hq⟩, fun ⟨hxV, hq⟩ => ⟨hxV, h x hxV, hq⟩⟩
    }, ?_⟩
    intro g
    cases g with
    | mk app nat =>
      congr
      funext U s
      apply constPt4Sec_ext
      intro x q
      constructor
      · intro hq
        exact ⟨(app U s).support x q hq, ht0 q⟩
      · rintro ⟨hx, rfl⟩
        obtain ⟨q', hq'⟩ := (app U s).total x hx
        exact (ht0 q') ▸ hq'

private def z2Grp : Grp.{0} where
  Carrier := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

private lemma z2Grp_nontrivial : z2Grp.IsNontrivial :=
  ⟨true, Bool.noConfusion⟩

private structure TwSec (G : Grp.{0}) (g0 : G.Carrier) (U : pseudoCircleFrame.Carrier) where
  rel : Pt4 → G.Carrier → Prop
  total : ∀ x, U.1 x → ∃ g, rel x g
  unique : ∀ x g1 g2, rel x g1 → rel x g2 → g1 = g2
  support : ∀ x g, rel x g → U.1 x
  compat_b1 : ∀ g, rel .b1 g → rel .a1 g ∧ rel .a2 g
  compat_b2 : ∀ g, rel .b2 g → rel .a1 g ∧ rel .a2 (G.mul g0 g)

private lemma twSec_ext {G : Grp.{0}} {g0 : G.Carrier} {U : pseudoCircleFrame.Carrier}
    {s1 s2 : TwSec G g0 U} (h : ∀ x g, s1.rel x g ↔ s2.rel x g) : s1 = s2 := by
  cases s1; cases s2
  simp only [TwSec.mk.injEq]
  exact funext fun x => funext fun g => propext (h x g)

private abbrev twistedSheaf (G : Grp.{0}) (g0 : G.Carrier) : Sheaf pseudoCircleFrame where
  Sec := TwSec G g0
  res := fun {U V} h s => {
    rel := fun x g => V.1 x ∧ s.rel x g
    total := fun x hx => by
      obtain ⟨g, hg⟩ := s.total x (h x hx)
      exact ⟨g, hx, hg⟩
    unique := fun x _ _ h1 h2 => s.unique x _ _ h1.2 h2.2
    support := fun _ _ hxg => hxg.1
    compat_b1 := fun g ⟨hb1, hrel⟩ =>
      ⟨⟨(V.2.1 hb1).1, (s.compat_b1 g hrel).1⟩, ⟨(V.2.1 hb1).2, (s.compat_b1 g hrel).2⟩⟩
    compat_b2 := fun g ⟨hb2, hrel⟩ =>
      ⟨⟨(V.2.2 hb2).1, (s.compat_b2 g hrel).1⟩, ⟨(V.2.2 hb2).2, (s.compat_b2 g hrel).2⟩⟩
  }
  res_id := fun s => twSec_ext fun x g => ⟨fun h => h.2, fun h => ⟨s.support x g h, h⟩⟩
  res_comp := fun h1 _ _ => twSec_ext fun x _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h1 x h.1, h.2⟩⟩
  glue := fun U I cov hcov s hcompat => {
    rel := fun x g => ∃ i, (s i).rel x g
    total := fun x hx => by
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      obtain ⟨g, hg⟩ := (s i).total x hi
      exact ⟨g, i, hg⟩
    unique := fun x g1 g2 ⟨i, hi⟩ ⟨j, hj⟩ => by
      have hij := hcompat i j
      have hrel : ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s i).rel x g1) ↔
                  ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s j).rel x g1) :=
        Eq.to_iff (congrArg (fun sec : TwSec G g0 _ => sec.rel x g1) hij)
      exact (s j).unique x g1 g2 (hrel.mp ⟨⟨(s i).support x g1 hi, (s j).support x g2 hj⟩, hi⟩).2 hj
    support := fun x g ⟨i, hi⟩ => by
      rw [← hcov]
      exact ⟨cov i, ⟨i, rfl⟩, (s i).support x g hi⟩
    compat_b1 := fun g ⟨i, hi⟩ =>
      ⟨⟨i, ((s i).compat_b1 g hi).1⟩, ⟨i, ((s i).compat_b1 g hi).2⟩⟩
    compat_b2 := fun g ⟨i, hi⟩ =>
      ⟨⟨i, ((s i).compat_b2 g hi).1⟩, ⟨i, ((s i).compat_b2 g hi).2⟩⟩
  }
  glue_res := fun U I cov hcov s hcompat i => by
    apply twSec_ext
    intro x g
    constructor
    · rintro ⟨hi, j, hj⟩
      have hij := hcompat i j
      have hrel : ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s i).rel x g) ↔
                  ((pseudoCircleFrame.inf (cov i) (cov j)).1 x ∧ (s j).rel x g) :=
        Eq.to_iff (congrArg (fun sec : TwSec G g0 _ => sec.rel x g) hij)
      exact (hrel.mpr ⟨⟨hi, (s j).support x g hj⟩, hj⟩).2
    · intro hg
      exact ⟨(s i).support x g hg, i, hg⟩
  glue_unique := fun U I cov hcov t1 t2 h => by
    apply twSec_ext
    intro x g
    constructor
    · intro hg1
      have hx : U.1 x := t1.support x g hg1
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      have hrel := Eq.to_iff (congrArg (fun sec : TwSec G g0 (cov i) => sec.rel x g) (h i))
      exact (hrel.mp ⟨hi, hg1⟩).2
    · intro hg2
      have hx : U.1 x := t2.support x g hg2
      rw [← hcov] at hx
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx
      have hrel := Eq.to_iff (congrArg (fun sec : TwSec G g0 (cov i) => sec.rel x g) (h i))
      exact (hrel.mpr ⟨hi, hg2⟩).2

private def openV1 : pseudoCircleFrame.Carrier :=
  ⟨fun x => x = .a1 ∨ x = .a2 ∨ x = .b1,
    ⟨fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
     fun h => by cases h with | inl h => cases h | inr h => cases h with | inl h => cases h | inr h => cases h⟩⟩

private def openV2 : pseudoCircleFrame.Carrier :=
  ⟨fun x => x = .a1 ∨ x = .a2 ∨ x = .b2,
    ⟨(fun h => by cases h with | inl h => cases h | inr h => cases h with | inl h => cases h | inr h => cases h),
     (fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)⟩⟩

private abbrev twistedTorsor (G : Grp.{0}) (g0 : G.Carrier) : GTorsor G pseudoCircleFrame where
  sheaf := twistedSheaf G g0
  act := fun U s g => {
    rel := fun x y => ∃ z, s.rel x z ∧ y = G.mul z g
    total := fun x hx => by
      obtain ⟨z, hz⟩ := s.total x hx
      exact ⟨G.mul z g, z, hz, rfl⟩
    unique := fun x y1 y2 ⟨z1, hz1, h1⟩ ⟨z2, hz2, h2⟩ =>
      h1.trans ((congrArg (fun z => G.mul z g) (s.unique x z1 z2 hz1 hz2)).trans h2.symm)
    support := fun x _ ⟨z, hz, _⟩ => s.support x z hz
    compat_b1 := fun y ⟨z, hz, hy⟩ =>
      ⟨⟨z, (s.compat_b1 z hz).1, hy⟩, ⟨z, (s.compat_b1 z hz).2, hy⟩⟩
    compat_b2 := fun y ⟨z, hz, hy⟩ =>
      ⟨⟨z, (s.compat_b2 z hz).1, hy⟩,
       ⟨G.mul g0 z, (s.compat_b2 z hz).2, hy.symm ▸ (G.mul_assoc g0 z g).symm⟩⟩
  }
  act_one := fun U s => twSec_ext fun x y =>
    ⟨fun ⟨z, hz, hy⟩ => by rw [hy, G.mul_one]; exact hz,
     fun hy => ⟨y, hy, (G.mul_one y).symm⟩⟩
  act_mul := fun U s g h => twSec_ext fun x y =>
    ⟨by rintro ⟨w, ⟨z, hz, hw⟩, hy⟩; exact ⟨z, hz, by rw [hy, hw, G.mul_assoc]⟩,
     by rintro ⟨z, hz, hy⟩; exact ⟨G.mul z g, ⟨z, hz, rfl⟩, by rw [hy, G.mul_assoc]⟩⟩
  act_res := fun h s g => twSec_ext fun x y =>
    ⟨by rintro ⟨hv, z, hz, hy⟩; exact ⟨z, ⟨hv, hz⟩, hy⟩,
     by rintro ⟨z, ⟨hv, hz⟩, hy⟩; exact ⟨hv, z, hz, hy⟩⟩
  locally_inhabited := by
    refine ⟨Bool, fun b => if b then openV2 else openV1, ?_, ?_⟩
    · apply Subtype.ext
      funext x
      exact propext ⟨fun _ => trivial, fun _ => by
        cases x with
        | a1 => exact ⟨openV1, ⟨false, rfl⟩, Or.inl rfl⟩
        | a2 => exact ⟨openV1, ⟨false, rfl⟩, Or.inr (Or.inl rfl)⟩
        | b1 => exact ⟨openV1, ⟨false, rfl⟩, Or.inr (Or.inr rfl)⟩
        | b2 => exact ⟨openV2, ⟨true, rfl⟩, Or.inr (Or.inr rfl)⟩⟩
    · intro b
      cases b with
      | false =>
        refine ⟨{
          rel := fun x g => openV1.1 x ∧ g = G.one
          total := fun x hx => ⟨G.one, hx, rfl⟩
          unique := fun _ _ _ h1 h2 => h1.2.trans h2.2.symm
          support := fun _ _ h => h.1
          compat_b1 := fun _ ⟨_, h1⟩ => ⟨⟨Or.inl rfl, h1⟩, ⟨Or.inr (Or.inl rfl), h1⟩⟩
          compat_b2 := fun _ ⟨hb2, _⟩ => by
            cases hb2 with | inl h => cases h | inr h => cases h with | inl h => cases h | inr h => cases h
        }⟩
      | true =>
        refine ⟨{
          rel := fun x g => (x = .a1 ∧ g = G.one) ∨ (x = .a2 ∧ g = g0) ∨ (x = .b2 ∧ g = G.one)
          total := fun x hx => by
            cases hx with
            | inl h => exact ⟨G.one, Or.inl ⟨h, rfl⟩⟩
            | inr h =>
              cases h with
              | inl h => exact ⟨g0, Or.inr (Or.inl ⟨h, rfl⟩)⟩
              | inr h => exact ⟨G.one, Or.inr (Or.inr ⟨h, rfl⟩)⟩
          unique := fun x g1 g2 h1 h2 => by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
              first | rfl | cases h
          support := fun x _ h => by
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          compat_b1 := fun _ h => by
            rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          compat_b2 := fun g h => by
            rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · cases h
            · cases h
            · rw [G.mul_one]
              exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        }⟩
  locally_transitive := fun U x y => by
    let cov : G.Carrier → pseudoCircleFrame.Carrier := fun g =>
      ⟨fun p => U.1 p ∧ ∀ a b, x.rel p a → y.rel p b → G.mul a g = b,
        ⟨fun ⟨hb1, hrel⟩ =>
          ⟨⟨(U.2.1 hb1).1, fun a b ha hb => by
              obtain ⟨a', ha'⟩ := x.total .b1 hb1
              obtain ⟨b', hb'⟩ := y.total .b1 hb1
              have ea : a = a' := x.unique .a1 a a' ha (x.compat_b1 a' ha').1
              have eb : b = b' := y.unique .a1 b b' hb (y.compat_b1 b' hb').1
              rw [ea, eb]; exact hrel a' b' ha' hb'⟩,
           ⟨(U.2.1 hb1).2, fun a b ha hb => by
              obtain ⟨a', ha'⟩ := x.total .b1 hb1
              obtain ⟨b', hb'⟩ := y.total .b1 hb1
              have ea : a = a' := x.unique .a2 a a' ha (x.compat_b1 a' ha').2
              have eb : b = b' := y.unique .a2 b b' hb (y.compat_b1 b' hb').2
              rw [ea, eb]; exact hrel a' b' ha' hb'⟩⟩,
         fun ⟨hb2, hrel⟩ =>
          ⟨⟨(U.2.2 hb2).1, fun a b ha hb => by
              obtain ⟨a', ha'⟩ := x.total .b2 hb2
              obtain ⟨b', hb'⟩ := y.total .b2 hb2
              have ea : a = a' := x.unique .a1 a a' ha (x.compat_b2 a' ha').1
              have eb : b = b' := y.unique .a1 b b' hb (y.compat_b2 b' hb').1
              rw [ea, eb]; exact hrel a' b' ha' hb'⟩,
           ⟨(U.2.2 hb2).2, fun a b ha hb => by
              obtain ⟨a', ha'⟩ := x.total .b2 hb2
              obtain ⟨b', hb'⟩ := y.total .b2 hb2
              have ea : a = G.mul g0 a' := x.unique .a2 a _ ha (x.compat_b2 a' ha').2
              have eb : b = G.mul g0 b' := y.unique .a2 b _ hb (y.compat_b2 b' hb').2
              rw [ea, eb, G.mul_assoc, hrel a' b' ha' hb']⟩⟩⟩⟩
    have hcov : pseudoCircleFrame.sSup (fun V => ∃ g, cov g = V) = U := by
      apply Subtype.ext
      funext p
      exact propext
        ⟨fun ⟨_, ⟨g, rfl⟩, hp, _⟩ => hp,
         fun hp => by
          obtain ⟨a, ha⟩ := x.total p hp
          obtain ⟨b, hb⟩ := y.total p hp
          refine ⟨cov (G.mul (G.inv a) b), ⟨G.mul (G.inv a) b, rfl⟩, hp, fun a' b' ha' hb' => ?_⟩
          have ea : a' = a := x.unique p a' a ha' ha
          have eb : b' = b := y.unique p b' b hb' hb
          rw [ea, eb, ← G.mul_assoc, G.mul_inv, G.one_mul]⟩
    refine ⟨cov, hcov, fun g => twSec_ext fun p b => ?_⟩
    constructor
    · rintro ⟨⟨hp, hrel⟩, a, ha, rfl⟩
      obtain ⟨b', hb'⟩ := y.total p hp
      have heq : G.mul a g = b' := hrel a b' ha hb'
      exact ⟨⟨hp, hrel⟩, heq ▸ hb'⟩
    · rintro ⟨⟨hp, hrel⟩, hb⟩
      obtain ⟨a, ha⟩ := x.total p hp
      exact ⟨⟨hp, hrel⟩, a, ha, (hrel a b ha hb).symm⟩
  locally_free := fun U V hVU x g1 g2 heq hne => by
    apply Subtype.ext
    funext p
    exact propext ⟨fun hp => by
      obtain ⟨a, ha⟩ := x.total p (hVU p hp)
      have hrel := Eq.to_iff (congrArg (fun sec : TwSec G g0 V => sec.rel p (G.mul a g1)) heq)
      have h1 : V.1 p ∧ ∃ z, x.rel p z ∧ G.mul a g1 = G.mul z g1 := ⟨hp, a, ha, rfl⟩
      obtain ⟨_, z, hz, hmul⟩ := hrel.mp h1
      have ez : z = a := x.unique p z a hz ha
      rw [ez] at hmul
      have hg : g1 = g2 := by
        have h2 := congrArg (G.mul (G.inv a)) hmul
        rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h2
        exact h2
      exact hne hg, False.elim⟩

private lemma twistedTorsor_no_global_sec (G : Grp.{0}) (g0 : G.Carrier) (hg0 : g0 ≠ G.one) :
    ¬ Nonempty ((twistedTorsor G g0).sheaf.Sec pseudoCircleFrame.top) := by
  rintro ⟨t⟩
  let t : TwSec G g0 pseudoCircleFrame.top := t
  obtain ⟨g1, hb1⟩ := t.total .b1 trivial
  obtain ⟨g2, hb2⟩ := t.total .b2 trivial
  have h1 := t.compat_b1 g1 hb1
  have h2 := t.compat_b2 g2 hb2
  have heq12 : g1 = g2 := t.unique .a1 g1 g2 h1.1 h2.1
  have heq2 : g1 = G.mul g0 g2 := t.unique .a2 g1 (G.mul g0 g2) h1.2 h2.2
  rw [← heq12] at heq2
  have h3 := congrArg (fun x => G.mul x (G.inv g1)) heq2
  rw [G.mul_assoc, G.mul_inv, G.mul_one] at h3
  exact hg0 h3.symm

private lemma part4_bg_not_essSurj (G : Grp.{0}) (hG : G.IsNontrivial)
    (P : GeometricPullback jPt4) : ¬ TorsorPullbackEssSurj G P := by
  obtain ⟨g0, hg0⟩ := hG
  intro hess
  obtain ⟨Q, ⟨iso⟩⟩ := hess (twistedTorsor G g0)
  obtain ⟨I, cov, hcov, hinh⟩ := Q.locally_inhabited
  have htop : ∃ p, (∃ i, cov i = p) ∧ p := by
    change pointFrame.sSup (fun V => ∃ i, cov i = V)
    rw [hcov]
    trivial
  obtain ⟨p, ⟨i, rfl⟩, hp⟩ := htop
  have hp_eq : cov i = True := propext ⟨fun _ => trivial, fun _ => hp⟩
  obtain ⟨q0⟩ := hinh i
  have qTop : Q.sheaf.Sec True := hp_eq ▸ q0
  let sHom : SheafHom (terminalSheaf pointFrame) Q.sheaf := {
    app := fun r _ => Q.sheaf.res (fun (_ : r) => trivial) qTop
    natural := fun h _ => Q.sheaf.res_comp _ _ qTop
  }
  have hT := P.preservesTerminal (terminalSheaf pointFrame) (terminalSheaf_isTerminal pointFrame)
  obtain ⟨tHom, _⟩ := hT (terminalSheaf pseudoCircleFrame)
  let glob : SheafHom (terminalSheaf pseudoCircleFrame) (twistedTorsor G g0).sheaf :=
    SheafHom.comp iso.hom (SheafHom.comp (P.map sHom) tHom)
  exact twistedTorsor_no_global_sec G g0 hg0 ⟨glob.app pseudoCircleFrame.top PUnit.unit⟩

end OMA.S_mo_385289

open OMA.S_mo_385289 in
theorem OMA.solution : type_of% @OMA.S_mo_385289.main :=
  ⟨part1_stoneCech_exists,
   part2_localic_char,
   ⟨jSierp, jSierp_isStoneCech, ⟨constSheafSierp⟩, part3_sierp_not_essSurj⟩,
   ⟨jPt4, jPt4_isStoneCech, ⟨constSheafPt4⟩, ⟨z2Grp, z2Grp_nontrivial⟩, part4_bg_not_essSurj⟩⟩
