import OMAStatements.S_mo_299149

open OMA.S_mo_299149

private theorem shift1_elimSort (c : SetCoding) (d k : Nat) :
    ∀ Ψ : TwoSortedForm, shift1 d k (elimSort c Ψ) = elimSort c (shift2 d k Ψ)
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .isNat x => c.shift_dom d k x
  | .isZero x => c.shift_isZero d k x
  | .isSucc x y => c.shift_isSucc d k x y
  | .isAdd x y z => c.shift_isAdd d k x y z
  | .isMul x y z => c.shift_isMul d k x y z
  | .bot => rfl
  | .imp p q => by
      simp only [elimSort, shift1, shift2, shift1_elimSort c d k p, shift1_elimSort c d k q]
  | .and p q => by
      simp only [elimSort, shift1, shift2, shift1_elimSort c d k p, shift1_elimSort c d k q]
  | .or p q => by
      simp only [elimSort, shift1, shift2, shift1_elimSort c d k p, shift1_elimSort c d k q]
  | .allS p => by
      simp only [elimSort, shift1, shift2, shift1_elimSort c d (k + 1) p]
  | .exS p => by
      simp only [elimSort, shift1, shift2, shift1_elimSort c d (k + 1) p]
  | .allN p => by
      simp only [elimSort, shift1, shift2, c.shift_dom d (k + 1) 0, shift1_elimSort c d (k + 1) p]
      rfl
  | .exN p => by
      simp only [elimSort, shift1, shift2, c.shift_dom d (k + 1) 0, shift1_elimSort c d (k + 1) p]
      rfl

private theorem subst1_elimSort (c : SetCoding) (k v : Nat) :
    ∀ Ψ : TwoSortedForm, subst1 k v (elimSort c Ψ) = elimSort c (subst2 k v Ψ)
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .isNat x => c.subst_dom k v x
  | .isZero x => c.subst_isZero k v x
  | .isSucc x y => c.subst_isSucc k v x y
  | .isAdd x y z => c.subst_isAdd k v x y z
  | .isMul x y z => c.subst_isMul k v x y z
  | .bot => rfl
  | .imp p q => by
      simp only [elimSort, subst1, subst2, subst1_elimSort c k v p, subst1_elimSort c k v q]
  | .and p q => by
      simp only [elimSort, subst1, subst2, subst1_elimSort c k v p, subst1_elimSort c k v q]
  | .or p q => by
      simp only [elimSort, subst1, subst2, subst1_elimSort c k v p, subst1_elimSort c k v q]
  | .allS p => by
      simp only [elimSort, subst1, subst2, subst1_elimSort c (k + 1) (v + 1) p]
  | .exS p => by
      simp only [elimSort, subst1, subst2, subst1_elimSort c (k + 1) (v + 1) p]
  | .allN p => by
      simp only [elimSort, subst1, subst2, c.subst_dom (k + 1) (v + 1) 0,
        subst1_elimSort c (k + 1) (v + 1) p]
      rfl
  | .exN p => by
      simp only [elimSort, subst1, subst2, c.subst_dom (k + 1) (v + 1) 0,
        subst1_elimSort c (k + 1) (v + 1) p]
      rfl

private theorem elimSort_embed1 (c : SetCoding) :
    ∀ ψ : SetForm, elimSort c (embed1 ψ) = ψ
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .bot => rfl
  | .imp p q => by simp only [embed1, elimSort, elimSort_embed1 c p, elimSort_embed1 c q]
  | .and p q => by simp only [embed1, elimSort, elimSort_embed1 c p, elimSort_embed1 c q]
  | .or p q => by simp only [embed1, elimSort, elimSort_embed1 c p, elimSort_embed1 c q]
  | .all p => by simp only [embed1, elimSort, elimSort_embed1 c p]
  | .ex p => by simp only [embed1, elimSort, elimSort_embed1 c p]

private theorem prov2_to_prov1 (c : SetCoding) (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hAx : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ)) {Ψ : TwoSortedForm}
    (h : IProv2 ZFI Ψ) : IProv1 IZF (elimSort c Ψ) := by
  induction h with
  | ax hZ => exact hAx _ hZ
  | k => exact IProv1.k
  | s => exact IProv1.s
  | efq => exact IProv1.efq
  | andIntro => exact IProv1.andIntro
  | andElimL => exact IProv1.andElimL
  | andElimR => exact IProv1.andElimR
  | orIntroL => exact IProv1.orIntroL
  | orIntroR => exact IProv1.orIntroR
  | orElim => exact IProv1.orElim
  | @allSElim p v =>
      change IProv1 IZF (.imp (.all (elimSort c p)) (elimSort c (subst2 0 v p)))
      rw [← subst1_elimSort c 0 v p]
      exact IProv1.allElim v
  | @allSIntro p q _ ih =>
      change IProv1 IZF (.imp (elimSort c p) (.all (elimSort c q)))
      apply IProv1.allIntro
      rw [shift1_elimSort c 1 0 p]
      exact ih
  | @exSIntro p v =>
      change IProv1 IZF (.imp (elimSort c (subst2 0 v p)) (.ex (elimSort c p)))
      rw [← subst1_elimSort c 0 v p]
      exact IProv1.exIntro v
  | @exSElim p q _ ih =>
      change IProv1 IZF (.imp (.ex (elimSort c p)) (elimSort c q))
      apply IProv1.exElim
      rw [shift1_elimSort c 1 0 q]
      exact ih
  | @allNElim p v =>
      have hsub : subst1 0 v (.imp (c.dom 0) (elimSort c p)) =
          .imp (c.dom v) (elimSort c (subst2 0 v p)) := by
        simp only [subst1, c.subst_dom 0 v 0, subst1_elimSort c 0 v p]
        rfl
      change IProv1 IZF (.imp (.all (.imp (c.dom 0) (elimSort c p)))
        (.imp (c.dom v) (elimSort c (subst2 0 v p))))
      rw [← hsub]
      exact IProv1.allElim v
  | @allNIntro p q _ ih =>
      change IProv1 IZF (.imp (elimSort c p) (.all (.imp (c.dom 0) (elimSort c q))))
      apply IProv1.allIntro
      rw [shift1_elimSort c 1 0 p]
      exact ih
  | @exNIntro p v =>
      have hsub : subst1 0 v (.and (c.dom 0) (elimSort c p)) =
          .and (c.dom v) (elimSort c (subst2 0 v p)) := by
        simp only [subst1, c.subst_dom 0 v 0, subst1_elimSort c 0 v p]
        rfl
      change IProv1 IZF (.imp (.and (c.dom v) (elimSort c (subst2 0 v p)))
        (.ex (.and (c.dom 0) (elimSort c p))))
      rw [← hsub]
      exact IProv1.exIntro v
  | @exNElim p q _ ih =>
      change IProv1 IZF (.imp (.ex (.and (c.dom 0) (elimSort c p))) (elimSort c q))
      apply IProv1.exElim
      rw [shift1_elimSort c 1 0 q]
      exact ih
  | mp _ _ ih1 ih2 => exact IProv1.mp ih1 ih2

private theorem shift2_embed1 (d k : Nat) :
    ∀ ψ : SetForm, shift2 d k (embed1 ψ) = embed1 (shift1 d k ψ)
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .bot => rfl
  | .imp p q => by simp only [embed1, shift1, shift2, shift2_embed1 d k p, shift2_embed1 d k q]
  | .and p q => by simp only [embed1, shift1, shift2, shift2_embed1 d k p, shift2_embed1 d k q]
  | .or p q => by simp only [embed1, shift1, shift2, shift2_embed1 d k p, shift2_embed1 d k q]
  | .all p => by simp only [embed1, shift1, shift2, shift2_embed1 d (k + 1) p]
  | .ex p => by simp only [embed1, shift1, shift2, shift2_embed1 d (k + 1) p]

private theorem subst2_embed1 (k v : Nat) :
    ∀ ψ : SetForm, subst2 k v (embed1 ψ) = embed1 (subst1 k v ψ)
  | .eq _ _ => rfl
  | .mem _ _ => rfl
  | .bot => rfl
  | .imp p q => by simp only [embed1, subst1, subst2, subst2_embed1 k v p, subst2_embed1 k v q]
  | .and p q => by simp only [embed1, subst1, subst2, subst2_embed1 k v p, subst2_embed1 k v q]
  | .or p q => by simp only [embed1, subst1, subst2, subst2_embed1 k v p, subst2_embed1 k v q]
  | .all p => by simp only [embed1, subst1, subst2, subst2_embed1 (k + 1) (v + 1) p]
  | .ex p => by simp only [embed1, subst1, subst2, subst2_embed1 (k + 1) (v + 1) p]

private theorem prov1_to_prov2 (IZF : SetForm → Prop) (ZFI : TwoSortedForm → Prop)
    (hExt : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ)) {ψ : SetForm}
    (h : IProv1 IZF ψ) : IProv2 ZFI (embed1 ψ) := by
  induction h with
  | ax hI => exact hExt _ hI
  | k => exact IProv2.k
  | s => exact IProv2.s
  | efq => exact IProv2.efq
  | andIntro => exact IProv2.andIntro
  | andElimL => exact IProv2.andElimL
  | andElimR => exact IProv2.andElimR
  | orIntroL => exact IProv2.orIntroL
  | orIntroR => exact IProv2.orIntroR
  | orElim => exact IProv2.orElim
  | @allElim p v =>
      change IProv2 ZFI (.imp (.allS (embed1 p)) (embed1 (subst1 0 v p)))
      rw [← subst2_embed1 0 v p]
      exact IProv2.allSElim v
  | @allIntro p q _ ih =>
      change IProv2 ZFI (.imp (embed1 p) (.allS (embed1 q)))
      apply IProv2.allSIntro
      rw [shift2_embed1 1 0 p]
      exact ih
  | @exIntro p v =>
      change IProv2 ZFI (.imp (embed1 (subst1 0 v p)) (.exS (embed1 p)))
      rw [← subst2_embed1 0 v p]
      exact IProv2.exSIntro v
  | @exElim p q _ ih =>
      change IProv2 ZFI (.imp (.exS (embed1 p)) (embed1 q))
      apply IProv2.exSElim
      rw [shift2_embed1 1 0 q]
      exact ih
  | mp _ _ ih1 ih2 => exact IProv2.mp ih1 ih2

private theorem transfer_iff_zfi (c : SetCoding) (IZF : SetForm → Prop)
    (ZFI : TwoSortedForm → Prop)
    (hExt : ∀ ψ, IZF ψ → IProv2 ZFI (embed1 ψ))
    (hElim : ∀ Ψ, ZFI Ψ → IProv1 IZF (elimSort c Ψ))
    (hBridge : ∀ φ, IProv2 ZFI (iff2 (embedA φ) (embed1 (arithCode c φ))))
    (φ : ArithForm) :
    IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ) := by
  constructor
  · intro h1
    have h2 : IProv2 ZFI (embed1 (arithCode c φ)) := prov1_to_prov2 IZF ZFI hExt h1
    have hba : IProv2 ZFI (.imp (embed1 (arithCode c φ)) (embedA φ)) :=
      IProv2.mp IProv2.andElimR (hBridge φ)
    exact IProv2.mp hba h2
  · intro h2
    have hab : IProv2 ZFI (.imp (embedA φ) (embed1 (arithCode c φ))) :=
      IProv2.mp IProv2.andElimL (hBridge φ)
    have h3 : IProv2 ZFI (embed1 (arithCode c φ)) := IProv2.mp hab h2
    have h4 : IProv1 IZF (elimSort c (embed1 (arithCode c φ))) := prov2_to_prov1 c IZF ZFI hElim h3
    rw [elimSort_embed1 c (arithCode c φ)] at h4
    exact h4

private theorem consEnv_comp {α β : Type} (f : α → β) (a : α) (ρ : Nat → α) :
    (fun n => f (consEnv a ρ n)) = consEnv (f a) (fun n => f (ρ n)) := by
  funext n
  cases n with
  | zero => rfl
  | succ k => rfl

private theorem evalArith_iso {α β : Type} (M1 : ArithStructure α) (M2 : ArithStructure β)
    (f : α → β) (g : β → α)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (hz : f M1.zero = M2.zero)
    (hs : ∀ x, f (M1.succ x) = M2.succ (f x))
    (ha : ∀ x y, f (M1.add x y) = M2.add (f x) (f y))
    (hm : ∀ x y, f (M1.mul x y) = M2.mul (f x) (f y)) :
    ∀ (φ : ArithForm) (ρ : Nat → α),
      evalArith M1 ρ φ ↔ evalArith M2 (fun n => f (ρ n)) φ := by
  have finj : ∀ x y, f x = f y → x = y := by
    intro x y h
    have := congrArg g h
    rwa [hgf x, hgf y] at this
  intro φ
  induction φ with
  | eq x y =>
      intro ρ
      exact ⟨fun h => congrArg f h, fun h => finj _ _ h⟩
  | isZero x =>
      intro ρ
      constructor
      · intro h; simp only [evalArith]; rw [← hz, h]
      · intro h; simp only [evalArith] at h; exact finj _ _ (h.trans hz.symm)
  | isSucc x y =>
      intro ρ
      constructor
      · intro h; simp only [evalArith]; rw [← hs, h]
      · intro h; simp only [evalArith] at h; exact finj _ _ ((hs (ρ x)).trans h)
  | isAdd x y z =>
      intro ρ
      constructor
      · intro h; simp only [evalArith]; rw [← ha, h]
      · intro h; simp only [evalArith] at h; exact finj _ _ ((ha (ρ x) (ρ y)).trans h)
  | isMul x y z =>
      intro ρ
      constructor
      · intro h; simp only [evalArith]; rw [← hm, h]
      · intro h; simp only [evalArith] at h; exact finj _ _ ((hm (ρ x) (ρ y)).trans h)
  | bot =>
      intro _; exact Iff.rfl
  | imp p q ihp ihq =>
      intro ρ
      exact ⟨fun h hp => (ihq ρ).mp (h ((ihp ρ).mpr hp)),
             fun h hp => (ihq ρ).mpr (h ((ihp ρ).mp hp))⟩
  | and p q ihp ihq =>
      intro ρ
      exact ⟨fun ⟨hp, hq⟩ => ⟨(ihp ρ).mp hp, (ihq ρ).mp hq⟩,
             fun ⟨hp, hq⟩ => ⟨(ihp ρ).mpr hp, (ihq ρ).mpr hq⟩⟩
  | or p q ihp ihq =>
      intro ρ
      exact ⟨fun h => h.elim (fun hp => Or.inl ((ihp ρ).mp hp)) (fun hq => Or.inr ((ihq ρ).mp hq)),
             fun h => h.elim (fun hp => Or.inl ((ihp ρ).mpr hp)) (fun hq => Or.inr ((ihq ρ).mpr hq))⟩
  | all p ih =>
      intro ρ
      constructor
      · intro h b
        have hb := (ih (consEnv (g b) ρ)).mp (h (g b))
        rw [consEnv_comp, hfg b] at hb
        exact hb
      · intro h a
        have ha' := h (f a)
        rw [← consEnv_comp] at ha'
        exact (ih (consEnv a ρ)).mpr ha'
  | ex p ih =>
      intro ρ
      constructor
      · intro ⟨a, ha'⟩
        refine ⟨f a, ?_⟩
        rw [← consEnv_comp]
        exact (ih (consEnv a ρ)).mp ha'
      · intro ⟨b, hb⟩
        refine ⟨g b, ?_⟩
        apply (ih (consEnv (g b) ρ)).mpr
        rw [consEnv_comp, hfg b]
        exact hb

private theorem peano_categoricity {α β : Type} (P1 : PeanoStructure α) (P2 : PeanoStructure β) :
    ∃ f : α → β, ∃ g : β → α,
      (∀ x, g (f x) = x) ∧
      (∀ y, f (g y) = y) ∧
      f P1.zero = P2.zero ∧
      (∀ x, f (P1.succ x) = P2.succ (f x)) ∧
      (∀ x y, f (P1.add x y) = P2.add (f x) (f y)) ∧
      (∀ x y, f (P1.mul x y) = P2.mul (f x) (f y)) ∧
      (∀ h : α → β, h P1.zero = P2.zero → (∀ x, h (P1.succ x) = P2.succ (h x)) → ∀ x, h x = f x) ∧
      (∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
              evalArith P2.toArithStructure (fun n => f (ρ n)) φ) := by
  let f : α → β := P1.primRec P2.zero (fun _ b => P2.succ b)
  let g : β → α := P2.primRec P1.zero (fun _ a => P1.succ a)
  have hf0 : f P1.zero = P2.zero := P1.primRec_zero _ _
  have hfs : ∀ x, f (P1.succ x) = P2.succ (f x) := fun x => P1.primRec_succ _ _ x
  have hg0 : g P2.zero = P1.zero := P2.primRec_zero _ _
  have hgs : ∀ y, g (P2.succ y) = P1.succ (g y) := fun y => P2.primRec_succ _ _ y
  have hgf : ∀ x, g (f x) = x := by
    apply P1.ind
    · rw [hf0, hg0]
    · intro x ih; rw [hfs, hgs, ih]
  have hfg : ∀ y, f (g y) = y := by
    apply P2.ind
    · rw [hg0, hf0]
    · intro y ih; rw [hgs, hfs, ih]
  have hfa : ∀ x y, f (P1.add x y) = P2.add (f x) (f y) := by
    intro x
    apply P1.ind
    · rw [P1.add_zero, hf0, P2.add_zero]
    · intro y ih; rw [P1.add_succ, hfs, ih, hfs, P2.add_succ]
  have hfm : ∀ x y, f (P1.mul x y) = P2.mul (f x) (f y) := by
    intro x
    apply P1.ind
    · rw [P1.mul_zero, hf0, P2.mul_zero]
    · intro y ih; rw [P1.mul_succ, hfa, ih, hfs, P2.mul_succ]
  have huniq : ∀ h : α → β, h P1.zero = P2.zero →
      (∀ x, h (P1.succ x) = P2.succ (h x)) → ∀ x, h x = f x := by
    intro h h0 hs
    apply P1.ind
    · rw [h0, hf0]
    · intro x ih; rw [hs, hfs, ih]
  have heval : ∀ φ ρ, evalArith P1.toArithStructure ρ φ ↔
      evalArith P2.toArithStructure (fun n => f (ρ n)) φ :=
    evalArith_iso P1.toArithStructure P2.toArithStructure f g hgf hfg hf0 hfs hfa hfm
  exact ⟨f, g, hgf, hfg, hf0, hfs, hfa, hfm, huniq, heval⟩

private theorem hfCard_vN : ∀ n : Nat, hfCard (vN n) = n
  | 0 => rfl
  | n + 1 => by
      have ih := hfCard_vN n
      unfold vN
      cases h : vN n with
      | mk xs =>
          rw [h] at ih
          simp only [hfCard, List.length] at ih ⊢
          rw [ih]

private def hfDepth : HFTree → Nat
  | .mk [] => 0
  | .mk (x :: _) => hfDepth x + 1

private theorem hfDepth_zermelo : ∀ n : Nat, hfDepth (zermelo n) = n
  | 0 => rfl
  | n + 1 => by
      simp only [zermelo, hfDepth, hfDepth_zermelo n]

private def vnMk (n : Nat) : VNNum := ⟨vN n, ⟨n, rfl⟩⟩

private theorem vn_eq_mk (x : VNNum) : vnMk (hfCard x.val) = x := by
  rcases x with ⟨t, ⟨n, rfl⟩⟩
  apply Subtype.ext
  change vN (hfCard (vN n)) = vN n
  rw [hfCard_vN n]

private def vnPeano : PeanoStructure VNNum where
  zero := vnMk 0
  succ x := vnMk (hfCard x.val + 1)
  add x y := vnMk (hfCard x.val + hfCard y.val)
  mul x y := vnMk (hfCard x.val * hfCard y.val)
  succ_ne_zero x h := by
    have h1 := congrArg (fun u : VNNum => hfCard u.val) h
    simp only [vnMk, hfCard_vN] at h1
    exact Nat.succ_ne_zero _ h1
  succ_inj x y h := by
    have h1 := congrArg (fun u : VNNum => hfCard u.val) h
    simp only [vnMk, hfCard_vN] at h1
    have h2 : hfCard x.val = hfCard y.val := Nat.succ.inj h1
    rw [← vn_eq_mk x, ← vn_eq_mk y, h2]
  add_zero x := by
    change vnMk (hfCard x.val + hfCard (vN 0)) = x
    rw [hfCard_vN 0, Nat.add_zero]
    exact vn_eq_mk x
  add_succ x y := by
    change vnMk (hfCard x.val + hfCard (vN (hfCard y.val + 1))) =
      vnMk (hfCard (vN (hfCard x.val + hfCard y.val)) + 1)
    rw [hfCard_vN, hfCard_vN, Nat.add_succ]
  mul_zero x := by
    change vnMk (hfCard x.val * hfCard (vN 0)) = vnMk 0
    rw [hfCard_vN 0, Nat.mul_zero]
  mul_succ x y := by
    change vnMk (hfCard x.val * hfCard (vN (hfCard y.val + 1))) =
      vnMk (hfCard (vN (hfCard x.val * hfCard y.val)) + hfCard x.val)
    rw [hfCard_vN, hfCard_vN, Nat.mul_succ]
  ind _ h0 hs x := by
    rw [← vn_eq_mk x]
    induction hfCard x.val with
    | zero => exact h0
    | succ k ih =>
        have hstep := hs (vnMk k) ih
        change _ at hstep
        have hcard : hfCard (vnMk k).val = k := hfCard_vN k
        have heq : vnMk (hfCard (vnMk k).val + 1) = vnMk (k + 1) := by rw [hcard]
        rwa [heq] at hstep
  primRec z s x := Nat.rec z (fun k acc => s (vnMk k) acc) (hfCard x.val)
  primRec_zero z s := by
    change Nat.rec z (fun k acc => s (vnMk k) acc) (hfCard (vN 0)) = z
    rw [hfCard_vN 0]; rfl
  primRec_succ z s x := by
    change Nat.rec z (fun k acc => s (vnMk k) acc) (hfCard (vN (hfCard x.val + 1))) =
      s x (Nat.rec z (fun k acc => s (vnMk k) acc) (hfCard x.val))
    rw [hfCard_vN]
    exact congrArg (fun u => s u _) (vn_eq_mk x)

private def zermeloMk (n : Nat) : ZermeloNum := ⟨zermelo n, ⟨n, rfl⟩⟩

private theorem zermelo_eq_mk (x : ZermeloNum) : zermeloMk (hfDepth x.val) = x := by
  rcases x with ⟨t, ⟨n, rfl⟩⟩
  apply Subtype.ext
  change zermelo (hfDepth (zermelo n)) = zermelo n
  rw [hfDepth_zermelo n]

private def zermeloPeano : PeanoStructure ZermeloNum where
  zero := zermeloMk 0
  succ x := zermeloMk (hfDepth x.val + 1)
  add x y := zermeloMk (hfDepth x.val + hfDepth y.val)
  mul x y := zermeloMk (hfDepth x.val * hfDepth y.val)
  succ_ne_zero x h := by
    have h1 := congrArg (fun u : ZermeloNum => hfDepth u.val) h
    simp only [zermeloMk, hfDepth_zermelo] at h1
    exact Nat.succ_ne_zero _ h1
  succ_inj x y h := by
    have h1 := congrArg (fun u : ZermeloNum => hfDepth u.val) h
    simp only [zermeloMk, hfDepth_zermelo] at h1
    have h2 : hfDepth x.val = hfDepth y.val := Nat.succ.inj h1
    rw [← zermelo_eq_mk x, ← zermelo_eq_mk y, h2]
  add_zero x := by
    change zermeloMk (hfDepth x.val + hfDepth (zermelo 0)) = x
    rw [hfDepth_zermelo 0, Nat.add_zero]
    exact zermelo_eq_mk x
  add_succ x y := by
    change zermeloMk (hfDepth x.val + hfDepth (zermelo (hfDepth y.val + 1))) =
      zermeloMk (hfDepth (zermelo (hfDepth x.val + hfDepth y.val)) + 1)
    rw [hfDepth_zermelo, hfDepth_zermelo, Nat.add_succ]
  mul_zero x := by
    change zermeloMk (hfDepth x.val * hfDepth (zermelo 0)) = zermeloMk 0
    rw [hfDepth_zermelo 0, Nat.mul_zero]
  mul_succ x y := by
    change zermeloMk (hfDepth x.val * hfDepth (zermelo (hfDepth y.val + 1))) =
      zermeloMk (hfDepth (zermelo (hfDepth x.val * hfDepth y.val)) + hfDepth x.val)
    rw [hfDepth_zermelo, hfDepth_zermelo, Nat.mul_succ]
  ind _ h0 hs x := by
    rw [← zermelo_eq_mk x]
    induction hfDepth x.val with
    | zero => exact h0
    | succ k ih =>
        have hstep := hs (zermeloMk k) ih
        have hdep : hfDepth (zermeloMk k).val = k := hfDepth_zermelo k
        have heq : zermeloMk (hfDepth (zermeloMk k).val + 1) = zermeloMk (k + 1) := by rw [hdep]
        rwa [heq] at hstep
  primRec z s x := Nat.rec z (fun k acc => s (zermeloMk k) acc) (hfDepth x.val)
  primRec_zero z s := by
    change Nat.rec z (fun k acc => s (zermeloMk k) acc) (hfDepth (zermelo 0)) = z
    rw [hfDepth_zermelo 0]; rfl
  primRec_succ z s x := by
    change Nat.rec z (fun k acc => s (zermeloMk k) acc) (hfDepth (zermelo (hfDepth x.val + 1))) =
      s x (Nat.rec z (fun k acc => s (zermeloMk k) acc) (hfDepth x.val))
    rw [hfDepth_zermelo]
    exact congrArg (fun u => s u _) (zermelo_eq_mk x)

private theorem ti_nat_lt : TIPrinciple (fun m n : Nat => m < n) := by
  intro P hProg
  have hStrong : ∀ n m, m < n → P m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
        intro m hm
        exact hProg m (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hm)))
  intro x
  exact hStrong (x + 1) x (Nat.lt_succ_self x)

private theorem ti_lexLt : TIPrinciple lexLt := by
  intro P hProg
  have hOuter : ∀ a b, P (a, b) := by
    apply ti_nat_lt (fun a => ∀ b, P (a, b))
    intro a ihA
    apply ti_nat_lt (fun b => P (a, b))
    intro b ihB
    apply hProg (a, b)
    intro y hy
    rcases hy with h1 | ⟨hEq, h2⟩
    · exact ihA y.1 h1 y.2
    · cases y with
      | mk y1 y2 =>
          simp only at hEq h2
          subst hEq
          exact ihB y2 h2
  intro p
  cases p with
  | mk a b => exact hOuter a b

private def dropEnv {α : Type} (c : Nat) (ρ : Nat → α) : Nat → α :=
  fun n => ρ (shiftIdx 1 c n)

private theorem consEnv_dropEnv {α : Type} (a : α) (c : Nat) (ρ : Nat → α) :
    consEnv a (dropEnv c ρ) = dropEnv (c + 1) (consEnv a ρ) := by
  funext n
  cases n with
  | zero =>
      simp only [consEnv, dropEnv, shiftIdx]
      have h : (0 : Nat) < c + 1 := Nat.zero_lt_succ c
      simp only [if_pos h]
  | succ k =>
      simp only [consEnv, dropEnv, shiftIdx]
      by_cases hk : k < c
      · have h1 : k + 1 < c + 1 := Nat.succ_lt_succ hk
        simp only [if_pos hk, if_pos h1]
      · have h1 : ¬ (k + 1 < c + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
        simp only [if_neg hk, if_neg h1]

private theorem evalArith_shiftA {α : Type} (M : ArithStructure α) :
    ∀ (φ : ArithForm) (c : Nat) (ρ : Nat → α),
      evalArith M ρ (shiftA 1 c φ) ↔ evalArith M (dropEnv c ρ) φ
  | .eq _ _, _, _ => Iff.rfl
  | .isZero _, _, _ => Iff.rfl
  | .isSucc _ _, _, _ => Iff.rfl
  | .isAdd _ _ _, _, _ => Iff.rfl
  | .isMul _ _ _, _, _ => Iff.rfl
  | .bot, _, _ => Iff.rfl
  | .imp p q, c, ρ => by
      have hp := evalArith_shiftA M p c ρ
      have hq := evalArith_shiftA M q c ρ
      exact ⟨fun h h1 => hq.mp (h (hp.mpr h1)), fun h h1 => hq.mpr (h (hp.mp h1))⟩
  | .and p q, c, ρ => by
      have hp := evalArith_shiftA M p c ρ
      have hq := evalArith_shiftA M q c ρ
      exact ⟨fun ⟨h1, h2⟩ => ⟨hp.mp h1, hq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hp.mpr h1, hq.mpr h2⟩⟩
  | .or p q, c, ρ => by
      have hp := evalArith_shiftA M p c ρ
      have hq := evalArith_shiftA M q c ρ
      exact ⟨fun h => h.elim (fun h1 => Or.inl (hp.mp h1)) (fun h2 => Or.inr (hq.mp h2)),
             fun h => h.elim (fun h1 => Or.inl (hp.mpr h1)) (fun h2 => Or.inr (hq.mpr h2))⟩
  | .all p, c, ρ => by
      constructor
      · intro h a
        have h1 := (evalArith_shiftA M p (c + 1) (consEnv a ρ)).mp (h a)
        rwa [← consEnv_dropEnv] at h1
      · intro h a
        apply (evalArith_shiftA M p (c + 1) (consEnv a ρ)).mpr
        rw [← consEnv_dropEnv]
        exact h a
  | .ex p, c, ρ => by
      constructor
      · intro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h1 := (evalArith_shiftA M p (c + 1) (consEnv a ρ)).mp ha
        rwa [← consEnv_dropEnv] at h1
      · intro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        apply (evalArith_shiftA M p (c + 1) (consEnv a ρ)).mpr
        rw [← consEnv_dropEnv]
        exact ha

private def insertEnv {α : Type} (k : Nat) (a : α) (ρ : Nat → α) : Nat → α :=
  fun n => if n < k then ρ n else if n = k then a else ρ (n - 1)

private theorem consEnv_insertEnv {α : Type} (k : Nat) (a b : α) (ρ : Nat → α) :
    consEnv b (insertEnv k a ρ) = insertEnv (k + 1) a (consEnv b ρ) := by
  funext n
  cases n with
  | zero =>
      simp only [consEnv, insertEnv]
      have h : (0 : Nat) < k + 1 := Nat.zero_lt_succ k
      simp only [if_pos h]
  | succ m =>
      simp only [consEnv, insertEnv]
      by_cases h1 : m < k
      · have h1' : m + 1 < k + 1 := Nat.succ_lt_succ h1
        simp only [if_pos h1, if_pos h1']
      · have h1' : ¬ (m + 1 < k + 1) := fun h => h1 (Nat.lt_of_succ_lt_succ h)
        simp only [if_neg h1, if_neg h1']
        by_cases h2 : m = k
        · have h2' : m + 1 = k + 1 := congrArg Nat.succ h2
          simp only [if_pos h2, if_pos h2']
        · have h2' : m + 1 ≠ k + 1 := fun h => h2 (Nat.succ.inj h)
          simp only [if_neg h2, if_neg h2']
          cases m with
          | zero =>
              exfalso
              cases k with
              | zero => exact h2 rfl
              | succ j => exact h1 (Nat.zero_lt_succ j)
          | succ j =>
              simp only [Nat.add_sub_cancel]

private theorem insertEnv_zero {α : Type} (a : α) (ρ : Nat → α) :
    insertEnv 0 a ρ = consEnv a ρ := by
  funext n
  cases n with
  | zero => rfl
  | succ m => rfl

private theorem insertEnv_substIdx {α : Type} (k v : Nat) (ρ : Nat → α) (x : Nat) :
    ρ (substIdx k v x) = insertEnv k (ρ v) ρ x := by
  simp only [substIdx, insertEnv]
  split
  · rfl
  · split
    · rfl
    · rfl

private theorem evalArith_substA {α : Type} (M : ArithStructure α) :
    ∀ (φ : ArithForm) (k v : Nat) (ρ : Nat → α),
      evalArith M ρ (substA k v φ) ↔ evalArith M (insertEnv k (ρ v) ρ) φ
  | .eq x y, k, v, ρ => by
      simp only [substA, evalArith]
      rw [insertEnv_substIdx k v ρ x, insertEnv_substIdx k v ρ y]
  | .isZero x, k, v, ρ => by
      simp only [substA, evalArith]
      rw [insertEnv_substIdx k v ρ x]
  | .isSucc x y, k, v, ρ => by
      simp only [substA, evalArith]
      rw [insertEnv_substIdx k v ρ x, insertEnv_substIdx k v ρ y]
  | .isAdd x y z, k, v, ρ => by
      simp only [substA, evalArith]
      rw [insertEnv_substIdx k v ρ x, insertEnv_substIdx k v ρ y, insertEnv_substIdx k v ρ z]
  | .isMul x y z, k, v, ρ => by
      simp only [substA, evalArith]
      rw [insertEnv_substIdx k v ρ x, insertEnv_substIdx k v ρ y, insertEnv_substIdx k v ρ z]
  | .bot, _, _, _ => Iff.rfl
  | .imp p q, k, v, ρ => by
      have hp := evalArith_substA M p k v ρ
      have hq := evalArith_substA M q k v ρ
      exact ⟨fun h h1 => hq.mp (h (hp.mpr h1)), fun h h1 => hq.mpr (h (hp.mp h1))⟩
  | .and p q, k, v, ρ => by
      have hp := evalArith_substA M p k v ρ
      have hq := evalArith_substA M q k v ρ
      exact ⟨fun ⟨h1, h2⟩ => ⟨hp.mp h1, hq.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hp.mpr h1, hq.mpr h2⟩⟩
  | .or p q, k, v, ρ => by
      have hp := evalArith_substA M p k v ρ
      have hq := evalArith_substA M q k v ρ
      exact ⟨fun h => h.elim (fun h1 => Or.inl (hp.mp h1)) (fun h2 => Or.inr (hq.mp h2)),
             fun h => h.elim (fun h1 => Or.inl (hp.mpr h1)) (fun h2 => Or.inr (hq.mpr h2))⟩
  | .all p, k, v, ρ => by
      constructor
      · intro h b
        have h1 := (evalArith_substA M p (k + 1) (v + 1) (consEnv b ρ)).mp (h b)
        change evalArith M (insertEnv (k + 1) (ρ v) (consEnv b ρ)) p at h1
        rwa [← consEnv_insertEnv] at h1
      · intro h b
        apply (evalArith_substA M p (k + 1) (v + 1) (consEnv b ρ)).mpr
        change evalArith M (insertEnv (k + 1) (ρ v) (consEnv b ρ)) p
        rw [← consEnv_insertEnv]
        exact h b
  | .ex p, k, v, ρ => by
      constructor
      · intro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        have h1 := (evalArith_substA M p (k + 1) (v + 1) (consEnv b ρ)).mp hb
        change evalArith M (insertEnv (k + 1) (ρ v) (consEnv b ρ)) p at h1
        rwa [← consEnv_insertEnv] at h1
      · intro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        apply (evalArith_substA M p (k + 1) (v + 1) (consEnv b ρ)).mpr
        change evalArith M (insertEnv (k + 1) (ρ v) (consEnv b ρ)) p
        rw [← consEnv_insertEnv]
        exact hb

private theorem prov_sound_nat {φ : ArithForm} (h : IProv HAStarAxioms φ) :
    ∀ ρ : Nat → Nat, evalArith natPeano.toArithStructure ρ φ := by
  induction h with
  | ax hA => exact hA
  | k => intro _ hp _; exact hp
  | s => intro _ hpqr hpq hp; exact hpqr hp (hpq hp)
  | efq => intro _ hbot; exact False.elim hbot
  | andIntro => intro _ hp hq; exact ⟨hp, hq⟩
  | andElimL => intro _ hpq; exact hpq.1
  | andElimR => intro _ hpq; exact hpq.2
  | orIntroL => intro _ hp; exact Or.inl hp
  | orIntroR => intro _ hq; exact Or.inr hq
  | orElim => intro _ hpr hqr hpq; exact hpq.elim hpr hqr
  | @allElim p v =>
      intro ρ hall
      apply (evalArith_substA natPeano.toArithStructure p 0 v ρ).mpr
      rw [insertEnv_zero]
      exact hall (ρ v)
  | @allIntro p q _ ih =>
      intro ρ hp a
      have hp' : evalArith natPeano.toArithStructure (consEnv a ρ) (shiftA 1 0 p) :=
        (evalArith_shiftA natPeano.toArithStructure p 0 (consEnv a ρ)).mpr hp
      exact ih (consEnv a ρ) hp'
  | @exIntro p v =>
      intro ρ hsub
      refine ⟨ρ v, ?_⟩
      have h1 := (evalArith_substA natPeano.toArithStructure p 0 v ρ).mp hsub
      rwa [insertEnv_zero] at h1
  | @exElim p q _ ih =>
      intro ρ ⟨a, ha⟩
      have hq' := ih (consEnv a ρ) ha
      exact (evalArith_shiftA natPeano.toArithStructure q 0 (consEnv a ρ)).mp hq'
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)

theorem OMA.solution : type_of% @OMA.S_mo_299149.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c IZF ZFI hElim
    refine ⟨fun Ψ h => prov2_to_prov1 c IZF ZFI hElim h, ?_⟩
    intro ψ h
    have h1 := prov2_to_prov1 c IZF ZFI hElim h
    rwa [elimSort_embed1 c ψ] at h1
  · intro c T IZF ZFI hExt hElim hCons hBridge φ
    have h1 : IProv1 IZF (arithCode c φ) ↔ IProv2 ZFI (embedA φ) :=
      transfer_iff_zfi c IZF ZFI hExt hElim hBridge φ
    exact ⟨h1, h1.trans (hCons φ)⟩
  · intro c1 c2 IZF ZFI hExt hElim1 hElim2 hBridge1 hBridge2 φ
    have h1 := transfer_iff_zfi c1 IZF ZFI hExt hElim1 hBridge1 φ
    have h2 := transfer_iff_zfi c2 IZF ZFI hExt hElim2 hBridge2 φ
    exact h1.trans h2.symm
  · intro α β P1 P2
    exact peano_categoricity P1 P2
  · obtain ⟨f, _, _, _, _, _, _, _, _, heval⟩ := peano_categoricity vnPeano zermeloPeano
    refine ⟨vnPeano, zermeloPeano, f, rfl, rfl, ?_, heval⟩
    intro hEq
    have hCard := congrArg hfCard hEq
    have h21 : (2 : Nat) = 1 := hCard
    cases h21
  · constructor
    · intro ρ
      exact ⟨false, true, false, rfl, rfl, rfl, rfl⟩
    · intro ρ ⟨x, y, z, hx, hxy, hyz, hzx⟩
      change x = 0 at hx
      change x + 1 = y at hxy
      change y + 1 = z at hyz
      change z = x at hzx
      rw [hx] at hxy hzx
      rw [← hxy] at hyz
      rw [← hyz] at hzx
      exact Nat.noConfusion hzx
  · refine ⟨ti_nat_lt, ti_lexLt, fun φ h => prov_sound_nat h, ?_, ?_⟩
    · intro hBot
      exact prov_sound_nat hBot (fun _ => 0)
    · intro c IZF ZFI hExt hElim hCons hBridge hBot
      have h1 := (transfer_iff_zfi c IZF ZFI hExt hElim hBridge .bot).mp hBot
      have h2 := (hCons .bot).mp h1
      exact prov_sound_nat h2 (fun _ => 0)
