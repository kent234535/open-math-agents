import OMAStatements.S_mo_513730

open OMA.S_mo_513730

private lemma cm_inv_inv {G : Type} (M : CMGroup G) (a : G) : M.inv (M.inv a) = a := by
  have h1 : M.mul (M.inv (M.inv a)) (M.mul (M.inv a) a) = M.inv (M.inv a) := by
    rw [M.inv_mul_cancel, M.mul_one]
  have h2 : M.mul (M.inv (M.inv a)) (M.mul (M.inv a) a) = a := by
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  exact h1.symm.trans h2

private lemma cm_inv_mul {G : Type} (M : CMGroup G) (a b : G) :
    M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) := by
  have h1 : M.mul (M.inv (M.mul a b)) (M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a))) =
      M.mul (M.inv b) (M.inv a) := by
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  have h2 : M.mul (M.mul a b) (M.mul (M.inv b) (M.inv a)) = M.one := by
    rw [M.mul_assoc a b (M.mul (M.inv b) (M.inv a)),
      ← M.mul_assoc b (M.inv b) (M.inv a), M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel]
  rw [h2, M.mul_one] at h1
  exact h1

private lemma cm_inv_conj {G : Type} (M : CMGroup G) : M.inv M.conj = M.conj := by
  have h1 : M.mul (M.inv M.conj) (M.mul M.conj M.conj) = M.conj := by
    rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
  rw [M.conj_sq, M.mul_one] at h1
  exact h1

private lemma reflex_is_cmtype {G : Type} (M : CMGroup G) (H Φ : G → Prop)
    (hcm : IsCMType G M H Φ) :
    IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) := by
  rcases hcm with ⟨_, _, _, hpart⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    rw [M.one_mul]
  · intro a b ha hb x
    rw [M.mul_assoc]
    exact (hb x).trans (ha (M.mul b x))
  · intro a ha x
    have h := ha (M.mul (M.inv a) x)
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h
    exact h.symm
  · intro hc
    have h1 := hc M.one
    rw [M.mul_one] at h1
    rcases hpart M.one with ⟨hor, hnot⟩
    rw [M.mul_one] at hor hnot
    rcases hor with h0 | h0
    · exact hnot ⟨h0, h1.mp h0⟩
    · exact hnot ⟨h1.mpr h0, h0⟩
  · intro g h hg hh
    dsimp [reflexType] at hg ⊢
    rw [cm_inv_mul]
    have hinv : reflexSubgroup G M Φ (M.inv h) := by
      intro x
      have h0 := hh (M.mul (M.inv h) x)
      rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h0
      exact h0.symm
    exact (hinv (M.inv g)).mp hg
  · intro g
    dsimp [reflexType]
    rw [cm_inv_mul, cm_inv_conj, ← M.conj_comm]
    exact hpart (M.inv g)

private lemma reflex_right_stab_iff {G : Type} (M : CMGroup G) (Φ : G → Prop) (g : G) :
    rightStab G M (reflexType G M Φ) g ↔ reflexSubgroup G M Φ g := by
  constructor
  · intro hr x
    have h1 := hr (M.inv x)
    dsimp [reflexType] at h1
    rw [cm_inv_mul, cm_inv_inv] at h1
    have h2 := hr (M.mul (M.inv x) (M.inv g))
    dsimp [reflexType] at h2
    rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one, cm_inv_mul, cm_inv_inv, cm_inv_inv] at h2
    exact h2.symm
  · intro hl x
    dsimp [reflexType]
    rw [cm_inv_mul]
    have h := hl (M.mul (M.inv g) (M.inv x))
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at h
    exact h.symm

private lemma double_reflex_subgroup_iff {G : Type} (M : CMGroup G) (Φ : G → Prop) (g : G) :
    reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
  constructor
  · intro hl x
    have h := hl (M.mul (M.inv g) (M.inv x))
    dsimp [reflexType] at h
    rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul, cm_inv_mul, cm_inv_inv, cm_inv_inv] at h
    exact h.symm
  · intro hr x
    dsimp [reflexType]
    rw [cm_inv_mul]
    have h := hr (M.mul (M.inv x) (M.inv g))
    rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one] at h
    exact h.symm

private lemma double_reflex_type_iff {G : Type} (M : CMGroup G) (Φ : G → Prop) (g : G) :
    reflexType G M (reflexType G M Φ) g ↔ Φ g := by
  dsimp [reflexType]
  rw [cm_inv_inv]

private lemma abelian_reflex_eq_right {G : Type} (M : CMGroup G)
    (hcomm : ∀ a b, M.mul a b = M.mul b a) (Φ : G → Prop) (g : G) :
    reflexSubgroup G M Φ g ↔ rightStab G M Φ g := by
  constructor
  · intro hl x
    rw [hcomm x g]
    exact hl x
  · intro hr x
    rw [hcomm g x]
    exact hr x

private lemma c4_cmtype_props (Φ : Fin 4 → Prop)
    (hcm : IsCMType (Fin 4) c4Group (fun g => g = 0) Φ) :
    IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ ∧
    (∀ g, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0) := by
  rcases hcm with ⟨_, _, _, hpart⟩
  have h02 := hpart 0
  have hc0 : c4Group.mul c4Group.conj 0 = 2 := rfl
  rw [hc0] at h02
  have href : ∀ g : Fin 4, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0 := by
    intro g
    constructor
    · intro hg
      match g with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        exfalso
        have h01 : Φ 0 ↔ Φ 1 := hg 0
        have h12 : Φ 1 ↔ Φ 2 := hg 1
        rcases h02.1 with h0 | h2
        · exact h02.2 ⟨h0, h12.mp (h01.mp h0)⟩
        · exact h02.2 ⟨h01.mpr (h12.mpr h2), h2⟩
      | ⟨2, _⟩ =>
        exfalso
        have h02' : Φ 0 ↔ Φ 2 := hg 0
        rcases h02.1 with h0 | h2
        · exact h02.2 ⟨h0, h02'.mp h0⟩
        · exact h02.2 ⟨h02'.mpr h2, h2⟩
      | ⟨3, _⟩ =>
        exfalso
        have h03 : Φ 0 ↔ Φ 3 := by
          have hm : c4Group.mul 3 0 = 3 := rfl
          simpa [hm] using hg 0
        have h32 : Φ 3 ↔ Φ 2 := by
          have hm : c4Group.mul 3 3 = 2 := rfl
          simpa [hm] using hg 3
        rcases h02.1 with h0 | h2
        · exact h02.2 ⟨h0, h32.mp (h03.mp h0)⟩
        · exact h02.2 ⟨h03.mpr (h32.mpr h2), h2⟩
    · intro h0
      subst h0
      intro x
      have hx : c4Group.mul 0 x = x := c4Group.one_mul x
      rw [hx]
  have hcomm : ∀ a b : Fin 4, c4Group.mul a b = c4Group.mul b a := by
    intro a b; cases a; cases b; apply Fin.ext; dsimp [c4Group]; omega
  constructor
  · intro g
    exact (abelian_reflex_eq_right c4Group hcomm Φ g).symm.trans (href g)
  · exact href

private lemma v4_cmtype_props (Φ : Bool × Bool → Prop)
    (hcm : IsCMType (Bool × Bool) v4Group (fun g => g = (false, false)) Φ) :
    ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false)) Φ ∧
    ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
  rcases hcm with ⟨_, _, _, hpart⟩
  have h00 := hpart (false, false)
  have h10 := hpart (true, false)
  have hc00 : v4Group.mul v4Group.conj (false, false) = (true, true) := rfl
  have hc10 : v4Group.mul v4Group.conj (true, false) = (false, true) := rfl
  rw [hc00] at h00
  rw [hc10] at h10
  have hcomm : ∀ a b : Bool × Bool, v4Group.mul a b = v4Group.mul b a := by
    intro a b
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  have hex : ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h := by
    rcases h00.1 with hff | htt
    · rcases h10.1 with htf | hft
      · refine ⟨(true, false), by decide, ?_⟩
        intro x
        rcases x with ⟨x1, x2⟩
        cases x1 <;> cases x2
        · exact ⟨fun _ => htf, fun _ => hff⟩
        · exact ⟨fun h => False.elim (h10.2 ⟨htf, h⟩), fun h => False.elim (h00.2 ⟨hff, h⟩)⟩
        · exact ⟨fun _ => hff, fun _ => htf⟩
        · exact ⟨fun h => False.elim (h00.2 ⟨hff, h⟩), fun h => False.elim (h10.2 ⟨htf, h⟩)⟩
      · refine ⟨(false, true), by decide, ?_⟩
        intro x
        rcases x with ⟨x1, x2⟩
        cases x1 <;> cases x2
        · exact ⟨fun _ => hft, fun _ => hff⟩
        · exact ⟨fun _ => hff, fun _ => hft⟩
        · exact ⟨fun h => False.elim (h10.2 ⟨h, hft⟩), fun h => False.elim (h00.2 ⟨hff, h⟩)⟩
        · exact ⟨fun h => False.elim (h00.2 ⟨hff, h⟩), fun h => False.elim (h10.2 ⟨h, hft⟩)⟩
    · rcases h10.1 with htf | hft
      · refine ⟨(false, true), by decide, ?_⟩
        intro x
        rcases x with ⟨x1, x2⟩
        cases x1 <;> cases x2
        · exact ⟨fun h => False.elim (h00.2 ⟨h, htt⟩), fun h => False.elim (h10.2 ⟨htf, h⟩)⟩
        · exact ⟨fun h => False.elim (h10.2 ⟨htf, h⟩), fun h => False.elim (h00.2 ⟨h, htt⟩)⟩
        · exact ⟨fun _ => htt, fun _ => htf⟩
        · exact ⟨fun _ => htf, fun _ => htt⟩
      · refine ⟨(true, false), by decide, ?_⟩
        intro x
        rcases x with ⟨x1, x2⟩
        cases x1 <;> cases x2
        · exact ⟨fun h => False.elim (h00.2 ⟨h, htt⟩), fun h => False.elim (h10.2 ⟨h, hft⟩)⟩
        · exact ⟨fun _ => htt, fun _ => hft⟩
        · exact ⟨fun h => False.elim (h10.2 ⟨h, hft⟩), fun h => False.elim (h00.2 ⟨h, htt⟩)⟩
        · exact ⟨fun _ => hft, fun _ => htt⟩
  constructor
  · intro hprim
    rcases hex with ⟨h, hne, href⟩
    have hr : rightStab (Bool × Bool) v4Group Φ h :=
      (abelian_reflex_eq_right v4Group hcomm Φ h).mp href
    exact hne ((hprim h).mp hr)
  · exact hex

private lemma d4_cmtype_props (Φ : D4 → Prop)
    (hcm : IsCMType D4 d4Group (fun g => g = .e ∨ g = .s) Φ) :
    IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ ∧
    ((∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
     (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s))) ∧
    (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
      (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
       d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
    (∀ g, reflexSubgroup D4 d4Group (reflexType D4 d4Group Φ) g ↔ (g = .e ∨ g = .s)) := by
  rcases hcm with ⟨_, _, hinv, hpart⟩
  have he2 := hpart .e
  have hr3 := hpart .r
  have hce : d4Group.mul d4Group.conj .e = .r2 := rfl
  have hcr : d4Group.mul d4Group.conj .r = .r3 := rfl
  rw [hce] at he2
  rw [hcr] at hr3
  have hs_iff : ∀ g : D4, Φ g ↔ Φ (d4Group.mul g .s) := by
    intro g
    constructor
    · intro hg; exact hinv g .s hg (Or.inr rfl)
    · intro hgs
      have h := hinv (d4Group.mul g .s) .s hgs (Or.inr rfl)
      have hss : d4Group.mul (d4Group.mul g .s) .s = g := by cases g <;> rfl
      rw [hss] at h
      exact h
  have h_e_s : Φ .e ↔ Φ .s := hs_iff .e
  have h_r_rs : Φ .r ↔ Φ .rs := hs_iff .r
  have h_r2_r2s : Φ .r2 ↔ Φ .r2s := hs_iff .r2
  have h_r3_r3s : Φ .r3 ↔ Φ .r3s := hs_iff .r3
  have hprim : IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ := by
    intro g
    constructor
    · intro hr
      cases g
      · exact Or.inl rfl
      · exfalso
        have h1 : Φ .e ↔ Φ .r := hr .e
        have h3 : Φ .r ↔ Φ .r2 := hr .r
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h3.mp (h1.mp he)⟩
        · exact he2.2 ⟨h1.mpr (h3.mpr hr2), hr2⟩
      · exfalso
        have h1 : Φ .e ↔ Φ .r2 := hr .e
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h1.mp he⟩
        · exact he2.2 ⟨h1.mpr hr2, hr2⟩
      · exfalso
        have h1 : Φ .e ↔ Φ .r3 := hr .e
        have h2 : Φ .r3 ↔ Φ .r2 := hr .r3
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h2.mp (h1.mp he)⟩
        · exact he2.2 ⟨h1.mpr (h2.mpr hr2), hr2⟩
      · exact Or.inr rfl
      · exfalso
        have h1 : Φ .e ↔ Φ .rs := hr .e
        have h3 : Φ .r ↔ Φ .r2s := hr .r
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h_r2_r2s.mpr (h3.mp (h_r_rs.mpr (h1.mp he)))⟩
        · exact he2.2 ⟨h1.mpr (h_r_rs.mp (h3.mpr (h_r2_r2s.mp hr2))), hr2⟩
      · exfalso
        have h1 : Φ .e ↔ Φ .r2s := hr .e
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h_r2_r2s.mpr (h1.mp he)⟩
        · exact he2.2 ⟨h1.mpr (h_r2_r2s.mp hr2), hr2⟩
      · exfalso
        have h1 : Φ .e ↔ Φ .r3s := hr .e
        have h2 : Φ .r3 ↔ Φ .r2s := hr .r3
        rcases he2.1 with he | hr2
        · exact he2.2 ⟨he, h_r2_r2s.mpr (h2.mp (h_r3_r3s.mpr (h1.mp he)))⟩
        · exact he2.2 ⟨h1.mpr (h_r3_r3s.mp (h2.mpr (h_r2_r2s.mp hr2))), hr2⟩
    · intro hH
      rcases hH with rfl | rfl
      · intro x; have hx : d4Group.mul x .e = x := d4Group.mul_one x; rw [hx]
      · exact hs_iff
  have hcase :
      (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
      (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s)) := by
    have h_of_er : (Φ .e ∧ Φ .r) ∨ (Φ .r2 ∧ Φ .r3) →
        ∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs) := by
      intro hdir g
      have hne_er : (Φ .e ↔ Φ .r) := by
        rcases hdir with ⟨he, hr⟩ | ⟨hr2, hr3'⟩
        · exact ⟨fun _ => hr, fun _ => he⟩
        · exact ⟨fun h => False.elim (he2.2 ⟨h, hr2⟩), fun h => False.elim (hr3.2 ⟨h, hr3'⟩)⟩
      have hne_r23 : (Φ .r2 ↔ Φ .r3) := by
        rcases hdir with ⟨he, hr⟩ | ⟨hr2, hr3'⟩
        · exact ⟨fun h => False.elim (he2.2 ⟨he, h⟩), fun h => False.elim (hr3.2 ⟨hr, h⟩)⟩
        · exact ⟨fun _ => hr3', fun _ => hr2⟩
      constructor
      · intro hl
        cases g
        · exact Or.inl rfl
        · exfalso
          have h1 : Φ .e ↔ Φ .r := hl .e
          have h2 : Φ .r ↔ Φ .r2 := hl .r
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h2.mp (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h2.mpr hr2), hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r2 := hl .e
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h1.mp he⟩
          · exact he2.2 ⟨h1.mpr hr2, hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r3 := hl .e
          have h2 : Φ .r3 ↔ Φ .r2 := hl .r3
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h2.mp (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h2.mpr hr2), hr2⟩
        · exfalso
          have h1 : Φ .r ↔ Φ .r3s := hl .r
          rcases hr3.1 with hr | hr3'
          · exact hr3.2 ⟨hr, h_r3_r3s.mpr (h1.mp hr)⟩
          · exact hr3.2 ⟨h1.mpr (h_r3_r3s.mp hr3'), hr3'⟩
        · exact Or.inr rfl
        · exfalso
          have h1 : Φ .e ↔ Φ .r2s := hl .e
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h_r2_r2s.mpr (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h_r2_r2s.mp hr2), hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r3s := hl .e
          rcases he2.1 with he | hr2
          · exact hr3.2 ⟨hne_er.mp he, h_r3_r3s.mpr (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h_r3_r3s.mp (hne_r23.mp hr2)), hr2⟩
      · intro hH
        rcases hH with rfl | rfl
        · intro x; have hx : d4Group.mul .e x = x := d4Group.one_mul x; rw [hx]
        · intro x
          cases x
          · exact hne_er.trans h_r_rs
          · exact hne_er.symm.trans h_e_s
          · exact hne_r23.trans h_r3_r3s
          · exact hne_r23.symm.trans h_r2_r2s
          · exact h_e_s.symm.trans hne_er
          · exact h_r_rs.symm.trans hne_er.symm
          · exact h_r2_r2s.symm.trans hne_r23
          · exact h_r3_r3s.symm.trans hne_r23.symm
    have h_of_er3 : (Φ .e ∧ Φ .r3) ∨ (Φ .r2 ∧ Φ .r) →
        ∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s) := by
      intro hdir g
      have hne_er3 : (Φ .e ↔ Φ .r3) := by
        rcases hdir with ⟨he, hr3'⟩ | ⟨hr2, hr⟩
        · exact ⟨fun _ => hr3', fun _ => he⟩
        · exact ⟨fun h => False.elim (he2.2 ⟨h, hr2⟩), fun h => False.elim (hr3.2 ⟨hr, h⟩)⟩
      have hne_r2r : (Φ .r2 ↔ Φ .r) := by
        rcases hdir with ⟨he, hr3'⟩ | ⟨hr2, hr⟩
        · exact ⟨fun h => False.elim (he2.2 ⟨he, h⟩), fun h => False.elim (hr3.2 ⟨h, hr3'⟩)⟩
        · exact ⟨fun _ => hr, fun _ => hr2⟩
      constructor
      · intro hl
        cases g
        · exact Or.inl rfl
        · exfalso
          have h1 : Φ .e ↔ Φ .r := hl .e
          have h2 : Φ .r ↔ Φ .r2 := hl .r
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h2.mp (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h2.mpr hr2), hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r2 := hl .e
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h1.mp he⟩
          · exact he2.2 ⟨h1.mpr hr2, hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r3 := hl .e
          have h2 : Φ .r3 ↔ Φ .r2 := hl .r3
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h2.mp (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h2.mpr hr2), hr2⟩
        · exfalso
          have h1 : Φ .r ↔ Φ .r3s := hl .r
          rcases hr3.1 with hr | hr3'
          · exact hr3.2 ⟨hr, h_r3_r3s.mpr (h1.mp hr)⟩
          · exact hr3.2 ⟨h1.mpr (h_r3_r3s.mp hr3'), hr3'⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .rs := hl .e
          rcases he2.1 with he | hr2
          · exact hr3.2 ⟨h_r_rs.mpr (h1.mp he), hne_er3.mp he⟩
          · exact he2.2 ⟨h1.mpr (h_r_rs.mp (hne_r2r.mp hr2)), hr2⟩
        · exfalso
          have h1 : Φ .e ↔ Φ .r2s := hl .e
          rcases he2.1 with he | hr2
          · exact he2.2 ⟨he, h_r2_r2s.mpr (h1.mp he)⟩
          · exact he2.2 ⟨h1.mpr (h_r2_r2s.mp hr2), hr2⟩
        · exact Or.inr rfl
      · intro hH
        rcases hH with rfl | rfl
        · intro x; have hx : d4Group.mul .e x = x := d4Group.one_mul x; rw [hx]
        · intro x
          cases x
          · exact hne_er3.trans h_r3_r3s
          · exact hne_r2r.symm.trans h_r2_r2s
          · exact hne_r2r.trans h_r_rs
          · exact hne_er3.symm.trans h_e_s
          · exact h_e_s.symm.trans hne_er3
          · exact h_r_rs.symm.trans hne_r2r.symm
          · exact h_r2_r2s.symm.trans hne_r2r
          · exact h_r3_r3s.symm.trans hne_er3.symm
    rcases he2.1 with he | hr2
    · rcases hr3.1 with hr | hr3'
      · exact Or.inl (h_of_er (Or.inl ⟨he, hr⟩))
      · exact Or.inr (h_of_er3 (Or.inl ⟨he, hr3'⟩))
    · rcases hr3.1 with hr | hr3'
      · exact Or.inr (h_of_er3 (Or.inr ⟨hr2, hr⟩))
      · exact Or.inl (h_of_er (Or.inr ⟨hr2, hr3'⟩))
  have hnonconj : ∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
      (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
       d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s)) := by
    intro x hconj
    rcases hcase with h1 | h2
    · have hrs := (hconj .rs).mp ((h1 .rs).mpr (Or.inr rfl))
      cases x <;> simp [d4Group, d4Mul, d4Inv] at hrs
    · have hr3s := (hconj .r3s).mp ((h2 .r3s).mpr (Or.inr rfl))
      cases x <;> simp [d4Group, d4Mul, d4Inv] at hr3s
  refine ⟨hprim, hcase, hnonconj, ?_⟩
  intro g
  exact (double_reflex_subgroup_iff d4Group Φ g).trans (hprim g)

theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G M H Φ hcm
    refine ⟨reflex_is_cmtype M H Φ hcm, reflex_right_stab_iff M Φ,
      double_reflex_subgroup_iff M Φ, double_reflex_type_iff M Φ, ?_⟩
    constructor
    · intro hprim g
      exact (double_reflex_subgroup_iff M Φ g).trans (hprim g)
    · intro hdbl g
      exact (double_reflex_subgroup_iff M Φ g).symm.trans (hdbl g)
  · intro G M H Φ hcomm _ hprim g
    exact (abelian_reflex_eq_right M hcomm Φ g).trans (hprim g)
  · exact c4_cmtype_props
  · exact v4_cmtype_props
  · exact d4_cmtype_props
