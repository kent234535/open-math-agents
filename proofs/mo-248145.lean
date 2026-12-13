import OMAStatements.S_mo_248145

open OMA.S_mo_248145
open scoped commutatorElement

private lemma elemClosure_base {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] (h : B G) : ElemClosure B G :=
  fun _ hB _ _ _ _ _ => hB G h

private lemma elemClosure_iso {B : ∀ (G : Type) [Group G], Prop}
    {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : ElemClosure B G) :
    ElemClosure B H :=
  fun C hB hiso hsub hq hext hdir =>
    hiso G H e (h C hB hiso hsub hq hext hdir)

private lemma elemClosure_sub {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] (K : Subgroup G) (h : ElemClosure B G) :
    ElemClosure B K :=
  fun C hB hiso hsub hq hext hdir =>
    hsub G K (h C hB hiso hsub hq hext hdir)

private lemma elemClosure_quot {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] (N : Subgroup G) [N.Normal] (h : ElemClosure B G) :
    ElemClosure B (G ⧸ N) :=
  fun C hB hiso hsub hq hext hdir =>
    hq G N (h C hB hiso hsub hq hext hdir)

private lemma elemClosure_ext {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hN : ElemClosure B N) (hQ : ElemClosure B (G ⧸ N)) :
    ElemClosure B G :=
  fun C hB hiso hsub hq hext hdir =>
    hext G N (hN C hB hiso hsub hq hext hdir) (hQ C hB hiso hsub hq hext hdir)

private lemma elemClosure_dir {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] (ι : Type) [Nonempty ι] (F : ι → Subgroup G)
    (hdirF : Directed (· ≤ ·) F) (htop : (⨆ i, F i) = ⊤)
    (hF : ∀ i, ElemClosure B (F i)) :
    ElemClosure B G :=
  fun C hB hiso hsub hq hext hdir =>
    hdir G ι F hdirF htop (fun i => hF i C hB hiso hsub hq hext hdir)

private lemma elemClosure_mono {B₁ B₂ : ∀ (G : Type) [Group G], Prop}
    (hsubB : ∀ (G : Type) [Group G], B₁ G → B₂ G)
    {G : Type} [Group G] (h : ElemClosure B₁ G) :
    ElemClosure B₂ G :=
  fun C hB₂ hiso hsub hq hext hdir =>
    h C (fun H _ h₁ => hB₂ H (hsubB H h₁)) hiso hsub hq hext hdir

private lemma elemClosure_idem {B : ∀ (G : Type) [Group G], Prop}
    {G : Type} [Group G] :
    ElemClosure (ElemClosure B) G ↔ ElemClosure B G :=
  ⟨fun h =>
    h (ElemClosure B)
      (fun _ _ hB => hB)
      (fun _ _ _ _ e hG => elemClosure_iso e hG)
      (fun _ _ K hG => elemClosure_sub K hG)
      (fun _ _ N _ hG => elemClosure_quot N hG)
      (fun _ _ N _ hN hQ => elemClosure_ext N hN hQ)
      (fun _ _ ι _ F hdirF htop hF => elemClosure_dir ι F hdirF htop hF),
   elemClosure_base⟩

private lemma isSQClosed_elemClosure (B : ∀ (G : Type) [Group G], Prop) :
    IsSQClosed (ElemClosure B) :=
  ⟨fun e h => elemClosure_iso e h,
   fun K h => elemClosure_sub K h,
   fun N _ h => elemClosure_quot N h⟩

private lemma isSQClosed_baseFA : IsSQClosed BaseFA := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    rcases h with hfin | hcomm
    · left
      exact Finite.of_equiv G e.toEquiv
    · right
      intro a b
      calc a * b = e (e.symm a) * e (e.symm b) := by
            rw [e.apply_symm_apply, e.apply_symm_apply]
        _ = e (e.symm a * e.symm b) := (map_mul e _ _).symm
        _ = e (e.symm b * e.symm a) := by rw [hcomm]
        _ = b * a := by rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
  · intro G _ K h
    rcases h with hfin | hcomm
    · left
      exact inferInstance
    · right
      intro a b
      exact Subtype.ext (hcomm a.1 b.1)
  · intro G _ N _ h
    rcases h with hfin | hcomm
    · left
      exact inferInstance
    · right
      intro a b
      refine QuotientGroup.induction_on a fun x => ?_
      refine QuotientGroup.induction_on b fun y => ?_
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [hcomm]

private lemma isSQClosed_nilpotent : IsSQClosed (fun G _ => Group.IsNilpotent G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact (Group.isNilpotent_congr e).mp h
  · intro G _ K h
    exact inferInstance
  · intro G _ N _ h
    exact inferInstance

private lemma isSQClosed_solvable : IsSQClosed (fun G _ => Group.IsSolvable G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · intro G _ K h
    exact inferInstance
  · intro G _ N _ h
    exact inferInstance

private lemma isSQClosed_locallyFinite : IsSQClosed IsLocallyFinite := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h s
    let t : Finset G := s.image e.symm
    have hfin : Finite (Subgroup.closure (t : Set G)) := h t
    have himg : e.toMonoidHom '' (t : Set G) = (s : Set H) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, t, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        simpa using hy'
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.closure (t : Set G)) =
        Subgroup.closure (s : Set H) := by
      rw [MonoidHom.map_closure, himg]
    refine Finite.of_surjective
      (fun x : Subgroup.closure (t : Set G) =>
        (⟨e x.1, hmap ▸ Subgroup.mem_map_of_mem e.toMonoidHom x.2⟩ : Subgroup.closure (s : Set H))) ?_
    rintro ⟨y, hy⟩
    rw [← hmap, Subgroup.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro G _ K h s
    let t : Finset G := s.image Subtype.val
    have hfin : Finite (Subgroup.closure (t : Set G)) := h t
    have himg : K.subtype '' (s : Set K) = (t : Set G) := by
      ext x
      simp [t]
    have hmap : Subgroup.map K.subtype (Subgroup.closure (s : Set K)) =
        Subgroup.closure (t : Set G) := by
      rw [MonoidHom.map_closure, himg]
    refine Finite.of_injective
      (fun x : Subgroup.closure (s : Set K) =>
        (⟨x.1.1, hmap ▸ Subgroup.mem_map_of_mem K.subtype x.2⟩ : Subgroup.closure (t : Set G))) ?_
    intro x y hxy
    have hval : x.1.1 = y.1.1 := congrArg (fun z : Subgroup.closure (t : Set G) => z.1) hxy
    exact Subtype.ext (Subtype.ext hval)
  · intro G _ N _ h s
    let t : Finset G := s.image Quotient.out
    have hfin : Finite (Subgroup.closure (t : Set G)) := h t
    have himg : (QuotientGroup.mk' N) '' (t : Set G) = (s : Set (G ⧸ N)) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, t, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        change QuotientGroup.mk (Quotient.out y') ∈ s
        simpa using hy'
      · intro hy
        exact ⟨Quotient.out y, ⟨y, hy, rfl⟩, Quotient.out_eq y⟩
    have hmap : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure (t : Set G)) =
        Subgroup.closure (s : Set (G ⧸ N)) := by
      rw [MonoidHom.map_closure, himg]
    refine Finite.of_surjective
      (fun x : Subgroup.closure (t : Set G) =>
        (⟨QuotientGroup.mk' N x.1,
          hmap ▸ Subgroup.mem_map_of_mem (QuotientGroup.mk' N) x.2⟩ :
          Subgroup.closure (s : Set (G ⧸ N)))) ?_
    rintro ⟨y, hy⟩
    rw [← hmap, Subgroup.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private lemma isNilpotent_dihedral4 : Group.IsNilpotent (DihedralGroup 4) := by
  have hcard : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    rfl
  have hp : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card hcard
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact hp.isNilpotent

private lemma not_baseFA_int_dihedral4 : ¬ BaseFA (Multiplicative ℤ × DihedralGroup 4) := by
  rintro (hfin | hcomm)
  · have : Infinite (Multiplicative ℤ × DihedralGroup 4) :=
      Infinite.of_surjective Prod.fst Prod.fst_surjective
    exact not_finite (Multiplicative ℤ × DihedralGroup 4)
  · have h := congrArg Prod.snd
      (hcomm (1, DihedralGroup.r 1) (1, DihedralGroup.sr 0))
    have hne : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
    exact hne h

private lemma isSolvable_perm3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  let N : Subgroup (Equiv.Perm (Fin 3)) := (Equiv.Perm.sign (α := Fin 3)).ker
  have hNcomm : ∀ a b : N, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    change a * b = b * a
    have ha' : Equiv.Perm.sign a = 1 := ha
    have hb' : Equiv.Perm.sign b = 1 := hb
    revert a b ha' hb'
    decide
  have : Group.IsSolvable N := Group.isSolvable_of_comm hNcomm
  exact Group.isSolvable_of_ker_le_range N.subtype (Equiv.Perm.sign (α := Fin 3)) (by simp [N])

private lemma not_isNilpotent_perm3 : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro hnil
  have hcenter : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    ext σ
    simp only [Subgroup.mem_center_iff, Subgroup.mem_bot]
    constructor
    · intro hσ
      have h01 := hσ (Equiv.swap (0 : Fin 3) 1)
      have h12 := hσ (Equiv.swap (1 : Fin 3) 2)
      revert σ h01 h12
      decide
    · rintro rfl g
      simp
  have hucs : ∀ n : ℕ, Subgroup.upperCentralSeries (Equiv.Perm (Fin 3)) n = ⊥ := by
    intro n
    induction n with
    | zero => exact Subgroup.upperCentralSeries_zero _
    | succ k ih =>
      ext σ
      simp only [Subgroup.mem_upperCentralSeries_succ_iff, ih, Subgroup.mem_bot]
      constructor
      · intro hσ
        have hmem : σ ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
          rw [Subgroup.mem_center_iff]
          intro g
          exact (commutatorElement_eq_one_iff_mul_comm.mp (hσ g)).symm
        rw [hcenter] at hmem
        exact hmem
      · rintro rfl g
        simp
  rcases Group.IsNilpotent.nilpotent (Equiv.Perm (Fin 3)) with ⟨n, hn⟩
  rw [hucs n] at hn
  have hne : (Equiv.swap (0 : Fin 3) 1) ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))) := trivial
  rw [← hn] at hne
  have h01 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  exact h01 hne

private lemma not_isNilpotent_int_perm3 :
    ¬ Group.IsNilpotent (Multiplicative ℤ × Equiv.Perm (Fin 3)) := by
  intro h
  let K : Subgroup (Multiplicative ℤ × Equiv.Perm (Fin 3)) :=
    (MonoidHom.inr (Multiplicative ℤ) (Equiv.Perm (Fin 3))).range
  have : Group.IsNilpotent K := inferInstance
  let e : Equiv.Perm (Fin 3) ≃* K :=
    MulEquiv.ofBijective
      ((MonoidHom.inr (Multiplicative ℤ) (Equiv.Perm (Fin 3))).rangeRestrict)
      ⟨fun a b hab => by
        have := congrArg (fun x : K => x.1.2) hab
        exact this,
       fun ⟨⟨_, y⟩, ⟨z, hz⟩⟩ => ⟨z, Subtype.ext hz⟩⟩
  exact not_isNilpotent_perm3 ((Group.isNilpotent_congr e.symm).mp inferInstance)

private lemma not_baseFA_int_perm3 : ¬ BaseFA (Multiplicative ℤ × Equiv.Perm (Fin 3)) := by
  rintro (hfin | hcomm)
  · have : Infinite (Multiplicative ℤ × Equiv.Perm (Fin 3)) :=
      Infinite.of_surjective Prod.fst Prod.fst_surjective
    exact not_finite (Multiplicative ℤ × Equiv.Perm (Fin 3))
  · have h := congrArg Prod.snd
      (hcomm (1, Equiv.swap (0 : Fin 3) 1) (1, Equiv.swap (1 : Fin 3) 2))
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    exact hne h

private lemma isLocallyFinite_nat_unitsInt : IsLocallyFinite (ℕ → ℤˣ) := by
  classical
  intro s
  have hsq : ∀ x : ℕ → ℤˣ, x * x = 1 := by
    intro x
    ext n
    rcases Int.units_eq_one_or (x n) with h | h <;> simp [h]
  let f : (s → Bool) → (ℕ → ℤˣ) := fun b =>
    ∏ x : s, if b x then x.1 else 1
  let H : Subgroup (ℕ → ℤˣ) :=
    { carrier := Set.range f
      one_mem' := ⟨fun _ => false, by simp [f]⟩
      mul_mem' := by
        rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        refine ⟨fun x => xor (b₁ x) (b₂ x), ?_⟩
        simp only [f, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hb₁ : b₁ x = true <;> by_cases hb₂ : b₂ x = true <;> simp [hb₁, hb₂, hsq]
      inv_mem' := by
        rintro _ ⟨b, rfl⟩
        refine ⟨b, ?_⟩
        have : f b * f b = 1 := hsq (f b)
        exact (inv_eq_of_mul_eq_one_left this).symm }
  have hle : Subgroup.closure (s : Set (ℕ → ℤˣ)) ≤ H := by
    rw [Subgroup.closure_le]
    intro x hx
    refine ⟨fun y => decide (y.1 = x), ?_⟩
    simp only [f]
    rw [Finset.prod_eq_single ⟨x, hx⟩]
    · simp
    · intro y _ hy
      have : y.1 ≠ x := fun h => hy (Subtype.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ (⟨x, hx⟩ : s)) h
  have : Finite H := Finite.of_surjective (fun b : s → Bool => (⟨f b, ⟨b, rfl⟩⟩ : H))
    (fun y => by rcases y with ⟨_, b, hb⟩; exact ⟨b, Subtype.ext hb⟩)
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma isLocallyFinite_prod {G H : Type} [Group G] [Group H]
    (hG : IsLocallyFinite G) (hH : IsLocallyFinite H) :
    IsLocallyFinite (G × H) := by
  classical
  intro s
  have : Finite (Subgroup.closure ((s.image Prod.fst : Finset G) : Set G)) :=
    hG (s.image Prod.fst)
  have : Finite (Subgroup.closure ((s.image Prod.snd : Finset H) : Set H)) :=
    hH (s.image Prod.snd)
  have hfst : ∀ x ∈ Subgroup.closure (s : Set (G × H)),
      x.1 ∈ Subgroup.closure ((s.image Prod.fst : Finset G) : Set G) := by
    intro x hx
    have hmem : x.1 ∈ Subgroup.map (MonoidHom.fst G H) (Subgroup.closure (s : Set (G × H))) :=
      Subgroup.mem_map_of_mem (MonoidHom.fst G H) hx
    rw [MonoidHom.map_closure] at hmem
    simpa [Finset.coe_image] using hmem
  have hsnd : ∀ x ∈ Subgroup.closure (s : Set (G × H)),
      x.2 ∈ Subgroup.closure ((s.image Prod.snd : Finset H) : Set H) := by
    intro x hx
    have hmem : x.2 ∈ Subgroup.map (MonoidHom.snd G H) (Subgroup.closure (s : Set (G × H))) :=
      Subgroup.mem_map_of_mem (MonoidHom.snd G H) hx
    rw [MonoidHom.map_closure] at hmem
    simpa [Finset.coe_image] using hmem
  refine Finite.of_injective
    (fun x : Subgroup.closure (s : Set (G × H)) =>
      ((⟨x.1.1, hfst x.1 x.2⟩ : Subgroup.closure ((s.image Prod.fst : Finset G) : Set G)),
       (⟨x.1.2, hsnd x.1 x.2⟩ : Subgroup.closure ((s.image Prod.snd : Finset H) : Set H)))) ?_
  intro x y hxy
  apply Subtype.ext
  exact Prod.ext (congrArg (fun p => p.1.1) hxy) (congrArg (fun p => p.2.1) hxy)

private lemma not_baseFA_nat_unitsInt_perm3 :
    ¬ BaseFA ((ℕ → ℤˣ) × Equiv.Perm (Fin 3)) := by
  rintro (hfin | hcomm)
  · have hinf : Infinite (ℕ → ℤˣ) := by
      refine Infinite.of_injective (fun n k => if k = n then (-1 : ℤˣ) else 1) ?_
      intro m n hmn
      by_contra hne
      have := congrFun hmn m
      simp [hne] at this
    have : Infinite ((ℕ → ℤˣ) × Equiv.Perm (Fin 3)) :=
      Infinite.of_surjective Prod.fst Prod.fst_surjective
    exact not_finite ((ℕ → ℤˣ) × Equiv.Perm (Fin 3))
  · have h := congrArg Prod.snd
      (hcomm (1, Equiv.swap (0 : Fin 3) 1) (1, Equiv.swap (1 : Fin 3) 2))
    have hne : Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 := by decide
    exact hne h

private lemma map_derivedSeries_derivedSeries_one (G : Type) [Group G] (k : ℕ) :
    Subgroup.map (derivedSeries G 1).subtype (derivedSeries (derivedSeries G 1) k) =
      derivedSeries G (k + 1) := by
  induction k with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ k ih =>
    rw [derivedSeries_succ (derivedSeries G 1) k, Subgroup.map_commutator, ih]
    rfl

private lemma elemClosure_baseFA_of_derivedSeries_eq_bot :
    ∀ (n : ℕ) (G : Type) [Group G], derivedSeries G n = ⊥ → ElemClosure BaseFA G
  | 0, G, _, hbot => by
    have htop : (⊤ : Subgroup G) = ⊥ := by
      simpa [derivedSeries_zero] using hbot
    have : Subsingleton G := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := htop ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    exact elemClosure_base (Or.inl inferInstance)
  | n + 1, G, _, hbot => by
    let N : Subgroup G := derivedSeries G 1
    have hNbot : derivedSeries N n = ⊥ := by
      have hmap : Subgroup.map N.subtype (derivedSeries N n) = ⊥ := by
        rw [map_derivedSeries_derivedSeries_one, hbot]
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have hmem : (x : G) ∈ Subgroup.map N.subtype (derivedSeries N n) :=
          Subgroup.mem_map_of_mem N.subtype hx
        rw [hmap, Subgroup.mem_bot] at hmem
        exact Subtype.ext hmem
      · rintro rfl
        exact Subgroup.one_mem _
    have hN : ElemClosure BaseFA N :=
      elemClosure_baseFA_of_derivedSeries_eq_bot n N hNbot
    have hQcomm : ∀ a b : G ⧸ N, a * b = b * a := by
      intro a b
      refine QuotientGroup.induction_on a fun x => ?_
      refine QuotientGroup.induction_on b fun y => ?_
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [QuotientGroup.eq]
      have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [heq]
      change ⁅y⁻¹, x⁻¹⁆ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hQ : ElemClosure BaseFA (G ⧸ N) :=
      elemClosure_base (Or.inr hQcomm)
    exact elemClosure_ext N hN hQ

private lemma elemClosure_baseFA_of_isSolvable {G : Type} [Group G] (h : Group.IsSolvable G) :
    ElemClosure BaseFA G := by
  rcases h.solvable with ⟨n, hn⟩
  exact elemClosure_baseFA_of_derivedSeries_eq_bot n G hn

private lemma elemClosure_baseFA_of_isLocallyFinite {G : Type} [Group G] (h : IsLocallyFinite G) :
    ElemClosure BaseFA G := by
  classical
  let F : Finset G → Subgroup G := fun s => Subgroup.closure (s : Set G)
  have hdir : Directed (· ≤ ·) F := fun s t =>
    ⟨s ∪ t,
     Subgroup.closure_mono (by simp),
     Subgroup.closure_mono (by simp)⟩
  have htop : (⨆ s : Finset G, F s) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact Subgroup.mem_iSup_of_mem {g} (Subgroup.subset_closure (by simp))
  exact elemClosure_dir (Finset G) F hdir htop (fun s => elemClosure_base (Or.inl (h s)))

private lemma elemClosure_union_collapse {B' : ∀ (G : Type) [Group G], Prop}
    (hB' : ∀ (G : Type) [Group G], B' G → ElemClosure BaseFA G)
    {G : Type} [Group G] :
    ElemClosure (fun H _ => BaseFA H ∨ B' H) G ↔ ElemClosure BaseFA G := by
  constructor
  · intro h
    refine elemClosure_idem.mp ?_
    refine elemClosure_mono (fun H _ hH => ?_) h
    rcases hH with hFA | h'
    · exact elemClosure_base hFA
    · exact hB' H h'
  · exact elemClosure_mono (fun _ _ hH => Or.inl hH)

theorem OMA.solution : type_of% @OMA.S_mo_248145.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    exact ⟨fun _ _ h => elemClosure_base h,
           fun _ _ => elemClosure_idem,
           isSQClosed_elemClosure B⟩
  · intro B₁ B₂ hsub _ _ h
    exact elemClosure_mono hsub h
  · exact ⟨isSQClosed_baseFA, isSQClosed_nilpotent, isSQClosed_solvable, isSQClosed_locallyFinite⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, not_baseFA_int_dihedral4⟩
      have : Group.IsNilpotent (DihedralGroup 4) := isNilpotent_dihedral4
      exact inferInstance
    · refine ⟨?_, not_isNilpotent_int_perm3, not_baseFA_int_perm3⟩
      have : Group.IsSolvable (Equiv.Perm (Fin 3)) := isSolvable_perm3
      exact inferInstance
    · refine ⟨?_, not_baseFA_nat_unitsInt_perm3⟩
      exact isLocallyFinite_prod isLocallyFinite_nat_unitsInt (fun _ => inferInstance)
    · exact ⟨fun _ => inferInstance, Equiv.Perm.not_isSolvable_fin_5⟩
  · intro G _
    exact ⟨elemClosure_baseFA_of_isSolvable, elemClosure_baseFA_of_isLocallyFinite⟩
  · intro G _
    refine ⟨?_, ?_, ?_⟩
    · exact elemClosure_union_collapse (fun H _ h => by
        have : Group.IsNilpotent H := h
        exact elemClosure_baseFA_of_isSolvable inferInstance)
    · exact elemClosure_union_collapse (fun H _ h => elemClosure_baseFA_of_isSolvable h)
    · exact elemClosure_union_collapse (fun H _ h => elemClosure_baseFA_of_isLocallyFinite h)
