import OMAStatements.S_mo_111370

open OMA.S_mo_111370

/-!
# Proof of MathOverflow 111370: Global Linear Ordering vs. Global Well-Ordering

All helper definitions and lemmas are `private` and proved constructively without
`Classical.choice`.
-/

/-! ### Part 1: Hamkins's Class Forcing `ℙ` of Rank-Bounded Linear Orders -/

private lemma extends_refl {U : Type} {rank : U → Nat} (p : LinOrdCond U rank) :
    Extends p p :=
  ⟨fun _ hx => hx, fun _ _ _ _ => Iff.rfl⟩

private lemma extends_trans {U : Type} {rank : U → Nat} {p q r : LinOrdCond U rank}
    (hpq : Extends p q) (hqr : Extends q r) : Extends p r :=
  ⟨fun x hx => hpq.1 x (hqr.1 x hx),
   fun x y hx hy => (hpq.2 x y (hqr.1 x hx) (hqr.1 y hy)).trans (hqr.2 x y hx hy)⟩

private lemma chain_upper {U : Type} {rank : U → Nat} {I : Type}
    (c : I → LinOrdCond U rank)
    (hchain : ∀ i j : I, Extends (c i) (c j) ∨ Extends (c j) (c i))
    (i j : I) :
    ∃ k : I, Extends (c k) (c i) ∧ Extends (c k) (c j) := by
  rcases hchain i j with hij | hji
  · exact ⟨i, extends_refl (c i), hij⟩
  · exact ⟨j, hji, extends_refl (c j)⟩

private lemma extends_chain_union {U : Type} {rank : U → Nat}
    (I : Type) (c : I → LinOrdCond U rank) (B : Nat)
    (hchain : ∀ i j : I, Extends (c i) (c j) ∨ Extends (c j) (c i))
    (hbound : ∀ i : I, (c i).bound ≤ B) :
    ∃ p : LinOrdCond U rank, ∀ i : I, Extends p (c i) := by
  let domU : U → Prop := fun x => ∃ i : I, (c i).dom x
  let ltU : U → U → Prop := fun x y => ∃ i : I, (c i).dom x ∧ (c i).dom y ∧ (c i).lt x y
  have hdomB : ∀ x, domU x → rank x < B := by
    rintro x ⟨i, hx⟩
    exact Nat.lt_of_lt_of_le ((c i).dom_bounded x hx) (hbound i)
  have hirrefl : ∀ x, domU x → ¬ ltU x x := by
    rintro x _ ⟨i, hx, _, hxx⟩
    exact (c i).isLin.1 x hx hxx
  have htrans : ∀ x y z, domU x → domU y → domU z → ltU x y → ltU y z → ltU x z := by
    rintro x y z _ _ _ ⟨i, hxi, hyi, hxy⟩ ⟨j, hyj, hzj, hyz⟩
    rcases chain_upper c hchain i j with ⟨k, hki, hkj⟩
    have hxk : (c k).dom x := hki.1 x hxi
    have hyk : (c k).dom y := hki.1 y hyi
    have hzk : (c k).dom z := hkj.1 z hzj
    have hxyk : (c k).lt x y := (hki.2 x y hxi hyi).2 hxy
    have hyzk : (c k).lt y z := (hkj.2 y z hyj hzj).2 hyz
    exact ⟨k, hxk, hzk, (c k).isLin.2.1 x y z hxk hyk hzk hxyk hyzk⟩
  have htrich : ∀ x y, domU x → domU y → ltU x y ∨ x = y ∨ ltU y x := by
    rintro x y ⟨i, hxi⟩ ⟨j, hyj⟩
    rcases chain_upper c hchain i j with ⟨k, hki, hkj⟩
    have hxk : (c k).dom x := hki.1 x hxi
    have hyk : (c k).dom y := hkj.1 y hyj
    rcases (c k).isLin.2.2 x y hxk hyk with hlt | heq | hgt
    · exact Or.inl ⟨k, hxk, hyk, hlt⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨k, hyk, hxk, hgt⟩)
  refine ⟨⟨domU, ltU, B, hdomB, ⟨hirrefl, htrans, htrich⟩⟩, ?_⟩
  intro i
  refine ⟨fun x hx => ⟨i, hx⟩, fun x y hx hy => ⟨?_, fun hxy => ⟨i, hx, hy, hxy⟩⟩⟩
  rintro ⟨j, hxj, hyj, hxyj⟩
  rcases chain_upper c hchain i j with ⟨k, hki, hkj⟩
  have hxyk : (c k).lt x y := (hkj.2 x y hxj hyj).2 hxyj
  exact (hki.2 x y hx hy).1 hxyk

private lemma extends_field_density {U : Type} {rank : U → Nat}
    (p : LinOrdCond U rank) (x : U) (hx : ¬ p.dom x) :
    ∃ q : LinOrdCond U rank, Extends q p ∧ q.dom x ∧ ∀ y, p.dom y → q.lt y x := by
  let domQ : U → Prop := fun y => p.dom y ∨ y = x
  let ltQ : U → U → Prop := fun a b =>
    (p.dom a ∧ p.dom b ∧ p.lt a b) ∨ (p.dom a ∧ b = x)
  let B : Nat := max p.bound (rank x + 1)
  have hdomB : ∀ y, domQ y → rank y < B := by
    rintro y (hy | rfl)
    · exact Nat.lt_of_lt_of_le (p.dom_bounded y hy) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (rank y)) (Nat.le_max_right _ _)
  have hirrefl : ∀ a, domQ a → ¬ ltQ a a := by
    rintro a _ (⟨ha, _, haa⟩ | ⟨ha, rfl⟩)
    · exact p.isLin.1 a ha haa
    · exact hx ha
  have htrans : ∀ a b d, domQ a → domQ b → domQ d → ltQ a b → ltQ b d → ltQ a d := by
    rintro a b d _ _ _ (⟨ha, hb, hab⟩ | ⟨ha, rfl⟩) (⟨hb', hd, hbd⟩ | ⟨hb', rfl⟩)
    · exact Or.inl ⟨ha, hd, p.isLin.2.1 a b d ha hb hd hab hbd⟩
    · exact Or.inr ⟨ha, rfl⟩
    · exact False.elim (hx hb')
    · exact False.elim (hx hb')
  have htrich : ∀ a b, domQ a → domQ b → ltQ a b ∨ a = b ∨ ltQ b a := by
    rintro a b (ha | rfl) (hb | rfl)
    · rcases p.isLin.2.2 a b ha hb with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨ha, hb, hlt⟩)
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hgt⟩))
    · exact Or.inl (Or.inr ⟨ha, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hb, rfl⟩))
    · exact Or.inr (Or.inl rfl)
  refine ⟨⟨domQ, ltQ, B, hdomB, ⟨hirrefl, htrans, htrich⟩⟩, ?_, Or.inr rfl, ?_⟩
  · refine ⟨fun y hy => Or.inl hy, fun a b ha hb => ⟨?_, fun hab => Or.inl ⟨ha, hb, hab⟩⟩⟩
    rintro (⟨_, _, hab⟩ | ⟨_, rfl⟩)
    · exact hab
    · exact False.elim (hx hb)
  · intro y hy
    exact Or.inr ⟨hy, rfl⟩

private lemma extends_wo_density {U : Type} {rank : U → Nat}
    (p : LinOrdCond U rank) (r : Nat) (ltR : U → U → Prop)
    (hr : p.bound ≤ r) (hwo : WellOrderOn (fun u => rank u = r) ltR) :
    ∃ q : LinOrdCond U rank,
      Extends q p ∧
      (∀ u, rank u = r → q.dom u) ∧
      WellOrderOn (fun u => rank u = r) q.lt := by
  have hdisj : ∀ u, p.dom u → rank u ≠ r := by
    intro u hu heq
    have hlt : rank u < r := Nat.lt_of_lt_of_le (p.dom_bounded u hu) hr
    rw [heq] at hlt
    exact Nat.lt_irrefl r hlt
  let domQ : U → Prop := fun y => p.dom y ∨ rank y = r
  let ltQ : U → U → Prop := fun a b =>
    (p.dom a ∧ p.dom b ∧ p.lt a b) ∨
    (p.dom a ∧ rank b = r) ∨
    (rank a = r ∧ rank b = r ∧ ltR a b)
  have hdomB : ∀ y, domQ y → rank y < r + 1 := by
    rintro y (hy | hy)
    · exact Nat.lt_trans (Nat.lt_of_lt_of_le (p.dom_bounded y hy) hr) (Nat.lt_succ_self r)
    · rw [hy]; exact Nat.lt_succ_self r
  have hirrefl : ∀ a, domQ a → ¬ ltQ a a := by
    rintro a _ (⟨ha, _, haa⟩ | ⟨ha, har⟩ | ⟨har, _, haa⟩)
    · exact p.isLin.1 a ha haa
    · exact hdisj a ha har
    · exact hwo.1.1 a har haa
  have htrans : ∀ a b d, domQ a → domQ b → domQ d → ltQ a b → ltQ b d → ltQ a d := by
    rintro a b d _ _ _
      (⟨ha, hb, hab⟩ | ⟨ha, hbr⟩ | ⟨har, hbr, hab⟩)
      (⟨hb', hd, hbd⟩ | ⟨hb', hdr⟩ | ⟨hbr', hdr, hbd⟩)
    · exact Or.inl ⟨ha, hd, p.isLin.2.1 a b d ha hb hd hab hbd⟩
    · exact Or.inr (Or.inl ⟨ha, hdr⟩)
    · exact False.elim (hdisj b hb hbr')
    · exact False.elim (hdisj b hb' hbr)
    · exact False.elim (hdisj b hb' hbr)
    · exact Or.inr (Or.inl ⟨ha, hdr⟩)
    · exact False.elim (hdisj b hb' hbr)
    · exact False.elim (hdisj b hb' hbr)
    · exact Or.inr (Or.inr ⟨har, hdr, hwo.1.2.1 a b d har hbr hdr hab hbd⟩)
  have htrich : ∀ a b, domQ a → domQ b → ltQ a b ∨ a = b ∨ ltQ b a := by
    rintro a b (ha | har) (hb | hbr)
    · rcases p.isLin.2.2 a b ha hb with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨ha, hb, hlt⟩)
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (Or.inl ⟨hb, ha, hgt⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨ha, hbr⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, har⟩)))
    · rcases hwo.1.2.2 a b har hbr with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inr ⟨har, hbr, hlt⟩))
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbr, har, hgt⟩)))
  have hqR_iff : ∀ a b, rank a = r → rank b = r → (ltQ a b ↔ ltR a b) := by
    intro a b har hbr
    constructor
    · rintro (⟨ha, _, _⟩ | ⟨ha, _⟩ | ⟨_, _, hab⟩)
      · exact False.elim (hdisj a ha har)
      · exact False.elim (hdisj a ha har)
      · exact hab
    · intro hab
      exact Or.inr (Or.inr ⟨har, hbr, hab⟩)
  have hwoQ : WellOrderOn (fun u => rank u = r) ltQ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a ha hlt; exact hwo.1.1 a ha ((hqR_iff a a ha ha).1 hlt)
    · intro a b d ha hb hd hab hbd
      exact (hqR_iff a d ha hd).2
        (hwo.1.2.1 a b d ha hb hd ((hqR_iff a b ha hb).1 hab) ((hqR_iff b d hb hd).1 hbd))
    · intro a b ha hb
      rcases hwo.1.2.2 a b ha hb with hlt | heq | hgt
      · exact Or.inl ((hqR_iff a b ha hb).2 hlt)
      · exact Or.inr (Or.inl heq)
      · exact Or.inr (Or.inr ((hqR_iff b a hb ha).2 hgt))
    · refine ⟨fun x => ?_⟩
      exact Subrelation.accessible
        (r := fun a b => rank a = r ∧ rank b = r ∧ ltR a b)
        (fun {a b} h => ⟨h.1, h.2.1, (hqR_iff a b h.1 h.2.1).1 h.2.2⟩)
        (hwo.2.apply x)
  refine ⟨⟨domQ, ltQ, r + 1, hdomB, ⟨hirrefl, htrans, htrich⟩⟩, ?_, fun u hu => Or.inr hu, hwoQ⟩
  refine ⟨fun y hy => Or.inl hy, fun a b ha hb => ⟨?_, fun hab => Or.inl ⟨ha, hb, hab⟩⟩⟩
  rintro (⟨_, _, hab⟩ | ⟨_, hbr⟩ | ⟨har, _, _⟩)
  · exact hab
  · exact False.elim (hdisj b hb hbr)
  · exact False.elim (hdisj a ha har)

/-! ### Part 2: Global Well-Ordering Collapse from Cofinal Well-Ordered Coding Slices -/

private lemma global_wo_of_cofinal_slices
    (U : Type) (rank : U → Nat) (ltG : U → U → Prop)
    (code : ∀ (r : Nat) (x : U), rank x ≤ r → U)
    (goodRank : Nat → Nat)
    (hltG : GlobalLinearOrder U ltG)
    (hcode_rank : ∀ r x (hx : rank x ≤ r), rank (code r x hx) = r)
    (hcode_inj : ∀ r x y (hx : rank x ≤ r) (hy : rank y ≤ r), code r x hx = code r y hy → x = y)
    (hgood : ∀ k, k ≤ goodRank k ∧ WellOrderOn (fun u => rank u = goodRank k) ltG) :
    ∃ wo : U → U → Prop, GlobalWellOrder U wo := by
  let codeAt : U → U := fun x => code (goodRank (rank x)) x (hgood (rank x)).1
  have hcodeAt_rank : ∀ x, rank (codeAt x) = goodRank (rank x) := fun x =>
    hcode_rank (goodRank (rank x)) x (hgood (rank x)).1
  have hcodeAt_inj : ∀ x y, rank x = rank y → codeAt x = codeAt y → x = y := by
    intro x y hr hEq
    have hEq' : code (goodRank (rank x)) x (hgood (rank x)).1 =
        code (goodRank (rank x)) y (by rw [hr]; exact (hgood (rank y)).1) := by
      simpa [codeAt, hr] using hEq
    exact hcode_inj (goodRank (rank x)) x y (hgood (rank x)).1
      (by rw [hr]; exact (hgood (rank y)).1) hEq'
  let wo : U → U → Prop := fun x y =>
    rank x < rank y ∨ (rank x = rank y ∧ ltG (codeAt x) (codeAt y))
  have hlin : GlobalLinearOrder U wo := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x _ (hlt | ⟨_, hlt⟩)
      · exact Nat.lt_irrefl (rank x) hlt
      · exact hltG.1 (codeAt x) trivial hlt
    · rintro x y z _ _ _ (hxy | ⟨hrxy, hxy⟩) (hyz | ⟨hryz, hyz⟩)
      · exact Or.inl (Nat.lt_trans hxy hyz)
      · exact Or.inl (by rw [← hryz]; exact hxy)
      · exact Or.inl (by rw [hrxy]; exact hyz)
      · exact Or.inr ⟨hrxy.trans hryz, hltG.2.1 (codeAt x) (codeAt y) (codeAt z)
          trivial trivial trivial hxy hyz⟩
    · intro x y _ _
      rcases Nat.lt_trichotomy (rank x) (rank y) with hlt | hr | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases hltG.2.2 (codeAt x) (codeAt y) trivial trivial with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hr, hlt⟩)
        · exact Or.inr (Or.inl (hcodeAt_inj x y hr heq))
        · exact Or.inr (Or.inr (Or.inr ⟨hr.symm, hgt⟩))
      · exact Or.inr (Or.inr (Or.inl hgt))
  have hwf : WellFounded wo := by
    have hacc_rank : ∀ k : Nat, ∀ x : U, rank x = k → Acc wo x := by
      intro k
      refine Nat.lt_wfRel.wf.induction (C := fun k => ∀ x : U, rank x = k → Acc wo x) k ?_
      intro k ihk
      have hslice_wf := (hgood k).2.2
      have hacc_u : ∀ u : U,
          Acc (fun a b => rank a = goodRank k ∧ rank b = goodRank k ∧ ltG a b) u →
          ∀ x : U, rank x = k → codeAt x = u → Acc wo x := by
        intro u hu
        refine Acc.rec ?_ hu
        intro u _ ihu x hrx hcu
        refine Acc.intro x ?_
        rintro y (hry | ⟨hry, hlt⟩)
        · rw [hrx] at hry
          exact ihk (rank y) hry y rfl
        · have hry' : rank y = k := hry.trans hrx
          have hr_cy : rank (codeAt y) = goodRank k := by
            rw [hcodeAt_rank y, hry']
          have hr_u : rank u = goodRank k := by
            rw [← hcu, hcodeAt_rank x, hrx]
          rw [hcu] at hlt
          exact ihu (codeAt y) ⟨hr_cy, hr_u, hlt⟩ y hry' rfl
      intro x hrx
      exact hacc_u (codeAt x) (hslice_wf.apply (codeAt x)) x hrx rfl
    exact ⟨fun x => hacc_rank (rank x) x rfl⟩
  exact ⟨wo, hlin, hwf⟩

/-! ### Part 3: Hereditary Tree Universe `HFTree A`, Global Symmetric Linear Order, and Obstruction -/

private def autInv {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) : OrderAut A ltA where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv
  map_lt := fun a b => by
    have h := π.map_lt (π.invFun a) (π.invFun b)
    rw [π.right_inv a, π.right_inv b] at h
    exact h.symm

private lemma fixesList_inv {A : Type} {ltA : A → A → Prop}
    (π : OrderAut A ltA) {E : List A} (hfix : FixesList π E) :
    FixesList (autInv π) E := by
  intro e he
  dsimp only [autInv]
  have h := congrArg π.invFun (hfix e he)
  rw [π.left_inv e] at h
  exact h.symm

private lemma listLt_irrefl_aux {A : Type} {ltA : A → A → Prop} :
    ∀ l : List (HFTree A), (∀ u, u ∈ l → ¬ treeLt ltA u u) → ¬ listLt ltA l l
  | [], _ => fun h => h
  | u :: us, hu => by
      rintro (hlt | ⟨_, hrest⟩)
      · exact hu u (List.Mem.head us) hlt
      · exact listLt_irrefl_aux us (fun v hv => hu v (List.Mem.tail u hv)) hrest

private lemma treeLt_irrefl_aux {A : Type} {ltA : A → A → Prop}
    (hlin : GlobalLinearOrder A ltA) :
    ∀ t : HFTree A, ¬ treeLt ltA t t
  | HFTree.atom a => hlin.1 a trivial
  | HFTree.node xs => listLt_irrefl_aux xs (fun u _ => treeLt_irrefl_aux hlin u)
termination_by t => sizeOf t

private lemma listLt_trans_aux {A : Type} {ltA : A → A → Prop} :
    ∀ (l₁ l₂ l₃ : List (HFTree A)),
      (∀ u, u ∈ l₁ → ∀ v w, treeLt ltA u v → treeLt ltA v w → treeLt ltA u w) →
      listLt ltA l₁ l₂ → listLt ltA l₂ l₃ → listLt ltA l₁ l₃
  | [], [], [], _, h1, _ => False.elim h1
  | [], [], _ :: _, _, h1, _ => False.elim h1
  | [], _ :: _, [], _, _, h2 => False.elim h2
  | [], _ :: _, _ :: _, _, _, _ => trivial
  | _ :: _, [], _, _, h1, _ => False.elim h1
  | _ :: _, _ :: _, [], _, _, h2 => False.elim h2
  | u :: us, v :: vs, w :: ws, ih, h1, h2 => by
      rcases h1 with huv | ⟨rfl, hus⟩
      · rcases h2 with hvw | ⟨rfl, _⟩
        · exact Or.inl (ih u (List.Mem.head us) v w huv hvw)
        · exact Or.inl huv
      · rcases h2 with hvw | ⟨rfl, hvs⟩
        · exact Or.inl hvw
        · exact Or.inr ⟨rfl, listLt_trans_aux us vs ws
            (fun a ha => ih a (List.Mem.tail u ha)) hus hvs⟩

private lemma treeLt_trans_aux {A : Type} {ltA : A → A → Prop}
    (hlin : GlobalLinearOrder A ltA) :
    ∀ x y z : HFTree A, treeLt ltA x y → treeLt ltA y z → treeLt ltA x z
  | HFTree.atom a, HFTree.atom b, HFTree.atom c, hab, hbc =>
      hlin.2.1 a b c trivial trivial trivial hab hbc
  | HFTree.atom _, HFTree.atom _, HFTree.node _, _, _ => trivial
  | HFTree.atom _, HFTree.node _, HFTree.node _, _, _ => trivial
  | HFTree.atom _, HFTree.node _, HFTree.atom _, _, hbc => False.elim hbc
  | HFTree.node _, HFTree.atom _, _, hab, _ => False.elim hab
  | HFTree.node _, HFTree.node _, HFTree.atom _, _, hbc => False.elim hbc
  | HFTree.node xs, HFTree.node ys, HFTree.node zs, hxy, hyz =>
      listLt_trans_aux xs ys zs (fun u _ => treeLt_trans_aux hlin u) hxy hyz
termination_by x => sizeOf x

private lemma listLt_trich_aux {A : Type} {ltA : A → A → Prop} :
    ∀ (l₁ l₂ : List (HFTree A)),
      (∀ u, u ∈ l₁ → ∀ v, treeLt ltA u v ∨ u = v ∨ treeLt ltA v u) →
      listLt ltA l₁ l₂ ∨ l₁ = l₂ ∨ listLt ltA l₂ l₁
  | [], [], _ => Or.inr (Or.inl rfl)
  | [], _ :: _, _ => Or.inl trivial
  | _ :: _, [], _ => Or.inr (Or.inr trivial)
  | u :: us, v :: vs, ih => by
      rcases ih u (List.Mem.head us) v with huv | rfl | hvu
      · exact Or.inl (Or.inl huv)
      · rcases listLt_trich_aux us vs (fun a ha => ih a (List.Mem.tail u ha)) with hus | rfl | hvs
        · exact Or.inl (Or.inr ⟨rfl, hus⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hvs⟩))
      · exact Or.inr (Or.inr (Or.inl hvu))

private lemma treeLt_trich_aux {A : Type} {ltA : A → A → Prop}
    (hlin : GlobalLinearOrder A ltA) :
    ∀ x y : HFTree A, treeLt ltA x y ∨ x = y ∨ treeLt ltA y x
  | HFTree.atom a, HFTree.atom b => by
      rcases hlin.2.2 a b trivial trivial with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hgt)
  | HFTree.atom _, HFTree.node _ => Or.inl trivial
  | HFTree.node _, HFTree.atom _ => Or.inr (Or.inr trivial)
  | HFTree.node xs, HFTree.node ys => by
      rcases listLt_trich_aux xs ys (fun u _ => treeLt_trich_aux hlin u) with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hgt)
termination_by x => sizeOf x

private lemma listLt_sym_aux {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) :
    ∀ (l₁ l₂ : List (HFTree A)),
      (∀ u, u ∈ l₁ → ∀ v, treeLt ltA u v → treeLt ltA (actTree π u) (actTree π v)) →
      listLt ltA l₁ l₂ → listLt ltA (l₁.map (actTree π)) (l₂.map (actTree π))
  | [], [], _, h => False.elim h
  | [], _ :: _, _, _ => trivial
  | _ :: _, [], _, h => False.elim h
  | u :: us, v :: vs, ih, h => by
      simp only [List.map, listLt]
      rcases h with huv | ⟨rfl, hus⟩
      · exact Or.inl (ih u (List.Mem.head us) v huv)
      · exact Or.inr ⟨rfl, listLt_sym_aux π us vs (fun a ha => ih a (List.Mem.tail u ha)) hus⟩

private lemma treeLt_sym {A : Type} {ltA : A → A → Prop} (π : OrderAut A ltA) :
    ∀ x y : HFTree A, treeLt ltA x y → treeLt ltA (actTree π x) (actTree π y)
  | HFTree.atom a, HFTree.atom b, hab => by
      simp only [actTree, treeLt]
      exact (π.map_lt a b).1 hab
  | HFTree.atom _, HFTree.node _, _ => by
      simp only [actTree, treeLt]
  | HFTree.node _, HFTree.atom _, h => False.elim h
  | HFTree.node xs, HFTree.node ys, hxy => by
      simp only [actTree, treeLt]
      exact listLt_sym_aux π xs ys (fun u _ => treeLt_sym π u) hxy
termination_by x => sizeOf x

private lemma no_sym_wellOrder {A : Type} {ltA : A → A → Prop}
    (hobs : ∀ E : List A,
      ∃ (S : A → Prop) (x₀ : A) (π : OrderAut A ltA),
        S x₀ ∧
        FixesList π E ∧
        (∀ a, S a → S (π.toFun a) ∧ S (π.invFun a) ∧ π.toFun a ≠ a))
    (E : List A) (wo : HFTree A → HFTree A → Prop)
    (hsym : IsSymTreeRel ltA E wo) (hwo : GlobalWellOrder (HFTree A) wo) : False := by
  rcases hobs E with ⟨S, x₀, π, hx₀, hfix, hmove⟩
  have hfixInv : FixesList (autInv π) E := fixesList_inv π hfix
  have hmain : ∀ t : HFTree A, Acc wo t → ∀ a : A, S a → t = HFTree.atom a → False := by
    intro t ht
    refine Acc.rec ?_ ht
    intro t _ ih a ha hta
    subst hta
    have hstep := hmove a ha
    have htrich := hwo.1.2.2 (HFTree.atom (π.toFun a)) (HFTree.atom a) trivial trivial
    rcases htrich with hlt | heq | hgt
    · exact ih (HFTree.atom (π.toFun a)) hlt (π.toFun a) hstep.1 rfl
    · exact hstep.2.2 (HFTree.atom.inj heq)
    · have hinv_lt : wo (actTree (autInv π) (HFTree.atom a))
          (actTree (autInv π) (HFTree.atom (π.toFun a))) :=
        hsym (autInv π) hfixInv (HFTree.atom a) (HFTree.atom (π.toFun a)) hgt
      simp only [actTree, autInv] at hinv_lt
      rw [π.left_inv a] at hinv_lt
      exact ih (HFTree.atom (π.invFun a)) hinv_lt (π.invFun a) hstep.2.1 rfl
  exact hmain (HFTree.atom x₀) (hwo.2.apply (HFTree.atom x₀)) x₀ hx₀ rfl

/-! ### Part 4: Concrete Separation Model `HFTree (Int × Int)` under `lexLt` -/

private lemma lexLt_globalLin : GlobalLinearOrder (Int × Int) lexLt := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ _ (hlt | ⟨_, hlt⟩)
    · exact Int.lt_irrefl a hlt
    · exact Int.lt_irrefl b hlt
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ _ _ _
      (h12 | ⟨rfl, h12⟩) (h23 | ⟨rfl, h23⟩)
    · exact Or.inl (Int.lt_trans h12 h23)
    · exact Or.inl h12
    · exact Or.inl h23
    · exact Or.inr ⟨rfl, Int.lt_trans h12 h23⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _
    rcases Int.lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases Int.lt_trichotomy b₁ b₂ with hltb | rfl | hgtb
      · exact Or.inl (Or.inr ⟨rfl, hltb⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgtb⟩))
    · exact Or.inr (Or.inr (Or.inl hgt))

private def maxFst : List (Int × Int) → Int
  | [] => 0
  | p :: ps => if p.1 ≤ maxFst ps then maxFst ps else p.1

private lemma le_maxFst : ∀ (E : List (Int × Int)) (p : Int × Int), p ∈ E → p.1 ≤ maxFst E
  | [], _, h => nomatch h
  | q :: qs, p, h => by
      dsimp only [maxFst]
      cases h with
      | head _ =>
        split
        · assumption
        · exact Int.le_refl q.1
      | tail _ hp =>
        have hqs := le_maxFst qs p hp
        split
        · exact hqs
        · rename_i hnot
          have hlt : maxFst qs < q.1 := by omega
          exact Int.le_trans hqs (Int.le_of_lt hlt)

private def shiftAut (M : Int) : OrderAut (Int × Int) lexLt where
  toFun := fun p => if p.1 < M then p else (p.1, p.2 + 1)
  invFun := fun p => if p.1 < M then p else (p.1, p.2 - 1)
  left_inv := fun ⟨a, b⟩ => by
    dsimp only
    by_cases h : a < M
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact Prod.ext rfl (by omega)
  right_inv := fun ⟨a, b⟩ => by
    dsimp only
    by_cases h : a < M
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; exact Prod.ext rfl (by omega)
  map_lt := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    dsimp only [lexLt]
    by_cases h1 : a₁ < M
    · by_cases h2 : a₂ < M
      · rw [if_pos h1, if_pos h2]
      · rw [if_pos h1, if_neg h2]
        constructor
        · intro _; exact Or.inl (by omega)
        · intro _; exact Or.inl (by omega)
    · by_cases h2 : a₂ < M
      · rw [if_neg h1, if_pos h2]
        constructor
        · rintro (hlt | ⟨rfl, _⟩) <;> omega
        · rintro (hlt | ⟨rfl, _⟩) <;> omega
      · rw [if_neg h1, if_neg h2]
        constructor
        · rintro (hlt | ⟨rfl, hltb⟩)
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, by omega⟩
        · rintro (hlt | ⟨rfl, hltb⟩)
          · exact Or.inl hlt
          · exact Or.inr ⟨rfl, by omega⟩

private lemma lexLt_obstruction (E : List (Int × Int)) :
    ∃ (S : Int × Int → Prop) (x₀ : Int × Int) (π : OrderAut (Int × Int) lexLt),
      S x₀ ∧
      FixesList π E ∧
      (∀ a, S a → S (π.toFun a) ∧ S (π.invFun a) ∧ π.toFun a ≠ a) := by
  let M : Int := maxFst E + 1
  refine ⟨fun p => p.1 = M, (M, 0), shiftAut M, rfl, ?_, ?_⟩
  · intro e he
    have hle : e.1 ≤ maxFst E := le_maxFst E e he
    have hlt : e.1 < M := by omega
    dsimp only [shiftAut]
    rw [if_pos hlt]
  · rintro ⟨a, b⟩ ha
    dsimp only at ha
    subst ha
    have hnot : ¬ (M < M) := Int.lt_irrefl M
    dsimp only [shiftAut]
    rw [if_neg hnot, if_neg hnot]
    refine ⟨rfl, rfl, ?_⟩
    intro heq
    have hb := congrArg Prod.snd heq
    dsimp only at hb
    omega

theorem OMA.solution : type_of% @OMA.S_mo_111370.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U rank
    exact ⟨extends_refl, fun _ _ _ => extends_trans, extends_chain_union,
      extends_field_density, extends_wo_density⟩
  · exact global_wo_of_cofinal_slices
  · intro A ltA hlin
    refine ⟨⟨⟨fun t _ => treeLt_irrefl_aux hlin t,
              fun x y z _ _ _ => treeLt_trans_aux hlin x y z,
              fun x y _ _ => treeLt_trich_aux hlin x y⟩,
            fun π _ x y hxy => treeLt_sym π x y hxy⟩,
            fun hobs => no_sym_wellOrder hobs⟩
  · exact ⟨lexLt_globalLin,
      ⟨fun t _ => treeLt_irrefl_aux lexLt_globalLin t,
       fun x y z _ _ _ => treeLt_trans_aux lexLt_globalLin x y z,
       fun x y _ _ => treeLt_trich_aux lexLt_globalLin x y⟩,
      fun π _ x y hxy => treeLt_sym π x y hxy,
      no_sym_wellOrder lexLt_obstruction⟩
