import OMAStatements.S_mo_294730

open OMA.S_mo_294730

/-! ### Part 1: Discrete Topology on Arbitrary Abelian Groups -/

private theorem discrete_isHausdorff (α : Type) : IsHausdorff (discreteTop α) := by
  intro x y hxy
  exact ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
    fun z ⟨hzx, hzy⟩ => hxy (hzx.symm.trans hzy)⟩

private theorem discrete_isLocallyCompact (α : Type) : IsLocallyCompact (discreteTop α) := by
  intro x
  refine ⟨fun z => z = x, fun z => z = x, trivial, rfl, fun _ h => h, ?_⟩
  intro F _ hcov
  rcases hcov x rfl with ⟨U, hFU, hUx⟩
  refine ⟨[U], ?_, fun z hz => ⟨U, List.Mem.head _, hz ▸ hUx⟩⟩
  intro W hW
  cases hW with
  | head => exact hFU
  | tail _ h => cases h

private def discreteTopAbGroup {G : Type} (gG : AbGroup G) : TopAbGroup G where
  grp := gG
  top := discreteTop G
  continuous_add := fun U _ p hp =>
    ⟨fun x => x = p.1, fun y => y = p.2, trivial, trivial, rfl, rfl,
      fun q hq1 hq2 => by
        cases p with
        | mk p1 p2 =>
          cases q with
          | mk q1 q2 =>
            dsimp at hq1 hq2 ⊢
            subst hq1; subst hq2; exact hp⟩
  continuous_neg := fun _ _ => trivial

private theorem prove_part1 : Part1DiscreteTopologyAlwaysWorks := by
  intro G H gG gH f _
  refine ⟨discreteTopAbGroup gG, discreteTopAbGroup gH, rfl, rfl,
    discrete_isHausdorff G, discrete_isLocallyCompact G,
    discrete_isHausdorff H, discrete_isLocallyCompact H,
    fun _ _ => trivial, ?_⟩
  intro x
  exact ⟨fun y => y = f x, trivial, rfl, fun _ hy => hy⟩

/-! ### Generic Compactness for Countable Products of Finite Discrete Spaces -/

private def NoFinCover {α : Type} (F : ((Nat → α) → Prop) → Prop)
    (N : Nat) (pref : Nat → α) : Prop :=
  ¬ ∃ L : List ((Nat → α) → Prop),
      (∀ U ∈ L, F U) ∧ ∀ x, (∀ k, k < N → x k = pref k) → ∃ U ∈ L, U x

private theorem exists_cover_from_list {α : Type}
    (F : ((Nat → α) → Prop) → Prop) (N : Nat) (pref : Nat → α)
    (elems : List α)
    (hstep : ∀ a ∈ elems, ∃ L : List ((Nat → α) → Prop),
      (∀ U ∈ L, F U) ∧
      ∀ x, (∀ k, k < N → x k = pref k) → x N = a → ∃ U ∈ L, U x) :
    ∃ L : List ((Nat → α) → Prop),
      (∀ U ∈ L, F U) ∧
      ∀ x, (∀ k, k < N → x k = pref k) → x N ∈ elems → ∃ U ∈ L, U x := by
  induction elems with
  | nil =>
    exact ⟨[], (fun _ h => by cases h), (fun _ _ hx => by cases hx)⟩
  | cons a rest ih =>
    rcases hstep a (List.Mem.head _) with ⟨La, hLaF, hLacov⟩
    rcases ih (fun b hb => hstep b (List.Mem.tail _ hb)) with ⟨Lr, hLrF, hLrcov⟩
    refine ⟨La ++ Lr, ?_, ?_⟩
    · intro U hU
      cases List.mem_append.mp hU with
      | inl h => exact hLaF U h
      | inr h => exact hLrF U h
    · intro x hpref hxmem
      cases hxmem with
      | head =>
        rcases hLacov x hpref rfl with ⟨U, hU, hUx⟩
        exact ⟨U, List.mem_append.mpr (Or.inl hU), hUx⟩
      | tail _ hrest =>
        rcases hLrcov x hpref hrest with ⟨U, hU, hUx⟩
        exact ⟨U, List.mem_append.mpr (Or.inr hU), hUx⟩

private theorem step_noFinCover {α : Type}
    (elems : List α) (hAll : ∀ a : α, a ∈ elems)
    (F : ((Nat → α) → Prop) → Prop) (N : Nat) (pref : Nat → α)
    (hno : NoFinCover F N pref) :
    ∃ a : α, NoFinCover F (N + 1) (fun k => if k = N then a else pref k) := by
  apply Classical.byContradiction
  intro hnot
  have hall : ∀ a ∈ elems, ∃ L : List ((Nat → α) → Prop),
      (∀ U ∈ L, F U) ∧
      ∀ x, (∀ k, k < N → x k = pref k) → x N = a → ∃ U ∈ L, U x := by
    intro a _
    have hnot_a : ¬ NoFinCover F (N + 1) (fun k => if k = N then a else pref k) :=
      fun h => hnot ⟨a, h⟩
    have hex := Classical.not_not.mp hnot_a
    rcases hex with ⟨L, hLF, hLcov⟩
    refine ⟨L, hLF, fun x hpref hxN => hLcov x (fun k hk => ?_)⟩
    by_cases hkn : k = N
    · subst hkn; simp only [↓reduceIte]; exact hxN
    · have hklt : k < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn
      simp only [hkn, ↓reduceIte]
      exact hpref k hklt
  rcases exists_cover_from_list F N pref elems hall with ⟨L, hLF, hLcov⟩
  exact hno ⟨L, hLF, fun x hpref => hLcov x hpref (hAll (x N))⟩

private noncomputable def badBranch {α : Type}
    (a0 : α) (elems : List α) (hAll : ∀ a : α, a ∈ elems)
    (F : ((Nat → α) → Prop) → Prop)
    (h0 : NoFinCover F 0 (fun _ => a0)) :
    (n : Nat) → { pref : Nat → α // NoFinCover F n pref }
  | 0 => ⟨fun _ => a0, h0⟩
  | n + 1 =>
    let prev := badBranch a0 elems hAll F h0 n
    let hex := step_noFinCover elems hAll F n prev.val prev.property
    ⟨fun k => if k = n then Classical.choose hex else prev.val k,
     Classical.choose_spec hex⟩

private theorem badBranch_agree {α : Type}
    (a0 : α) (elems : List α) (hAll : ∀ a : α, a ∈ elems)
    (F : ((Nat → α) → Prop) → Prop)
    (h0 : NoFinCover F 0 (fun _ => a0)) :
    ∀ n m k, k < n → n ≤ m →
      (badBranch a0 elems hAll F h0 m).val k = (badBranch a0 elems hAll F h0 n).val k := by
  intro n m k hkn hnm
  induction hnm with
  | refl => rfl
  | @step m' hle ih =>
    have hne : k ≠ m' := Nat.ne_of_lt (Nat.lt_of_lt_of_le hkn hle)
    change (if k = m' then _ else (badBranch a0 elems hAll F h0 m').val k) = _
    simp only [hne, ↓reduceIte]
    exact ih

private theorem compact_prod_finite {α : Type}
    (a0 : α) (elems : List α) (hAll : ∀ a : α, a ∈ elems)
    (τ : TopSpace (Nat → α))
    (hOpen : ∀ U, τ.IsOpen U → ∀ x, U x → ∃ N, ∀ y, (∀ k, k < N → y k = x k) → U y) :
    IsCompact τ (fun _ => True) := by
  intro F hFopen hFcov
  apply Classical.byContradiction
  intro hno
  have h0 : NoFinCover F 0 (fun _ => a0) := by
    intro ⟨L, hLF, hLcov⟩
    exact hno ⟨L, hLF, fun x _ => hLcov x (fun _ hk => absurd hk (Nat.not_lt_zero _))⟩
  let lim : Nat → α := fun k => (badBranch a0 elems hAll F h0 (k + 1)).val k
  rcases hFcov lim trivial with ⟨U, hFU, hUlim⟩
  rcases hOpen U (hFopen U hFU) lim hUlim with ⟨N, hN⟩
  apply (badBranch a0 elems hAll F h0 N).property
  refine ⟨[U], ?_, fun y hy => ⟨U, List.Mem.head _, hN y (fun k hk => ?_)⟩⟩
  · intro W hW
    cases hW with
    | head => exact hFU
    | tail _ h => cases h
  have h1 : y k = (badBranch a0 elems hAll F h0 N).val k := hy k hk
  have h2 : (badBranch a0 elems hAll F h0 N).val k =
      (badBranch a0 elems hAll F h0 (k + 1)).val k :=
    badBranch_agree a0 elems hAll F h0 (k + 1) N k (Nat.lt_succ_self k) hk
  exact h1.trans h2

private theorem compact_implies_locallyCompact {α : Type} (τ : TopSpace α)
    (hcomp : IsCompact τ (fun _ => True)) : IsLocallyCompact τ :=
  fun _ => ⟨fun _ => True, fun _ => True, τ.isOpen_univ, trivial, fun _ _ => trivial, hcomp⟩

private theorem closed_subtype_isCompact {α : Type} (τ : TopSpace α)
    (P : α → Prop)
    (hcomp : IsCompact τ (fun _ => True))
    (hclosed : τ.IsOpen (fun x => ¬ P x)) :
    IsCompact (subtypeTop τ P) (fun _ => True) := by
  intro F hFopen hFcov
  let F' : (α → Prop) → Prop := fun U =>
    U = (fun x => ¬ P x) ∨ ∃ V, F V ∧ τ.IsOpen U ∧ ∀ x : { x : α // P x }, V x ↔ U x.val
  have hF'open : ∀ U, F' U → τ.IsOpen U := by
    intro U hU
    cases hU with
    | inl h => subst h; exact hclosed
    | inr h => rcases h with ⟨_, _, hUo, _⟩; exact hUo
  have hF'cov : ∀ x, True → ∃ U, F' U ∧ U x := by
    intro x _
    by_cases hPx : P x
    · rcases hFcov ⟨x, hPx⟩ trivial with ⟨V, hFV, hVx⟩
      rcases hFopen V hFV with ⟨U, hUo, heq⟩
      exact ⟨U, Or.inr ⟨V, hFV, hUo, heq⟩, (heq ⟨x, hPx⟩).mp hVx⟩
    · exact ⟨fun y => ¬ P y, Or.inl rfl, hPx⟩
  rcases hcomp F' hF'open hF'cov with ⟨L', hL'F', hL'cov⟩
  have hbuild : ∀ (M : List (α → Prop)), (∀ U ∈ M, F' U) →
      ∃ L : List ({ x : α // P x } → Prop),
        (∀ V ∈ L, F V) ∧
        ∀ x : { x : α // P x }, (∃ U ∈ M, U x.val) → ∃ V ∈ L, V x := by
    intro M hM
    induction M with
    | nil =>
      exact ⟨[], (fun _ h => by cases h), (fun _ ⟨_, h, _⟩ => by cases h)⟩
    | cons U rest ih =>
      rcases ih (fun W hW => hM W (List.Mem.tail _ hW)) with ⟨Lr, hLrF, hLrcov⟩
      cases hM U (List.Mem.head _) with
      | inl hEq =>
        refine ⟨Lr, hLrF, fun x ⟨W, hW, hWx⟩ => ?_⟩
        cases hW with
        | head =>
          rw [hEq] at hWx
          exact absurd x.property hWx
        | tail _ hWrest => exact hLrcov x ⟨W, hWrest, hWx⟩
      | inr hex =>
        rcases hex with ⟨V, hFV, _, heq⟩
        refine ⟨V :: Lr, ?_, ?_⟩
        · intro W hW
          cases hW with
          | head => exact hFV
          | tail _ h => exact hLrF W h
        · intro x ⟨W, hW, hWx⟩
          cases hW with
          | head => exact ⟨V, List.Mem.head _, (heq x).mpr hWx⟩
          | tail _ hWrest =>
            rcases hLrcov x ⟨W, hWrest, hWx⟩ with ⟨V', hV', hV'x⟩
            exact ⟨V', List.Mem.tail _ hV', hV'x⟩
  rcases hbuild L' hL'F' with ⟨L, hLF, hLcov⟩
  exact ⟨L, hLF, fun x _ => hLcov x (hL'cov x.val trivial)⟩

private theorem subtype_isHausdorff {α : Type} (τ : TopSpace α) (P : α → Prop)
    (hH : IsHausdorff τ) : IsHausdorff (subtypeTop τ P) := by
  intro x y hxy
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  rcases hH x.val y.val hne with ⟨U, V, hUo, hVo, hUx, hVy, hdisj⟩
  exact ⟨fun z => U z.val, fun z => V z.val,
    ⟨U, hUo, fun _ => Iff.rfl⟩, ⟨V, hVo, fun _ => Iff.rfl⟩,
    hUx, hVy, fun z hz => hdisj z.val hz⟩

/-! ### Part 2: Abelian Group, Topology, Compactness, and Degree 0/1 Proofs -/

private def zeroA : SheafA := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

private def negA (a : SheafA) : SheafA :=
  ⟨fun k => -a.val k,
    let ⟨Ma, hMa⟩ := a.property
    ⟨Ma, fun k hk => by dsimp only; rw [hMa k hk]; rfl⟩⟩

private def abGroupA : AbGroup SheafA where
  add := addA
  zero := zeroA
  neg := negA
  add_assoc := fun a b c => by
    apply Subtype.ext; funext k; dsimp [addA]; omega
  add_comm := fun a b => by
    apply Subtype.ext; funext k; dsimp [addA]; omega
  zero_add := fun a => by
    apply Subtype.ext; funext k; dsimp [addA, zeroA]; omega
  add_left_neg := fun a => by
    apply Subtype.ext; funext k; dsimp [addA, negA, zeroA]; omega

private def abGroupB : AbGroup SheafB where
  add := addB
  zero := zeroB
  neg := negB
  add_assoc := fun a b c => by
    funext k; apply Fin.ext; dsimp [addB, addZ4]
    have ha := (a k).isLt; have hb := (b k).isLt; have hc := (c k).isLt; omega
  add_comm := fun a b => by
    funext k; apply Fin.ext; dsimp [addB, addZ4]; omega
  zero_add := fun a => by
    funext k; apply Fin.ext; dsimp [addB, zeroB, addZ4, zeroZ4]
    have ha := (a k).isLt; omega
  add_left_neg := fun a => by
    funext k; apply Fin.ext; dsimp [addB, negB, zeroB, addZ4, negZ4, zeroZ4]
    have ha := (a k).isLt; omega

private def topAbGroupB : TopAbGroup SheafB where
  grp := abGroupB
  top := topB
  continuous_add := by
    intro U hU p hp
    rcases hU (abGroupB.add p.1 p.2) hp with ⟨N, hN⟩
    refine ⟨fun x => ∀ k, k < N → x k = p.1 k, fun y => ∀ k, k < N → y k = p.2 k,
      ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · intro x hx
      exact ⟨N, fun x' hx' k hk => (hx' k hk).trans (hx k hk)⟩
    · intro y hy
      exact ⟨N, fun y' hy' k hk => (hy' k hk).trans (hy k hk)⟩
    · intro q hq1 hq2
      apply hN
      intro k hk
      change addZ4 (q.1 k) (q.2 k) = addZ4 (p.1 k) (p.2 k)
      rw [hq1 k hk, hq2 k hk]
  continuous_neg := by
    intro U hU x hx
    rcases hU (abGroupB.neg x) hx with ⟨N, hN⟩
    refine ⟨N, fun y hy => hN (abGroupB.neg y) (fun k hk => ?_)⟩
    change negZ4 (y k) = negZ4 (x k)
    rw [hy k hk]

private theorem hausdorff_topB : IsHausdorff topB := by
  intro x y hxy
  have hex : ∃ k, x k ≠ y k := by
    apply Classical.byContradiction
    intro hall
    apply hxy
    funext k
    exact Classical.byContradiction (fun hne => hall ⟨k, hne⟩)
  rcases hex with ⟨k, hk⟩
  refine ⟨fun z => z k = x k, fun z => z k = y k, ?_, ?_, rfl, rfl,
    fun z ⟨h1, h2⟩ => hk (h1.symm.trans h2)⟩
  · intro z hz
    exact ⟨k + 1, fun z' hz' => (hz' k (Nat.lt_succ_self k)).trans hz⟩
  · intro z hz
    exact ⟨k + 1, fun z' hz' => (hz' k (Nat.lt_succ_self k)).trans hz⟩

private theorem compact_topB : IsCompact topB (fun _ => True) :=
  compact_prod_finite zeroZ4
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    (fun a => by
      rcases a with ⟨v, hv⟩
      match v, hv with
      | 0, _ => exact List.Mem.head _
      | 1, _ => exact List.Mem.tail _ (List.Mem.head _)
      | 2, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      | 3, _ => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    topB (fun _ hU => hU)

private theorem invB_closed (H : OpenSubgroupG) :
    topB.IsOpen (fun b => ¬ ∀ g, H.mem g → actB g b = b) := by
  intro b hb
  have hex : ∃ g, H.mem g ∧ actB g b ≠ b := by
    apply Classical.byContradiction
    intro hnot
    apply hb
    intro g hg
    exact Classical.byContradiction (fun hne => hnot ⟨g, hg, hne⟩)
  rcases hex with ⟨g, hg, hne⟩
  have hkex : ∃ k, actB g b k ≠ b k := by
    apply Classical.byContradiction
    intro hnot
    apply hne
    funext k
    exact Classical.byContradiction (fun h => hnot ⟨k, h⟩)
  rcases hkex with ⟨k, hk⟩
  refine ⟨k + 1, fun b' hb' hall => ?_⟩
  have hbk : b' k = b k := hb' k (Nat.lt_succ_self k)
  have hact : actB g b' k = b' k := congrArg (fun f => f k) (hall g hg)
  dsimp [actB] at hact hk
  rw [hbk] at hact
  exact hk hact

private theorem phi_equivariant (g : ProfiniteG) (a : SheafA) :
    actB g (phi a) = phi (actA g a) := by
  funext k
  apply Fin.ext
  dsimp [actB, actA, phi, intMod4, negZ4]
  by_cases hgk : g k = true
  · simp [hgk]
    omega
  · simp [hgk]

private theorem invA_vanish_tail (H : OpenSubgroupG) (N : Nat)
    (hN : ∀ g, (∀ k, k < N → g k = false) → H.mem g)
    (x : InvA H) (k : Nat) (hk : N ≤ k) :
    x.val.val k = 0 := by
  have hmem : H.mem (basisG k) := by
    apply hN
    intro j hj
    have hne : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hk)
    dsimp [basisG]
    simp [hne]
  have hfix := congrArg (fun a => a.val k) (x.property (basisG k) hmem)
  dsimp [actA, basisG] at hfix
  simp only [decide_true, ↓reduceIte] at hfix
  omega

private theorem prove_degree0 (H : OpenSubgroupG) :
    ∃ phiH : InvA H → InvB H,
      (∀ x, (phiH x).val = phi x.val) ∧
      IsHausdorff (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      IsLocallyCompact (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      Continuous (discreteTop (InvA H))
        (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH ∧
      HasDiscreteImage (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH := by
  let phiH : InvA H → InvB H := fun x =>
    ⟨phi x.val, fun g hg => by rw [phi_equivariant, x.property g hg]⟩
  refine ⟨phiH, fun _ => rfl,
    subtype_isHausdorff topB _ hausdorff_topB,
    compact_implies_locallyCompact _
      (closed_subtype_isCompact topB _ compact_topB (invB_closed H)),
    fun _ _ => trivial, ?_⟩
  rcases H.contains_cylinder with ⟨N, hN⟩
  intro x
  let U : SheafB → Prop := fun b => ∀ k, k < N → b k = phi x.val k
  have hUo : topB.IsOpen U := fun b hb =>
    ⟨N, fun b' hb' k hk => (hb' k hk).trans (hb k hk)⟩
  refine ⟨fun y => U y.val, ⟨U, hUo, fun _ => Iff.rfl⟩, fun _ _ => rfl, ?_⟩
  intro y hy
  apply Subtype.ext
  funext k
  by_cases hk : k < N
  · exact hy k hk
  · have hge : N ≤ k := Nat.le_of_not_lt hk
    have hx0 := invA_vanish_tail H N hN x k hge
    have hy0 := invA_vanish_tail H N hN y k hge
    change intMod4 (y.val.val k) = intMod4 (x.val.val k)
    rw [hx0, hy0]

private def zeroZ1A : Z1ContA where
  fn := fun _ => zeroA
  cocycle := fun g _ => by
    apply Subtype.ext; funext k
    dsimp [zeroA, addA, actA]
    cases g k <;> rfl
  locally_const := ⟨0, fun _ _ _ => rfl⟩

private theorem phiToH1B_zero : phiToH1B zeroZ1A = zeroH1B := by
  apply Quot.sound
  refine ⟨zeroB, fun g => ?_⟩
  funext k
  apply Fin.ext
  dsimp [phi, zeroZ1A, zeroA, zeroZ1B, zeroB, addB, actB, negB, intMod4, addZ4, negZ4, zeroZ4]
  by_cases hgk : g k = true <;> simp [hgk]

private def gammaFin (y : ProfiniteG) (N : Nat) : Z1ContA where
  fn := fun g =>
    ⟨fun k => if k < N ∧ y k = true ∧ g k = true then 1 else 0,
     ⟨N, fun k hk => by
       have hlt : ¬ k < N := Nat.not_lt_of_ge hk
       simp only [hlt, false_and, ↓reduceIte]⟩⟩
  cocycle := fun g h => by
    apply Subtype.ext; funext k
    dsimp [addA, actA, addG]
    by_cases hkN : k < N
    · by_cases hyk : y k = true
      · by_cases hgk : g k = true <;> by_cases hhk : h k = true <;> simp [hkN, hyk, hgk, hhk]
      · simp [hkN, hyk]
    · simp [hkN]
  locally_const := ⟨N, fun g g' hgg' => by
    apply Subtype.ext; funext k
    by_cases hkN : k < N
    · simp [hkN, hgg' k hkN]
    · simp [hkN]⟩

private def gammaSingle (n : Nat) : Z1ContA := gammaFin (basisG n) (n + 1)

private theorem eval_gammaFin (y : ProfiniteG) (N : Nat) (k : Nat) (hk : k < N) :
    evalH1B (phiToH1B (gammaFin y N)) k = y k := by
  change decide ((intMod4 (if k < N ∧ y k = true ∧ basisG k k = true then 1 else 0)).val % 2 = 1) = y k
  have hbk : basisG k k = true := by dsimp [basisG]; simp
  cases hyk : y k <;> simp [hk, hbk, intMod4]

private theorem eval_gammaSingle (n : Nat) :
    evalH1B (phiToH1B (gammaSingle n)) n = true := by
  have h := eval_gammaFin (basisG n) (n + 1) n (Nat.lt_succ_self n)
  dsimp [gammaSingle]
  rw [h]
  dsimp [basisG]
  simp

private theorem eval_zeroH1B (k : Nat) : evalH1B zeroH1B k = false := by
  change decide ((zeroZ4).val % 2 = 1) = false
  decide

private theorem gammaSingle_nonzero (n : Nat) : phiToH1B (gammaSingle n) ≠ zeroH1B := by
  intro heq
  have h := congrArg (fun x => evalH1B x n) heq
  rw [eval_gammaSingle, eval_zeroH1B] at h
  cases h

private theorem gammaSingle_converges (V : H1B → Prop)
    (hVo : quotTopH1B.IsOpen V) (hV0 : V zeroH1B) :
    ∃ N : Nat, ∀ n, N ≤ n → V (phiToH1B (gammaSingle n)) := by
  rcases hVo zeroZ1B hV0 with ⟨N, hN⟩
  refine ⟨N, fun n hn => hN _ (fun g k hk => ?_)⟩
  have hne : k ≠ n := Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hn)
  have hbk : basisG n k = false := by dsimp [basisG]; simp [hne]
  change intMod4 (if k < n + 1 ∧ basisG n k = true ∧ g k = true then 1 else 0) = zeroZ4
  simp [hbk, intMod4, zeroZ4]

private theorem prove_part2 : Part2CanonicalProfiniteCounterexample := by
  refine ⟨⟨discreteTopAbGroup abGroupA, rfl,
      discrete_isHausdorff SheafA, discrete_isLocallyCompact SheafA⟩,
    ⟨topAbGroupB, rfl, hausdorff_topB, compact_topB,
      compact_implies_locallyCompact topB compact_topB⟩,
    prove_degree0,
    ⟨gammaSingle, gammaSingle_nonzero, gammaSingle_converges⟩,
    ?_⟩
  intro hdisc
  rcases hdisc zeroZ1A with ⟨V, hVo, hV0, hisol⟩
  rw [phiToH1B_zero] at hV0
  rcases gammaSingle_converges V hVo hV0 with ⟨N, hN⟩
  have heq := hisol (gammaSingle N) (hN N (Nat.le_refl N))
  rw [phiToH1B_zero] at heq
  exact gammaSingle_nonzero N heq

/-! ### Part 3: Compact Hausdorff Cantor Quotient, Density, and Non-Discreteness -/

private theorem hausdorff_topCantor : IsHausdorff topCantor := by
  intro x y hxy
  have hex : ∃ k, x k ≠ y k := by
    apply Classical.byContradiction
    intro hall
    apply hxy
    funext k
    exact Classical.byContradiction (fun hne => hall ⟨k, hne⟩)
  rcases hex with ⟨k, hk⟩
  refine ⟨fun z => z k = x k, fun z => z k = y k, ?_, ?_, rfl, rfl,
    fun z ⟨h1, h2⟩ => hk (h1.symm.trans h2)⟩
  · intro z hz
    exact ⟨k + 1, fun z' hz' => (hz' k (Nat.lt_succ_self k)).trans hz⟩
  · intro z hz
    exact ⟨k + 1, fun z' hz' => (hz' k (Nat.lt_succ_self k)).trans hz⟩

private theorem compact_topCantor : IsCompact topCantor (fun _ => True) :=
  compact_prod_finite false [false, true]
    (fun b => by cases b; exact List.Mem.head _; exact List.Mem.tail _ (List.Mem.head _))
    topCantor (fun _ hU => hU)

private theorem continuous_evalH1B : Continuous quotTopH1B topCantor evalH1B := by
  intro U hUo c hc
  rcases hUo (evalH1B (Quot.mk CohomEqB c)) hc with ⟨N, hN⟩
  refine ⟨N, fun c' hc' => hN (evalH1B (Quot.mk CohomEqB c')) (fun k hk => ?_)⟩
  change decide ((c'.fn (basisG k) k).val % 2 = 1) = decide ((c.fn (basisG k) k).val % 2 = 1)
  rw [hc' (basisG k) k hk]

private theorem dense_eval_phi : IsDenseImage topCantor (fun z => evalH1B (phiToH1B z)) := by
  intro U hUo ⟨y, hy⟩
  rcases hUo y hy with ⟨N, hN⟩
  exact ⟨gammaFin y N, hN _ (fun k hk => eval_gammaFin y N k hk)⟩

private theorem not_discrete_eval_phi :
    ¬ HasDiscreteImage topCantor (fun z => evalH1B (phiToH1B z)) := by
  intro hdisc
  rcases hdisc zeroZ1A with ⟨V, hVo, hV0, hisol⟩
  dsimp only at hV0 hisol
  rw [phiToH1B_zero] at hV0
  rcases hVo (evalH1B zeroH1B) hV0 with ⟨N, hN⟩
  have hmem : V (evalH1B (phiToH1B (gammaSingle N))) := by
    apply hN
    intro k hk
    have hlt : k < N + 1 := Nat.lt_trans hk (Nat.lt_succ_self N)
    have hne : k ≠ N := Nat.ne_of_lt hk
    have h1 := eval_gammaFin (basisG N) (N + 1) k hlt
    dsimp [gammaSingle]
    rw [h1, eval_zeroH1B]
    dsimp [basisG]
    simp [hne]
  have heq := hisol (gammaSingle N) hmem
  rw [phiToH1B_zero] at heq
  have hNcoord := congrArg (fun f => f N) heq
  rw [eval_gammaSingle, eval_zeroH1B] at hNcoord
  cases hNcoord

private theorem prove_part3 : Part3DenseInCompactHausdorffQuotient :=
  ⟨hausdorff_topCantor,
   compact_topCantor,
   compact_implies_locallyCompact topCantor compact_topCantor,
   continuous_evalH1B,
   dense_eval_phi,
   not_discrete_eval_phi⟩

theorem OMA.solution : type_of% @OMA.S_mo_294730.main :=
  ⟨prove_part1, prove_part2, prove_part3⟩
