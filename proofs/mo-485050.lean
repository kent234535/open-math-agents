import OMAStatements.S_mo_485050

namespace OMA.S_mo_485050

private theorem inv_inv_eq (G : GroupData) (g : G.Carrier) : G.inv (G.inv g) = g := by
  have h1 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) = G.inv (G.inv g) := by
    rw [G.inv_mul, G.mul_one]
  have h2 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) = g := by
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  exact h1.symm.trans h2

private theorem inv_mul_eq (G : GroupData) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) =
      G.inv (G.mul a b) := by
    have hinner : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
      rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a), G.mul_inv, G.one_mul, G.mul_inv]
    rw [hinner, G.mul_one]
  have h2 : G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) =
      G.mul (G.inv b) (G.inv a) := by
    rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  exact h1.symm.trans h2

private theorem conj_cancel (G : GroupData) (g x : G.Carrier) :
    G.mul (G.inv g) (G.mul (G.mul g (G.mul x (G.inv g))) g) = x := by
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_assoc, G.inv_mul, G.mul_one]

private theorem conjugate_symm (G : GroupData) {H₁ H₂ : G.Carrier → Prop}
    (h : Conjugate G H₁ H₂) : Conjugate G H₂ H₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨G.inv g, fun x => ?_⟩
  rw [inv_inv_eq]
  have hx := hg (G.mul g (G.mul x (G.inv g)))
  rw [conj_cancel] at hx
  exact hx.symm

private theorem conjugate_trans (G : GroupData) {H₁ H₂ H₃ : G.Carrier → Prop}
    (h12 : Conjugate G H₁ H₂) (h23 : Conjugate G H₂ H₃) : Conjugate G H₁ H₃ := by
  rcases h12 with ⟨g₁, hg₁⟩
  rcases h23 with ⟨g₂, hg₂⟩
  refine ⟨G.mul g₁ g₂, fun x => ?_⟩
  rw [inv_mul_eq]
  have hstep1 := hg₁ x
  have hstep2 := hg₂ (G.mul (G.inv g₁) (G.mul x g₁))
  have hassoc :
      G.mul (G.inv g₂) (G.mul (G.mul (G.inv g₁) (G.mul x g₁)) g₂) =
      G.mul (G.mul (G.inv g₂) (G.inv g₁)) (G.mul x (G.mul g₁ g₂)) := by
    rw [G.mul_assoc (G.inv g₂) (G.inv g₁) (G.mul x (G.mul g₁ g₂)),
        G.mul_assoc (G.inv g₁) (G.mul x g₁) g₂,
        G.mul_assoc x g₁ g₂]
  rw [hassoc] at hstep2
  exact hstep1.trans hstep2

private theorem stab_act_conj (G : GroupData) (A : GroupAction G) (g : G.Carrier) (p : A.Space) :
    Conjugate G (Stab A (A.act g p)) (Stab A p) := by
  refine ⟨g, fun x => ?_⟩
  constructor
  · intro hx
    show A.act (G.mul (G.inv g) (G.mul x g)) p = p
    rw [A.act_mul, A.act_mul]
    have hx' : A.act x (A.act g p) = A.act g p := hx
    rw [hx', ← A.act_mul, G.inv_mul, A.act_one]
  · intro hx
    show A.act x (A.act g p) = A.act g p
    have hx' : A.act (G.mul (G.inv g) (G.mul x g)) p = p := hx
    have h := congrArg (A.act g) hx'
    rw [← A.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul, A.act_mul] at h
    exact h

private theorem orbit_stratum_invariant (G : GroupData) (A : GroupAction G)
    (E : G.Carrier → Prop) (g : G.Carrier) (p : A.Space) :
    OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p := by
  have hc := stab_act_conj G A g p
  constructor
  · intro h
    exact conjugate_trans G (conjugate_symm G hc) h
  · intro h
    exact conjugate_trans G hc h

private def finSwap {n : Nat} (a b z : Fin n) : Fin n :=
  if z = a then b else if z = b then a else z

private theorem finSwap_self {n : Nat} (a b : Fin n) : finSwap a b a = b := by
  unfold finSwap
  exact if_pos rfl

private theorem finSwap_invol {n : Nat} (a b z : Fin n) :
    finSwap a b (finSwap a b z) = z := by
  unfold finSwap
  by_cases hza : z = a
  · rw [if_pos hza]
    by_cases hba : b = a
    · rw [if_pos hba, hba, ← hza]
    · rw [if_neg hba, if_pos rfl, ← hza]
  · rw [if_neg hza]
    by_cases hzb : z = b
    · rw [if_pos hzb, if_pos rfl, ← hzb]
    · rw [if_neg hzb, if_neg hza, if_neg hzb]

private theorem finSwap_inj {n : Nat} (a b : Fin n) {x y : Fin n}
    (h : finSwap a b x = finSwap a b y) : x = y := by
  have h' := congrArg (finSwap a b) h
  rw [finSwap_invol, finSwap_invol] at h'
  exact h'

private theorem fin_surj_of_inj :
    ∀ (n : Nat) (f : Fin n → Fin n),
      (∀ x y, f x = f y → x = y) → ∀ y : Fin n, ∃ x : Fin n, f x = y
  | 0, _, _, y => Fin.elim0 y
  | n + 1, f, hfinj, y => by
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    by_cases hly : f last = y
    · exact ⟨last, hly⟩
    · let f' : Fin (n + 1) → Fin (n + 1) := fun x => finSwap (f last) last (f x)
      have hf'inj : ∀ x₁ x₂, f' x₁ = f' x₂ → x₁ = x₂ := fun x₁ x₂ h =>
        hfinj x₁ x₂ (finSwap_inj (f last) last h)
      have hf'last : f' last = last := finSwap_self (f last) last
      have hlt_of_ne_last : ∀ z : Fin (n + 1), z ≠ last → z.val < n := fun z hne => by
        have hle : z.val ≤ n := Nat.le_of_lt_succ z.isLt
        have hne_val : z.val ≠ n := fun hv => hne (Fin.ext hv)
        exact Nat.lt_of_le_of_ne hle hne_val
      have hf'lt : ∀ i : Fin n, (f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := fun i => by
        apply hlt_of_ne_last
        intro heq
        have hsame : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = last :=
          hf'inj _ _ (heq.trans hf'last.symm)
        have hval : i.val = n := congrArg (fun k : Fin (n + 1) => k.val) hsame
        exact Nat.ne_of_lt i.isLt hval
      let g : Fin n → Fin n := fun i => ⟨(f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hf'lt i⟩
      have hginj : ∀ i₁ i₂, g i₁ = g i₂ → i₁ = i₂ := fun i₁ i₂ h => by
        have hval : (f' ⟨i₁.val, Nat.lt_succ_of_lt i₁.isLt⟩).val =
            (f' ⟨i₂.val, Nat.lt_succ_of_lt i₂.isLt⟩).val :=
          congrArg (fun k : Fin n => k.val) h
        have hf'eq : f' ⟨i₁.val, Nat.lt_succ_of_lt i₁.isLt⟩ =
            f' ⟨i₂.val, Nat.lt_succ_of_lt i₂.isLt⟩ := Fin.ext hval
        have hcast := hf'inj _ _ hf'eq
        exact Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) hcast)
      let y' : Fin (n + 1) := finSwap (f last) last y
      have hy'ne : y' ≠ last := by
        intro heq
        have h1 : finSwap (f last) last y = finSwap (f last) last (f last) :=
          heq.trans (finSwap_self (f last) last).symm
        exact hly (finSwap_inj (f last) last h1).symm
      have hy'lt : y'.val < n := hlt_of_ne_last y' hy'ne
      rcases fin_surj_of_inj n g hginj ⟨y'.val, hy'lt⟩ with ⟨i, hi⟩
      have hfi : f' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = y' :=
        Fin.ext (congrArg (fun k : Fin n => k.val) hi)
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, finSwap_inj (f last) last hfi⟩

private theorem finite_sub_conj_eq (G : GroupData) (H K : G.Carrier → Prop)
    (hfin : IsFiniteSub G H) (hsub : ∀ x, K x → H x) :
    Conjugate G K H ↔ ∀ x, K x ↔ H x := by
  constructor
  · intro hconj
    rcases hconj with ⟨g, hg⟩
    rcases hfin with ⟨n, toFin, ofFin, hleft, hright⟩
    have hmapH : ∀ y : G.Carrier, H y → H (G.mul g (G.mul y (G.inv g))) := fun y hy => by
      apply hsub
      apply (hg (G.mul g (G.mul y (G.inv g)))).mpr
      rw [conj_cancel]
      exact hy
    let φ : Fin n → Fin n := fun i =>
      let a := ofFin i
      toFin ⟨G.mul g (G.mul a.val (G.inv g)), hmapH a.val a.property⟩
    have hφinj : ∀ i₁ i₂, φ i₁ = φ i₂ → i₁ = i₂ := fun i₁ i₂ h => by
      have h1 : ofFin (φ i₁) = ofFin (φ i₂) := congrArg ofFin h
      rw [hleft, hleft] at h1
      have hval : G.mul g (G.mul (ofFin i₁).val (G.inv g)) =
          G.mul g (G.mul (ofFin i₂).val (G.inv g)) := congrArg Subtype.val h1
      have h2 := congrArg (fun z => G.mul (G.inv g) (G.mul z g)) hval
      rw [conj_cancel, conj_cancel] at h2
      have hsub_eq : ofFin i₁ = ofFin i₂ := Subtype.ext h2
      have h3 := congrArg toFin hsub_eq
      rw [hright, hright] at h3
      exact h3
    intro x
    constructor
    · exact hsub x
    · intro hx
      rcases fin_surj_of_inj n φ hφinj (toFin ⟨x, hx⟩) with ⟨i, hi⟩
      have h1 : ofFin (φ i) = ofFin (toFin ⟨x, hx⟩) := congrArg ofFin hi
      rw [hleft, hleft] at h1
      have hval : G.mul g (G.mul (ofFin i).val (G.inv g)) = x := congrArg Subtype.val h1
      apply (hg x).mpr
      rw [← hval, conj_cancel]
      exact (ofFin i).property
  · intro heq
    refine ⟨G.one, fun x => ?_⟩
    have hinv : G.inv G.one = G.one := by
      have h := G.mul_inv G.one
      rw [G.one_mul] at h
      exact h
    rw [hinv, G.one_mul, G.mul_one]
    exact heq x

private theorem fixed_locus_is_subspace {G : GroupData} {H : G.Carrier → Prop}
    (R : LinearRep G H) : IsLinearSubspace R (FixedLocus R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    exact R.act_zero h hh
  · intro u v hu hv h hh
    rw [R.act_add h hh u v, hu h hh, hv h hh]
  · intro c v hv h hh
    rw [R.act_smul h hh c v, hv h hh]

end OMA.S_mo_485050

open OMA.S_mo_485050 in
theorem OMA.solution : type_of% @OMA.S_mo_485050.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A E g p
    exact orbit_stratum_invariant G A E g p
  · intro G A E₁ E₂
    refine ⟨?_, ?_⟩
    · intro h12 p
      constructor
      · intro hp
        exact conjugate_trans G hp h12
      · intro hp
        exact conjugate_trans G hp (conjugate_symm G h12)
    · intro hne p ⟨hp1, hp2⟩
      exact hne (conjugate_trans G (conjugate_symm G hp1) hp2)
  · intro G A D hfin p
    have hdim : ∀ q, D.orbitDim q = D.dimG := fun q => by
      have hz := D.finite_stab_dim_zero q (hfin q)
      have ho := D.orbit_stabilizer_dim q
      rw [hz, Nat.add_zero] at ho
      exact ho
    refine ⟨hdim p, D.closed_of_minimal_dim p fun q hlt => ?_⟩
    rw [hdim q, hdim p] at hlt
    exact Nat.lt_irrefl D.dimG hlt
  · intro G H K hfin hsub
    exact finite_sub_conj_eq G H K hfin hsub
  · intro G A E hfin p hp S
    have hchar : ∀ (g : G.Carrier) (s : S.Slice),
        OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s) := fun g s => by
      have h1 : OrbitStratum A E (A.act g (S.embed s)) ↔ OrbitStratum A E (S.embed s) :=
        orbit_stratum_invariant G A E g (S.embed s)
      have h2 : OrbitStratum A E (S.embed s) ↔ Conjugate G (Stab A (S.embed s)) (Stab A p) := by
        constructor
        · intro hs
          exact conjugate_trans G hs (conjugate_symm G hp)
        · intro hs
          exact conjugate_trans G hs hp
      have h3 : Conjugate G (Stab A (S.embed s)) (Stab A p) ↔
          ∀ x, Stab A (S.embed s) x ↔ Stab A p x :=
        finite_sub_conj_eq G (Stab A p) (Stab A (S.embed s)) (hfin p) (S.stab_subset s)
      have h4 : (∀ x, Stab A (S.embed s) x ↔ Stab A p x) ↔ FixedLocus S.rep (S.chart s) := by
        constructor
        · intro hiff h hh
          exact (S.chart_stab s h hh).mp ((hiff h).mpr hh)
        · intro hfix x
          constructor
          · exact S.stab_subset s x
          · intro hx
            exact (S.chart_stab s x hx).mpr (hfix x hx)
      exact h1.trans (h2.trans (h3.trans h4))
    exact ⟨⟨FixedLocus S.rep, fixed_locus_is_subspace S.rep, hchar⟩, hchar⟩
