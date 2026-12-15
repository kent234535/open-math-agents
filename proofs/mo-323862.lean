import OMAStatements.S_mo_323862

namespace OMA.P_mo_323862

open OMA.S_mo_323862

/-! ### Helper Abelian Group Lemmas -/

private theorem ab_add_right_neg {M : Type} (G : AbGroup M) (a : M) :
    G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_right_cancel {M : Type} (G : AbGroup M) {a b c : M}
    (h : G.add a c = G.add b c) : a = b := by
  have h1 := congrArg (fun x => G.add x (G.neg c)) h
  rw [G.add_assoc, G.add_assoc, ab_add_right_neg, G.add_zero, G.add_zero] at h1
  exact h1

private theorem ab_sub_eq_zero_imp {M : Type} (G : AbGroup M) {a b : M}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  apply ab_add_right_cancel G (c := G.neg b)
  rw [ab_add_right_neg]
  exact h

private theorem ab_hom_neg {M₁ M₂ : Type} {G₁ : AbGroup M₁} {G₂ : AbGroup M₂}
    (f : AbHom G₁ G₂) (a : M₁) : f.toFun (G₁.neg a) = G₂.neg (f.toFun a) := by
  apply ab_add_right_cancel G₂ (c := f.toFun a)
  rw [← f.map_add, G₁.add_left_neg, f.map_zero, G₂.add_left_neg]

private theorem ab_add_sub_cancel {M : Type} (G : AbGroup M) (a b : M) :
    G.add b (G.add a (G.neg b)) = a := by
  rw [G.add_comm b, G.add_assoc, G.add_left_neg, G.add_zero]

/-! ### Part 1: Snake Lemma Étaleness Criterion for Tate Modules -/

private theorem fConn_inj_thm {K₁ M₁ Q₁ K₂ M₂ Q₂ : Type}
    (D : TateIsogenyData K₁ M₁ Q₁ K₂ M₂ Q₂) (a b : K₁)
    (h : D.fConn.toFun a = D.fConn.toFun b) : a = b := by
  apply D.ses₁.incl_inj
  apply D.fTot_inj
  rw [D.comm_left, D.comm_left, h]

private theorem fConn_surj_iff_thm {K₁ M₁ Q₁ K₂ M₂ Q₂ : Type}
    (D : TateIsogenyData K₁ M₁ Q₁ K₂ M₂ Q₂) :
    (∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
    ((∀ q₁ a₁, D.fEt.toFun q₁ = D.fEt.toFun a₁ → q₁ = a₁) ∧
     (∀ m₂ : M₂, (∃ q₁ : Q₁, D.fEt.toFun q₁ = D.ses₂.proj.toFun m₂) →
       ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂)) := by
  constructor
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro q₁ a₁ hEq
      let d := D.ses₁.GQ.add q₁ (D.ses₁.GQ.neg a₁)
      have hd0 : D.fEt.toFun d = D.ses₂.GQ.zero := by
        change D.fEt.toFun (D.ses₁.GQ.add q₁ (D.ses₁.GQ.neg a₁)) = D.ses₂.GQ.zero
        rw [D.fEt.map_add, ab_hom_neg, hEq, ab_add_right_neg]
      rcases D.ses₁.proj_surj d with ⟨m₁, hm₁⟩
      have hproj2 : D.ses₂.proj.toFun (D.fTot.toFun m₁) = D.ses₂.GQ.zero := by
        rw [D.comm_right, hm₁, hd0]
      rcases D.ses₂.exact_at_M (D.fTot.toFun m₁) hproj2 with ⟨k₂, hk₂⟩
      rcases hsurj k₂ with ⟨k₁, hk₁⟩
      have hinc : D.ses₁.incl.toFun k₁ = m₁ := by
        apply D.fTot_inj
        rw [D.comm_left, hk₁, hk₂]
      have hd_zero : d = D.ses₁.GQ.zero := by
        rw [← hm₁, ← hinc, D.ses₁.proj_incl]
      exact ab_sub_eq_zero_imp D.ses₁.GQ hd_zero
    · intro m₂ ⟨q₁, hq₁⟩
      rcases D.ses₁.proj_surj q₁ with ⟨m₁, hm₁⟩
      let m₂' := D.ses₂.GM.add m₂ (D.ses₂.GM.neg (D.fTot.toFun m₁))
      have hproj' : D.ses₂.proj.toFun m₂' = D.ses₂.GQ.zero := by
        change D.ses₂.proj.toFun (D.ses₂.GM.add m₂ (D.ses₂.GM.neg (D.fTot.toFun m₁))) = D.ses₂.GQ.zero
        rw [D.ses₂.proj.map_add, ab_hom_neg, D.comm_right, hm₁, hq₁, ab_add_right_neg]
      rcases D.ses₂.exact_at_M m₂' hproj' with ⟨k₂, hk₂⟩
      rcases hsurj k₂ with ⟨k₁, hk₁⟩
      refine ⟨D.ses₁.GM.add m₁ (D.ses₁.incl.toFun k₁), ?_⟩
      rw [D.fTot.map_add, D.comm_left, hk₁, hk₂]
      exact ab_add_sub_cancel D.ses₂.GM m₂ (D.fTot.toFun m₁)
  · rintro ⟨hEt_inj, hCoker⟩ k₂
    let m₂ := D.ses₂.incl.toFun k₂
    have hex : ∃ q₁ : Q₁, D.fEt.toFun q₁ = D.ses₂.proj.toFun m₂ :=
      ⟨D.ses₁.GQ.zero, by rw [D.fEt.map_zero, D.ses₂.proj_incl]⟩
    rcases hCoker m₂ hex with ⟨m₁, hm₁⟩
    have hproj1 : D.ses₁.proj.toFun m₁ = D.ses₁.GQ.zero := by
      apply hEt_inj
      rw [← D.comm_right, hm₁, D.ses₂.proj_incl, D.fEt.map_zero]
    rcases D.ses₁.exact_at_M m₁ hproj1 with ⟨k₁, hk₁⟩
    refine ⟨k₁, ?_⟩
    apply D.ses₂.incl_inj
    rw [← D.comm_left, hk₁, hm₁]

private theorem supersingular_obstruction_thm {K₁ M₁ Q₁ K₂ M₂ Q₂ : Type}
    (D : TateIsogenyData K₁ M₁ Q₁ K₂ M₂ Q₂)
    (hQ1 : ∀ q₁ : Q₁, q₁ = D.ses₁.GQ.zero)
    (hQ2 : ∀ q₂ : Q₂, q₂ = D.ses₂.GQ.zero) :
    (∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
    (∀ m₂ : M₂, ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂) := by
  constructor
  · intro hsurj m₂
    have hproj : D.ses₂.proj.toFun m₂ = D.ses₂.GQ.zero := hQ2 (D.ses₂.proj.toFun m₂)
    rcases D.ses₂.exact_at_M m₂ hproj with ⟨k₂, hk₂⟩
    rcases hsurj k₂ with ⟨k₁, hk₁⟩
    exact ⟨D.ses₁.incl.toFun k₁, by rw [D.comm_left, hk₁, hk₂]⟩
  · intro hTotSurj k₂
    rcases hTotSurj (D.ses₂.incl.toFun k₂) with ⟨m₁, hm₁⟩
    have hproj1 : D.ses₁.proj.toFun m₁ = D.ses₁.GQ.zero := hQ1 (D.ses₁.proj.toFun m₁)
    rcases D.ses₁.exact_at_M m₁ hproj1 with ⟨k₁, hk₁⟩
    exact ⟨k₁, D.ses₂.incl_inj _ _ (by rw [← D.comm_left, hk₁, hm₁])⟩

/-! ### Part 2: CM Elliptic Curves ($g = 1$) — Split vs. Supersingular -/

private theorem intDiv_zero (q : Int) : IntDiv q 0 :=
  ⟨0, (Int.mul_zero q).symm⟩

private theorem intDiv_add {q a b : Int} (ha : IntDiv q a) (hb : IntDiv q b) :
    IntDiv q (a + b) := by
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  exact ⟨k + l, (Int.mul_add q k l).symm⟩

private theorem intDiv_sub {q a b : Int} (ha : IntDiv q a) (hb : IntDiv q b) :
    IntDiv q (a - b) := by
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨l, rfl⟩
  exact ⟨k - l, (Int.mul_sub q k l).symm⟩

private theorem intDiv_neg {q a : Int} (ha : IntDiv q a) : IntDiv q (-a) := by
  rcases ha with ⟨k, rfl⟩
  exact ⟨-k, (Int.mul_neg q k).symm⟩

private theorem not_intDiv_one {q : Int} (hq : 1 < q) : ¬ IntDiv q 1 := by
  rintro ⟨k, hk⟩
  cases k with
  | ofNat n =>
      cases n with
      | zero =>
          change 1 = q * 0 at hk
          rw [Int.mul_zero] at hk
          omega
      | succ m =>
          change 1 = q * ((m : Int) + 1) at hk
          have hm : (1 : Int) ≤ (m : Int) + 1 := by omega
          have hge : q * 1 ≤ q * ((m : Int) + 1) :=
            Int.mul_le_mul_of_nonneg_left hm (by omega)
          rw [Int.mul_one] at hge
          omega
  | negSucc n =>
      have hneg : q * Int.negSucc n ≤ 0 := by
        have h1 : Int.negSucc n ≤ 0 := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ q)
        rw [Int.mul_zero] at h2
        exact h2
      omega

private theorem cm_elliptic_thm (q : Int) (hq : 1 < q) :
    (∀ v, cmL1Split q v → cmL2Split q v) ∧
    (∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2)) ∧
    (∀ a : Int, cmL2Split q (a, 0) ↔ cmL1Split q (a, 0)) ∧
    (∀ b : Int, ∃ a : Int, cmL2Split q (a, b)) ∧
    (∀ a b : Int, cmL1Split q (a, b) → IntDiv q b) ∧
    (∀ v, cmL1Split q v → cmL2SS q v) ∧
    (cmL2SS q (1, 0) ∧ ¬ cmL1Split q (1, 0)) := by
  have hsub : ∀ v, cmL1Split q v → cmL2Split q v := fun v hv =>
    ⟨0, v, hv, Prod.ext (Int.zero_add v.1).symm (Int.zero_add v.2).symm⟩
  have hchar : ∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2) := by
    intro v
    constructor
    · rintro ⟨c, w, ⟨hw1, hw2⟩, hv⟩
      have hdiff : v.1 - v.2 = w.1 - w.2 := by
        have h1 : v.1 = c + w.1 := congrArg Prod.fst hv
        have h2 : v.2 = c + w.2 := congrArg Prod.snd hv
        omega
      rw [hdiff]
      exact intDiv_sub hw1 hw2
    · intro hd
      refine ⟨v.2, (v.1 - v.2, 0), ⟨hd, intDiv_zero q⟩, ?_⟩
      apply Prod.ext
      · omega
      · omega
  refine ⟨hsub, hchar, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hchar (a, 0)]
    change IntDiv q (a - 0) ↔ IntDiv q a ∧ IntDiv q 0
    rw [Int.sub_zero]
    exact ⟨fun h => ⟨h, intDiv_zero q⟩, fun h => h.1⟩
  · intro b
    refine ⟨b, (hchar (b, b)).mpr ?_⟩
    change IntDiv q (b - b)
    rw [Int.sub_self]
    exact intDiv_zero q
  · intro _ _ h
    exact h.2
  · intro _ hv
    exact hv.2
  · refine ⟨intDiv_zero q, ?_⟩
    rintro ⟨h1, _⟩
    exact not_intDiv_one hq h1

/-! ### Part 3: Higher-Dimensional CM Abelian Varieties (Arbitrary Dimension $g \ge 1$) -/

private theorem cm_higher_dim_thm (g : Nat) (q : Int) (hg : 0 < g) (hq : 1 < q) :
    (∀ v, cmL1Dim g q v → cmL2Dim g q v) ∧
    (cmL2Dim g q (diagOnes g) ∧ ¬ cmL1Dim g q (diagOnes g)) ∧
    (∀ u : Fin g → Int,
      cmL2Dim g q (u, fun _ => 0) ↔ cmL1Dim g q (u, fun _ => 0)) := by
  have hsub : ∀ v, cmL1Dim g q v → cmL2Dim g q v := fun v hv =>
    ⟨0, v, hv, fun i => (Int.zero_add (v.1 i)).symm, fun i => (Int.zero_add (v.2 i)).symm⟩
  refine ⟨hsub, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨1, (fun _ => 0, fun _ => 0), ⟨fun _ => intDiv_zero q, fun _ => intDiv_zero q⟩,
        fun _ => (Int.add_zero 1).symm, fun _ => (Int.add_zero 1).symm⟩
    · rintro ⟨h1, _⟩
      exact not_intDiv_one hq (h1 ⟨0, hg⟩)
  · intro u
    constructor
    · rintro ⟨c, w, ⟨hw1, hw2⟩, hu, hz⟩
      have hc_eq : c = -(w.2 ⟨0, hg⟩) := by
        have h0 := hz ⟨0, hg⟩
        dsimp only at h0
        omega
      have hdivc : IntDiv q c := by
        rw [hc_eq]
        exact intDiv_neg (hw2 ⟨0, hg⟩)
      refine ⟨fun i => ?_, fun _ => intDiv_zero q⟩
      rw [hu i]
      exact intDiv_add hdivc (hw1 i)
    · intro h1
      exact hsub (u, fun _ => 0) h1

end OMA.P_mo_323862

open OMA.S_mo_323862 OMA.P_mo_323862 in
theorem OMA.solution : type_of% @OMA.S_mo_323862.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K₁ M₁ Q₁ K₂ M₂ Q₂ D
    exact ⟨fConn_inj_thm D, fConn_surj_iff_thm D, supersingular_obstruction_thm D⟩
  · intro q hq
    exact cm_elliptic_thm q hq
  · intro g q hg hq
    exact cm_higher_dim_thm g q hg hq
