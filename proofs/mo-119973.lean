import OMAStatements.S_mo_119973

open OMA.S_mo_119973

private theorem ec_isDelta {V : VocSystem} (L : AbstractLogic V) {τ : V.Voc}
    (K : V.Str τ → Bool) (hec : IsEC L (fun M => K M = true)) : IsDelta L K := by
  rcases hec with ⟨φ, hspec⟩
  refine ⟨⟨τ, V.subId τ, φ, fun M => ?_⟩, ⟨τ, V.subId τ, L.neg φ, fun M => ?_⟩⟩
  · constructor
    · intro hk
      exact ⟨M, V.reduct_id M, (hspec M).mp hk⟩
    · rintro ⟨M', hred, hsat⟩
      rw [V.reduct_id] at hred
      subst hred
      exact (hspec M').mpr hsat
  · constructor
    · intro hk
      refine ⟨M, V.reduct_id M, (L.sat_neg M φ).mpr ?_⟩
      intro hsat
      have ht : K M = true := (hspec M).mpr hsat
      exact Bool.noConfusion (hk.symm.trans ht)
    · rintro ⟨M', hred, hsat⟩
      rw [V.reduct_id] at hred
      subst hred
      have hnsat : ¬ L.Sat M' φ := (L.sat_neg M' φ).mp hsat
      cases hk : K M' with
      | false => rfl
      | true => exact False.elim (hnsat ((hspec M').mp hk))

private theorem deltaClosure_props {V : VocSystem} (L : AbstractLogic V) (hreg : DeltaRegular L) :
    ExtendsBool L (deltaClosure L hreg) ∧
    ∀ (τ : V.Voc) (K : V.Str τ → Bool),
      IsDelta L K → IsEC (deltaClosure L hreg) (fun M => K M = true) := by
  refine ⟨?_, ?_⟩
  · intro τ K hec
    exact ⟨⟨K, ec_isDelta L K hec⟩, fun _ => Iff.rfl⟩
  · intro τ K hd
    exact ⟨⟨K, hd⟩, fun _ => Iff.rfl⟩

private theorem craig_implies_delta {V : VocSystem} (L : AbstractLogic V)
    (hcraig : HasCraigInterp L) : HasDeltaInterp L := by
  intro τ K hd
  have hdisj : ∀ M : V.Str τ, ¬ (K M = true ∧ K M = false) := by
    intro M h
    exact Bool.noConfusion (h.1.symm.trans h.2)
  rcases hcraig τ (fun M => K M = true) (fun M => K M = false) hd.1 hd.2 hdisj with
    ⟨φ, h1, h2⟩
  refine ⟨φ, fun M => ?_⟩
  dsimp only
  cases hk : K M with
  | false =>
    constructor
    · intro hf; exact Bool.noConfusion hf
    · intro hsat; exact False.elim (h2 M hk hsat)
  | true =>
    constructor
    · intro _; exact h1 M hk
    · intro _; rfl

private theorem lindstrom_implies_delta {V : VocSystem} (P : AbstractLogic V → Prop)
    (L : AbstractLogic V) (hreg : DeltaRegular L)
    (hmax : IsLindstromMaximal P L) (hpres : P L → P (deltaClosure L hreg)) :
    HasDeltaInterp L := by
  have hdp := deltaClosure_props L hreg
  have hback : ExtendsBool (deltaClosure L hreg) L :=
    hmax.2 (deltaClosure L hreg) hdp.1 (hpres hmax.1)
  intro τ K hd
  exact hback τ K (hdp.2 τ K hd)

private theorem completeFin3_craig : HasCraigInterp CompleteFin3Logic := by
  intro τ K₁ K₂ hpc₁ _ hdisj
  rcases hpc₁ with ⟨σ, h, φ, hspec⟩
  cases τ
  · cases σ
    · refine ⟨φ, ?_, ?_⟩
      · intro M hM
        rcases (hspec M).mp hM with ⟨M', hred, hsat⟩
        dsimp [Fin3Voc] at hred
        subst hred
        exact hsat
      · intro M hM2 hsat
        exact hdisj M ⟨(hspec M).mpr ⟨M, rfl, hsat⟩, hM2⟩
    · let ψ : Fin3 → Bool := fun x => Bool.or (φ (x, false)) (φ (x, true))
      refine ⟨ψ, ?_, ?_⟩
      · intro M hM
        rcases (hspec M).mp hM with ⟨⟨x, y⟩, hred, hsat⟩
        dsimp [Fin3Voc] at hred
        subst hred
        dsimp [CompleteFin3Logic, ψ]
        cases y with
        | false =>
          dsimp [CompleteFin3Logic] at hsat
          rw [hsat]
          rfl
        | true =>
          dsimp [CompleteFin3Logic] at hsat
          rw [hsat]
          cases φ (x, false) <;> rfl
      · intro M hM2 hsat
        dsimp [CompleteFin3Logic, ψ] at hsat
        cases hf : φ (M, false) with
        | true =>
          exact hdisj M ⟨(hspec M).mpr ⟨(M, false), rfl, hf⟩, hM2⟩
        | false =>
          rw [hf] at hsat
          exact hdisj M ⟨(hspec M).mpr ⟨(M, true), rfl, hsat⟩, hM2⟩
  · cases σ
    · rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1
    · refine ⟨φ, ?_, ?_⟩
      · intro M hM
        rcases (hspec M).mp hM with ⟨M', hred, hsat⟩
        dsimp [Fin3Voc] at hred
        subst hred
        exact hsat
      · intro M hM2 hsat
        exact hdisj M ⟨(hspec M).mpr ⟨M, rfl, hsat⟩, hM2⟩

private theorem gap_pc_c_implies_all (K : Fin3 → Prop)
    (hpc : IsPC GapLogic (τ := false) K) (hc : K Fin3.c) : ∀ x : Fin3, K x := by
  rcases hpc with ⟨σ, h, φ, hspec⟩
  cases σ
  · rcases (hspec Fin3.c).mp hc with ⟨_, _, hsat⟩
    intro x
    exact (hspec x).mpr ⟨x, rfl, hsat⟩
  · rcases φ with ⟨m1, m2, m3⟩
    rcases (hspec Fin3.c).mp hc with ⟨⟨x, y⟩, hred, hsat⟩
    dsimp [Fin3Voc] at hred
    subst hred
    have hm3 : m3 = true := by
      cases y <;> exact hsat
    intro z
    refine (hspec z).mpr ⟨(z, false), rfl, ?_⟩
    cases z <;> exact hm3

private theorem gap_hasDelta : HasDeltaInterp GapLogic := by
  intro τ K hd
  cases τ
  · cases hc : K Fin3.c with
    | true =>
      have hall : ∀ x : Fin3, K x = true :=
        gap_pc_c_implies_all (fun M => K M = true) hd.1 hc
      refine ⟨true, fun M => ?_⟩
      constructor
      · intro _; rfl
      · intro _; exact hall M
    | false =>
      have hall : ∀ x : Fin3, K x = false :=
        gap_pc_c_implies_all (fun M => K M = false) hd.2 hc
      refine ⟨false, fun M => ?_⟩
      constructor
      · intro hk; exact Bool.noConfusion ((hall M).symm.trans hk)
      · intro hf; exact Bool.noConfusion hf
  · rcases hd.1 with ⟨σ, h, φ, hspec⟩
    cases σ
    · rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1
    · refine ⟨φ, fun M => ?_⟩
      constructor
      · intro hk
        rcases (hspec M).mp hk with ⟨M', hred, hsat⟩
        dsimp [Fin3Voc] at hred
        subst hred
        exact hsat
      · intro hsat
        exact (hspec M).mpr ⟨M, rfl, hsat⟩

private theorem gap_not_craig : ¬ HasCraigInterp GapLogic := by
  intro hcraig
  have hpcA : IsPC GapLogic (τ := false) (fun x : Fin3 => x = Fin3.a) := by
    refine ⟨true, ⟨Or.inl rfl⟩, (true, false, false), fun x => ?_⟩
    constructor
    · intro hx
      subst hx
      exact ⟨(Fin3.a, true), rfl, rfl⟩
    · rintro ⟨⟨z, y⟩, hred, hsat⟩
      dsimp [Fin3Voc] at hred
      subst hred
      cases z <;> cases y
      · exact Bool.noConfusion hsat
      · rfl
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
  have hpcB : IsPC GapLogic (τ := false) (fun x : Fin3 => x = Fin3.b) := by
    refine ⟨true, ⟨Or.inl rfl⟩, (false, true, false), fun x => ?_⟩
    constructor
    · intro hx
      subst hx
      exact ⟨(Fin3.b, true), rfl, rfl⟩
    · rintro ⟨⟨z, y⟩, hred, hsat⟩
      dsimp [Fin3Voc] at hred
      subst hred
      cases z <;> cases y
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
      · rfl
      · exact Bool.noConfusion hsat
      · exact Bool.noConfusion hsat
  have hdisj : ∀ x : Fin3, ¬ (x = Fin3.a ∧ x = Fin3.b) := by
    intro x h
    exact Fin3.noConfusion (h.1.symm.trans h.2)
  rcases hcraig false (fun x => x = Fin3.a) (fun x => x = Fin3.b) hpcA hpcB hdisj with
    ⟨φ, h1, h2⟩
  exact h2 Fin3.b rfl (h1 Fin3.a rfl)

theorem OMA.solution : type_of% @OMA.S_mo_119973.main :=
  ⟨fun _ L _ K hec => ec_isDelta L K hec,
   fun _ L hreg => deltaClosure_props L hreg,
   fun _ L hcraig => craig_implies_delta L hcraig,
   fun _ P L hreg hmax hpres => lindstrom_implies_delta P L hreg hmax hpres,
   ⟨completeFin3_craig, craig_implies_delta CompleteFin3Logic completeFin3_craig⟩,
   ⟨gap_hasDelta, gap_not_craig⟩⟩
