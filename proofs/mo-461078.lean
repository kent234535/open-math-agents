import OMAStatements.S_mo_461078

namespace OMA.P_mo_461078

open OMA.S_mo_461078

/-! ## Section 1: Renaming Lemmas and Truth Extraction -/

private def liftRen {m n : Nat} (r : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ n⟩
  | ⟨k + 1, hk⟩ =>
      ⟨(r ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
        Nat.succ_lt_succ (r ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩

private theorem envCons_liftRen {α : Type 0} {m n : Nat} (x : α)
    (ρ : Fin n → α) (r : Fin m → Fin n) :
    (fun i => envCons x ρ (liftRen r i)) = envCons x (fun i => ρ (r i)) := by
  funext i
  cases i with
  | mk v _ =>
    cases v with
    | zero => rfl
    | succ _ => rfl

private theorem proj_envCons {P : PCA} (M : RealizModel P) {n : Nat}
    (a : M.Vtr) (ρ : Fin n → M.Vtr) :
    (fun i => M.proj (envCons a ρ i)) = envCons (M.proj a) (fun i => M.proj (ρ i)) := by
  funext i
  cases i with
  | mk v _ =>
    cases v with
    | zero => rfl
    | succ _ => rfl

private theorem proj_envNil {P : PCA} (M : RealizModel P) :
    (fun i : Fin 0 => M.proj (envNil i)) = envNil := by
  funext i
  exact nomatch i

private theorem evalTrue_ren {P : PCA} (M : RealizModel P) :
    ∀ {m n : Nat} (φ : Formula m) (r : Fin m → Fin n) (ρ : Fin n → M.V),
      evalTrue M ρ (φ.ren r) ↔ evalTrue M (fun i => ρ (r i)) φ
  | _, _, .atom _ _, _, _ => Iff.rfl
  | _, _, .bot, _, _ => Iff.rfl
  | _, _, .and φ ψ, r, ρ =>
      and_congr (evalTrue_ren M φ r ρ) (evalTrue_ren M ψ r ρ)
  | _, _, .or φ ψ, r, ρ =>
      or_congr (evalTrue_ren M φ r ρ) (evalTrue_ren M ψ r ρ)
  | _, _, .imp φ ψ, r, ρ =>
      imp_congr (evalTrue_ren M φ r ρ) (evalTrue_ren M ψ r ρ)
  | _, _, .all φ, r, ρ => by
      change (∀ v : M.V, evalTrue M (envCons v ρ) (φ.ren (liftRen r))) ↔
        (∀ v : M.V, evalTrue M (envCons v (fun i => ρ (r i))) φ)
      constructor
      · intro h v
        have hv := (evalTrue_ren M φ (liftRen r) (envCons v ρ)).mp (h v)
        rw [envCons_liftRen] at hv
        exact hv
      · intro h v
        have hv := h v
        rw [← envCons_liftRen] at hv
        exact (evalTrue_ren M φ (liftRen r) (envCons v ρ)).mpr hv
  | _, _, .ex φ, r, ρ => by
      change (∃ v : M.V, evalTrue M (envCons v ρ) (φ.ren (liftRen r))) ↔
        (∃ v : M.V, evalTrue M (envCons v (fun i => ρ (r i))) φ)
      constructor
      · rintro ⟨v, hv⟩
        have hv' := (evalTrue_ren M φ (liftRen r) (envCons v ρ)).mp hv
        rw [envCons_liftRen] at hv'
        exact ⟨v, hv'⟩
      · rintro ⟨v, hv⟩
        rw [← envCons_liftRen] at hv
        exact ⟨v, (evalTrue_ren M φ (liftRen r) (envCons v ρ)).mpr hv⟩

private theorem realizes_ren {P : PCA} (M : RealizModel P) :
    ∀ {m n : Nat} (φ : Formula m) (r : Fin m → Fin n) (e : P.A) (ρ : Fin n → M.Vtr),
      Realizes M e ρ (φ.ren r) ↔ Realizes M e (fun i => ρ (r i)) φ
  | _, _, .atom _ _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _ => Iff.rfl
  | _, _, .and φ ψ, r, e, ρ =>
      and_congr (realizes_ren M φ r (P.fst e) ρ) (realizes_ren M ψ r (P.snd e) ρ)
  | _, _, .or φ ψ, r, e, ρ =>
      or_congr (and_congr Iff.rfl (realizes_ren M φ r (P.snd e) ρ))
               (and_congr Iff.rfl (realizes_ren M ψ r (P.snd e) ρ))
  | _, _, .imp φ ψ, r, e, ρ => by
      constructor
      · intro h f hf
        rcases h f ((realizes_ren M φ r f ρ).mpr hf) with ⟨ef, happ, hψ⟩
        exact ⟨ef, happ, (realizes_ren M ψ r ef ρ).mp hψ⟩
      · intro h f hf
        rcases h f ((realizes_ren M φ r f ρ).mp hf) with ⟨ef, happ, hψ⟩
        exact ⟨ef, happ, (realizes_ren M ψ r ef ρ).mpr hψ⟩
  | _, _, .all φ, r, e, ρ => by
      change (∀ a : M.Vtr, Realizes M e (envCons a ρ) (φ.ren (liftRen r))) ↔
        (∀ a : M.Vtr, Realizes M e (envCons a (fun i => ρ (r i))) φ)
      constructor
      · intro h a
        have ha := (realizes_ren M φ (liftRen r) e (envCons a ρ)).mp (h a)
        rw [envCons_liftRen] at ha
        exact ha
      · intro h a
        have ha := h a
        rw [← envCons_liftRen] at ha
        exact (realizes_ren M φ (liftRen r) e (envCons a ρ)).mpr ha
  | _, _, .ex φ, r, e, ρ => by
      change (∃ a : M.Vtr, Realizes M e (envCons a ρ) (φ.ren (liftRen r))) ↔
        (∃ a : M.Vtr, Realizes M e (envCons a (fun i => ρ (r i))) φ)
      constructor
      · rintro ⟨a, ha⟩
        have ha' := (realizes_ren M φ (liftRen r) e (envCons a ρ)).mp ha
        rw [envCons_liftRen] at ha'
        exact ⟨a, ha'⟩
      · rintro ⟨a, ha⟩
        rw [← envCons_liftRen] at ha
        exact ⟨a, (realizes_ren M φ (liftRen r) e (envCons a ρ)).mpr ha⟩

private theorem realizesRT_ren {P : PCA} (M : RealizModel P) :
    ∀ {m n : Nat} (φ : Formula m) (r : Fin m → Fin n) (e : P.A) (ρ : Fin n → M.Vtr),
      RealizesRT M e ρ (φ.ren r) ↔ RealizesRT M e (fun i => ρ (r i)) φ
  | _, _, .atom _ _, _, _, _ => Iff.rfl
  | _, _, .bot, _, _, _ => Iff.rfl
  | _, _, .and φ ψ, r, e, ρ =>
      and_congr (realizesRT_ren M φ r (P.fst e) ρ) (realizesRT_ren M ψ r (P.snd e) ρ)
  | _, _, .or φ ψ, r, e, ρ =>
      or_congr (and_congr Iff.rfl (realizesRT_ren M φ r (P.snd e) ρ))
               (and_congr Iff.rfl (realizesRT_ren M ψ r (P.snd e) ρ))
  | _, _, .imp φ ψ, r, e, ρ => by
      constructor
      · rintro ⟨htr, hreal⟩
        refine ⟨fun hφ => ?_, fun f hf => ?_⟩
        · have hφ' := (evalTrue_ren M φ r (fun i => M.proj (ρ i))).mpr hφ
          exact (evalTrue_ren M ψ r (fun i => M.proj (ρ i))).mp (htr hφ')
        · rcases hreal f ((realizesRT_ren M φ r f ρ).mpr hf) with ⟨ef, happ, hψ⟩
          exact ⟨ef, happ, (realizesRT_ren M ψ r ef ρ).mp hψ⟩
      · rintro ⟨htr, hreal⟩
        refine ⟨fun hφ => ?_, fun f hf => ?_⟩
        · have hφ' := (evalTrue_ren M φ r (fun i => M.proj (ρ i))).mp hφ
          exact (evalTrue_ren M ψ r (fun i => M.proj (ρ i))).mpr (htr hφ')
        · rcases hreal f ((realizesRT_ren M φ r f ρ).mp hf) with ⟨ef, happ, hψ⟩
          exact ⟨ef, happ, (realizesRT_ren M ψ r ef ρ).mpr hψ⟩
  | _, _, .all φ, r, e, ρ => by
      change ((∀ v : M.V, evalTrue M (envCons v (fun i => M.proj (ρ i))) (φ.ren (liftRen r))) ∧
              (∀ a : M.Vtr, RealizesRT M e (envCons a ρ) (φ.ren (liftRen r)))) ↔
             ((∀ v : M.V, evalTrue M (envCons v (fun i => M.proj (ρ (r i)))) φ) ∧
              (∀ a : M.Vtr, RealizesRT M e (envCons a (fun i => ρ (r i))) φ))
      constructor
      · rintro ⟨htr, hreal⟩
        refine ⟨fun v => ?_, fun a => ?_⟩
        · have hv := (evalTrue_ren M φ (liftRen r) (envCons v (fun i => M.proj (ρ i)))).mp (htr v)
          rw [envCons_liftRen] at hv
          exact hv
        · have ha := (realizesRT_ren M φ (liftRen r) e (envCons a ρ)).mp (hreal a)
          rw [envCons_liftRen] at ha
          exact ha
      · rintro ⟨htr, hreal⟩
        refine ⟨fun v => ?_, fun a => ?_⟩
        · have hv := htr v
          rw [← envCons_liftRen (ρ := fun i => M.proj (ρ i))] at hv
          exact (evalTrue_ren M φ (liftRen r) (envCons v (fun i => M.proj (ρ i)))).mpr hv
        · have ha := hreal a
          rw [← envCons_liftRen] at ha
          exact (realizesRT_ren M φ (liftRen r) e (envCons a ρ)).mpr ha
  | _, _, .ex φ, r, e, ρ => by
      change (∃ a : M.Vtr, RealizesRT M e (envCons a ρ) (φ.ren (liftRen r))) ↔
        (∃ a : M.Vtr, RealizesRT M e (envCons a (fun i => ρ (r i))) φ)
      constructor
      · rintro ⟨a, ha⟩
        have ha' := (realizesRT_ren M φ (liftRen r) e (envCons a ρ)).mp ha
        rw [envCons_liftRen] at ha'
        exact ⟨a, ha'⟩
      · rintro ⟨a, ha⟩
        rw [← envCons_liftRen] at ha
        exact ⟨a, (realizesRT_ren M φ (liftRen r) e (envCons a ρ)).mpr ha⟩

private theorem evalTrue_weaken {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula n) (v : M.V) (ρ : Fin n → M.V) :
    evalTrue M (envCons v ρ) φ.weaken ↔ evalTrue M ρ φ :=
  evalTrue_ren M φ (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (envCons v ρ)

private theorem realizes_weaken {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula n) (e : P.A) (a : M.Vtr) (ρ : Fin n → M.Vtr) :
    Realizes M e (envCons a ρ) φ.weaken ↔ Realizes M e ρ φ :=
  realizes_ren M φ (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) e (envCons a ρ)

private theorem realizesRT_weaken {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula n) (e : P.A) (a : M.Vtr) (ρ : Fin n → M.Vtr) :
    RealizesRT M e (envCons a ρ) φ.weaken ↔ RealizesRT M e ρ φ :=
  realizesRT_ren M φ (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) e (envCons a ρ)

private theorem envCons_subst0 {α : Type 0} {n : Nat} (t : Fin n) (ρ : Fin n → α) :
    (fun i : Fin (n + 1) => ρ (match i with
      | ⟨0, _⟩ => t
      | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩)) = envCons (ρ t) ρ := by
  funext i
  cases i with
  | mk v _ =>
    cases v with
    | zero => rfl
    | succ _ => rfl

private theorem evalTrue_subst0 {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula (n + 1)) (t : Fin n) (ρ : Fin n → M.V) :
    evalTrue M ρ (φ.subst0 t) ↔ evalTrue M (envCons (ρ t) ρ) φ := by
  have h := evalTrue_ren M φ (fun i => match i with
    | ⟨0, _⟩ => t
    | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩) ρ
  rw [envCons_subst0] at h
  exact h

private theorem realizes_subst0 {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula (n + 1)) (t : Fin n) (e : P.A) (ρ : Fin n → M.Vtr) :
    Realizes M e ρ (φ.subst0 t) ↔ Realizes M e (envCons (ρ t) ρ) φ := by
  have h := realizes_ren M φ (fun i => match i with
    | ⟨0, _⟩ => t
    | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩) e ρ
  rw [envCons_subst0] at h
  exact h

private theorem realizesRT_subst0 {P : PCA} (M : RealizModel P) {n : Nat}
    (φ : Formula (n + 1)) (t : Fin n) (e : P.A) (ρ : Fin n → M.Vtr) :
    RealizesRT M e ρ (φ.subst0 t) ↔ RealizesRT M e (envCons (ρ t) ρ) φ := by
  have h := realizesRT_ren M φ (fun i => match i with
    | ⟨0, _⟩ => t
    | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩) e ρ
  rw [envCons_subst0] at h
  exact h

private theorem realizesRT_sound {P : PCA} (M : RealizModel P) :
    ∀ {n : Nat} (e : P.A) (ρ : Fin n → M.Vtr) (φ : Formula n),
      RealizesRT M e ρ φ → evalTrue M (fun i => M.proj (ρ i)) φ
  | _, e, ρ, .atom p x, h => M.atomRealRT_sound p e (ρ x) h
  | _, _, _, .bot, h => False.elim h
  | _, e, ρ, .and φ ψ, h =>
      ⟨realizesRT_sound M (P.fst e) ρ φ h.1, realizesRT_sound M (P.snd e) ρ ψ h.2⟩
  | _, e, ρ, .or φ ψ, h => by
      rcases h with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact Or.inl (realizesRT_sound M (P.snd e) ρ φ h1)
      · exact Or.inr (realizesRT_sound M (P.snd e) ρ ψ h2)
  | _, _, _, .imp _ _, h => h.1
  | _, _, _, .all _, h => h.1
  | _, e, ρ, .ex φ, h => by
      rcases h with ⟨a, ha⟩
      have h1 := realizesRT_sound M e (envCons a ρ) φ ha
      rw [proj_envCons] at h1
      exact ⟨M.proj a, h1⟩

/-! ## Section 2: IQC Soundness for `evalTrue`, `⊩`, and `⊩_rt` -/

private theorem pca_id (P : PCA) : ∃ idA : P.A, ∀ x : P.A, P.App idA x x := by
  rcases P.s_spec P.k P.k with ⟨sk, _, skk, _, hskk⟩
  refine ⟨skk, fun x => ?_⟩
  rcases P.k_spec x with ⟨kx, hkx, hkxb⟩
  exact hskk x kx kx x hkx hkx (hkxb kx)

private theorem iqc_sound_true {P : PCA} (M : RealizModel P) {n : Nat} {φ : Formula n}
    (h : IQCProof φ) : ∀ ρ : Fin n → M.V, evalTrue M ρ φ := by
  induction h with
  | axK _ _ => intro _ h1 _; exact h1
  | axS _ _ _ => intro _ h1 h2 h3; exact h1 h3 (h2 h3)
  | axAndI _ _ => intro _ h1 h2; exact ⟨h1, h2⟩
  | axAndEL _ _ => intro _ h1; exact h1.1
  | axAndER _ _ => intro _ h1; exact h1.2
  | axOrIL _ _ => intro _ h1; exact Or.inl h1
  | axOrIR _ _ => intro _ h1; exact Or.inr h1
  | axOrE _ _ _ =>
      intro _ h1 h2 h3
      rcases h3 with ha | hb
      · exact h1 ha
      · exact h2 hb
  | axBotE _ => intro _ h1; exact False.elim h1
  | axAllE φ t =>
      intro ρ hall
      exact (evalTrue_subst0 M φ t ρ).mpr (hall (ρ t))
  | axExI φ t =>
      intro ρ hsub
      exact ⟨ρ t, (evalTrue_subst0 M φ t ρ).mp hsub⟩
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | allI _ ih =>
      intro ρ hφ v
      exact ih (envCons v ρ) ((evalTrue_weaken M _ v ρ).mpr hφ)
  | exE _ ih =>
      intro ρ hex
      rcases hex with ⟨v, hv⟩
      exact (evalTrue_weaken M _ v ρ).mp (ih (envCons v ρ) hv)

private theorem iqc_sound_realizes {P : PCA} (M : RealizModel P) {n : Nat} {φ : Formula n}
    (h : IQCProof φ) : ∃ e : P.A, ∀ ρ : Fin n → M.Vtr, Realizes M e ρ φ := by
  induction h with
  | axK _ _ =>
      refine ⟨P.k, fun _ f hf => ?_⟩
      rcases P.k_spec f with ⟨kf, hkf, hkfb⟩
      exact ⟨kf, hkf, fun g _ => ⟨f, hkfb g, hf⟩⟩
  | axS _ _ _ =>
      refine ⟨P.s, fun _ f hf => ?_⟩
      rcases P.s_spec f P.k with ⟨sf, hsf, _⟩
      refine ⟨sf, hsf, fun g hg => ?_⟩
      rcases P.s_spec f g with ⟨sf', hsf', sfg, hsfg, hspec⟩
      have hEq : sf = sf' := P.app_func hsf hsf'
      subst hEq
      refine ⟨sfg, hsfg, fun c hc => ?_⟩
      rcases hf c hc with ⟨fc, hfc, hfc_real⟩
      rcases hg c hc with ⟨gc, hgc, hgc_real⟩
      rcases hfc_real gc hgc_real with ⟨r, hr, hr_real⟩
      exact ⟨r, hspec c fc gc r hfc hgc hr, hr_real⟩
  | axAndI _ _ =>
      refine ⟨P.pPair, fun _ f hf => ?_⟩
      rcases P.pPair_spec f with ⟨pf, hpf, hpfb⟩
      refine ⟨pf, hpf, fun g hg => ⟨P.pair f g, hpfb g, ?_, ?_⟩⟩
      · rw [P.fst_pair]; exact hf
      · rw [P.snd_pair]; exact hg
  | axAndEL _ _ =>
      exact ⟨P.pFst, fun _ f hf => ⟨P.fst f, P.pFst_spec f, hf.1⟩⟩
  | axAndER _ _ =>
      exact ⟨P.pSnd, fun _ f hf => ⟨P.snd f, P.pSnd_spec f, hf.2⟩⟩
  | axOrIL _ _ =>
      refine ⟨P.pInl, fun _ f hf => ⟨P.pair P.tag0 f, P.pInl_spec f, Or.inl ⟨?_, ?_⟩⟩⟩
      · exact P.fst_pair P.tag0 f
      · rw [P.snd_pair]; exact hf
  | axOrIR _ _ =>
      refine ⟨P.pInr, fun _ f hf => ⟨P.pair P.tag1 f, P.pInr_spec f, Or.inr ⟨?_, ?_⟩⟩⟩
      · exact P.fst_pair P.tag1 f
      · rw [P.snd_pair]; exact hf
  | axOrE _ _ _ =>
      refine ⟨P.pCase, fun _ f hf => ?_⟩
      rcases P.pCase_spec f P.k with ⟨cf, hcf, _⟩
      refine ⟨cf, hcf, fun g hg => ?_⟩
      rcases P.pCase_spec f g with ⟨cf', hcf', cfg, hcfg, h0, h1⟩
      have hEq : cf = cf' := P.app_func hcf hcf'
      subst hEq
      refine ⟨cfg, hcfg, fun x hx => ?_⟩
      rcases hx with ⟨ht0, hL⟩ | ⟨ht1, hR⟩
      · rcases hf (P.snd x) hL with ⟨r, hr, hr_real⟩
        exact ⟨r, h0 x r ht0 hr, hr_real⟩
      · rcases hg (P.snd x) hR with ⟨r, hr, hr_real⟩
        exact ⟨r, h1 x r ht1 hr, hr_real⟩
  | axBotE _ =>
      exact ⟨P.k, fun _ _ hf => False.elim hf⟩
  | axAllE φ t =>
      rcases pca_id P with ⟨idA, hid⟩
      exact ⟨idA, fun ρ f hf => ⟨f, hid f, (realizes_subst0 M φ t f ρ).mpr (hf (ρ t))⟩⟩
  | axExI φ t =>
      rcases pca_id P with ⟨idA, hid⟩
      exact ⟨idA, fun ρ f hf => ⟨f, hid f, ⟨ρ t, (realizes_subst0 M φ t f ρ).mp hf⟩⟩⟩
  | mp _ _ ih1 ih2 =>
      rcases ih1 with ⟨e1, he1⟩
      rcases ih2 with ⟨e2, he2⟩
      rcases he1 (fun _ => M.inhab) e2 (he2 (fun _ => M.inhab)) with ⟨ef, happ, _⟩
      refine ⟨ef, fun ρ => ?_⟩
      rcases he1 ρ e2 (he2 ρ) with ⟨ef', happ', hreal'⟩
      have hEq : ef = ef' := P.app_func happ happ'
      subst hEq
      exact hreal'
  | allI _ ih =>
      rcases ih with ⟨e, he⟩
      refine ⟨e, fun ρ f hf => ?_⟩
      rcases he (envCons M.inhab ρ) f ((realizes_weaken M _ f M.inhab ρ).mpr hf) with ⟨ef, happ, _⟩
      refine ⟨ef, happ, fun a => ?_⟩
      rcases he (envCons a ρ) f ((realizes_weaken M _ f a ρ).mpr hf) with ⟨ef', happ', hreal'⟩
      have hEq : ef = ef' := P.app_func happ happ'
      subst hEq
      exact hreal'
  | exE _ ih =>
      rcases ih with ⟨e, he⟩
      refine ⟨e, fun ρ f ⟨a, ha⟩ => ?_⟩
      rcases he (envCons a ρ) f ha with ⟨ef, happ, hreal⟩
      exact ⟨ef, happ, (realizes_weaken M _ ef a ρ).mp hreal⟩

private theorem iqc_sound_realizesRT {P : PCA} (M : RealizModel P) {n : Nat} {φ : Formula n}
    (h : IQCProof φ) : ∃ e : P.A, ∀ ρ : Fin n → M.Vtr, RealizesRT M e ρ φ := by
  induction h with
  | axK φ _ =>
      refine ⟨P.k, fun ρ => ⟨fun h1 _ => h1, fun f hf => ?_⟩⟩
      rcases P.k_spec f with ⟨kf, hkf, hkfb⟩
      exact ⟨kf, hkf, fun _ => realizesRT_sound M f ρ φ hf, fun g _ => ⟨f, hkfb g, hf⟩⟩
  | axS _ _ _ =>
      refine ⟨P.s, fun _ => ⟨fun h1 h2 h3 => h1 h3 (h2 h3), fun f hf => ?_⟩⟩
      rcases P.s_spec f P.k with ⟨sf, hsf, _⟩
      refine ⟨sf, hsf, fun hg hφ => hf.1 hφ (hg hφ), fun g hg => ?_⟩
      rcases P.s_spec f g with ⟨sf', hsf', sfg, hsfg, hspec⟩
      have hEq : sf = sf' := P.app_func hsf hsf'
      subst hEq
      refine ⟨sfg, hsfg, fun hφ => hf.1 hφ (hg.1 hφ), fun c hc => ?_⟩
      rcases hf.2 c hc with ⟨fc, hfc, hfc_real⟩
      rcases hg.2 c hc with ⟨gc, hgc, hgc_real⟩
      rcases hfc_real.2 gc hgc_real with ⟨r, hr, hr_real⟩
      exact ⟨r, hspec c fc gc r hfc hgc hr, hr_real⟩
  | axAndI φ _ =>
      refine ⟨P.pPair, fun ρ => ⟨fun h1 h2 => ⟨h1, h2⟩, fun f hf => ?_⟩⟩
      rcases P.pPair_spec f with ⟨pf, hpf, hpfb⟩
      refine ⟨pf, hpf, fun h2 => ⟨realizesRT_sound M f ρ φ hf, h2⟩,
        fun g hg => ⟨P.pair f g, hpfb g, ?_, ?_⟩⟩
      · rw [P.fst_pair]; exact hf
      · rw [P.snd_pair]; exact hg
  | axAndEL _ _ =>
      exact ⟨P.pFst, fun _ => ⟨fun h => h.1, fun f hf => ⟨P.fst f, P.pFst_spec f, hf.1⟩⟩⟩
  | axAndER _ _ =>
      exact ⟨P.pSnd, fun _ => ⟨fun h => h.2, fun f hf => ⟨P.snd f, P.pSnd_spec f, hf.2⟩⟩⟩
  | axOrIL _ _ =>
      refine ⟨P.pInl, fun _ => ⟨fun h => Or.inl h,
        fun f hf => ⟨P.pair P.tag0 f, P.pInl_spec f, Or.inl ⟨?_, ?_⟩⟩⟩⟩
      · exact P.fst_pair P.tag0 f
      · rw [P.snd_pair]; exact hf
  | axOrIR _ _ =>
      refine ⟨P.pInr, fun _ => ⟨fun h => Or.inr h,
        fun f hf => ⟨P.pair P.tag1 f, P.pInr_spec f, Or.inr ⟨?_, ?_⟩⟩⟩⟩
      · exact P.fst_pair P.tag1 f
      · rw [P.snd_pair]; exact hf
  | axOrE _ _ _ =>
      refine ⟨P.pCase, fun _ => ⟨fun h1 h2 h3 => Or.elim h3 h1 h2, fun f hf => ?_⟩⟩
      rcases P.pCase_spec f P.k with ⟨cf, hcf, _⟩
      refine ⟨cf, hcf, fun h2 h3 => Or.elim h3 hf.1 h2, fun g hg => ?_⟩
      rcases P.pCase_spec f g with ⟨cf', hcf', cfg, hcfg, h0, h1⟩
      have hEq : cf = cf' := P.app_func hcf hcf'
      subst hEq
      refine ⟨cfg, hcfg, fun h3 => Or.elim h3 hf.1 hg.1, fun x hx => ?_⟩
      rcases hx with ⟨ht0, hL⟩ | ⟨ht1, hR⟩
      · rcases hf.2 (P.snd x) hL with ⟨r, hr, hr_real⟩
        exact ⟨r, h0 x r ht0 hr, hr_real⟩
      · rcases hg.2 (P.snd x) hR with ⟨r, hr, hr_real⟩
        exact ⟨r, h1 x r ht1 hr, hr_real⟩
  | axBotE _ =>
      exact ⟨P.k, fun _ => ⟨fun h => False.elim h, fun _ hf => False.elim hf⟩⟩
  | axAllE φ t =>
      rcases pca_id P with ⟨idA, hid⟩
      refine ⟨idA, fun ρ => ⟨fun hall => (evalTrue_subst0 M φ t (fun i => M.proj (ρ i))).mpr
          (hall (M.proj (ρ t))),
        fun f hf => ⟨f, hid f, (realizesRT_subst0 M φ t f ρ).mpr (hf.2 (ρ t))⟩⟩⟩
  | axExI φ t =>
      rcases pca_id P with ⟨idA, hid⟩
      refine ⟨idA, fun ρ => ⟨fun hsub => ⟨M.proj (ρ t),
          (evalTrue_subst0 M φ t (fun i => M.proj (ρ i))).mp hsub⟩,
        fun f hf => ⟨f, hid f, ⟨ρ t, (realizesRT_subst0 M φ t f ρ).mp hf⟩⟩⟩⟩
  | mp _ _ ih1 ih2 =>
      rcases ih1 with ⟨e1, he1⟩
      rcases ih2 with ⟨e2, he2⟩
      rcases (he1 (fun _ => M.inhab)).2 e2 (he2 (fun _ => M.inhab)) with ⟨ef, happ, _⟩
      refine ⟨ef, fun ρ => ?_⟩
      rcases (he1 ρ).2 e2 (he2 ρ) with ⟨ef', happ', hreal'⟩
      have hEq : ef = ef' := P.app_func happ happ'
      subst hEq
      exact hreal'
  | allI h0 ih =>
      rcases ih with ⟨e, he⟩
      have htr0 := iqc_sound_true M h0
      refine ⟨e, fun ρ => ⟨fun hφ v => htr0 (envCons v (fun i => M.proj (ρ i)))
          ((evalTrue_weaken M _ v (fun i => M.proj (ρ i))).mpr hφ), fun f hf => ?_⟩⟩
      rcases (he (envCons M.inhab ρ)).2 f ((realizesRT_weaken M _ f M.inhab ρ).mpr hf) with
        ⟨ef, happ, _⟩
      have hφ_tr := realizesRT_sound M f ρ _ hf
      refine ⟨ef, happ,
        fun v => htr0 (envCons v (fun i => M.proj (ρ i)))
          ((evalTrue_weaken M _ v (fun i => M.proj (ρ i))).mpr hφ_tr),
        fun a => ?_⟩
      rcases (he (envCons a ρ)).2 f ((realizesRT_weaken M _ f a ρ).mpr hf) with
        ⟨ef', happ', hreal'⟩
      have hEq : ef = ef' := P.app_func happ happ'
      subst hEq
      exact hreal'
  | exE h0 ih =>
      rcases ih with ⟨e, he⟩
      have htr0 := iqc_sound_true M h0
      refine ⟨e, fun ρ => ⟨fun ⟨v, hv⟩ => (evalTrue_weaken M _ v (fun i => M.proj (ρ i))).mp
          (htr0 (envCons v (fun i => M.proj (ρ i))) hv),
        fun f ⟨a, ha⟩ => ?_⟩⟩
      rcases (he (envCons a ρ)).2 f ha with ⟨ef, happ, hreal⟩
      exact ⟨ef, happ, (realizesRT_weaken M _ ef a ρ).mp hreal⟩

/-! ## Section 3: Structural Characterization of `⊩` vs. `⊩_rt` -/

private theorem inTheoryR_neg_iff {P : PCA} (M : RealizModel P) (φ : Formula 0) :
    InTheoryR M φ.neg ↔ ¬ InTheoryR M φ := by
  constructor
  · rintro ⟨e, he⟩ ⟨f, hf⟩
    rcases he f hf with ⟨_, _, hbot⟩
    exact hbot
  · intro hnot
    exact ⟨P.k, fun f hf => False.elim (hnot ⟨f, hf⟩)⟩

private theorem inTheoryRT_neg_iff {P : PCA} (M : RealizModel P) (φ : Formula 0) :
    InTheoryRT M φ.neg ↔ ¬ evalTrue M envNil φ := by
  constructor
  · rintro ⟨_, htr, _⟩
    rw [proj_envNil] at htr
    exact htr
  · intro hnot
    refine ⟨P.k, ?_, fun f hf => ?_⟩
    · rw [proj_envNil]
      exact hnot
    · have htr := realizesRT_sound M f envNil φ hf
      rw [proj_envNil] at htr
      exact False.elim (hnot htr)

private theorem dp_R {P : PCA} (M : RealizModel P) (φ ψ : Formula 0) :
    InTheoryR M (.or φ ψ) → InTheoryR M φ ∨ InTheoryR M ψ := by
  rintro ⟨e, ⟨_, hL⟩ | ⟨_, hR⟩⟩
  · exact Or.inl ⟨P.snd e, hL⟩
  · exact Or.inr ⟨P.snd e, hR⟩

private theorem dp_RT {P : PCA} (M : RealizModel P) (φ ψ : Formula 0) :
    InTheoryRT M (.or φ ψ) → InTheoryRT M φ ∨ InTheoryRT M ψ := by
  rintro ⟨e, ⟨_, hL⟩ | ⟨_, hR⟩⟩
  · exact Or.inl ⟨P.snd e, hL⟩
  · exact Or.inr ⟨P.snd e, hR⟩

private theorem ep_R {P : PCA} (M : RealizModel P) (φ : Formula 1) :
    InTheoryR M (.ex φ) → ∃ (a : M.Vtr) (e : P.A), Realizes M e (envCons a envNil) φ := by
  rintro ⟨e, a, ha⟩
  exact ⟨a, e, ha⟩

private theorem ep_RT {P : PCA} (M : RealizModel P) (φ : Formula 1) :
    InTheoryRT M (.ex φ) → ∃ (a : M.Vtr) (e : P.A), RealizesRT M e (envCons a envNil) φ := by
  rintro ⟨e, a, ha⟩
  exact ⟨a, e, ha⟩

private theorem slem_R {P : PCA} (M : RealizModel P) (φ : Formula 0)
    (hdec : InTheoryR M φ ∨ ¬ InTheoryR M φ) :
    InTheoryR M (.or φ φ.neg) := by
  rcases hdec with ⟨e, he⟩ | hnot
  · refine ⟨P.pair P.tag0 e, Or.inl ⟨P.fst_pair P.tag0 e, ?_⟩⟩
    rw [P.snd_pair]
    exact he
  · refine ⟨P.pair P.tag1 P.k, Or.inr ⟨P.fst_pair P.tag1 P.k, ?_⟩⟩
    rw [P.snd_pair]
    exact fun f hf => False.elim (hnot ⟨f, hf⟩)

private theorem slem_RT_fail {P : PCA} (M : RealizModel P) (φ : Formula 0)
    (htr : evalTrue M envNil φ) (hnot : ¬ InTheoryRT M φ) :
    ¬ InTheoryRT M (.or φ φ.neg) := by
  intro hor
  rcases dp_RT M φ φ.neg hor with hφ | hneg
  · exact hnot hφ
  · exact (inTheoryRT_neg_iff M φ).mp hneg htr

/-! ## Section 4: Engeler's Graph PCA (Zero `Classical.choice`) -/

private inductive EngElem : Type 0 where
  | atom : Nat → EngElem
  | arr : List EngElem → EngElem → EngElem

private abbrev EngA : Type 0 := EngElem → Prop

private def engApp (X Y : EngA) : EngA :=
  fun z => ∃ l : List EngElem, (∀ u ∈ l, Y u) ∧ X (.arr l z)

private def engK : EngA :=
  fun e => ∃ a : EngElem, e = .arr [a] (.arr [] a)

private def engS : EngA :=
  fun e =>
    ∃ (la : List EngElem) (pairs : List (List EngElem × EngElem)) (z : EngElem),
      e = .arr [.arr la (.arr (pairs.map Prod.snd) z)]
            (.arr (pairs.map (fun p => .arr p.1 p.2))
              (.arr (la ++ pairs.flatMap Prod.fst) z))

private def engPair (X Y : EngA) : EngA :=
  fun z => (∃ a : EngElem, X a ∧ z = .arr [.atom 0] a) ∨
           (∃ b : EngElem, Y b ∧ z = .arr [.atom 1] b)

private def engFst (P : EngA) : EngA :=
  fun a => P (.arr [.atom 0] a)

private def engSnd (P : EngA) : EngA :=
  fun b => P (.arr [.atom 1] b)

private def engTag0 : EngA := fun z => z = .atom 0
private def engTag1 : EngA := fun z => z = .atom 1

private def engPPair : EngA :=
  fun e => (∃ a : EngElem, e = .arr [a] (.arr [] (.arr [.atom 0] a))) ∨
           (∃ b : EngElem, e = .arr [] (.arr [b] (.arr [.atom 1] b)))

private def engPFst : EngA :=
  fun e => ∃ a : EngElem, e = .arr [.arr [.atom 0] a] a

private def engPSnd : EngA :=
  fun e => ∃ b : EngElem, e = .arr [.arr [.atom 1] b] b

private def engPInl : EngA :=
  fun e => e = .arr [] (.arr [.atom 0] (.atom 0)) ∨
           ∃ a : EngElem, e = .arr [a] (.arr [.atom 1] a)

private def engPInr : EngA :=
  fun e => e = .arr [] (.arr [.atom 0] (.atom 1)) ∨
           ∃ b : EngElem, e = .arr [b] (.arr [.atom 1] b)

private def engPCase : EngA :=
  fun e =>
    (∃ (l : List EngElem) (z : EngElem),
      e = .arr [.arr l z] (.arr [] (.arr (.arr [.atom 0] (.atom 0) ::
            l.map (fun b => .arr [.atom 1] b)) z))) ∨
    (∃ (l : List EngElem) (z : EngElem),
      e = .arr [] (.arr [.arr l z] (.arr (.arr [.atom 0] (.atom 1) ::
            l.map (fun b => .arr [.atom 1] b)) z)))

private theorem engK_spec (X : EngA) :
    ∀ Y : EngA, engApp (engApp engK X) Y = X := by
  intro Y
  funext z
  apply propext
  constructor
  · rintro ⟨l2, _, l1, hl1, a, heq⟩
    injection heq with hl1_eq hy_eq
    injection hy_eq with _ haz
    subst hl1_eq
    subst haz
    exact hl1 z (List.mem_cons_self ..)
  · intro hz
    refine ⟨[], (fun _ h => nomatch h), [z], ?_, z, rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hnil
    · exact hz
    · exact nomatch hnil

private theorem list_collect_pairs (B C : EngA) :
    ∀ (l : List EngElem),
      (∀ y ∈ l, engApp B C y) →
      ∃ pairs : List (List EngElem × EngElem),
        pairs.map Prod.snd = l ∧
        (∀ p ∈ pairs, B (.arr p.1 p.2)) ∧
        (∀ p ∈ pairs, ∀ u ∈ p.1, C u)
  | [], _ => ⟨[], rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | y :: ys, hall => by
      rcases hall y (List.mem_cons_self ..) with ⟨ly, hlyC, hlyB⟩
      rcases list_collect_pairs B C ys (fun u hu => hall u (List.mem_cons_of_mem _ hu)) with
        ⟨ps, hmap, hpsB, hpsC⟩
      refine ⟨(ly, y) :: ps, ?_, ?_, ?_⟩
      · simp [hmap]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hlyB
        · exact hpsB p hmem
      · intro p hp u hu
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hlyC u hu
        · exact hpsC p hmem u hu

private theorem engS_spec (A B C : EngA) :
    engApp (engApp (engApp engS A) B) C = engApp (engApp A C) (engApp B C) := by
  funext z
  apply propext
  constructor
  · rintro ⟨l3, hl3C, l2, hl2B, l1, hl1A, la, pairs, z', heq⟩
    injection heq with hl1_eq hrest1
    injection hrest1 with hl2_eq hrest2
    injection hrest2 with hl3_eq hz_eq
    subst hl1_eq; subst hl2_eq; subst hl3_eq; subst hz_eq
    refine ⟨pairs.map Prod.snd, ?_, la, ?_, ?_⟩
    · intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      refine ⟨p.1, fun u hu => hl3C u ?_, hl2B (.arr p.1 p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hu⟩)
    · intro u hu
      exact hl3C u (List.mem_append_left _ hu)
    · exact hl1A _ (List.mem_cons_self ..)
  · rintro ⟨lbc, hlbc, la, hlaC, hA⟩
    rcases list_collect_pairs B C lbc hlbc with ⟨pairs, hmap, hpsB, hpsC⟩
    subst hmap
    refine ⟨la ++ pairs.flatMap Prod.fst, ?_,
            pairs.map (fun p => .arr p.1 p.2), ?_,
            [.arr la (.arr (pairs.map Prod.snd) z)], ?_,
            la, pairs, z, rfl⟩
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hlaC u h1
      · rcases List.mem_flatMap.mp h2 with ⟨p, hp, hu'⟩
        exact hpsC p hp u hu'
    · intro u hu
      rcases List.mem_map.mp hu with ⟨p, hp, rfl⟩
      exact hpsB p hp
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hA
      · exact nomatch hnil

private theorem engFst_pair (X Y : EngA) : engFst (engPair X Y) = X := by
  funext a
  apply propext
  constructor
  · rintro (⟨a', ha', heq⟩ | ⟨b', _, heq⟩)
    · injection heq with _ ha_eq
      subst ha_eq
      exact ha'
    · injection heq with hlist _
      injection hlist with hatom _
      injection hatom with h01
      exact absurd h01 (by decide)
  · intro ha
    exact Or.inl ⟨a, ha, rfl⟩

private theorem engSnd_pair (X Y : EngA) : engSnd (engPair X Y) = Y := by
  funext b
  apply propext
  constructor
  · rintro (⟨a', _, heq⟩ | ⟨b', hb', heq⟩)
    · injection heq with hlist _
      injection hlist with hatom _
      injection hatom with h10
      exact absurd h10 (by decide)
    · injection heq with _ hb_eq
      subst hb_eq
      exact hb'
  · intro hb
    exact Or.inr ⟨b, hb, rfl⟩

private theorem engTag_ne : engTag0 ≠ engTag1 := by
  intro heq
  have h : engTag0 (.atom 0) = engTag1 (.atom 0) := congrFun heq (.atom 0)
  have h01 : EngElem.atom 0 = EngElem.atom 1 := h.mp rfl
  injection h01 with hnat
  exact absurd hnat (by decide)

private theorem engPPair_spec (X Y : EngA) :
    engApp (engApp engPPair X) Y = engPair X Y := by
  funext z
  apply propext
  constructor
  · rintro ⟨l2, hl2, l1, hl1, (⟨a, heq⟩ | ⟨b, heq⟩)⟩
    · injection heq with hl1_eq hrest
      injection hrest with hl2_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hz_eq
      exact Or.inl ⟨a, hl1 a (List.mem_cons_self ..), rfl⟩
    · injection heq with hl1_eq hrest
      injection hrest with hl2_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hz_eq
      exact Or.inr ⟨b, hl2 b (List.mem_cons_self ..), rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · refine ⟨[], (fun _ h => nomatch h), [a], ?_, Or.inl ⟨a, rfl⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact ha
      · exact nomatch hnil
    · refine ⟨[b], ?_, [], (fun _ h => nomatch h), Or.inr ⟨b, rfl⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hb
      · exact nomatch hnil

private theorem engPFst_spec (P : EngA) : engApp engPFst P = engFst P := by
  funext a
  apply propext
  constructor
  · rintro ⟨l, hl, a', heq⟩
    injection heq with hl_eq ha_eq
    subst hl_eq; subst ha_eq
    exact hl _ (List.mem_cons_self ..)
  · intro h
    refine ⟨[.arr [.atom 0] a], ?_, a, rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hnil
    · exact h
    · exact nomatch hnil

private theorem engPSnd_spec (P : EngA) : engApp engPSnd P = engSnd P := by
  funext b
  apply propext
  constructor
  · rintro ⟨l, hl, b', heq⟩
    injection heq with hl_eq hb_eq
    subst hl_eq; subst hb_eq
    exact hl _ (List.mem_cons_self ..)
  · intro h
    refine ⟨[.arr [.atom 1] b], ?_, b, rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hnil
    · exact h
    · exact nomatch hnil

private theorem engPInl_spec (X : EngA) : engApp engPInl X = engPair engTag0 X := by
  funext z
  apply propext
  constructor
  · rintro ⟨l, hl, heq | ⟨a, heq⟩⟩
    · injection heq with _ hz_eq
      subst hz_eq
      exact Or.inl ⟨.atom 0, rfl, rfl⟩
    · injection heq with hl_eq hz_eq
      subst hl_eq; subst hz_eq
      exact Or.inr ⟨a, hl a (List.mem_cons_self ..), rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · cases ha
      exact ⟨[], (fun _ h => nomatch h), Or.inl rfl⟩
    · refine ⟨[b], ?_, Or.inr ⟨b, rfl⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hb
      · exact nomatch hnil

private theorem engPInr_spec (Y : EngA) : engApp engPInr Y = engPair engTag1 Y := by
  funext z
  apply propext
  constructor
  · rintro ⟨l, hl, heq | ⟨b, heq⟩⟩
    · injection heq with _ hz_eq
      subst hz_eq
      exact Or.inl ⟨.atom 1, rfl, rfl⟩
    · injection heq with hl_eq hz_eq
      subst hl_eq; subst hz_eq
      exact Or.inr ⟨b, hl b (List.mem_cons_self ..), rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · cases ha
      exact ⟨[], (fun _ h => nomatch h), Or.inl rfl⟩
    · refine ⟨[b], ?_, Or.inr ⟨b, rfl⟩⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hb
      · exact nomatch hnil

private theorem engPCase_spec_left (F G X : EngA) (hX : engFst X = engTag0) :
    engApp (engApp (engApp engPCase F) G) X = engApp F (engSnd X) := by
  have hX0 : X (.arr [.atom 0] (.atom 0)) := by
    have h := congrFun hX (.atom 0)
    exact h.mpr rfl
  have hX1 : ¬ X (.arr [.atom 0] (.atom 1)) := by
    intro h1
    have h := congrFun hX (.atom 1)
    have h10 : EngElem.atom 1 = EngElem.atom 0 := h.mp h1
    injection h10 with hnat
    exact absurd hnat (by decide)
  funext z
  apply propext
  constructor
  · rintro ⟨l3, hl3, l2, _, l1, hl1, (⟨l, z', heq⟩ | ⟨l, z', heq⟩)⟩
    · injection heq with hl1_eq hrest1
      injection hrest1 with hl2_eq hrest2
      injection hrest2 with hl3_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hl3_eq; subst hz_eq
      refine ⟨l, fun b hb => hl3 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)),
        hl1 _ (List.mem_cons_self ..)⟩
    · injection heq with hl1_eq hrest1
      injection hrest1 with hl2_eq hrest2
      injection hrest2 with hl3_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hl3_eq; subst hz_eq
      exact False.elim (hX1 (hl3 _ (List.mem_cons_self ..)))
  · rintro ⟨l, hl, hF⟩
    refine ⟨.arr [.atom 0] (.atom 0) :: l.map (fun b => .arr [.atom 1] b), ?_,
            [], (fun _ h => nomatch h),
            [.arr l z], ?_,
            Or.inl ⟨l, z, rfl⟩⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hX0
      · rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
        exact hl b hb
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hF
      · exact nomatch hnil

private theorem engPCase_spec_right (F G X : EngA) (hX : engFst X = engTag1) :
    engApp (engApp (engApp engPCase F) G) X = engApp G (engSnd X) := by
  have hX1 : X (.arr [.atom 0] (.atom 1)) := by
    have h := congrFun hX (.atom 1)
    exact h.mpr rfl
  have hX0 : ¬ X (.arr [.atom 0] (.atom 0)) := by
    intro h0
    have h := congrFun hX (.atom 0)
    have h01 : EngElem.atom 0 = EngElem.atom 1 := h.mp h0
    injection h01 with hnat
    exact absurd hnat (by decide)
  funext z
  apply propext
  constructor
  · rintro ⟨l3, hl3, l2, hl2, l1, _, (⟨l, z', heq⟩ | ⟨l, z', heq⟩)⟩
    · injection heq with hl1_eq hrest1
      injection hrest1 with hl2_eq hrest2
      injection hrest2 with hl3_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hl3_eq; subst hz_eq
      exact False.elim (hX0 (hl3 _ (List.mem_cons_self ..)))
    · injection heq with hl1_eq hrest1
      injection hrest1 with hl2_eq hrest2
      injection hrest2 with hl3_eq hz_eq
      subst hl1_eq; subst hl2_eq; subst hl3_eq; subst hz_eq
      refine ⟨l, fun b hb => hl3 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)),
        hl2 _ (List.mem_cons_self ..)⟩
  · rintro ⟨l, hl, hG⟩
    refine ⟨.arr [.atom 0] (.atom 1) :: l.map (fun b => .arr [.atom 1] b), ?_,
            [.arr l z], ?_,
            [], (fun _ h => nomatch h),
            Or.inr ⟨l, z, rfl⟩⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hX1
      · rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
        exact hl b hb
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hnil
      · exact hG
      · exact nomatch hnil

private def engelerPCA : PCA where
  A := EngA
  App := fun a b c => engApp a b = c
  app_func := fun h1 h2 => h1.symm.trans h2
  k := engK
  k_spec := fun a => ⟨engApp engK a, rfl, engK_spec a⟩
  s := engS
  s_spec := fun a b =>
    ⟨engApp engS a, rfl, engApp (engApp engS a) b, rfl, fun c _ _ _ hac hbc hr => by
      subst hac; subst hbc; subst hr
      exact engS_spec a b c⟩
  pair := engPair
  fst := engFst
  snd := engSnd
  fst_pair := engFst_pair
  snd_pair := engSnd_pair
  tag0 := engTag0
  tag1 := engTag1
  tag_ne := engTag_ne
  pPair := engPPair
  pPair_spec := fun a => ⟨engApp engPPair a, rfl, engPPair_spec a⟩
  pFst := engPFst
  pFst_spec := engPFst_spec
  pSnd := engPSnd
  pSnd_spec := engPSnd_spec
  pInl := engPInl
  pInl_spec := engPInl_spec
  pInr := engPInr
  pInr_spec := engPInr_spec
  pCase := engPCase
  pCase_spec := fun f g =>
    ⟨engApp engPCase f, rfl, engApp (engApp engPCase f) g, rfl,
      fun x r h0 hr => by subst hr; exact engPCase_spec_left f g x h0,
      fun x r h1 hr => by subst hr; exact engPCase_spec_right f g x h1⟩

/-! ## Section 5: Concrete Separation Model (Church's Thesis vs. Diagonalization) -/

private def compSeq (c : Nat) : Nat → Bool :=
  fun n => decide (n < c)

private def isCompSeq (f : Nat → Bool) : Prop :=
  ∃ c : Nat, compSeq c = f

private def diagSeq : Nat → Bool :=
  fun n => !(compSeq n n)

private theorem diagSeq_not_comp : ¬ isCompSeq diagSeq := by
  rintro ⟨c, hc⟩
  have h := congrFun hc c
  change compSeq c c = !(compSeq c c) at h
  cases hval : compSeq c c <;> rw [hval] at h <;> exact Bool.noConfusion h

private def ctModel : RealizModel engelerPCA where
  V := Nat → Bool
  Vtr := Nat
  inhab := 0
  proj := compSeq
  atomTrue := fun p v =>
    match p with
    | 0 => isCompSeq v
    | 1 => ¬ isCompSeq v
    | _ => False
  atomReal := fun p _ _ =>
    match p with
    | 0 => True
    | _ => False
  atomRealRT := fun p _ _ =>
    match p with
    | 0 => True
    | _ => False
  atomRealRT_sound := fun p _ a h => by
    cases p with
    | zero => exact ⟨a, rfl⟩
    | succ _ => exact False.elim h

private def phiCT : Formula 0 :=
  .all (.atom 0 ⟨0, Nat.zero_lt_one⟩)

private def psiNonComp : Formula 0 :=
  .ex (.atom 1 ⟨0, Nat.zero_lt_one⟩)

private theorem concrete_separation :
    InTheoryR ctModel phiCT ∧ ¬ InTheoryR ctModel phiCT.neg ∧
    InTheoryRT ctModel phiCT.neg ∧ ¬ InTheoryRT ctModel phiCT ∧
    evalTrue ctModel envNil psiNonComp ∧ ¬ InTheoryRT ctModel (.or psiNonComp psiNonComp.neg) := by
  have hR_CT : InTheoryR ctModel phiCT := ⟨engelerPCA.k, fun _ => trivial⟩
  have hR_notNeg : ¬ InTheoryR ctModel phiCT.neg := by
    intro hneg
    exact (inTheoryR_neg_iff ctModel phiCT).mp hneg hR_CT
  have hNotTrue_CT : ¬ evalTrue ctModel envNil phiCT := by
    intro hall
    exact diagSeq_not_comp (hall diagSeq)
  have hRT_neg : InTheoryRT ctModel phiCT.neg :=
    (inTheoryRT_neg_iff ctModel phiCT).mpr hNotTrue_CT
  have hRT_notCT : ¬ InTheoryRT ctModel phiCT := by
    rintro ⟨e, he⟩
    have htr := realizesRT_sound ctModel e envNil phiCT he
    rw [proj_envNil] at htr
    exact hNotTrue_CT htr
  have hPsi_true : evalTrue ctModel envNil psiNonComp :=
    ⟨diagSeq, diagSeq_not_comp⟩
  have hPsi_notRT : ¬ InTheoryRT ctModel psiNonComp := by
    rintro ⟨_, _, hfalse⟩
    exact hfalse
  have hPsi_noSLEM : ¬ InTheoryRT ctModel (.or psiNonComp psiNonComp.neg) :=
    slem_RT_fail ctModel psiNonComp hPsi_true hPsi_notRT
  exact ⟨hR_CT, hR_notNeg, hRT_neg, hRT_notCT, hPsi_true, hPsi_noSLEM⟩

/-! ## Section 6: Final Assembly -/

private theorem main_assembled : type_of% @OMA.S_mo_461078.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P M φ h
    rcases iqc_sound_realizes M h with ⟨e1, he1⟩
    rcases iqc_sound_realizesRT M h with ⟨e2, he2⟩
    exact ⟨⟨e1, he1 envNil⟩, ⟨e2, he2 envNil⟩⟩
  · intro P M n e ρ φ h
    exact realizesRT_sound M e ρ φ h
  · intro P M φ
    exact ⟨inTheoryR_neg_iff M φ, inTheoryRT_neg_iff M φ⟩
  · intro P M φ ψ
    exact ⟨dp_R M φ ψ, dp_RT M φ ψ⟩
  · intro P M φ
    exact ⟨ep_R M φ, ep_RT M φ⟩
  · intro P M φ
    exact ⟨slem_R M φ, slem_RT_fail M φ⟩
  · exact ⟨engelerPCA, ctModel, phiCT, psiNonComp, concrete_separation⟩

end OMA.P_mo_461078

theorem OMA.solution : type_of% @OMA.S_mo_461078.main :=
  OMA.P_mo_461078.main_assembled
