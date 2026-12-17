import OMAStatements.S_mo_219659

namespace OMA.S_mo_219659

private theorem coneHomog_zero_one {P : Type} (F : ForcingPoset P) (T : P → Prop)
    (hhom : ConeHomogeneous F)
    (hdown : ∀ p q, F.le q p → T p → T q)
    (hclose : ∀ p, (∀ r, F.le r p → ∃ s, F.le s r ∧ T s) → T p)
    (hinv : ∀ p q, Nonempty (ConeIso F p q) → (T p ↔ T q))
    (hex : ∃ p, T p) : ∀ q, T q := by
  obtain ⟨p₀, hp₀⟩ := hex
  intro q
  apply hclose q
  intro r hrq
  obtain ⟨p', r', hp'p₀, hr'r, hiso⟩ := hhom p₀ r
  exact ⟨r', hr'r, (hinv p' r' hiso).mp (hdown p₀ p' hp'p₀ hp₀)⟩

private theorem prikryLe_refl {K : Type} (U : FilterOn K) (p : PrikryCond U) :
    prikryLe U p p :=
  ⟨[], (List.append_nil p.stem).symm, fun _ hx => False.elim (List.not_mem_nil hx),
    fun _ hx => hx⟩

private theorem prikryLe_trans {K : Type} (U : FilterOn K) {p q r : PrikryCond U}
    (hpq : prikryLe U p q) (hqr : prikryLe U q r) : prikryLe U p r := by
  obtain ⟨s₁, hst₁, hmem₁, hsub₁⟩ := hpq
  obtain ⟨s₂, hst₂, hmem₂, hsub₂⟩ := hqr
  refine ⟨s₂ ++ s₁, ?_, ?_, fun x hx => hsub₂ x (hsub₁ x hx)⟩
  · rw [hst₁, hst₂, List.append_assoc]
  · intro x hx
    rcases List.mem_append.mp hx with hx₂ | hx₁
    · exact hmem₂ x hx₂
    · exact hsub₂ x (hmem₁ x hx₁)

private def prikryPoset {K : Type} (U : FilterOn K) : ForcingPoset (PrikryCond U) where
  le := prikryLe U
  le_refl := prikryLe_refl U
  le_trans := fun hpq hqr => prikryLe_trans U hpq hqr

private def prikrySwap {K : Type} {U : FilterOn K} (t₁ t₂ : List K)
    (r : PrikryCond U) : PrikryCond U :=
  ⟨t₂ ++ r.stem.drop t₁.length, r.res, r.hres⟩

private theorem prikrySwap_mem {K : Type} {U : FilterOn K}
    (t₁ t₂ : List K) (A : K → Prop) (hA : U.mem A)
    (r : PrikryCond U) (hr : prikryLe U r ⟨t₁, A, hA⟩) :
    prikryLe U (prikrySwap t₁ t₂ r) ⟨t₂, A, hA⟩ := by
  obtain ⟨s, hst, hmem, hsub⟩ := hr
  refine ⟨s, ?_, hmem, hsub⟩
  change t₂ ++ r.stem.drop t₁.length = t₂ ++ s
  rw [hst, List.drop_left]

private theorem prikrySwap_inv {K : Type} {U : FilterOn K}
    (t₁ t₂ : List K) (A : K → Prop) (hA : U.mem A)
    (r : PrikryCond U) (hr : prikryLe U r ⟨t₁, A, hA⟩) :
    prikrySwap t₂ t₁ (prikrySwap t₁ t₂ r) = r := by
  obtain ⟨s, hst, _, _⟩ := hr
  cases r with
  | mk stem res hres =>
    simp only [prikrySwap]
    congr 1
    simp only at hst
    rw [hst, List.drop_left, List.drop_left]

private theorem prikrySwap_le {K : Type} {U : FilterOn K}
    (t₁ t₂ : List K) (A : K → Prop) (hA : U.mem A)
    (r₁ r₂ : PrikryCond U)
    (hr₁ : prikryLe U r₁ ⟨t₁, A, hA⟩) (hr₂ : prikryLe U r₂ ⟨t₁, A, hA⟩)
    (hle : prikryLe U r₁ r₂) :
    prikryLe U (prikrySwap t₁ t₂ r₁) (prikrySwap t₁ t₂ r₂) := by
  obtain ⟨s₁, hst₁, _, _⟩ := hr₁
  obtain ⟨s₂, hst₂, _, _⟩ := hr₂
  obtain ⟨u, hstu, hmem, hsub⟩ := hle
  refine ⟨u, ?_, hmem, hsub⟩
  change t₂ ++ r₁.stem.drop t₁.length = (t₂ ++ r₂.stem.drop t₁.length) ++ u
  rw [hst₁, hst₂, List.drop_left, List.drop_left, List.append_assoc]
  have hs : s₁ = s₂ ++ u := by
    apply List.append_cancel_left (as := t₁)
    rw [← List.append_assoc, ← hst₁, ← hst₂]
    exact hstu
  rw [hs]

private theorem prikry_part {K : Type} (U : FilterOn K) :
    ∃ F : ForcingPoset (PrikryCond U),
      (∀ p' p, F.le p' p ↔ prikryLe U p' p) ∧ ConeHomogeneous F := by
  refine ⟨prikryPoset U, fun _ _ => Iff.rfl, ?_⟩
  intro p q
  let A : K → Prop := fun x => p.res x ∧ q.res x
  have hA : U.mem A := U.inter _ _ p.hres q.hres
  let p' : PrikryCond U := ⟨p.stem, A, hA⟩
  let q' : PrikryCond U := ⟨q.stem, A, hA⟩
  have hp' : prikryLe U p' p :=
    ⟨[], (List.append_nil p.stem).symm, fun _ hx => False.elim (List.not_mem_nil hx),
      fun _ h => h.1⟩
  have hq' : prikryLe U q' q :=
    ⟨[], (List.append_nil q.stem).symm, fun _ hx => False.elim (List.not_mem_nil hx),
      fun _ h => h.2⟩
  refine ⟨p', q', hp', hq', ⟨?_⟩⟩
  refine
    { toFun := fun x => ⟨prikrySwap p.stem q.stem x.1, prikrySwap_mem p.stem q.stem A hA x.1 x.2⟩
      invFun := fun y => ⟨prikrySwap q.stem p.stem y.1, prikrySwap_mem q.stem p.stem A hA y.1 y.2⟩
      left_inv := fun x => Subtype.ext (prikrySwap_inv p.stem q.stem A hA x.1 x.2)
      right_inv := fun y => Subtype.ext (prikrySwap_inv q.stem p.stem A hA y.1 y.2)
      map_le_iff := fun x y => ⟨fun h => ?_, fun h => prikrySwap_le p.stem q.stem A hA x.1 y.1 x.2 y.2 h⟩ }
  have hback := prikrySwap_le q.stem p.stem A hA
    (prikrySwap p.stem q.stem x.1) (prikrySwap p.stem q.stem y.1)
    (prikrySwap_mem p.stem q.stem A hA x.1 x.2)
    (prikrySwap_mem p.stem q.stem A hA y.1 y.2) h
  rwa [prikrySwap_inv p.stem q.stem A hA x.1 x.2,
    prikrySwap_inv p.stem q.stem A hA y.1 y.2] at hback

private theorem lastOf_append {K : Type} (a : K) (s u : List K) :
    lastOf a (s ++ u) = lastOf (lastOf a s) u := by
  induction s generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

private theorem lastOf_snoc {K : Type} (a b : K) (xs : List K) :
    lastOf a (xs ++ [b]) = b := by
  rw [lastOf_append]
  rfl

private theorem fullTrunk_eq_last {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    {p' p : VarPrikryCond U A} {s : List K}
    (h : fullTrunk p' = fullTrunk p ++ s) : p'.last = lastOf p.last s := by
  have h1 : lastOf p.last (fullTrunk p') = lastOf p.last (fullTrunk p ++ s) :=
    congrArg (lastOf p.last) h
  rw [fullTrunk, fullTrunk, lastOf_snoc, lastOf_append, lastOf_snoc] at h1
  exact h1

private theorem validPath_append {K : Type} {suc : List K → K → Prop} {s t : List K}
    (hs : ValidPath suc s) (ht : ValidPath (fun u => suc (s ++ u)) t) :
    ValidPath suc (s ++ t) := by
  induction s generalizing suc with
  | nil => exact ht
  | cons x xs ih =>
    exact ⟨hs.1, ih hs.2 ht⟩

private theorem validPath_mono {K : Type} {suc₁ suc₂ : List K → K → Prop}
    (hsub : ∀ u x, suc₁ u x → suc₂ u x) {s : List K} (hs : ValidPath suc₁ s) :
    ValidPath suc₂ s := by
  induction s generalizing suc₁ suc₂ with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨hsub [] x hs.1, ih (fun u y hy => hsub (x :: u) y hy) hs.2⟩

private theorem varPrikryLe_refl {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
    (p : VarPrikryCond U A) : varPrikryLe U A p p :=
  ⟨[], (List.append_nil (fullTrunk p)).symm, trivial, fun _ _ hx => hx⟩

private theorem varPrikryLe_trans {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
    {p q r : VarPrikryCond U A}
    (hpq : varPrikryLe U A p q) (hqr : varPrikryLe U A q r) :
    varPrikryLe U A p r := by
  obtain ⟨s₁, htr₁, hvp₁, hsub₁⟩ := hpq
  obtain ⟨s₂, htr₂, hvp₂, hsub₂⟩ := hqr
  refine ⟨s₂ ++ s₁, ?_, ?_, ?_⟩
  · rw [htr₁, htr₂, List.append_assoc]
  · exact validPath_append hvp₂ (validPath_mono hsub₂ hvp₁)
  · intro u x hx
    rw [List.append_assoc]
    exact hsub₂ (s₁ ++ u) x (hsub₁ u x hx)

private def varPrikryPoset {K : Type} (U : K → FilterOn K) (A : K → K → Prop) :
    ForcingPoset (VarPrikryCond U A) where
  le := varPrikryLe U A
  le_refl := varPrikryLe_refl U A
  le_trans := fun hpq hqr => varPrikryLe_trans U A hpq hqr

private def splitLast {K : Type} : List K → K → List K → List K × K
  | init, a, [] => (init, a)
  | init, a, x :: xs => splitLast (init ++ [a]) x xs

private theorem splitLast_spec {K : Type} (init : List K) (a : K) (s : List K) :
    (splitLast init a s).1 ++ [(splitLast init a s).2] = (init ++ [a]) ++ s := by
  induction s generalizing init a with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    simpa [splitLast, List.append_assoc] using ih (init ++ [a]) x

private theorem splitLast_snd {K : Type} (init : List K) (a : K) (s : List K) :
    (splitLast init a s).2 = lastOf a s := by
  induction s generalizing init a with
  | nil => rfl
  | cons x xs ih => exact ih (init ++ [a]) x

private theorem snoc_inj {K : Type} {xs ys : List K} {a b : K}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, and_true] at h
      exact ⟨rfl, h⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have hnil := h.2
      cases ys <;> simp at hnil
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      have hnil := h.2
      cases xs <;> simp at hnil
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxy, htail⟩ := h
      obtain ⟨hxs, hab⟩ := ih htail
      exact ⟨by rw [hxy, hxs], hab⟩

private theorem varPrikryCond_ext {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    {p q : VarPrikryCond U A}
    (hinit : p.init = q.init) (hlast : p.last = q.last) (hsuc : p.suc = q.suc) :
    p = q := by
  cases p; cases q
  simp only at hinit hlast hsuc
  subst hinit; subst hlast; subst hsuc
  rfl

private def varSwap {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p' q' : VarPrikryCond U A) (hlast : p'.last = q'.last)
    (r : VarPrikryCond U A) (hr : varPrikryLe U A r p') : VarPrikryCond U A :=
  let s := (fullTrunk r).drop (fullTrunk p').length
  let pr := splitLast q'.init q'.last s
  have hpr_last : pr.2 = r.last := by
    have h1 : pr.2 = lastOf q'.last s := splitLast_snd q'.init q'.last s
    have h2 : r.last = lastOf p'.last s := by
      obtain ⟨s', htr', _, _⟩ := hr
      have hs : s = s' := by
        change (fullTrunk r).drop (fullTrunk p').length = s'
        rw [htr', List.drop_left]
      rw [hs]
      exact fullTrunk_eq_last htr'
    rw [h1, ← hlast, ← h2]
  { init := pr.1
    last := pr.2
    suc := r.suc
    hsuc_mem := fun u => hpr_last.symm ▸ r.hsuc_mem u
    hsuc_sub := fun u x hx => hpr_last.symm ▸ r.hsuc_sub u x hx }

private theorem varSwap_fullTrunk {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p' q' : VarPrikryCond U A) (hlast : p'.last = q'.last)
    (r : VarPrikryCond U A) (hr : varPrikryLe U A r p') :
    fullTrunk (varSwap p' q' hlast r hr) =
      fullTrunk q' ++ (fullTrunk r).drop (fullTrunk p').length :=
  splitLast_spec q'.init q'.last ((fullTrunk r).drop (fullTrunk p').length)

private theorem varSwap_mem {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p' q' : VarPrikryCond U A) (hlast : p'.last = q'.last)
    (hsuc : p'.suc = q'.suc)
    (r : VarPrikryCond U A) (hr : varPrikryLe U A r p') :
    varPrikryLe U A (varSwap p' q' hlast r hr) q' := by
  have htr_sw := varSwap_fullTrunk p' q' hlast r hr
  have ⟨s, htr, hvp, hsub⟩ := hr
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [htr_sw, htr, List.drop_left]
  · rwa [← hsuc]
  · intro u x hx
    rw [← hsuc]
    exact hsub u x hx

private theorem varSwap_inv {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p' q' : VarPrikryCond U A) (hlast : p'.last = q'.last)
    (hsuc : p'.suc = q'.suc)
    (r : VarPrikryCond U A) (hr : varPrikryLe U A r p') :
    varSwap q' p' hlast.symm (varSwap p' q' hlast r hr)
      (varSwap_mem p' q' hlast hsuc r hr) = r := by
  have htr_eq : fullTrunk (varSwap q' p' hlast.symm (varSwap p' q' hlast r hr)
      (varSwap_mem p' q' hlast hsuc r hr)) = fullTrunk r := by
    rw [varSwap_fullTrunk, varSwap_fullTrunk, List.drop_left]
    have ⟨s, htr, _, _⟩ := hr
    rw [htr, List.drop_left]
  obtain ⟨hinit, hlst⟩ := snoc_inj htr_eq
  exact varPrikryCond_ext hinit hlst rfl

private theorem varSwap_le {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p' q' : VarPrikryCond U A) (hlast : p'.last = q'.last)
    (r₁ r₂ : VarPrikryCond U A)
    (hr₁ : varPrikryLe U A r₁ p') (hr₂ : varPrikryLe U A r₂ p')
    (hle : varPrikryLe U A r₁ r₂) :
    varPrikryLe U A (varSwap p' q' hlast r₁ hr₁) (varSwap p' q' hlast r₂ hr₂) := by
  have hsw₁ := varSwap_fullTrunk p' q' hlast r₁ hr₁
  have hsw₂ := varSwap_fullTrunk p' q' hlast r₂ hr₂
  have ⟨s₁, htr₁, _, _⟩ := hr₁
  have ⟨s₂, htr₂, _, _⟩ := hr₂
  obtain ⟨u, htru, hvp, hsub⟩ := hle
  refine ⟨u, ?_, hvp, hsub⟩
  rw [hsw₁, hsw₂, htr₁, htr₂, List.drop_left, List.drop_left, List.append_assoc]
  have hs : s₁ = s₂ ++ u := by
    apply List.append_cancel_left (as := fullTrunk p')
    rw [← List.append_assoc, ← htr₁, ← htr₂]
    exact htru
  rw [hs]

private theorem varPrikry_part {K : Type} (U : K → FilterOn K) (A : K → K → Prop) :
    ∃ F : ForcingPoset (VarPrikryCond U A),
      (∀ p' p, F.le p' p ↔ varPrikryLe U A p' p) ∧
      (∀ p q : VarPrikryCond U A, p.last = q.last →
        ∃ p' q', F.le p' p ∧ F.le q' q ∧ Nonempty (ConeIso F p' q')) := by
  refine ⟨varPrikryPoset U A, fun _ _ => Iff.rfl, ?_⟩
  intro p q hlast
  let commonSuc : List K → K → Prop := fun s x => p.suc s x ∧ q.suc s x
  have hmem_p : ∀ s, (U (lastOf p.last s)).mem (commonSuc s) := fun s =>
    (U (lastOf p.last s)).inter _ _ (p.hsuc_mem s) (hlast ▸ q.hsuc_mem s)
  have hmem_q : ∀ s, (U (lastOf q.last s)).mem (commonSuc s) := fun s =>
    hlast ▸ hmem_p s
  let p' : VarPrikryCond U A :=
    ⟨p.init, p.last, commonSuc, hmem_p, fun s x hx => p.hsuc_sub s x hx.1⟩
  let q' : VarPrikryCond U A :=
    ⟨q.init, q.last, commonSuc, hmem_q, fun s x hx => q.hsuc_sub s x hx.2⟩
  have hp' : varPrikryLe U A p' p :=
    ⟨[], (List.append_nil (fullTrunk p)).symm, trivial, fun _ _ hx => hx.1⟩
  have hq' : varPrikryLe U A q' q :=
    ⟨[], (List.append_nil (fullTrunk q)).symm, trivial, fun _ _ hx => hx.2⟩
  refine ⟨p', q', hp', hq', ⟨?_⟩⟩
  refine
    { toFun := fun x => ⟨varSwap p' q' hlast x.1 x.2, varSwap_mem p' q' hlast rfl x.1 x.2⟩
      invFun := fun y => ⟨varSwap q' p' hlast.symm y.1 y.2, varSwap_mem q' p' hlast.symm rfl y.1 y.2⟩
      left_inv := fun x => Subtype.ext (varSwap_inv p' q' hlast rfl x.1 x.2)
      right_inv := fun y => Subtype.ext (varSwap_inv q' p' hlast.symm rfl y.1 y.2)
      map_le_iff := fun x y => ⟨fun h => ?_, fun h => varSwap_le p' q' hlast x.1 y.1 x.2 y.2 h⟩ }
  have hback := varSwap_le q' p' hlast.symm
    (varSwap p' q' hlast x.1 x.2) (varSwap p' q' hlast y.1 y.2)
    (varSwap_mem p' q' hlast rfl x.1 x.2)
    (varSwap_mem p' q' hlast rfl y.1 y.2) h
  rwa [varSwap_inv p' q' hlast rfl x.1 x.2,
    varSwap_inv p' q' hlast rfl y.1 y.2] at hback

private theorem validPath_reachable {K : Type} (A : K → K → Prop)
    (a : K) (suc : List K → K → Prop)
    (hsub : ∀ u x, suc u x → A (lastOf a u) x)
    (s : List K) (hs : ValidPath suc s) :
    Reachable A a (lastOf a s) := by
  induction s generalizing a suc with
  | nil => exact Reachable.refl a
  | cons x xs ih =>
    exact Reachable.step (hsub [] x hs.1)
      (ih x (fun u => suc (x :: u)) (fun u y hy => hsub (x :: u) y hy) hs.2)

private theorem varPrikry_reachable {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
    (p' p : VarPrikryCond U A) (hle : varPrikryLe U A p' p) :
    Reachable A p.last p'.last := by
  obtain ⟨s, htr, hvp, _⟩ := hle
  rw [fullTrunk_eq_last htr]
  exact validPath_reachable A p.last p.suc p.hsuc_sub s hvp

private theorem reachable_cases_last {K : Type} {A : K → K → Prop} {i k : K}
    (h : Reachable A i k) : i = k ∨ ∃ b, Reachable A i b ∧ A b k := by
  induction h with
  | refl a => exact Or.inl rfl
  | @step a b c hab hbc ih =>
    rcases ih with rfl | ⟨d, hbd, hdc⟩
    · exact Or.inr ⟨a, Reachable.refl a, hab⟩
    · exact Or.inr ⟨d, Reachable.step hab hbd, hdc⟩

private theorem reachable_comparable_le (A : Nat → Nat → Prop)
    (hdisj : ∀ i j x, A i x → A j x → i = j)
    (hinc : ∀ i x, A i x → i < x) :
    ∀ m k, k ≤ m → ∀ i j, Reachable A i k → Reachable A j k →
      Reachable A i j ∨ Reachable A j i := by
  intro m
  induction m with
  | zero =>
    intro k hk i j hik hjk
    rcases reachable_cases_last hik with rfl | ⟨b, _, hbk⟩
    · exact Or.inr hjk
    · exact False.elim (Nat.not_lt_zero b (Nat.lt_of_lt_of_le (hinc b k hbk) hk))
  | succ m ih =>
    intro k hk i j hik hjk
    rcases reachable_cases_last hik with rfl | ⟨b₁, hib₁, hb₁k⟩
    · exact Or.inr hjk
    · rcases reachable_cases_last hjk with rfl | ⟨b₂, hjb₂, hb₂k⟩
      · exact Or.inl hik
      · have heq : b₁ = b₂ := hdisj b₁ b₂ k hb₁k hb₂k
        subst heq
        have hb₁m : b₁ ≤ m := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hinc b₁ k hb₁k) hk)
        exact ih b₁ hb₁m i j hib₁ hjb₂

private theorem reachable_comparable (A : Nat → Nat → Prop)
    (hdisj : ∀ i j x, A i x → A j x → i = j)
    (hinc : ∀ i x, A i x → i < x)
    (i j k : Nat) (hik : Reachable A i k) (hjk : Reachable A j k) :
    Reachable A i j ∨ Reachable A j i :=
  reachable_comparable_le A hdisj hinc k k (Nat.le_refl k) i j hik hjk

private theorem reachable_le_of_inc {A : Nat → Nat → Prop}
    (hinc : ∀ i x, A i x → i < x) {i j : Nat} (h : Reachable A i j) : i ≤ j := by
  induction h with
  | refl a => exact Nat.le_refl a
  | step hab _ ih => exact Nat.le_trans (Nat.le_of_lt (hinc _ _ hab)) ih

private theorem incomparable_roots_obstruction (U : Nat → FilterOn Nat)
    (p q : VarPrikryCond U (fun i x => x = 2 * i + 2))
    (hp : p.last = 0) (hq : q.last = 1) :
    ¬ ∃ p' q', varPrikryLe U (fun i x => x = 2 * i + 2) p' p ∧
      varPrikryLe U (fun i x => x = 2 * i + 2) q' q ∧ p'.last = q'.last := by
  intro ⟨p', q', hp', hq', heq⟩
  let A : Nat → Nat → Prop := fun i x => x = 2 * i + 2
  have hdisj : ∀ i j x, A i x → A j x → i = j := by
    intro i j x hi hj
    have h1 : 2 * i + 2 = 2 * j + 2 := hi.symm.trans hj
    have h2 : 2 * i = 2 * j := Nat.add_right_cancel h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) h2
  have hinc : ∀ i x, A i x → i < x := by
    intro i x hx
    rw [hx]
    have h2i : i ≤ 2 * i := by
      rw [Nat.two_mul]
      exact Nat.le_add_right i i
    exact Nat.lt_of_le_of_lt h2i (Nat.lt_succ_of_le (Nat.le_succ (2 * i)))
  have h0k : Reachable A 0 p'.last := hp ▸ varPrikry_reachable U A p' p hp'
  have h1k : Reachable A 1 p'.last := heq ▸ hq ▸ varPrikry_reachable U A q' q hq'
  rcases reachable_comparable A hdisj hinc 0 1 p'.last h0k h1k with h01 | h10
  · cases h01 with
    | @step _ b _ h0b hb1 =>
      have hb : b = 2 := h0b
      rw [hb] at hb1
      exact Nat.not_succ_le_self 1 (reachable_le_of_inc hinc hb1)
  · exact Nat.not_succ_le_zero 0 (reachable_le_of_inc hinc h10)

end OMA.S_mo_219659

theorem OMA.solution : type_of% @OMA.S_mo_219659.main :=
  ⟨fun F T hhom hdown hclose hinv hex =>
     OMA.S_mo_219659.coneHomog_zero_one F T hhom hdown hclose hinv hex,
   fun U => OMA.S_mo_219659.prikry_part U,
   fun U A => OMA.S_mo_219659.varPrikry_part U A,
   ⟨fun U A p' p h => OMA.S_mo_219659.varPrikry_reachable U A p' p h,
    OMA.S_mo_219659.reachable_comparable,
    OMA.S_mo_219659.incomparable_roots_obstruction⟩⟩
