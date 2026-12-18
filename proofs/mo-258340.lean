import OMAStatements.S_mo_258340

/-!
# Proof of MO 258340: The Cone Property in the Enumeration Degrees

Proves the main theorem from first principles:
- Part 1: Enumeration reducibility preorder (`EnumLe` refl/trans via `Nat.Partrec.Code`),
  exact least upper bound property of `eJoin`, and `EnumInv`/`BorelSet` for `TotalDeg`.
- Part 2: Cofinality of `TotalDeg` (`A ≤_e A ⊕ Aᶜ ∈ TOT`), cofinality of `TotalDegᶜ`
  via Medvedev's (1955) finite-extension diagonalization, and failure of the Borel cone
  property in the enumeration degrees and every nonempty upward-closed invariant class.
- Part 3: Structural and ultrafilter properties of cofinal non-total substructures `𝒜`.
-/

open OMA.S_mo_258340

section Helpers

/-! ### Section 1: Primitive Recursive Code Construction -/

private lemma exists_code_of_primrec₂ {p : ℕ → ℕ → Bool} (hp : Primrec₂ p) :
    ∃ e : Nat.Partrec.Code, ∀ a : ℕ,
      (∃ s : ℕ, (e.evaln s a).isSome) ↔ ∃ w : ℕ, p a w = true := by
  have hpart : Partrec (fun x : ℕ × ℕ => Part.some (p x.1 x.2)) :=
    (Partrec.some.comp hp.to_comp.partrec)
  have hrfind : Partrec (fun a : ℕ => Nat.rfind (fun w => Part.some (p a w))) :=
    Partrec.rfind hpart
  have hnat : Nat.Partrec (fun a : ℕ => Nat.rfind (fun w => Part.some (p a w))) :=
    Partrec.nat_iff.mp hrfind
  rcases Nat.Partrec.Code.exists_code.mp hnat with ⟨e, he⟩
  refine ⟨e, fun a => ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    rcases Option.isSome_iff_exists.mp hs with ⟨v, hv⟩
    have hmem : v ∈ e.eval a := Nat.Partrec.Code.evaln_sound hv
    rw [he] at hmem
    have hdom : (Nat.rfind (fun w => Part.some (p a w))).Dom := Part.dom_iff_mem.mpr ⟨v, hmem⟩
    rcases Nat.rfind_dom.mp hdom with ⟨w, hw, _⟩
    exact ⟨w, by simpa using hw⟩
  · rintro ⟨w, hw⟩
    have hdom : (Nat.rfind (fun w => Part.some (p a w))).Dom :=
      Nat.rfind_dom.mpr ⟨w, by simpa using hw, fun _ => trivial⟩
    have hdom' : (e.eval a).Dom := by
      rw [he]
      exact hdom
    rcases Part.dom_iff_mem.mp hdom' with ⟨v, hv⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hv with ⟨s, hs⟩
    exact ⟨s, Option.isSome_iff_exists.mpr ⟨v, hs⟩⟩

private lemma primrec_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => by cases f a <;> rfl

private lemma primrec_bool_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => by cases f a <;> rfl

private lemma primrec_decide_eq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private lemma primrec_list_mem : Primrec₂ (fun (x : ℕ) (l : List ℕ) => decide (x ∈ l)) := by
  have h : Primrec₂ (fun (x : ℕ) (l : List ℕ) => l.any (fun y => decide (x = y))) := by
    have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (sb : Bool × ℕ) => sb.1 || decide (p.1 = sb.2)) :=
      primrec_bool_or (Primrec.fst.comp Primrec.snd)
        (primrec_decide_eq (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    have h2 := Primrec.list_foldl (f := fun p : ℕ × List ℕ => p.2)
      (g := fun _ : ℕ × List ℕ => false) Primrec.snd (Primrec.const false) hstep
    refine h2.of_eq fun ⟨x, l⟩ => ?_
    change l.foldl (fun acc y => acc || decide (x = y)) false = l.any (fun y => decide (x = y))
    have hfold : ∀ (init : Bool) (xs : List ℕ),
        xs.foldl (fun acc y => acc || decide (x = y)) init =
          (init || xs.any (fun y => decide (x = y))) := by
      intro init xs
      induction xs generalizing init with
      | nil => simp
      | cons hd tl ih =>
        simp [List.foldl, List.any, ih, Bool.or_assoc]
    simpa using hfold false l
  refine h.of_eq fun x l => ?_
  by_cases hx : x ∈ l
  · simp only [hx, decide_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨x, hx, rfl⟩
  · simp only [hx, decide_false, Bool.eq_false_iff, ne_eq, List.any_eq_true, decide_eq_true_eq]
    rintro ⟨y, hy, rfl⟩
    exact hx hy

private lemma primrec_list_subset :
    Primrec₂ (fun (l₁ l₂ : List ℕ) => l₁.all (fun x => decide (x ∈ l₂))) := by
  have hstep : Primrec₂ (fun (p : List ℕ × List ℕ) (sb : Bool × ℕ) => sb.1 && decide (sb.2 ∈ p.2)) :=
    primrec_bool_and (Primrec.fst.comp Primrec.snd)
      (primrec_list_mem.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  have h := Primrec.list_foldl (f := fun p : List ℕ × List ℕ => p.1)
    (g := fun _ : List ℕ × List ℕ => true) Primrec.fst (Primrec.const true) hstep
  refine h.of_eq fun ⟨l₁, l₂⟩ => ?_
  change l₁.foldl (fun acc x => acc && decide (x ∈ l₂)) true = l₁.all (fun x => decide (x ∈ l₂))
  have hfold : ∀ (init : Bool) (xs : List ℕ),
      xs.foldl (fun acc x => acc && decide (x ∈ l₂)) init =
        (init && xs.all (fun x => decide (x ∈ l₂))) := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons hd tl ih =>
      simp [List.foldl, List.all, ih, Bool.and_assoc]
  simpa using hfold true l₁

private lemma primrec_decode_list : Primrec (fun n : ℕ => (Encodable.decode (α := List ℕ) n).getD []) := by
  have hd : Primrec (Encodable.decode (α := List ℕ)) := Primrec.decode
  exact (Primrec.option_casesOn hd (Primrec.const ([] : List ℕ)) Primrec₂.right).of_eq fun n => by
    cases Encodable.decode (α := List ℕ) n <;> rfl

/-! ### Section 2: Enumeration Reducibility Preorder and Join -/

private lemma enumLe_refl (A : Set ℕ) : EnumLe A A := by
  let p : ℕ → ℕ → Bool := fun a _ =>
    decide (a.unpair.2 = Encodable.encode [a.unpair.1])
  have hp : Primrec₂ p := by
    have h1 : Primrec (fun x : ℕ × ℕ => x.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have h2 : Primrec (fun x : ℕ × ℕ => Encodable.encode [x.1.unpair.1]) :=
      Primrec.encode.comp
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.const []))
    exact primrec_decide_eq h1 h2
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext n
  simp only [enumOp, Set.mem_ofPred_eq]
  constructor
  · intro hn
    have hpw : ∃ w, p (Nat.pair n (Encodable.encode [n])) w = true :=
      ⟨0, by simp [p]⟩
    rcases (he _).mpr hpw with ⟨s, hs⟩
    exact ⟨s, [n], hs, fun m hm => by simp only [List.mem_singleton] at hm; simpa [hm] using hn⟩
  · rintro ⟨s, D, hs, hD⟩
    have hpw : ∃ w, p (Nat.pair n (Encodable.encode D)) w = true := (he _).mp ⟨s, hs⟩
    rcases hpw with ⟨_, hw⟩
    simp only [p, Nat.unpair_pair, decide_eq_true_eq] at hw
    have hDeq : D = [n] := Encodable.encode_injective hw
    subst hDeq
    exact hD n (by simp)

private lemma enumLe_trans {A B C : Set ℕ} (hAB : EnumLe A B) (hBC : EnumLe B C) :
    EnumLe A C := by
  rcases hAB with ⟨e₁, rfl⟩
  rcases hBC with ⟨e₂, rfl⟩
  let decL : ℕ → List ℕ := fun n => (Encodable.decode (α := List ℕ) n).getD []
  let checkItem : List ℕ → ℕ → Bool := fun D t =>
    let m := t.unpair.1
    let s_m := t.unpair.2.unpair.1
    let D_m := decL t.unpair.2.unpair.2
    (e₂.evaln s_m (Nat.pair m (Encodable.encode D_m))).isSome &&
      D_m.all (fun x => decide (x ∈ D))
  let p : ℕ → ℕ → Bool := fun a w =>
    let n := a.unpair.1
    let D := decL a.unpair.2
    let s₁ := w.unpair.1
    let ws := decL w.unpair.2
    let D₁ := ws.map (fun t => t.unpair.1)
    (e₁.evaln s₁ (Nat.pair n (Encodable.encode D₁))).isSome &&
      ws.all (fun t => checkItem D t)
  have hcheck : Primrec₂ checkItem := by
    have hm : Primrec (fun q : List ℕ × ℕ => q.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hsm : Primrec (fun q : List ℕ × ℕ => q.2.unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hDm : Primrec (fun q : List ℕ × ℕ => decL q.2.unpair.2.unpair.2) :=
      primrec_decode_list.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
    have hev : Primrec (fun q : List ℕ × ℕ =>
        (e₂.evaln q.2.unpair.2.unpair.1
          (Nat.pair q.2.unpair.1 (Encodable.encode (decL q.2.unpair.2.unpair.2)))).isSome) := by
      have harg : Primrec (fun q : List ℕ × ℕ =>
          Nat.pair q.2.unpair.1 (Encodable.encode (decL q.2.unpair.2.unpair.2))) :=
        Primrec₂.natPair.comp hm (Primrec.encode.comp hDm)
      have hevaln := Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair hsm (Primrec.const e₂)) harg)
      exact Primrec.option_isSome.comp hevaln
    have hsub : Primrec (fun q : List ℕ × ℕ =>
        (decL q.2.unpair.2.unpair.2).all (fun x => decide (x ∈ q.1))) :=
      primrec_list_subset.comp hDm Primrec.fst
    exact primrec_bool_and hev hsub
  have hall : Primrec₂ (fun (D : List ℕ) (ws : List ℕ) => ws.all (fun t => checkItem D t)) := by
    have hstep : Primrec₂ (fun (q : List ℕ × List ℕ) (sb : Bool × ℕ) => sb.1 && checkItem q.1 sb.2) :=
      primrec_bool_and (Primrec.fst.comp Primrec.snd)
        (hcheck.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    have h := Primrec.list_foldl (f := fun q : List ℕ × List ℕ => q.2)
      (g := fun _ : List ℕ × List ℕ => true) Primrec.snd (Primrec.const true) hstep
    refine h.of_eq fun ⟨D, ws⟩ => ?_
    change ws.foldl (fun acc t => acc && checkItem D t) true = ws.all (fun t => checkItem D t)
    have hfold : ∀ (init : Bool) (xs : List ℕ),
        xs.foldl (fun acc t => acc && checkItem D t) init =
          (init && xs.all (fun t => checkItem D t)) := by
      intro init xs
      induction xs generalizing init with
      | nil => simp
      | cons hd tl ih =>
        simp [List.foldl, List.all, ih, Bool.and_assoc]
    simpa using hfold true ws
  have hp : Primrec₂ p := by
    have hn : Primrec (fun q : ℕ × ℕ => q.1.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hD : Primrec (fun q : ℕ × ℕ => decL q.1.unpair.2) :=
      primrec_decode_list.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
    have hs1 : Primrec (fun q : ℕ × ℕ => q.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hws : Primrec (fun q : ℕ × ℕ => decL q.2.unpair.2) :=
      primrec_decode_list.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
    have hD1 : Primrec (fun q : ℕ × ℕ => (decL q.2.unpair.2).map (fun t => t.unpair.1)) :=
      Primrec.list_map hws (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have hev1 : Primrec (fun q : ℕ × ℕ =>
        (e₁.evaln q.2.unpair.1
          (Nat.pair q.1.unpair.1
            (Encodable.encode ((decL q.2.unpair.2).map (fun t => t.unpair.1))))).isSome) := by
      have harg : Primrec (fun q : ℕ × ℕ =>
          Nat.pair q.1.unpair.1
            (Encodable.encode ((decL q.2.unpair.2).map (fun t => t.unpair.1)))) :=
        Primrec₂.natPair.comp hn (Primrec.encode.comp hD1)
      have hevaln := Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair hs1 (Primrec.const e₁)) harg)
      exact Primrec.option_isSome.comp hevaln
    exact primrec_bool_and hev1 (hall.comp hD hws)
  rcases exists_code_of_primrec₂ hp with ⟨e₃, he₃⟩
  refine ⟨e₃, ?_⟩
  ext n
  simp only [enumOp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s₁, D₁, hs₁, hD₁⟩
    have hbuild : ∀ (L : List ℕ), (∀ m ∈ L, ∃ (s_m : ℕ) (D_m : List ℕ),
        (e₂.evaln s_m (Nat.pair m (Encodable.encode D_m))).isSome ∧ ∀ x ∈ D_m, x ∈ C) →
        ∃ (ws : List ℕ) (D : List ℕ),
          ws.map (fun t => t.unpair.1) = L ∧
          (∀ x ∈ D, x ∈ C) ∧
          ws.all (fun t => checkItem D t) = true := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨[], [], rfl, (fun _ h => by cases h), rfl⟩
      | cons hd tl ih =>
        intro hL
        rcases hL hd (by simp) with ⟨s_hd, D_hd, hshd, hDhd⟩
        rcases ih (fun m hm => hL m (by simp [hm])) with ⟨ws, D, hmap, hDC, hws⟩
        refine ⟨Nat.pair hd (Nat.pair s_hd (Encodable.encode D_hd)) :: ws, D_hd ++ D, ?_, ?_, ?_⟩
        · simp [hmap]
        · intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hDhd x hx1
          · exact hDC x hx2
        · simp only [List.all_cons, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · simp only [checkItem, decL, Nat.unpair_pair, Encodable.encodek, Option.getD_some,
              Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
            exact ⟨hshd, fun x hx => List.mem_append_left D hx⟩
          · rw [List.all_eq_true] at hws ⊢
            intro t ht
            have hct := hws t ht
            simp only [checkItem, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hct ⊢
            exact ⟨hct.1, fun x hx => List.mem_append_right D_hd (hct.2 x hx)⟩
    rcases hbuild D₁ hD₁ with ⟨ws, D, hmap, hDC, hws⟩
    have hpw : p (Nat.pair n (Encodable.encode D)) (Nat.pair s₁ (Encodable.encode ws)) = true := by
      simp only [p, decL, Nat.unpair_pair, Encodable.encodek, Option.getD_some,
        Bool.and_eq_true, hmap]
      exact ⟨hs₁, hws⟩
    rcases (he₃ _).mpr ⟨Nat.pair s₁ (Encodable.encode ws), hpw⟩ with ⟨s, hs⟩
    exact ⟨s, D, hs, hDC⟩
  · rintro ⟨s, D, hs, hDC⟩
    rcases (he₃ _).mp ⟨s, hs⟩ with ⟨w, hw⟩
    simp only [p, decL, Nat.unpair_pair, Encodable.encodek, Option.getD_some,
      Bool.and_eq_true, List.all_eq_true] at hw
    rcases hw with ⟨hs₁, hallw⟩
    refine ⟨w.unpair.1, (decL w.unpair.2).map (fun t => t.unpair.1), hs₁, ?_⟩
    intro m hm
    rcases List.mem_map.mp hm with ⟨t, ht, rfl⟩
    have hct := hallw t ht
    simp only [checkItem, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hct
    exact ⟨t.unpair.2.unpair.1, decL t.unpair.2.unpair.2, hct.1, fun x hx => hDC x (hct.2 x hx)⟩

private lemma enumLe_eJoin_left (A B : Set ℕ) : EnumLe A (eJoin A B) := by
  let p : ℕ → ℕ → Bool := fun a _ =>
    decide (a.unpair.2 = Encodable.encode [2 * a.unpair.1])
  have hp : Primrec₂ p := by
    have h1 : Primrec (fun x : ℕ × ℕ => x.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have h2 : Primrec (fun x : ℕ × ℕ => Encodable.encode [2 * x.1.unpair.1]) :=
      Primrec.encode.comp
        (Primrec.list_cons.comp
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.const []))
    exact primrec_decide_eq h1 h2
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext n
  simp only [enumOp, Set.mem_ofPred_eq]
  constructor
  · intro hn
    rcases (he (Nat.pair n (Encodable.encode [2 * n]))).mpr ⟨0, by simp [p]⟩ with ⟨s, hs⟩
    refine ⟨s, [2 * n], hs, fun m hm => ?_⟩
    simp only [List.mem_singleton] at hm
    subst hm
    exact Or.inl ⟨by omega, by simpa using hn⟩
  · rintro ⟨s, D, hs, hD⟩
    rcases (he _).mp ⟨s, hs⟩ with ⟨_, hw⟩
    simp only [p, Nat.unpair_pair, decide_eq_true_eq] at hw
    have hDeq : D = [2 * n] := Encodable.encode_injective hw
    subst hDeq
    have hm := hD (2 * n) (by simp)
    rcases hm with ⟨_, hA⟩ | ⟨hodd, _⟩
    · simpa using hA
    · omega

private lemma enumLe_eJoin_right (A B : Set ℕ) : EnumLe B (eJoin A B) := by
  let p : ℕ → ℕ → Bool := fun a _ =>
    decide (a.unpair.2 = Encodable.encode [2 * a.unpair.1 + 1])
  have hp : Primrec₂ p := by
    have h1 : Primrec (fun x : ℕ × ℕ => x.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have h2 : Primrec (fun x : ℕ × ℕ => Encodable.encode [2 * x.1.unpair.1 + 1]) :=
      Primrec.encode.comp
        (Primrec.list_cons.comp
          (Primrec.succ.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
          (Primrec.const []))
    exact primrec_decide_eq h1 h2
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext n
  simp only [enumOp, Set.mem_ofPred_eq]
  constructor
  · intro hn
    rcases (he (Nat.pair n (Encodable.encode [2 * n + 1]))).mpr ⟨0, by simp [p]⟩ with ⟨s, hs⟩
    refine ⟨s, [2 * n + 1], hs, fun m hm => ?_⟩
    simp only [List.mem_singleton] at hm
    subst hm
    have hdiv : (2 * n + 1) / 2 = n := by omega
    exact Or.inr ⟨by omega, by rwa [hdiv]⟩
  · rintro ⟨s, D, hs, hD⟩
    rcases (he _).mp ⟨s, hs⟩ with ⟨_, hw⟩
    simp only [p, Nat.unpair_pair, decide_eq_true_eq] at hw
    have hDeq : D = [2 * n + 1] := Encodable.encode_injective hw
    subst hDeq
    have hm := hD (2 * n + 1) (by simp)
    rcases hm with ⟨heven, _⟩ | ⟨_, hB⟩
    · omega
    · have hdiv : (2 * n + 1) / 2 = n := by omega
      rwa [hdiv] at hB

private lemma enumLe_eJoin_lub {A B C : Set ℕ} (hAC : EnumLe A C) (hBC : EnumLe B C) :
    EnumLe (eJoin A B) C := by
  rcases hAC with ⟨e₁, rfl⟩
  rcases hBC with ⟨e₂, rfl⟩
  let p : ℕ → ℕ → Bool := fun a w =>
    if a.unpair.1.bodd then
      (e₂.evaln w (Nat.pair a.unpair.1.div2 a.unpair.2)).isSome
    else
      (e₁.evaln w (Nat.pair a.unpair.1.div2 a.unpair.2)).isSome
  have hp : Primrec₂ p := by
    have hk : Primrec (fun q : ℕ × ℕ => q.1.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hd : Primrec (fun q : ℕ × ℕ => q.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have harg : Primrec (fun q : ℕ × ℕ => Nat.pair q.1.unpair.1.div2 q.1.unpair.2) :=
      Primrec₂.natPair.comp (Primrec.nat_div2.comp hk) hd
    have hev1 : Primrec (fun q : ℕ × ℕ =>
        (e₁.evaln q.2 (Nat.pair q.1.unpair.1.div2 q.1.unpair.2)).isSome) :=
      Primrec.option_isSome.comp
        (Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const e₁)) harg))
    have hev2 : Primrec (fun q : ℕ × ℕ =>
        (e₂.evaln q.2 (Nat.pair q.1.unpair.1.div2 q.1.unpair.2)).isSome) :=
      Primrec.option_isSome.comp
        (Nat.Partrec.Code.primrec_evaln.comp
          (Primrec.pair (Primrec.pair Primrec.snd (Primrec.const e₂)) harg))
    exact (Primrec.cond (Primrec.nat_bodd.comp hk) hev2 hev1).of_eq fun ⟨a, w⟩ => by
      cases hb : a.unpair.1.bodd <;> simp [p, hb]
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext k
  simp only [eJoin, enumOp, Set.mem_ofPred_eq]
  have hbodd : k.bodd = false ↔ k % 2 = 0 := by
    rw [Nat.mod_two_of_bodd]
    cases k.bodd <;> simp
  have hboddT : k.bodd = true ↔ k % 2 = 1 := by
    rw [Nat.mod_two_of_bodd]
    cases k.bodd <;> simp
  constructor
  · rintro (⟨h0, ⟨s, D, hs, hD⟩⟩ | ⟨h1, ⟨s, D, hs, hD⟩⟩)
    · have hf : k.bodd = false := hbodd.mpr h0
      have hpw : p (Nat.pair k (Encodable.encode D)) s = true := by
        simp [p, hf, Nat.div2_val, hs]
      rcases (he _).mpr ⟨s, hpw⟩ with ⟨s', hs'⟩
      exact ⟨s', D, hs', hD⟩
    · have ht : k.bodd = true := hboddT.mpr h1
      have hpw : p (Nat.pair k (Encodable.encode D)) s = true := by
        simp [p, ht, Nat.div2_val, hs]
      rcases (he _).mpr ⟨s, hpw⟩ with ⟨s', hs'⟩
      exact ⟨s', D, hs', hD⟩
  · rintro ⟨s, D, hs, hD⟩
    rcases (he _).mp ⟨s, hs⟩ with ⟨w, hw⟩
    cases hb : k.bodd with
    | false =>
      simp only [p, Nat.unpair_pair, hb, Bool.false_eq_true, ↓reduceIte, Nat.div2_val] at hw
      exact Or.inl ⟨hbodd.mp hb, w, D, hw, hD⟩
    | true =>
      simp only [p, Nat.unpair_pair, hb, ↓reduceIte, Nat.div2_val] at hw
      exact Or.inr ⟨hboddT.mp hb, w, D, hw, hD⟩

/-! ### Section 3: Total Degrees and Borel Complexity -/

private lemma enumEquiv_trans {A B C : Set ℕ} (h1 : EnumEquiv A B) (h2 : EnumEquiv B C) :
    EnumEquiv A C :=
  ⟨enumLe_trans h1.1 h2.1, enumLe_trans h2.2 h1.2⟩

private lemma enumEquiv_symm {A B : Set ℕ} (h : EnumEquiv A B) : EnumEquiv B A :=
  ⟨h.2, h.1⟩

private lemma enumInv_totalDeg : EnumInv TotalDeg := by
  intro A B hAB
  constructor
  · rintro ⟨C, hAC, hCc⟩
    exact ⟨C, enumEquiv_trans (enumEquiv_symm hAB) hAC, hCc⟩
  · rintro ⟨C, hBC, hCc⟩
    exact ⟨C, enumEquiv_trans hAB hBC, hCc⟩

private lemma totalDeg_empty : TotalDeg ∅ := by
  refine ⟨∅, ⟨enumLe_refl ∅, enumLe_refl ∅⟩, ?_⟩
  let p : ℕ → ℕ → Bool := fun a _ =>
    decide (a.unpair.2 = Encodable.encode ([] : List ℕ))
  have hp : Primrec₂ p :=
    primrec_decide_eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (Primrec.const (Encodable.encode ([] : List ℕ)))
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext n
  simp only [Set.compl_empty, Set.mem_univ, enumOp, Set.mem_ofPred_eq, true_iff]
  rcases (he (Nat.pair n (Encodable.encode ([] : List ℕ)))).mpr ⟨0, by simp [p]⟩ with ⟨s, hs⟩
  exact ⟨s, [], hs, fun _ h => by cases h⟩

private lemma totalDeg_eJoin_compl (A : Set ℕ) : TotalDeg (eJoin A Aᶜ) := by
  refine ⟨eJoin A Aᶜ, ⟨enumLe_refl _, enumLe_refl _⟩, ?_⟩
  let flip : ℕ → ℕ := fun k => if k.bodd then k - 1 else k + 1
  let p : ℕ → ℕ → Bool := fun a _ =>
    decide (a.unpair.2 = Encodable.encode [flip a.unpair.1])
  have hflip : Primrec flip :=
    (Primrec.cond Primrec.nat_bodd Primrec.pred Primrec.succ).of_eq fun k => by
      cases hb : k.bodd <;> simp [flip, hb]
  have hp : Primrec₂ p := by
    have h1 : Primrec (fun q : ℕ × ℕ => q.1.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have h2 : Primrec (fun q : ℕ × ℕ => Encodable.encode [flip q.1.unpair.1]) :=
      Primrec.encode.comp
        (Primrec.list_cons.comp
          (hflip.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
          (Primrec.const []))
    exact primrec_decide_eq h1 h2
  rcases exists_code_of_primrec₂ hp with ⟨e, he⟩
  refine ⟨e, ?_⟩
  ext k
  have hflip_mem : k ∈ (eJoin A Aᶜ)ᶜ ↔ flip k ∈ eJoin A Aᶜ := by
    simp only [Set.mem_compl_iff, eJoin, Set.mem_ofPred_eq, flip]
    cases hb : k.bodd with
    | false =>
      have h0 : k % 2 = 0 := by rw [Nat.mod_two_of_bodd, hb]; rfl
      have h1 : (k + 1) % 2 = 1 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp [h0, h1, hdiv]
    | true =>
      have h1 : k % 2 = 1 := by rw [Nat.mod_two_of_bodd, hb]; rfl
      have h0 : (k - 1) % 2 = 0 := by omega
      have hdiv : (k - 1) / 2 = k / 2 := by omega
      simp [h0, h1, hdiv]
  simp only [enumOp, Set.mem_ofPred_eq]
  rw [hflip_mem]
  constructor
  · intro hfk
    rcases (he (Nat.pair k (Encodable.encode [flip k]))).mpr ⟨0, by simp [p]⟩ with ⟨s, hs⟩
    exact ⟨s, [flip k], hs, fun m hm => by simp only [List.mem_singleton] at hm; simpa [hm] using hfk⟩
  · rintro ⟨s, D, hs, hD⟩
    rcases (he _).mp ⟨s, hs⟩ with ⟨_, hw⟩
    simp only [p, Nat.unpair_pair, decide_eq_true_eq] at hw
    have hDeq : D = [flip k] := Encodable.encode_injective hw
    subst hDeq
    exact hD (flip k) (by simp)

private lemma borelSet_univ : BorelSet Set.univ := by
  have h : (Set.univ : Set (Set ℕ)) = ⋃ i : ℕ, if i = 0 then { A | 0 ∈ A } else { A | 0 ∈ A }ᶜ := by
    ext A
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    by_cases h0 : 0 ∈ A
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by simpa using h0⟩
  rw [h]
  apply BorelSet.iUnion
  intro i
  split_ifs
  · exact BorelSet.basic 0
  · exact BorelSet.compl (BorelSet.basic 0)

private lemma borelSet_empty : BorelSet ∅ := by
  simpa using BorelSet.compl borelSet_univ

private lemma borelSet_union {S T : Set (Set ℕ)} (hS : BorelSet S) (hT : BorelSet T) :
    BorelSet (S ∪ T) := by
  have h : S ∪ T = ⋃ i : ℕ, if i = 0 then S else T := by
    ext A
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hA | hA)
      · exact ⟨0, by simpa using hA⟩
      · exact ⟨1, by simpa using hA⟩
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact Or.inl hi
      · exact Or.inr hi
  rw [h]
  apply BorelSet.iUnion
  intro i
  split_ifs <;> assumption

private lemma borelSet_inter {S T : Set (Set ℕ)} (hS : BorelSet S) (hT : BorelSet T) :
    BorelSet (S ∩ T) := by
  have h : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by
    ext A
    simp
  rw [h]
  exact BorelSet.compl (borelSet_union (BorelSet.compl hS) (BorelSet.compl hT))

private lemma borelSet_iInter {f : ℕ → Set (Set ℕ)} (hf : ∀ i, BorelSet (f i)) :
    BorelSet (⋂ i, f i) := by
  have h : (⋂ i, f i) = (⋃ i, (f i)ᶜ)ᶜ := by
    ext A
    simp
  rw [h]
  exact BorelSet.compl (BorelSet.iUnion fun i => BorelSet.compl (hf i))

private lemma borelSet_iUnion_encodable {α : Type*} [Encodable α]
    {f : α → Set (Set ℕ)} (hf : ∀ a, BorelSet (f a)) :
    BorelSet (⋃ a, f a) := by
  let g : ℕ → Set (Set ℕ) := fun n =>
    match Encodable.decode (α := α) n with
    | some a => f a
    | none => ∅
  have h : (⋃ a, f a) = ⋃ n, g n := by
    ext A
    simp only [Set.mem_iUnion, g]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨Encodable.encode a, by simpa [Encodable.encodek] using ha⟩
    · rintro ⟨n, hn⟩
      cases hd : Encodable.decode (α := α) n with
      | none => simp [hd] at hn
      | some a =>
        simp only [hd] at hn
        exact ⟨a, hn⟩
  rw [h]
  apply BorelSet.iUnion
  intro n
  simp only [g]
  cases Encodable.decode (α := α) n with
  | none => exact borelSet_empty
  | some a => exact hf a

private lemma borelSet_list_all {P : ℕ → Set (Set ℕ)} (hP : ∀ m, BorelSet (P m)) (D : List ℕ) :
    BorelSet { A : Set ℕ | ∀ m ∈ D, A ∈ P m } := by
  induction D with
  | nil =>
    have : { A : Set ℕ | ∀ m ∈ ([] : List ℕ), A ∈ P m } = Set.univ := by ext; simp
    rw [this]
    exact borelSet_univ
  | cons hd tl ih =>
    have : { A : Set ℕ | ∀ m ∈ hd :: tl, A ∈ P m } = P hd ∩ { A : Set ℕ | ∀ m ∈ tl, A ∈ P m } := by
      ext A
      simp
    rw [this]
    exact borelSet_inter (hP hd) ih

private lemma borelSet_enumOp_apply {e : Nat.Partrec.Code} {F : Set ℕ → Set ℕ}
    (hF : ∀ m : ℕ, BorelSet { A : Set ℕ | m ∈ F A }) (n : ℕ) :
    BorelSet { A : Set ℕ | n ∈ enumOp e (F A) } := by
  have h : { A : Set ℕ | n ∈ enumOp e (F A) } =
      ⋃ (p : ℕ × List ℕ),
        if (e.evaln p.1 (Nat.pair n (Encodable.encode p.2))).isSome then
          { A : Set ℕ | ∀ m ∈ p.2, m ∈ F A }
        else ∅ := by
    ext A
    simp only [enumOp, Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨s, D, hs, hD⟩
      exact ⟨s, D, by simpa [hs] using hD⟩
    · rintro ⟨s, D, h⟩
      split_ifs at h with hs
      · exact ⟨s, D, hs, h⟩
      · cases h
  rw [h]
  apply borelSet_iUnion_encodable
  rintro ⟨s, D⟩
  split_ifs
  · exact borelSet_list_all hF D
  · exact borelSet_empty

private lemma borelSet_setEq {F G : Set ℕ → Set ℕ}
    (hF : ∀ n, BorelSet { A | n ∈ F A }) (hG : ∀ n, BorelSet { A | n ∈ G A }) :
    BorelSet { A : Set ℕ | F A = G A } := by
  have h : { A : Set ℕ | F A = G A } =
      ⋂ n : ℕ, ({ A | n ∈ F A } ∩ { A | n ∈ G A }) ∪
        ({ A | n ∈ F A }ᶜ ∩ { A | n ∈ G A }ᶜ) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.ext_iff]
    constructor
    · intro hEq n
      by_cases hn : n ∈ F A
      · exact Or.inl ⟨hn, (hEq n).mp hn⟩
      · exact Or.inr ⟨hn, fun hg => hn ((hEq n).mpr hg)⟩
    · intro hAll n
      rcases hAll n with ⟨hf, hg⟩ | ⟨hf, hg⟩
      · exact ⟨fun _ => hg, fun _ => hf⟩
      · exact ⟨fun h => absurd h hf, fun h => absurd h hg⟩
  rw [h]
  refine borelSet_iInter fun n => ?_
  exact borelSet_union
    (borelSet_inter (hF n) (hG n))
    (borelSet_inter (BorelSet.compl (hF n)) (BorelSet.compl (hG n)))

private lemma borelSet_totalDeg : BorelSet TotalDeg := by
  have hEq : (TotalDeg : Set (Set ℕ)) =
      ⋃ (t : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code),
        ({ A : Set ℕ | A = enumOp t.1 (enumOp t.2.1 A) } ∩
         { A : Set ℕ | (enumOp t.2.1 A)ᶜ = enumOp t.2.2 (enumOp t.2.1 A) }) := by
    ext A
    change TotalDeg A ↔ A ∈ ⋃ (t : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code),
        ({ A : Set ℕ | A = enumOp t.1 (enumOp t.2.1 A) } ∩
         { A : Set ℕ | (enumOp t.2.1 A)ᶜ = enumOp t.2.2 (enumOp t.2.1 A) })
    simp only [TotalDeg, EnumEquiv, EnumLe, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨B, ⟨⟨e₁, h1⟩, ⟨e₂, h2⟩⟩, ⟨e₃, h3⟩⟩
      subst h2
      exact ⟨e₁, e₂, e₃, h1, h3⟩
    · rintro ⟨e₁, e₂, e₃, h1, h3⟩
      exact ⟨enumOp e₂ A, ⟨⟨e₁, h1⟩, ⟨e₂, rfl⟩⟩, ⟨e₃, h3⟩⟩
  rw [hEq]
  refine borelSet_iUnion_encodable fun ⟨e₁, e₂, e₃⟩ => ?_
  have hId : ∀ n, BorelSet { A : Set ℕ | n ∈ A } := fun n => BorelSet.basic n
  have hE2 : ∀ n, BorelSet { A : Set ℕ | n ∈ enumOp e₂ A } :=
    fun n => borelSet_enumOp_apply hId n
  have hE2c : ∀ n, BorelSet { A : Set ℕ | n ∈ (enumOp e₂ A)ᶜ } :=
    fun n => BorelSet.compl (hE2 n)
  have hE12 : ∀ n, BorelSet { A : Set ℕ | n ∈ enumOp e₁ (enumOp e₂ A) } :=
    fun n => borelSet_enumOp_apply hE2 n
  have hE32 : ∀ n, BorelSet { A : Set ℕ | n ∈ enumOp e₃ (enumOp e₂ A) } :=
    fun n => borelSet_enumOp_apply hE2 n
  exact borelSet_inter (borelSet_setEq hId hE12) (borelSet_setEq hE2c hE32)

/-! ### Section 4: Medvedev (1955) Non-Total Extension Construction -/

private lemma enumOp_mono {e : Nat.Partrec.Code} {B₁ B₂ : Set ℕ} (hsub : B₁ ⊆ B₂) :
    enumOp e B₁ ⊆ enumOp e B₂ := by
  rintro n ⟨s, D, hs, hD⟩
  exact ⟨s, D, hs, fun m hm => hsub (hD m hm)⟩

private def toSet (σ : List Bool) : Set ℕ :=
  { j | ∃ h : j < σ.length, σ[j] = true }

private def Extends (H : Set ℕ) (σ : List Bool) : Prop :=
  ∀ j (h : j < σ.length), j ∈ H ↔ σ[j] = true

private lemma toSet_subset_of_prefix {σ τ : List Bool} (h : σ <+: τ) :
    toSet σ ⊆ toSet τ := by
  rcases h with ⟨u, rfl⟩
  rintro j ⟨hj, htrue⟩
  refine ⟨Nat.lt_of_lt_of_le hj (by simp), ?_⟩
  simpa [List.getElem_append_left hj] using htrue

private lemma toSet_subset_of_extends {H : Set ℕ} {σ : List Bool} (h : Extends H σ) :
    toSet σ ⊆ H := by
  rintro j ⟨hj, htrue⟩
  exact (h j hj).mpr htrue

private lemma eJoin_mono_right {A H₁ H₂ : Set ℕ} (hsub : H₁ ⊆ H₂) :
    eJoin A H₁ ⊆ eJoin A H₂ := by
  rintro k (hL | ⟨h1, hR⟩)
  · exact Or.inl hL
  · exact Or.inr ⟨h1, hsub hR⟩

private lemma list_prefix_iff {σ τ : List Bool} :
    σ <+: τ ↔ ∃ hlen : σ.length ≤ τ.length, ∀ j (h : j < σ.length), σ[j] = τ[j]'(Nat.lt_of_lt_of_le h hlen) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨by simp, fun j hj => ?_⟩
    simp [List.getElem_append_left hj]
  · rintro ⟨hlen, hget⟩
    refine ⟨τ.drop σ.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      by_cases hj : j < σ.length
      · rw [List.getElem_append_left hj]
        exact hget j hj
      · rw [List.getElem_append_right (Nat.le_of_not_lt hj)]
        simp [Nat.add_sub_cancel' (Nat.le_of_not_lt hj)]

private noncomputable def truncTo (H : Set ℕ) (N : ℕ) : List Bool :=
  List.ofFn (fun i : Fin N => by classical exact decide (i.1 ∈ H))

private lemma extends_truncTo (H : Set ℕ) (N : ℕ) : Extends H (truncTo H N) := by
  intro j hj
  simp only [truncTo, List.length_ofFn] at hj
  simp only [truncTo, List.getElem_ofFn]
  classical
  simp

private lemma prefix_truncTo {H : Set ℕ} {σ : List Bool} (hExt : Extends H σ) {N : ℕ}
    (hN : σ.length ≤ N) : σ <+: truncTo H N := by
  rw [list_prefix_iff]
  refine ⟨by simpa [truncTo] using hN, fun j hj => ?_⟩
  have h1 := hExt j hj
  have h2 := extends_truncTo H N j (by simp [truncTo]; omega)
  cases hs : σ[j] <;> cases ht : (truncTo H N)[j]'(by simp [truncTo]; omega)
  · rfl
  · exact absurd (h1.mp (h2.mpr ht)) (by simp [hs])
  · exact absurd (h2.mp (h1.mpr hs)) (by simp [ht])
  · rfl

private lemma finitary_enumOp {A H : Set ℕ} {σ : List Bool} (hExt : Extends H σ)
    {e : Nat.Partrec.Code} {y : ℕ} (hy : y ∈ enumOp e (eJoin A H)) :
    ∃ τ : List Bool, σ <+: τ ∧ Extends H τ ∧ y ∈ enumOp e (eJoin A (toSet τ)) := by
  rcases hy with ⟨s, D, hs, hD⟩
  let N := max σ.length (D.foldl max 0 + 1)
  have hNσ : σ.length ≤ N := le_max_left _ _
  have hND : ∀ m ∈ D, m < N := by
    have hfold : ∀ (init : ℕ) (xs : List ℕ), init ≤ xs.foldl max init ∧ ∀ x ∈ xs, x ≤ xs.foldl max init := by
      intro init xs
      induction xs generalizing init with
      | nil => exact ⟨le_refl _, fun _ h => by cases h⟩
      | cons hd tl ih =>
        have h1 := ih (max init hd)
        refine ⟨le_trans (le_max_left _ _) h1.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (le_max_right _ _) h1.1
        · exact h1.2 x htl
    intro m hm
    have hle := (hfold 0 D).2 m hm
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  refine ⟨truncTo H N, prefix_truncTo hExt hNσ, extends_truncTo H N, s, D, hs, fun m hm => ?_⟩
  rcases hD m hm with hL | ⟨hodd, hH⟩
  · exact Or.inl hL
  · refine Or.inr ⟨hodd, ?_⟩
    have hlt : m / 2 < (truncTo H N).length := by
      simp only [truncTo, List.length_ofFn]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self m 2) (hND m hm)
    exact ⟨hlt, (extends_truncTo H N (m / 2) hlt).mp hH⟩

private lemma finitary_enumOp_comp {A H : Set ℕ} {σ : List Bool} (hExt : Extends H σ)
    {e₁ e₂ : Nat.Partrec.Code} {y : ℕ} (hy : y ∈ enumOp e₁ (enumOp e₂ (eJoin A H))) :
    ∃ τ : List Bool, σ <+: τ ∧ Extends H τ ∧ y ∈ enumOp e₁ (enumOp e₂ (eJoin A (toSet τ))) := by
  rcases hy with ⟨s, D, hs, hD⟩
  have hbuild : ∀ (L : List ℕ), (∀ m ∈ L, m ∈ enumOp e₂ (eJoin A H)) →
      ∃ τ : List Bool, σ <+: τ ∧ Extends H τ ∧ ∀ m ∈ L, m ∈ enumOp e₂ (eJoin A (toSet τ)) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨σ, List.prefix_refl _, hExt, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro hL
      rcases ih (fun m hm => hL m (by simp [hm])) with ⟨τ₁, hστ₁, hExt₁, htl⟩
      rcases finitary_enumOp hExt₁ (hL hd (by simp)) with ⟨τ₂, hτ₁τ₂, hExt₂, hhd⟩
      refine ⟨τ₂, List.IsPrefix.trans hστ₁ hτ₁τ₂, hExt₂, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact hhd
      · exact enumOp_mono (eJoin_mono_right (toSet_subset_of_prefix hτ₁τ₂)) (htl m hmem)
  rcases hbuild D hD with ⟨τ, hστ, hExtτ, hDτ⟩
  exact ⟨τ, hστ, hExtτ, s, D, hs, hDτ⟩

private def listOr (τ₁ τ₂ : List Bool) : List Bool :=
  List.ofFn (fun i : Fin (max τ₁.length τ₂.length) => τ₁.getD i.1 false || τ₂.getD i.1 false)

private lemma prefix_listOr {σ τ₁ τ₂ : List Bool} (h1 : σ <+: τ₁) (h2 : σ <+: τ₂) :
    σ <+: listOr τ₁ τ₂ := by
  rw [list_prefix_iff] at h1 h2 ⊢
  rcases h1 with ⟨hlen1, h1⟩
  rcases h2 with ⟨hlen2, h2⟩
  refine ⟨by simp [listOr]; omega, fun j hj => ?_⟩
  simp only [listOr, List.getElem_ofFn, List.getD_eq_getElem?_getD]
  have hlt1 : j < τ₁.length := Nat.lt_of_lt_of_le hj hlen1
  have hlt2 : j < τ₂.length := Nat.lt_of_lt_of_le hj hlen2
  simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some]
  rw [← h1 j hj, ← h2 j hj, Bool.or_self]

private lemma toSet_subset_listOr_left (τ₁ τ₂ : List Bool) :
    toSet τ₁ ⊆ toSet (listOr τ₁ τ₂) := by
  rintro j ⟨hj, htrue⟩
  refine ⟨by simp [listOr]; omega, ?_⟩
  simp only [listOr, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, htrue, Bool.true_or]

private lemma toSet_subset_listOr_right (τ₁ τ₂ : List Bool) :
    toSet τ₂ ⊆ toSet (listOr τ₁ τ₂) := by
  rintro j ⟨hj, htrue⟩
  refine ⟨by simp [listOr]; omega, ?_⟩
  simp only [listOr, List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some, htrue, Bool.or_true]

private lemma medvedev_step (A : Set ℕ) (e₁ e₂ e₃ : Nat.Partrec.Code) (σ : List Bool) :
    ∃ σ' : List Bool, σ <+: σ' ∧ σ.length < σ'.length ∧
      ∀ H : Set ℕ, Extends H σ' →
        ¬ (∃ B : Set ℕ, eJoin A H = enumOp e₁ B ∧ B = enumOp e₂ (eJoin A H) ∧ Bᶜ = enumOp e₃ B) := by
  let k := σ.length
  let m := 2 * k + 1
  by_cases hCase1 : ∃ σ₁ : List Bool, (σ ++ [false]) <+: σ₁ ∧
      m ∈ enumOp e₁ (enumOp e₂ (eJoin A (toSet σ₁)))
  · rcases hCase1 with ⟨σ₁, hpre, hm⟩
    refine ⟨σ₁, List.IsPrefix.trans (List.prefix_append σ [false]) hpre, ?_, ?_⟩
    · have := hpre.length_le; simp at this; omega
    · rintro H hExt ⟨B, hG, hB, _⟩
      have hkm : k < σ₁.length := by have := hpre.length_le; simp at this; omega
      have hfalse : σ₁[k]'hkm = false := by
        rw [list_prefix_iff] at hpre
        have h1 := hpre.2 k (by simp [k])
        simpa [k] using h1.symm
      have hkNotH : k ∉ H := fun hkH => by
        have := (hExt k hkm).mp hkH
        simp [hfalse] at this
      have hmNotG : m ∉ eJoin A H := by
        rintro (⟨h0, _⟩ | ⟨_, hH⟩)
        · omega
        · have : m / 2 = k := by omega
          rw [this] at hH
          exact hkNotH hH
      have hmIn : m ∈ enumOp e₁ (enumOp e₂ (eJoin A H)) :=
        enumOp_mono (enumOp_mono (eJoin_mono_right (toSet_subset_of_extends hExt))) hm
      rw [← hB, ← hG] at hmIn
      exact hmNotG hmIn
  · by_cases hCase2 : ∃ σ₂ : List Bool, (σ ++ [true]) <+: σ₂ ∧
        m ∈ enumOp e₁ (enumOp e₂ (eJoin A (toSet σ₂)))
    · rcases hCase2 with ⟨σ₂, hpre₂, hm₂⟩
      rcases hm₂ with ⟨s₁, D_B, hs₁, hDB⟩
      let σ₂_flip := σ₂.set k false
      have hk₂ : k < σ₂.length := by have := hpre₂.length_le; simp at this; omega
      have hpre_flip : (σ ++ [false]) <+: σ₂_flip := by
        rw [list_prefix_iff] at hpre₂ ⊢
        rcases hpre₂ with ⟨hlen₂, hpre₂⟩
        refine ⟨by simp [σ₂_flip]; omega, fun j hj => ?_⟩
        simp only [σ₂_flip, List.getElem_set]
        by_cases hjk : j = k
        · subst hjk
          simp [k]
        · have hjlt : j < k := by simp at hj; omega
          have hkj : k ≠ j := Ne.symm hjk
          have h1 := hpre₂ j (by simp; omega)
          simp only [List.getElem_append_left hjlt] at h1 ⊢
          simp [hkj, h1]
      have hexX : ∃ x ∈ D_B, ∀ τ : List Bool, σ₂_flip <+: τ →
          x ∉ enumOp e₂ (eJoin A (toSet τ)) := by
        by_contra hall
        push Not at hall
        have hmerge : ∀ (L : List ℕ), (∀ x ∈ L, ∃ τ : List Bool, σ₂_flip <+: τ ∧
            x ∈ enumOp e₂ (eJoin A (toSet τ))) →
            ∃ σs : List Bool, σ₂_flip <+: σs ∧ ∀ x ∈ L, x ∈ enumOp e₂ (eJoin A (toSet σs)) := by
          intro L
          induction L with
          | nil =>
            intro _
            exact ⟨σ₂_flip, List.prefix_refl _, fun _ h => by cases h⟩
          | cons hd tl ih =>
            intro hL
            rcases ih (fun x hx => hL x (by simp [hx])) with ⟨σa, hpa, htl⟩
            rcases hL hd (by simp) with ⟨σb, hpb, hhd⟩
            refine ⟨listOr σa σb, prefix_listOr hpa hpb, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact enumOp_mono (eJoin_mono_right (toSet_subset_listOr_right σa σb)) hhd
            · exact enumOp_mono (eJoin_mono_right (toSet_subset_listOr_left σa σb)) (htl x hmem)
        rcases hmerge D_B hall with ⟨σs, hps, hDs⟩
        exact hCase1 ⟨σs, List.IsPrefix.trans hpre_flip hps, s₁, D_B, hs₁, hDs⟩
      rcases hexX with ⟨x, hxDB, hxNo⟩
      have hxIn₂ : x ∈ enumOp e₂ (eJoin A (toSet σ₂)) := hDB x hxDB
      by_cases hCase3a : ∃ σ₃ : List Bool, σ₂_flip <+: σ₃ ∧
          x ∈ enumOp e₃ (enumOp e₂ (eJoin A (toSet σ₃)))
      · rcases hCase3a with ⟨σ₃, hpre₃, hx₃⟩
        let σ' := σ₃.set k true
        have hk₃ : k < σ₃.length := by
          have := hpre₃.length_le; simp [σ₂_flip] at this; omega
        have hpreσ : σ <+: σ' := by
          rw [list_prefix_iff]
          refine ⟨by simp [σ']; omega, fun j hj => ?_⟩
          have hne : k ≠ j := by omega
          simp only [σ', List.getElem_set, hne, ↓reduceIte]
          have h1 := (list_prefix_iff.mp (List.IsPrefix.trans (List.prefix_append σ [false])
            (List.IsPrefix.trans hpre_flip hpre₃))).2 j hj
          exact h1
        have hsub₂ : toSet σ₂ ⊆ toSet σ' := by
          rintro j ⟨hj, htrue⟩
          have hj₃ : j < σ₃.length := by
            have := hpre₃.length_le; simp [σ₂_flip] at this; omega
          refine ⟨by simp [σ']; exact hj₃, ?_⟩
          simp only [σ', List.getElem_set]
          by_cases hjk : j = k
          · simp [hjk]
          · have hkj : k ≠ j := Ne.symm hjk
            simp only [hkj, ↓reduceIte]
            have h1 := (list_prefix_iff.mp hpre₃).2 j (by simp [σ₂_flip]; exact hj)
            simp only [σ₂_flip, List.getElem_set, hkj, ↓reduceIte] at h1
            rw [← h1, htrue]
        have hsub₃ : toSet σ₃ ⊆ toSet σ' := by
          rintro j ⟨hj, htrue⟩
          refine ⟨by simp [σ']; exact hj, ?_⟩
          simp only [σ', List.getElem_set]
          by_cases hjk : j = k
          · simp [hjk]
          · have hkj : k ≠ j := Ne.symm hjk
            simp [hkj, htrue]
        refine ⟨σ', hpreσ, by simp [σ']; exact hk₃, ?_⟩
        rintro H hExt ⟨B, _, hB, hBc⟩
        have hxB : x ∈ B := by
          rw [hB]
          exact enumOp_mono (eJoin_mono_right (Set.Subset.trans hsub₂ (toSet_subset_of_extends hExt))) hxIn₂
        have hxE3 : x ∈ enumOp e₃ B := by
          rw [hB]
          exact enumOp_mono (enumOp_mono (eJoin_mono_right (Set.Subset.trans hsub₃ (toSet_subset_of_extends hExt)))) hx₃
        rw [← hBc] at hxE3
        exact hxE3 hxB
      · refine ⟨σ₂_flip, List.IsPrefix.trans (List.prefix_append σ [false]) hpre_flip,
            by simp [σ₂_flip]; exact hk₂, ?_⟩
        rintro H hExt ⟨B, _, hB, hBc⟩
        have hxNotB : x ∉ B := by
          rw [hB]
          intro hxH
          rcases finitary_enumOp hExt hxH with ⟨τ, hpreτ, _, hxτ⟩
          exact hxNo τ hpreτ hxτ
        have hxE3 : x ∈ enumOp e₃ B := by
          rw [← hBc]
          exact hxNotB
        rw [hB] at hxE3
        rcases finitary_enumOp_comp hExt hxE3 with ⟨σ₃, hpre₃, _, hx₃⟩
        exact hCase3a ⟨σ₃, hpre₃, hx₃⟩
    · refine ⟨σ ++ [true], List.prefix_append σ [true], by simp, ?_⟩
      rintro H hExt ⟨B, hG, hB, _⟩
      have hkm : k < (σ ++ [true]).length := by simp [k]
      have hkH : k ∈ H := (hExt k hkm).mpr (by simp [k])
      have hdiv : m / 2 = k := by omega
      have hmG : m ∈ eJoin A H := Or.inr ⟨by omega, by rwa [hdiv]⟩
      rw [hG, hB] at hmG
      rcases finitary_enumOp_comp hExt hmG with ⟨σ₂, hpre₂, _, hm₂⟩
      exact hCase2 ⟨σ₂, hpre₂, hm₂⟩

private noncomputable def medvedevChain (A : Set ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    match Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) n with
    | some (e₁, e₂, e₃) => Classical.choose (medvedev_step A e₁ e₂ e₃ (medvedevChain A n))
    | none => medvedevChain A n ++ [false]

private lemma medvedevChain_step_prefix (A : Set ℕ) (n : ℕ) :
    medvedevChain A n <+: medvedevChain A (n + 1) := by
  simp only [medvedevChain]
  cases hd : Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) n with
  | none => exact List.prefix_append _ _
  | some t => exact (Classical.choose_spec (medvedev_step A t.1 t.2.1 t.2.2 (medvedevChain A n))).1

private lemma medvedevChain_mono (A : Set ℕ) {m n : ℕ} (h : m ≤ n) :
    medvedevChain A m <+: medvedevChain A n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact List.IsPrefix.trans ih (medvedevChain_step_prefix A _)

private lemma exists_nonTotal_above (A : Set ℕ) :
    ∃ G : Set ℕ, EnumLe A G ∧ ¬ TotalDeg G := by
  let H : Set ℕ := { j | ∃ (n : ℕ) (h : j < (medvedevChain A n).length), (medvedevChain A n)[j] = true }
  have hExt : ∀ n : ℕ, Extends H (medvedevChain A n) := by
    intro n j hj
    constructor
    · rintro ⟨m, hm, htrue⟩
      rcases le_total m n with hmn | hnm
      · have hp := (list_prefix_iff.mp (medvedevChain_mono A hmn)).2 j hm
        rw [← hp, htrue]
      · have hp := (list_prefix_iff.mp (medvedevChain_mono A hnm)).2 j hj
        rw [hp, htrue]
    · intro htrue
      exact ⟨n, hj, htrue⟩
  refine ⟨eJoin A H, enumLe_eJoin_left A H, ?_⟩
  rintro ⟨B, ⟨⟨e₁, h1⟩, ⟨e₂, h2⟩⟩, ⟨e₃, h3⟩⟩
  let n := Encodable.encode (e₁, e₂, e₃)
  have hspec := Classical.choose_spec (medvedev_step A e₁ e₂ e₃ (medvedevChain A n))
  have hchain : medvedevChain A (n + 1) =
      Classical.choose (medvedev_step A e₁ e₂ e₃ (medvedevChain A n)) := by
    simp [medvedevChain, n]
  have hExt1 : Extends H (Classical.choose (medvedev_step A e₁ e₂ e₃ (medvedevChain A n))) := by
    rw [← hchain]
    exact hExt (n + 1)
  exact hspec.2.2 H hExt1 ⟨B, h1, h2, h3⟩

/-! ### Section 5: Failure of Borel Cone Property and Cofinal Non-Total Substructures -/

private lemma upward_closed_not_cone (𝒰 : Set (Set ℕ)) (hNe : 𝒰.Nonempty)
    (hUp : ∀ X ∈ 𝒰, ∀ Y : Set ℕ, EnumLe X Y → Y ∈ 𝒰) :
    (∃ X ∈ 𝒰, TotalDeg X) ∧ ¬ HasBorelConeProp 𝒰 := by
  constructor
  · rcases hNe with ⟨X₀, hX₀⟩
    exact ⟨eJoin X₀ X₀ᶜ, hUp X₀ hX₀ _ (enumLe_eJoin_left X₀ X₀ᶜ), totalDeg_eJoin_compl X₀⟩
  · intro hCone
    rcases hCone TotalDeg borelSet_totalDeg enumInv_totalDeg with ⟨X, hX, hAll | hNone⟩
    · rcases exists_nonTotal_above X with ⟨G, hXG, hNotTot⟩
      exact hNotTot (hAll G (hUp X hX G hXG) hXG)
    · exact hNone (eJoin X Xᶜ) (hUp X hX _ (enumLe_eJoin_left X Xᶜ))
        (enumLe_eJoin_left X Xᶜ) (totalDeg_eJoin_compl X)

private lemma cofinal_nonTotal_props (𝒜 : Set (Set ℕ))
    (hCof : ∀ A : Set ℕ, ∃ X ∈ 𝒜, EnumLe A X)
    (hDisj : ∀ X ∈ 𝒜, ¬ TotalDeg X) :
    𝒜.Nonempty ∧
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, EnumLe A C ∧ EnumLe B C) ∧
    (∀ A ∈ 𝒜, ∃ B ∈ 𝒜, EnumLe A B ∧ ¬ EnumLe B A) ∧
    (HasBorelConeProp 𝒜 →
      let ℱ : Set (Set (Set ℕ)) :=
        { S | BorelSet S ∧ EnumInv S ∧ ∃ X ∈ 𝒜, ∀ Y ∈ 𝒜, EnumLe X Y → Y ∈ S }
      Set.univ ∈ ℱ ∧ ∅ ∉ ℱ ∧
      (∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ∩ S₂ ∈ ℱ) ∧
      (∀ S : Set (Set ℕ), BorelSet S → EnumInv S → (S ∈ ℱ ↔ Sᶜ ∉ ℱ))) := by
  have hNe : 𝒜.Nonempty := by
    rcases hCof ∅ with ⟨X, hX, _⟩
    exact ⟨X, hX⟩
  have hDir : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, EnumLe A C ∧ EnumLe B C := by
    intro A _ B _
    rcases hCof (eJoin A B) with ⟨C, hC, hle⟩
    exact ⟨C, hC, enumLe_trans (enumLe_eJoin_left A B) hle,
      enumLe_trans (enumLe_eJoin_right A B) hle⟩
  have hNoMax : ∀ A ∈ 𝒜, ∃ B ∈ 𝒜, EnumLe A B ∧ ¬ EnumLe B A := by
    intro A _
    let T := eJoin A Aᶜ
    have hAT : EnumLe A T := enumLe_eJoin_left A Aᶜ
    have hTotT : TotalDeg T := totalDeg_eJoin_compl A
    rcases hCof T with ⟨B, hB, hTB⟩
    refine ⟨B, hB, enumLe_trans hAT hTB, fun hBA => ?_⟩
    have hEq : EnumEquiv T B := ⟨hTB, enumLe_trans hBA hAT⟩
    exact hDisj B hB ((enumInv_totalDeg T B hEq).mp hTotT)
  refine ⟨hNe, hDir, hNoMax, fun hCone => ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hNe with ⟨X, hX⟩
    exact ⟨borelSet_univ, fun _ _ _ => Iff.rfl, X, hX, fun _ _ _ => trivial⟩
  · rintro ⟨_, _, X, hX, hAll⟩
    exact hAll X hX (enumLe_refl X)
  · rintro S₁ ⟨hB1, hI1, X₁, hX1, hAll1⟩ S₂ ⟨hB2, hI2, X₂, hX2, hAll2⟩
    rcases hDir X₁ hX1 X₂ hX2 with ⟨C, hC, h1C, h2C⟩
    refine ⟨borelSet_inter hB1 hB2, fun A B hAB => ?_, C, hC, fun Y hY hCY => ?_⟩
    · exact and_congr (hI1 A B hAB) (hI2 A B hAB)
    · exact ⟨hAll1 Y hY (enumLe_trans h1C hCY), hAll2 Y hY (enumLe_trans h2C hCY)⟩
  · intro S hBS hIS
    have hBSc : BorelSet Sᶜ := BorelSet.compl hBS
    have hISc : EnumInv Sᶜ := fun A B hAB => not_congr (hIS A B hAB)
    constructor
    · rintro ⟨_, _, X₁, hX1, hAll1⟩ ⟨_, _, X₂, hX2, hAll2⟩
      rcases hDir X₁ hX1 X₂ hX2 with ⟨C, hC, h1C, h2C⟩
      exact hAll2 C hC h2C (hAll1 C hC h1C)
    · intro hNotIn
      rcases hCone S hBS hIS with ⟨X, hX, hAll | hNone⟩
      · exact ⟨hBS, hIS, X, hX, hAll⟩
      · exact absurd ⟨hBSc, hISc, X, hX, hNone⟩ hNotIn

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_258340.main := by
  refine ⟨⟨enumLe_refl, fun _ _ _ h1 h2 => enumLe_trans h1 h2,
      fun A B => ⟨enumLe_eJoin_left A B, enumLe_eJoin_right A B,
        fun _ hAC hBC => enumLe_eJoin_lub hAC hBC⟩,
      enumInv_totalDeg, totalDeg_empty, borelSet_totalDeg⟩,
    ⟨fun A => ⟨enumLe_eJoin_left A Aᶜ, totalDeg_eJoin_compl A⟩,
      exists_nonTotal_above,
      (upward_closed_not_cone Set.univ ⟨∅, trivial⟩ (fun _ _ _ _ => trivial)).2,
      fun 𝒰 hNe _ hUp => upward_closed_not_cone 𝒰 hNe hUp⟩,
    fun 𝒜 _ hCof hDisj => cofinal_nonTotal_props 𝒜 hCof hDisj⟩

