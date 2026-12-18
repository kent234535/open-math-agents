import OMAStatements.S_mo_499650

/-!
# Proof of MathOverflow 499650: Alternative Set Theories and Elementary Topoi

Every auxiliary definition and lemma is marked `private` and reachable from the main theorem.
-/

namespace OMA.P_mo_499650

open OMA.S_mo_499650

/-! ## 1. Lawvere–McLarty Categorical Obstruction -/

private theorem lawvere_mclarty_obstruction
    (C : Cat) (T : HasTerminal C) (P : HasBinaryProducts C)
    (V B : C.Obj) (s : C.Hom B B)
    (hs : ∀ b : C.Hom T.term B, C.comp b s ≠ b)
    (E : HasExp C P V B) (R : IsRetract C E.exp V) : False := by
  let g : C.Hom V B := C.comp (P.pair R.retr (C.id V)) (C.comp E.ev s)
  let gbar : C.Hom T.term E.exp := E.curry (C.comp (P.snd T.term V) g)
  let a : C.Hom T.term V := C.comp gbar R.incl
  let b : C.Hom T.term B := C.comp (P.pair gbar a) E.ev
  have hpair :
      C.comp (P.pair (C.id T.term) a)
        (P.pair (C.comp (P.fst T.term V) gbar) (P.snd T.term V)) =
      P.pair gbar a := by
    apply P.pair_unique
    · rw [C.comp_assoc, P.fst_pair, ← C.comp_assoc, P.fst_pair, C.id_comp]
    · rw [C.comp_assoc, P.snd_pair, P.snd_pair]
  have h1 : b = C.comp a g := by
    change C.comp (P.pair gbar a) E.ev = C.comp a g
    rw [← hpair, C.comp_assoc, E.ev_curry, ← C.comp_assoc, P.snd_pair]
  have h2 : C.comp a (P.pair R.retr (C.id V)) = P.pair gbar a := by
    apply P.pair_unique
    · rw [C.comp_assoc, P.fst_pair]
      change C.comp (C.comp gbar R.incl) R.retr = gbar
      rw [C.comp_assoc, R.retr_incl, C.comp_id]
    · rw [C.comp_assoc, P.snd_pair, C.comp_id]
  have h3 : C.comp a g = C.comp b s := by
    change C.comp a (C.comp (P.pair R.retr (C.id V)) (C.comp E.ev s)) = C.comp b s
    rw [← C.comp_assoc, h2, ← C.comp_assoc]
  exact hs b (h1.trans h3).symm

/-! ## 2. Every `SetUniverse` Forms an Elementary Topos -/

private def setHasTerminal (U : SetUniverse) : HasTerminal (SetCat U) where
  term := U.unitObj
  toTerm _ := fun _ => U.pt
  toTerm_unique f := funext (fun x => U.unit_uniq (f x))

private def setHasBinaryProducts (U : SetUniverse) : HasBinaryProducts (SetCat U) where
  prod A B := U.prodObj A B
  fst A B := fun p => (U.prodTo p).1
  snd A B := fun p => (U.prodTo p).2
  pair f g := fun z => U.prodFrom (f z, g z)
  fst_pair f g := funext (fun z => congrArg Prod.fst (U.prod_right (f z, g z)))
  snd_pair f g := funext (fun z => congrArg Prod.snd (U.prod_right (f z, g z)))
  pair_unique f g h hf hg := by
    funext z
    have h1 : (U.prodTo (h z)).1 = f z := congrFun hf z
    have h2 : (U.prodTo (h z)).2 = g z := congrFun hg z
    have hp : U.prodTo (h z) = (f z, g z) := Prod.ext h1 h2
    calc
      h z = U.prodFrom (U.prodTo (h z)) := (U.prod_left (h z)).symm
      _ = U.prodFrom (f z, g z) := congrArg U.prodFrom hp

private noncomputable def setHasEqualizers (U : SetUniverse) : HasEqualizers (SetCat U) where
  eqObj {X _} f g := U.sepObj X (fun x => f x = g x)
  eqHom {X _} f g := U.sepIncl X (fun x => f x = g x)
  eq_cond {X _} f g := by
    funext y
    exact (U.sep_mem X (fun x => f x = g x) (U.sepIncl X (fun x => f x = g x) y)).mp ⟨y, rfl⟩
  eqLift {Z X _} f g h hh := fun z =>
    Classical.choose ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
  eqLift_fac {Z X _} f g h hh := by
    funext z
    exact Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
  eqLift_unique {Z X _} f g h hh k hk := by
    funext z
    apply U.sep_inj X (fun x => f x = g x)
    have hspec :=
      Classical.choose_spec ((U.sep_mem X (fun x => f x = g x) (h z)).mpr (congrFun hh z))
    exact (congrFun hk z).trans hspec.symm

private def setHasExp (U : SetUniverse) (A B : U.Obj) :
    HasExp (SetCat U) (setHasBinaryProducts U) A B where
  exp := U.funObj A B
  ev := fun p => U.funApp (U.prodTo p).1 (U.prodTo p).2
  curry f := fun z => U.funAbs (fun a => f (U.prodFrom (z, a)))
  ev_curry {Z} f := by
    funext p
    have h1 := U.prod_right
      (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))), (U.prodTo p).2)
    have h2 :
        U.funApp (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))),
          (U.prodTo p).2))).1
          (U.prodTo (U.prodFrom (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a))),
            (U.prodTo p).2))).2 =
        U.funApp (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a)))) (U.prodTo p).2 := by
      rw [h1]
    have h3 :
        U.funApp (U.funAbs (fun a => f (U.prodFrom ((U.prodTo p).1, a)))) (U.prodTo p).2 =
        f (U.prodFrom ((U.prodTo p).1, (U.prodTo p).2)) :=
      U.fun_beta (fun a => f (U.prodFrom ((U.prodTo p).1, a))) (U.prodTo p).2
    have h4 : f (U.prodFrom ((U.prodTo p).1, (U.prodTo p).2)) = f p :=
      congrArg f (U.prod_left p)
    exact h2.trans (h3.trans h4)
  curry_unique {Z} f g hg := by
    funext z
    rw [← U.fun_eta (g z)]
    apply congrArg U.funAbs
    funext a
    have h := congrFun hg (U.prodFrom (z, a))
    have hpr1 : (U.prodTo (U.prodFrom (z, a))).1 = z := congrArg Prod.fst (U.prod_right (z, a))
    have hpr2 : (U.prodTo (U.prodFrom (z, a))).2 = a := congrArg Prod.snd (U.prod_right (z, a))
    have hpr3 := U.prod_right
      (g (U.prodTo (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2)
    have hstep :
        U.funApp (U.prodTo (U.prodFrom
          (g (U.prodTo (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2))).1
          (U.prodTo (U.prodFrom
            (g (U.prodTo (U.prodFrom (z, a))).1, (U.prodTo (U.prodFrom (z, a))).2))).2 =
        U.funApp (g z) a := by
      rw [hpr3, hpr1, hpr2]
    exact hstep.symm.trans h

private theorem setMono_injective (U : SetUniverse) {A B : U.Obj}
    (m : (SetCat U).Hom A B) (hm : IsMono (SetCat U) m) :
    ∀ x y : U.El A, m x = m y → x = y := by
  intro x y hxy
  have hcomp :
      (SetCat U).comp (fun _ : U.El U.unitObj => x) m =
      (SetCat U).comp (fun _ : U.El U.unitObj => y) m := by
    funext _
    exact hxy
  exact congrFun (hm (fun _ : U.El U.unitObj => x) (fun _ : U.El U.unitObj => y) hcomp) U.pt

private noncomputable def setChar (U : SetUniverse) {A B : U.Obj}
    (m : (SetCat U).Hom A B) : (SetCat U).Hom B U.boolObj :=
  fun b => @ite _ (∃ a : U.El A, m a = b) (Classical.propDecidable _) U.tt U.ff

private noncomputable def setHasSubobjectClassifier (U : SetUniverse) :
    HasSubobjectClassifier (SetCat U) (setHasTerminal U) where
  Ω := U.boolObj
  trueHom := fun _ => U.tt
  char m _ := setChar U m
  char_pullback {A B} m hm := by
    refine ⟨?_, ?_⟩
    · funext a
      change @ite _ (∃ a' : U.El A, m a' = m a) (Classical.propDecidable _) U.tt U.ff = U.tt
      rw [if_pos ⟨a, rfl⟩]
    · intro Z h1 h2 hcomm
      have hex : ∀ z : U.El Z, ∃ a : U.El A, m a = h1 z := by
        intro z
        have hz : @ite _ (∃ a : U.El A, m a = h1 z) (Classical.propDecidable _) U.tt U.ff = U.tt :=
          congrFun hcomm z
        by_cases h : ∃ a : U.El A, m a = h1 z
        · exact h
        · rw [if_neg h] at hz
          exact False.elim (U.ff_ne_tt hz)
      refine ⟨fun z => Classical.choose (hex z), ⟨?_, ?_⟩, ?_⟩
      · funext z
        exact Classical.choose_spec (hex z)
      · funext z
        exact (U.unit_uniq (h2 z)).symm
      · intro u' hu1 _
        funext z
        apply setMono_injective U m hm
        exact (congrFun hu1 z).trans (Classical.choose_spec (hex z)).symm
  char_unique {A B} m _ χ hpb := by
    funext b
    by_cases h : ∃ a : U.El A, m a = b
    · rcases h with ⟨a, rfl⟩
      have hcomm := congrFun hpb.1 a
      change χ (m a) = U.tt at hcomm
      change χ (m a) = @ite _ (∃ a' : U.El A, m a' = m a) (Classical.propDecidable _) U.tt U.ff
      rw [if_pos ⟨a, rfl⟩, hcomm]
    · change χ b = @ite _ (∃ a : U.El A, m a = b) (Classical.propDecidable _) U.tt U.ff
      rw [if_neg h]
      rcases U.bool_elim (χ b) with hff | htt
      · exact hff
      · exfalso
        have hcomm :
            (SetCat U).comp (fun _ : U.El U.unitObj => b) χ =
            (SetCat U).comp (fun _ : U.El U.unitObj => U.pt) (fun _ : U.El U.unitObj => U.tt) := by
          funext _
          exact htt
        rcases hpb.2 (fun _ : U.El U.unitObj => b) (fun _ : U.El U.unitObj => U.pt) hcomm with
          ⟨u, ⟨hu1, _⟩, _⟩
        exact h ⟨u U.pt, congrFun hu1 U.pt⟩

private theorem setUniverse_is_topos (U : SetUniverse) :
    Nonempty (ElementaryTopos (SetCat U)) :=
  ⟨{ term := setHasTerminal U
     prod := setHasBinaryProducts U
     eq := setHasEqualizers U
     exp := setHasExp U
     subobj := setHasSubobjectClassifier U }⟩

/-! ## 3. Concrete Non-Degenerate Witness of `SetUniverse` (`FinSetUniverse`) -/

private def finProdTo {m n : Nat} (p : Fin (m * n)) : Fin m × Fin n :=
  if hn : n = 0 then
    False.elim (by subst hn; exact Nat.not_lt_zero p.1 (by simpa using p.2))
  else
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hlt : p.1 < n * m := Nat.lt_of_lt_of_eq p.2 (Nat.mul_comm m n)
    (⟨p.1 / n, Nat.div_lt_of_lt_mul hlt⟩,
     ⟨p.1 % n, Nat.mod_lt p.1 hnpos⟩)

private def finProdFrom {m n : Nat} (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.1 * n + p.2.1, by
    have h1 : p.1.1 + 1 ≤ m := p.1.2
    have h2 : p.1.1 * n + p.2.1 < p.1.1 * n + n := Nat.add_lt_add_left p.2.2 _
    have h3 : p.1.1 * n + n = (p.1.1 + 1) * n := by rw [Nat.succ_mul]
    have h4 : (p.1.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    exact Nat.lt_of_lt_of_le (h3 ▸ h2) h4⟩

private theorem finProd_left {m n : Nat} (p : Fin (m * n)) :
    finProdFrom (finProdTo p) = p := by
  unfold finProdTo
  split
  · rename_i hn
    subst hn
    exact False.elim (Nat.not_lt_zero p.1 (by simpa using p.2))
  · apply Fin.ext
    change (p.1 / n) * n + p.1 % n = p.1
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p.1 n

private theorem finProd_right {m n : Nat} (p : Fin m × Fin n) :
    finProdTo (finProdFrom p) = p := by
  rcases p with ⟨a, b⟩
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le b.1) b.2
  have hn : n ≠ 0 := Nat.ne_of_gt hnpos
  unfold finProdTo
  rw [dif_neg hn]
  apply Prod.ext
  · apply Fin.ext
    change (a.1 * n + b.1) / n = a.1
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hnpos,
      Nat.div_eq_of_lt b.2, Nat.zero_add]
  · apply Fin.ext
    change (a.1 * n + b.1) % n = b.1
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]

private noncomputable def finSepAux :
    (n : Nat) → (P : Fin n → Prop) →
    Σ k : Nat, { f : Fin k → Fin n //
      (∀ x y, f x = f y → x = y) ∧ (∀ x : Fin n, (∃ y : Fin k, f y = x) ↔ P x) }
  | 0, _ =>
    ⟨0, ⟨Fin.elim0, ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩⟩⟩
  | n + 1, P =>
    let P' : Fin n → Prop := fun i => P ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let ih := finSepAux n P'
    let k := ih.1
    let f := ih.2.1
    let hinj := ih.2.2.1
    let hmem := ih.2.2.2
    @dite _ (P ⟨n, Nat.lt_succ_self n⟩) (Classical.propDecidable _)
      (fun hlast =>
        ⟨k + 1,
         ⟨fun j =>
            if hj : j.1 < k then
              let r := f ⟨j.1, hj⟩
              ⟨r.1, Nat.lt_succ_of_lt r.2⟩
            else
              ⟨n, Nat.lt_succ_self n⟩,
          ⟨by
            intro x y hxy
            by_cases hx : x.1 < k
            · by_cases hy : y.1 < k
              · simp only [dif_pos hx, dif_pos hy] at hxy
                have hval : (f ⟨x.1, hx⟩).1 = (f ⟨y.1, hy⟩).1 :=
                  congrArg (fun a : Fin (n + 1) => a.1) hxy
                have hfeq : f ⟨x.1, hx⟩ = f ⟨y.1, hy⟩ := Fin.ext hval
                have heq : (⟨x.1, hx⟩ : Fin k) = ⟨y.1, hy⟩ := hinj _ _ hfeq
                exact Fin.ext (congrArg (fun a : Fin k => a.1) heq)
              · simp only [dif_pos hx, dif_neg hy] at hxy
                have hval : (f ⟨x.1, hx⟩).1 = n :=
                  congrArg (fun a : Fin (n + 1) => a.1) hxy
                exact False.elim (Nat.ne_of_lt (f ⟨x.1, hx⟩).2 hval)
            · by_cases hy : y.1 < k
              · simp only [dif_neg hx, dif_pos hy] at hxy
                have hval : n = (f ⟨y.1, hy⟩).1 :=
                  congrArg (fun a : Fin (n + 1) => a.1) hxy
                exact False.elim (Nat.ne_of_lt (f ⟨y.1, hy⟩).2 hval.symm)
              · apply Fin.ext
                have hx' : x.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp x.2) (Nat.not_lt.mp hx)
                have hy' : y.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp y.2) (Nat.not_lt.mp hy)
                exact hx'.trans hy'.symm,
           by
            intro x
            constructor
            · rintro ⟨y, hy⟩
              by_cases hyk : y.1 < k
              · simp only [dif_pos hyk] at hy
                have hxlt : x.1 < n := by rw [← hy]; exact (f ⟨y.1, hyk⟩).2
                have hfeq : f ⟨y.1, hyk⟩ = ⟨x.1, hxlt⟩ :=
                  Fin.ext (congrArg (fun a : Fin (n + 1) => a.1) hy)
                have hp : P' ⟨x.1, hxlt⟩ := (hmem ⟨x.1, hxlt⟩).mp ⟨⟨y.1, hyk⟩, hfeq⟩
                exact hp
              · simp only [dif_neg hyk] at hy
                rw [← hy]
                exact hlast
            · intro hx
              by_cases hxlt : x.1 < n
              · have hp : P' ⟨x.1, hxlt⟩ := hx
                rcases (hmem ⟨x.1, hxlt⟩).mpr hp with ⟨y, hy⟩
                refine ⟨⟨y.1, Nat.lt_succ_of_lt y.2⟩, ?_⟩
                dsimp only
                rw [dif_pos y.2]
                exact Fin.ext (congrArg (fun a : Fin n => a.1) hy)
              · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ :=
                  Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp x.2) (Nat.not_lt.mp hxlt))
                refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
                simp only [dif_neg (Nat.lt_irrefl k), hxeq]⟩⟩⟩)
      (fun hlast =>
        ⟨k,
         ⟨fun j => ⟨(f j).1, Nat.lt_succ_of_lt (f j).2⟩,
          ⟨by
            intro x y hxy
            exact hinj x y (Fin.ext (congrArg (fun a : Fin (n + 1) => a.1) hxy)),
           by
            intro x
            constructor
            · rintro ⟨y, hy⟩
              have hxlt : x.1 < n := by rw [← hy]; exact (f y).2
              have hp : P' ⟨x.1, hxlt⟩ :=
                (hmem ⟨x.1, hxlt⟩).mp ⟨y, Fin.ext (congrArg (fun a : Fin (n + 1) => a.1) hy)⟩
              exact hp
            · intro hx
              by_cases hxlt : x.1 < n
              · rcases (hmem ⟨x.1, hxlt⟩).mpr hx with ⟨y, hy⟩
                exact ⟨y, Fin.ext (congrArg (fun a : Fin n => a.1) hy)⟩
              · have hxeq : x = ⟨n, Nat.lt_succ_self n⟩ :=
                  Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp x.2) (Nat.not_lt.mp hxlt))
                rw [hxeq] at hx
                exact False.elim (hlast hx)⟩⟩⟩)

private def finFunApp : {m n : Nat} → Fin (n ^ m) → Fin m → Fin n
  | 0, _, _, i => Fin.elim0 i
  | m + 1, n, e, i =>
    let p := finProdTo (m := n ^ m) (n := n) e
    if hi : i.1 < m then
      finFunApp p.1 ⟨i.1, hi⟩
    else
      p.2

private def finFunAbs : {m n : Nat} → (Fin m → Fin n) → Fin (n ^ m)
  | 0, _, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 1, n, f =>
    finProdFrom (m := n ^ m) (n := n)
      (finFunAbs (fun i : Fin m => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩),
       f ⟨m, Nat.lt_succ_self m⟩)

private theorem finFun_beta : {m n : Nat} → (f : Fin m → Fin n) → (i : Fin m) →
    finFunApp (finFunAbs f) i = f i
  | 0, _, _, i => Fin.elim0 i
  | m + 1, n, f, i => by
    dsimp only [finFunAbs, finFunApp]
    rw [finProd_right]
    by_cases hi : i.1 < m
    · rw [dif_pos hi, finFun_beta]
    · rw [dif_neg hi]
      have hieq : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp hi))
      rw [hieq]

private theorem finFun_eta : {m n : Nat} → (e : Fin (n ^ m)) →
    finFunAbs (finFunApp e) = e
  | 0, _, e => Fin.ext (Nat.lt_one_iff.mp e.2).symm
  | m + 1, n, e => by
    dsimp only [finFunAbs]
    have h1 :
        (fun i : Fin m => finFunApp e ⟨i.1, Nat.lt_succ_of_lt i.2⟩) =
        finFunApp (finProdTo (m := n ^ m) (n := n) e).1 := by
      funext i
      dsimp only [finFunApp]
      rw [dif_pos i.2]
    have h2 :
        finFunApp e ⟨m, Nat.lt_succ_self m⟩ =
        (finProdTo (m := n ^ m) (n := n) e).2 := by
      dsimp only [finFunApp]
      rw [dif_neg (Nat.lt_irrefl m)]
    rw [h1, h2, finFun_eta]
    exact finProd_left (m := n ^ m) (n := n) e

private noncomputable def finSetUniverse : SetUniverse where
  Obj := Nat
  El n := Fin n
  unitObj := 1
  pt := ⟨0, Nat.zero_lt_one⟩
  unit_uniq x := Fin.ext (Nat.lt_one_iff.mp x.2)
  boolObj := 2
  ff := ⟨0, Nat.zero_lt_two⟩
  tt := ⟨1, Nat.one_lt_two⟩
  ff_ne_tt h := Nat.zero_ne_one (congrArg Fin.val h)
  bool_elim x := by
    rcases x with ⟨v, hv⟩
    cases v with
    | zero => exact Or.inl rfl
    | succ v' =>
      cases v' with
      | zero => exact Or.inr rfl
      | succ v'' => exact False.elim (Nat.not_lt_zero v'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))
  prodObj m n := m * n
  prodTo := finProdTo
  prodFrom := finProdFrom
  prod_left := finProd_left
  prod_right := finProd_right
  sepObj n P := (finSepAux n P).1
  sepIncl n P := (finSepAux n P).2.1
  sep_inj n P := (finSepAux n P).2.2.1
  sep_mem n P := (finSepAux n P).2.2.2
  funObj m n := n ^ m
  funApp := finFunApp
  funAbs := finFunAbs
  fun_beta := finFun_beta
  fun_eta := finFun_eta

/-! ## 4. NBG / MK Class Categories Are Not Cartesian Closed (Hence Not Topoi) -/

private def classTerminal (M : ClassSetModel) : HasTerminal (ClassCat M) where
  term := ⟨fun x => x = M.v0, M.unit_isClass⟩
  toTerm X := ⟨fun _ => ⟨M.v0, rfl⟩, M.const_isClassFunc X.isClass M.unit_isClass ⟨M.v0, rfl⟩⟩
  toTerm_unique f := by
    cases f with
    | mk fn hfn =>
      congr
      funext x
      exact Subtype.ext (fn x).2

private theorem classCat_no_exp (M : ClassSetModel)
    (P : HasBinaryProducts (ClassCat M)) :
    ¬ Nonempty (HasExp (ClassCat M) P
      ⟨fun _ => True, M.univ_isClass⟩
      ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isClass⟩) := by
  rintro ⟨E⟩
  let T := classTerminal M
  let V : ClassObj M := ⟨fun _ => True, M.univ_isClass⟩
  let B : ClassObj M := ⟨fun x => x = M.v0 ∨ x = M.v1, M.bool_isClass⟩
  rcases M.neg_isClassFunc with ⟨negFn, hnegF, hneg0, hneg1⟩
  let s : (ClassCat M).Hom B B := ⟨negFn, hnegF⟩
  have hs : ∀ b : (ClassCat M).Hom T.term B, (ClassCat M).comp b s ≠ b := by
    intro b hb
    have hval := congrFun (congrArg ClassHom.fn hb) ⟨M.v0, rfl⟩
    change negFn (b.fn ⟨M.v0, rfl⟩) = b.fn ⟨M.v0, rfl⟩ at hval
    rcases (b.fn ⟨M.v0, rfl⟩).2 with h0 | h1
    · have hbeq : b.fn ⟨M.v0, rfl⟩ = ⟨M.v0, Or.inl rfl⟩ := Subtype.ext h0
      have h10 : (⟨M.v1, Or.inr rfl⟩ : Subtype B.pred) = ⟨M.v0, Or.inl rfl⟩ :=
        (hneg0.symm.trans (congrArg negFn hbeq.symm)).trans (hval.trans hbeq)
      exact M.v0_ne_v1 (congrArg Subtype.val h10).symm
    · have hbeq : b.fn ⟨M.v0, rfl⟩ = ⟨M.v1, Or.inr rfl⟩ := Subtype.ext h1
      have h01 : (⟨M.v0, Or.inl rfl⟩ : Subtype B.pred) = ⟨M.v1, Or.inr rfl⟩ :=
        (hneg1.symm.trans (congrArg negFn hbeq.symm)).trans (hval.trans hbeq)
      exact M.v0_ne_v1 (congrArg Subtype.val h01)
  let const0 : (ClassCat M).Hom (P.prod T.term V) B :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩,
     M.const_isClassFunc (P.prod T.term V).isClass B.isClass ⟨M.v0, Or.inl rfl⟩⟩
  let e0 : (ClassCat M).Hom T.term E.exp := E.curry const0
  let a0 : Subtype E.exp.pred := e0.fn ⟨M.v0, rfl⟩
  rcases M.retr_univ_isClassFunc E.exp.isClass a0 with ⟨rFn, hrF, hrSpec⟩
  let R : IsRetract (ClassCat M) E.exp V :=
    { incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isClassFunc E.exp.isClass⟩
      retr := ⟨rFn, hrF⟩
      retr_incl := by
        change ClassHom.mk (fun x => rFn ⟨x.1, trivial⟩) _ = ClassHom.mk (fun x => x) _
        congr
        funext x
        exact hrSpec x }
  exact lawvere_mclarty_obstruction (ClassCat M) T P V B s hs E R

private theorem classCat_not_ccc (M : ClassSetModel) :
    ¬ Nonempty (IsCartesianClosed (ClassCat M)) := by
  rintro ⟨ccc⟩
  exact classCat_no_exp M ccc.prod ⟨ccc.exp _ _⟩

private theorem classCat_not_topos (M : ClassSetModel) :
    ¬ Nonempty (ElementaryTopos (ClassCat M)) := by
  rintro ⟨topos⟩
  exact classCat_not_ccc M ⟨⟨topos.term, topos.prod, topos.exp⟩⟩

/-! ## 5. NF / NFU Set Categories Are Not Cartesian Closed (McLarty 1992) -/

private def nfTerminal (M : UniversalSetModel) : HasTerminal (NFSetCat M) where
  term := ⟨fun x => x = M.v0, M.unit_isSet⟩
  toTerm X := ⟨fun _ => ⟨M.v0, rfl⟩, M.const_isSetFunc X.isSet M.unit_isSet ⟨M.v0, rfl⟩⟩
  toTerm_unique f := by
    cases f with
    | mk fn hfn =>
      congr
      funext x
      exact Subtype.ext (fn x).2

private theorem nfSetCat_no_exp (M : UniversalSetModel)
    (P : HasBinaryProducts (NFSetCat M)) :
    ¬ Nonempty (HasExp (NFSetCat M) P (nfUniv M) (nfBool M)) := by
  rintro ⟨E⟩
  let T := nfTerminal M
  let V : NFObj M := nfUniv M
  let B : NFObj M := nfBool M
  rcases M.neg_isSetFunc with ⟨negFn, hnegF, hneg0, hneg1⟩
  let s : (NFSetCat M).Hom B B := ⟨negFn, hnegF⟩
  have hs : ∀ b : (NFSetCat M).Hom T.term B, (NFSetCat M).comp b s ≠ b := by
    intro b hb
    have hval := congrFun (congrArg NFHom.fn hb) ⟨M.v0, rfl⟩
    change negFn (b.fn ⟨M.v0, rfl⟩) = b.fn ⟨M.v0, rfl⟩ at hval
    rcases (b.fn ⟨M.v0, rfl⟩).2 with h0 | h1
    · have hbeq : b.fn ⟨M.v0, rfl⟩ = ⟨M.v0, Or.inl rfl⟩ := Subtype.ext h0
      have h10 : (⟨M.v1, Or.inr rfl⟩ : Subtype B.pred) = ⟨M.v0, Or.inl rfl⟩ :=
        (hneg0.symm.trans (congrArg negFn hbeq.symm)).trans (hval.trans hbeq)
      exact M.v0_ne_v1 (congrArg Subtype.val h10).symm
    · have hbeq : b.fn ⟨M.v0, rfl⟩ = ⟨M.v1, Or.inr rfl⟩ := Subtype.ext h1
      have h01 : (⟨M.v0, Or.inl rfl⟩ : Subtype B.pred) = ⟨M.v1, Or.inr rfl⟩ :=
        (hneg1.symm.trans (congrArg negFn hbeq.symm)).trans (hval.trans hbeq)
      exact M.v0_ne_v1 (congrArg Subtype.val h01)
  let const0 : (NFSetCat M).Hom (P.prod T.term V) B :=
    ⟨fun _ => ⟨M.v0, Or.inl rfl⟩,
     M.const_isSetFunc (P.prod T.term V).isSet B.isSet ⟨M.v0, Or.inl rfl⟩⟩
  let e0 : (NFSetCat M).Hom T.term E.exp := E.curry const0
  let a0 : Subtype E.exp.pred := e0.fn ⟨M.v0, rfl⟩
  rcases M.retr_univ_isSetFunc E.exp.isSet a0 with ⟨rFn, hrF, hrSpec⟩
  let R : IsRetract (NFSetCat M) E.exp V :=
    { incl := ⟨fun x => ⟨x.1, trivial⟩, M.incl_univ_isSetFunc E.exp.isSet⟩
      retr := ⟨rFn, hrF⟩
      retr_incl := by
        change NFHom.mk (fun x => rFn ⟨x.1, trivial⟩) _ = NFHom.mk (fun x => x) _
        congr
        funext x
        exact hrSpec x }
  exact lawvere_mclarty_obstruction (NFSetCat M) T P V B s hs E R

private theorem nfSetCat_not_ccc (M : UniversalSetModel) :
    ¬ Nonempty (IsCartesianClosed (NFSetCat M)) := by
  rintro ⟨ccc⟩
  exact nfSetCat_no_exp M ccc.prod ⟨ccc.exp (nfUniv M) (nfBool M)⟩

private theorem nfSetCat_not_topos (M : UniversalSetModel) :
    ¬ Nonempty (ElementaryTopos (NFSetCat M)) := by
  rintro ⟨topos⟩
  exact nfSetCat_not_ccc M ⟨⟨topos.term, topos.prod, topos.exp⟩⟩

/-! ## 6. Concrete Non-Degenerate Witnesses for `ClassSetModel` and `UniversalSetModel` -/

private inductive ToyVal : Type
  | zero : ToyVal
  | one : ToyVal
  | pair : ToyVal → ToyVal → ToyVal

private def toyFst : ToyVal → ToyVal
  | ToyVal.pair a _ => a
  | x => x

private def toySnd : ToyVal → ToyVal
  | ToyVal.pair _ b => b
  | x => x

private def toyNeg :
    Subtype (fun x : ToyVal => x = ToyVal.zero ∨ x = ToyVal.one) →
    Subtype (fun x : ToyVal => x = ToyVal.zero ∨ x = ToyVal.one) :=
  fun x =>
    match x.1 with
    | ToyVal.zero => ⟨ToyVal.one, Or.inr rfl⟩
    | _ => ⟨ToyVal.zero, Or.inl rfl⟩

private noncomputable def toyClassSetModel : ClassSetModel where
  sets := finSetUniverse
  SetVal := ToyVal
  v0 := ToyVal.zero
  v1 := ToyVal.one
  v0_ne_v1 h := by cases h
  opair := ToyVal.pair
  ofst := toyFst
  osnd := toySnd
  ofst_opair _ _ := rfl
  osnd_opair _ _ := rfl
  IsClass _ := True
  univ_isClass := trivial
  unit_isClass := trivial
  bool_isClass := trivial
  prod_isClass _ _ := trivial
  IsClassFunc _ _ _ := True
  id_isClassFunc _ := trivial
  comp_isClassFunc _ _ := trivial
  const_isClassFunc _ _ _ := trivial
  incl_univ_isClassFunc _ := trivial
  retr_univ_isClassFunc {A} _ a0 :=
    ⟨fun x => @dite _ (A x.1) (Classical.propDecidable _) (fun hx => ⟨x.1, hx⟩) (fun _ => a0),
     trivial,
     fun x => by
       change @dite _ (A x.1) (Classical.propDecidable _) (fun hx => ⟨x.1, hx⟩) (fun _ => a0) = x
       rw [dif_pos x.2]⟩
  neg_isClassFunc := ⟨toyNeg, trivial, rfl, rfl⟩

private noncomputable def toyUniversalSetModel : UniversalSetModel where
  SetVal := ToyVal
  v0 := ToyVal.zero
  v1 := ToyVal.one
  v0_ne_v1 h := by cases h
  IsSet _ := True
  univ_isSet := trivial
  unit_isSet := trivial
  bool_isSet := trivial
  IsSetFunc _ _ _ := True
  id_isSetFunc _ := trivial
  comp_isSetFunc _ _ := trivial
  const_isSetFunc _ _ _ := trivial
  incl_univ_isSetFunc _ := trivial
  retr_univ_isSetFunc {A} _ a0 :=
    ⟨fun x => @dite _ (A x.1) (Classical.propDecidable _) (fun hx => ⟨x.1, hx⟩) (fun _ => a0),
     trivial,
     fun x => by
       change @dite _ (A x.1) (Classical.propDecidable _) (fun hx => ⟨x.1, hx⟩) (fun _ => a0) = x
       rw [dif_pos x.2]⟩
  neg_isSetFunc := ⟨toyNeg, trivial, rfl, rfl⟩

end OMA.P_mo_499650

theorem OMA.solution : type_of% @OMA.S_mo_499650.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact OMA.P_mo_499650.lawvere_mclarty_obstruction
  · exact OMA.P_mo_499650.setUniverse_is_topos
  · exact ⟨OMA.P_mo_499650.finSetUniverse⟩
  · intro M
    exact ⟨OMA.P_mo_499650.setUniverse_is_topos M.sets,
      OMA.P_mo_499650.classCat_not_ccc M,
      OMA.P_mo_499650.classCat_not_topos M⟩
  · exact ⟨OMA.P_mo_499650.toyClassSetModel⟩
  · intro M
    exact ⟨OMA.P_mo_499650.nfSetCat_no_exp M,
      OMA.P_mo_499650.nfSetCat_not_ccc M,
      OMA.P_mo_499650.nfSetCat_not_topos M⟩
  · exact ⟨OMA.P_mo_499650.toyUniversalSetModel⟩
