import OMAStatements.S_mo_260687

open OMA.S_mo_260687

/-! ## Section 1: Abelian Group Helpers & Parts 1–2 (Degree-1 Vanishing and Noetherian Induction) -/

private theorem ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_cancel_left (A : AbGrp) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  calc y = A.add A.zero y := (A.zero_add y).symm
    _ = A.add (A.add (A.neg x) x) y := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.add x y) := A.add_assoc _ _ _
    _ = A.add (A.neg x) (A.add x z) := by rw [h]
    _ = A.add (A.add (A.neg x) x) z := (A.add_assoc _ _ _).symm
    _ = A.add A.zero z := by rw [A.add_left_neg]
    _ = z := A.zero_add z

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero :=
  ab_cancel_left A (by rw [ab_add_right_neg, A.zero_add])

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x :=
  ab_cancel_left A (by rw [ab_add_right_neg, A.add_left_neg])

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_cancel_left A (x := A.add x y)
  rw [ab_add_right_neg]
  calc A.zero = A.add A.zero A.zero := (A.zero_add A.zero).symm
    _ = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
          rw [ab_add_right_neg, ab_add_right_neg]
    _ = A.add x (A.add (A.neg x) (A.add y (A.neg y))) := A.add_assoc _ _ _
    _ = A.add x (A.add y (A.add (A.neg x) (A.neg y))) := by
          rw [← A.add_assoc (A.neg x) y, A.add_comm (A.neg x) y, A.add_assoc]
    _ = A.add (A.add x y) (A.add (A.neg x) (A.neg y)) := (A.add_assoc _ _ _).symm

private theorem ab_add_swap (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc a b, ← A.add_assoc b c, A.add_comm b c, A.add_assoc c b, ← A.add_assoc a c]

private theorem hom_map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_cancel_left B (x := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, ab_add_zero]

private theorem hom_map_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_cancel_left B (x := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, hom_map_zero, ab_add_right_neg]

private theorem abAltSign_zero (A : AbGrp) (j : Nat) : abAltSign A j A.zero = A.zero := by
  dsimp only [abAltSign]
  split
  · rfl
  · exact ab_neg_zero A

private theorem abAltSign_add (A : AbGrp) (j : Nat) (x y : A.Carrier) :
    abAltSign A j (A.add x y) = A.add (abAltSign A j x) (abAltSign A j y) := by
  dsimp only [abAltSign]
  split
  · rfl
  · exact ab_neg_add A x y

private theorem abAltSign_succ (A : AbGrp) (j : Nat) (x : A.Carrier) :
    abAltSign A (j + 1) x = A.neg (abAltSign A j x) := by
  dsimp only [abAltSign]
  by_cases h : j % 2 = 0
  · have h1 : ¬ (j + 1) % 2 = 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private theorem abAltSign_hom {A B : AbGrp} (f : AbHom A B) (j : Nat) (x : A.Carrier) :
    f.toFun (abAltSign A j x) = abAltSign B j (f.toFun x) := by
  dsimp only [abAltSign]
  split
  · rfl
  · exact hom_map_neg f x

private theorem abFinSum_congr (A : AbGrp) {n : Nat} {f g : Fin n → A.Carrier}
    (h : ∀ i, f i = g i) : abFinSum A f = abFinSum A g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [abFinSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem abFinSum_zero (A : AbGrp) (n : Nat) :
    abFinSum A (fun _ : Fin n => A.zero) = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [abFinSum]
      rw [ih, A.zero_add]

private theorem abFinSum_add (A : AbGrp) {n : Nat} (f g : Fin n → A.Carrier) :
    abFinSum A (fun i => A.add (f i) (g i)) = A.add (abFinSum A f) (abFinSum A g) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ k ih =>
      dsimp only [abFinSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), ab_add_swap]

private theorem abFinSum_neg (A : AbGrp) {n : Nat} (f : Fin n → A.Carrier) :
    abFinSum A (fun i => A.neg (f i)) = A.neg (abFinSum A f) := by
  induction n with
  | zero => exact (ab_neg_zero A).symm
  | succ k ih =>
      dsimp only [abFinSum]
      rw [ih (fun i => f i.castSucc), ← ab_neg_add]

private theorem abFinSum_hom {A B : AbGrp} (h : AbHom A B) {n : Nat} (f : Fin n → A.Carrier) :
    h.toFun (abFinSum A f) = abFinSum B (fun i => h.toFun (f i)) := by
  induction n with
  | zero => exact hom_map_zero h
  | succ k ih =>
      dsimp only [abFinSum]
      rw [h.map_add, ih (fun i => f i.castSucc)]

private theorem abFinSum_swap (A : AbGrp) {m n : Nat} (f : Fin m → Fin n → A.Carrier) :
    abFinSum A (fun i => abFinSum A (fun j => f i j)) =
    abFinSum A (fun j => abFinSum A (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp only [abFinSum]
      exact (abFinSum_zero A n).symm
  | succ k ih =>
      dsimp only [abFinSum]
      rw [ih (fun i j => f i.castSucc j), ← abFinSum_add]

private theorem abFinSum_succ_first (A : AbGrp) {n : Nat} (f : Fin (n + 1) → A.Carrier) :
    abFinSum A f = A.add (f ⟨0, Nat.zero_lt_succ n⟩) (abFinSum A (fun i : Fin n => f i.succ)) := by
  induction n with
  | zero =>
      dsimp only [abFinSum]
      rw [A.zero_add, ab_add_zero]
      rfl
  | succ k ih =>
      change A.add (abFinSum A (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) =
        A.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
          (A.add (abFinSum A (fun i : Fin k => f i.castSucc.succ)) (f (Fin.last k).succ))
      rw [ih (fun i : Fin (k + 1) => f i.castSucc), A.add_assoc]
      rfl

private theorem part1_deg1_vanishing (T : CohomTheory)
    (Q : DegreeOneClass T) :
    ∀ F1 : T.Obj, Q.IsMember F1 → IsTrivialAb (T.H 1 F1) := by
  intro F1 hQ1 x
  rcases Q.embed F1 hQ1 with ⟨F2, F3, s, hF2⟩
  have hfx : (T.mapF s 1).toFun x = (T.H 1 F2).zero := hF2 _
  rcases (T.exact_at_F1 s 0 x).mp hfx with ⟨z, hz⟩
  rcases (Q.exactSections s hQ1).2.2 z with ⟨y, hy⟩
  have hdz : (T.delta s 0).toFun z = (T.H 1 F1).zero :=
    (T.exact_at_F3 s 0 z).mpr ⟨y, hy⟩
  rw [← hz, hdz]

private theorem part2_noetherian_induction (T : CohomTheory)
    (Q : AcyclicResolutionClass T) :
    ∀ (i : Nat) (F1 : T.Obj), Q.IsMember F1 → IsTrivialAb (T.H (i + 1) F1) := by
  intro i
  induction i with
  | zero =>
      intro F1 hQ1 x
      rcases Q.embed F1 hQ1 with ⟨F2, F3, hQ2, hQ3, s, hF2⟩
      have hfx : (T.mapF s 1).toFun x = (T.H 1 F2).zero := hF2 0 _
      rcases (T.exact_at_F1 s 0 x).mp hfx with ⟨z, hz⟩
      rcases (Q.exactSections s hQ1 hQ2 hQ3).2.2 z with ⟨y, hy⟩
      have hdz : (T.delta s 0).toFun z = (T.H 1 F1).zero :=
        (T.exact_at_F3 s 0 z).mpr ⟨y, hy⟩
      rw [← hz, hdz]
  | succ k ih =>
      intro F1 hQ1 x
      rcases Q.embed F1 hQ1 with ⟨F2, F3, _hQ2, hQ3, s, hF2⟩
      have hfx : (T.mapF s (k + 2)).toFun x = (T.H (k + 2) F2).zero := hF2 (k + 1) _
      rcases (T.exact_at_F1 s (k + 1) x).mp hfx with ⟨z, hz⟩
      have hz0 : z = (T.H (k + 1) F3).zero := ih F3 hQ3 z
      rw [← hz, hz0, hom_map_zero]

/-! ## Section 2: Part 3 — Constructive `F_2` Linear Algebra & `rep_{F_2}(A_3 / beta*alpha)` -/

private theorem f2_fin_exists_true {n : Nat} (v : Fin n → Bool) (hne : v ≠ (F2Vec n).zero) :
    ∃ j : Fin n, v j = true := by
  induction n with
  | zero =>
      exfalso
      apply hne
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      cases h0 : v ⟨0, Nat.zero_lt_succ k⟩ with
      | true => exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
      | false =>
          have hne' : (fun i : Fin k => v i.succ) ≠ (F2Vec k).zero := by
            intro heq
            apply hne
            funext i
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun heq j
          rcases ih (fun i : Fin k => v i.succ) hne' with ⟨j, hj⟩
          exact ⟨j.succ, hj⟩

private def f2Cons {k : Nat} (b : Bool) (x : (F2Vec k).Carrier) : (F2Vec (k + 1)).Carrier :=
  Fin.cases b x

private theorem f2Cons_add {k : Nat} (b1 b2 : Bool) (x1 x2 : (F2Vec k).Carrier) :
    (F2Vec (k + 1)).add (f2Cons b1 x1) (f2Cons b2 x2) =
    f2Cons (xor b1 b2) ((F2Vec k).add x1 x2) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem f2_vec_split {k : Nat} (x : Fin (k + 1) → Bool) :
    x = f2Cons (x ⟨0, Nat.zero_lt_succ k⟩) (fun i : Fin k => x i.succ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem f2_left_inverse {m n : Nat} (f : AbHom (F2Vec m) (F2Vec n))
    (hinj : ∀ x, f.toFun x = (F2Vec n).zero → x = (F2Vec m).zero) :
    ∃ r : AbHom (F2Vec n) (F2Vec m), ∀ x, r.toFun (f.toFun x) = x := by
  induction m with
  | zero =>
      refine ⟨{ toFun := fun _ i => Fin.elim0 i
                map_add := fun _ _ => funext fun i => Fin.elim0 i }, fun x => ?_⟩
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      let e0 : (F2Vec (k + 1)).Carrier := f2Cons true (F2Vec k).zero
      let v0 : (F2Vec n).Carrier := f.toFun e0
      have hv0_ne : v0 ≠ (F2Vec n).zero := by
        intro h0
        have he0 : e0 = (F2Vec (k + 1)).zero := hinj e0 h0
        have htrue : true = false := congrFun he0 ⟨0, Nat.zero_lt_succ k⟩
        exact Bool.noConfusion htrue
      rcases f2_fin_exists_true v0 hv0_ne with ⟨j, hj⟩
      have hbool_proj : ∀ a b c d e : Bool,
          xor (xor a b) (if xor c d then e else false) =
          xor (xor a (if c then e else false)) (xor b (if d then e else false)) := by
        intro a b c d e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      let proj : AbHom (F2Vec n) (F2Vec n) :=
        { toFun := fun w i => xor (w i) (if w j then v0 i else false)
          map_add := fun u w => funext fun i => hbool_proj (u i) (w i) (u j) (w j) (v0 i) }
      have hproj_v0 : proj.toFun v0 = (F2Vec n).zero := by
        funext i
        dsimp only [proj, F2Vec]
        rw [hj]
        cases v0 i <;> rfl
      let tailHom : AbHom (F2Vec k) (F2Vec (k + 1)) :=
        { toFun := fun x => f2Cons false x
          map_add := fun x y => (f2Cons_add false false x y).symm }
      let f' : AbHom (F2Vec k) (F2Vec n) :=
        { toFun := fun x => proj.toFun (f.toFun (tailHom.toFun x))
          map_add := fun x y => by rw [tailHom.map_add, f.map_add, proj.map_add] }
      have hf'_inj : ∀ x, f'.toFun x = (F2Vec n).zero → x = (F2Vec k).zero := by
        intro x hx
        let b : Bool := f.toFun (tailHom.toFun x) j
        have hfx : f.toFun (tailHom.toFun x) = if b then v0 else (F2Vec n).zero := by
          funext i
          have hxi := congrFun hx i
          dsimp only [f', proj, F2Vec] at hxi ⊢
          change xor (f.toFun (tailHom.toFun x) i) (if b then v0 i else false) = false at hxi
          cases hb : b
          · rw [hb] at hxi
            cases hv : f.toFun (tailHom.toFun x) i <;> simp [hv] at hxi ⊢
          · rw [hb] at hxi
            cases hv : f.toFun (tailHom.toFun x) i <;> cases hvi : v0 i <;> simp [hv, hvi] at hxi ⊢
        have hsum0 : f.toFun ((F2Vec (k + 1)).add (tailHom.toFun x) (if b then e0 else (F2Vec (k + 1)).zero)) =
            (F2Vec n).zero := by
          rw [f.map_add, hfx]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hom_map_zero]
            exact (F2Vec n).zero_add _
          · simp only [↓reduceIte]
            exact (F2Vec n).add_left_neg v0
        have heq := hinj _ hsum0
        funext i
        have hi := congrFun heq i.succ
        dsimp only [tailHom, f2Cons, e0, F2Vec] at hi ⊢
        cases hb : b
        · rw [hb] at hi
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false] at hi
          exact hi
        · rw [hb] at hi
          simp only [↓reduceIte] at hi
          change xor (x i) false = false at hi
          rw [Bool.xor_false] at hi
          exact hi
      rcases ih f' hf'_inj with ⟨r', hr'⟩
      let r : AbHom (F2Vec n) (F2Vec (k + 1)) :=
        { toFun := fun w =>
            let t := r'.toFun (proj.toFun w)
            f2Cons (xor (w j) (f.toFun (tailHom.toFun t) j)) t
          map_add := fun u w => by
            have ht : r'.toFun (proj.toFun ((F2Vec n).add u w)) =
                (F2Vec k).add (r'.toFun (proj.toFun u)) (r'.toFun (proj.toFun w)) := by
              rw [proj.map_add, r'.map_add]
            change f2Cons (xor (((F2Vec n).add u w) j) (f.toFun (tailHom.toFun (r'.toFun (proj.toFun ((F2Vec n).add u w)))) j))
              (r'.toFun (proj.toFun ((F2Vec n).add u w))) = _
            rw [ht, tailHom.map_add, f.map_add, f2Cons_add]
            congr 1
            dsimp only [F2Vec]
            cases u j <;> cases w j <;>
              cases f.toFun (tailHom.toFun (r'.toFun (proj.toFun u))) j <;>
              cases f.toFun (tailHom.toFun (r'.toFun (proj.toFun w))) j <;> rfl }
      refine ⟨r, fun x => ?_⟩
      let b0 := x ⟨0, Nat.zero_lt_succ k⟩
      let xt : (F2Vec k).Carrier := fun i => x i.succ
      have hx_eq : x = (F2Vec (k + 1)).add (if b0 then e0 else (F2Vec (k + 1)).zero) (tailHom.toFun xt) := by
        funext i
        cases i using Fin.cases with
        | zero =>
            change b0 = xor ((if b0 then e0 else (F2Vec (k + 1)).zero) 0) false
            cases b0 <;> rfl
        | succ s =>
            change xt s = xor ((if b0 then e0 else (F2Vec (k + 1)).zero) s.succ) (xt s)
            cases b0 <;> cases xt s <;> rfl
      have hproj_fx : proj.toFun (f.toFun x) = f'.toFun xt := by
        rw [hx_eq, f.map_add, proj.map_add]
        cases b0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hom_map_zero, hom_map_zero, (F2Vec n).zero_add]
        · simp only [↓reduceIte]
          change (F2Vec n).add (proj.toFun v0) (f'.toFun xt) = f'.toFun xt
          rw [hproj_v0, (F2Vec n).zero_add]
      have hrt : r'.toFun (proj.toFun (f.toFun x)) = xt := by
        rw [hproj_fx, hr' xt]
      have hsplit : x = f2Cons b0 xt := f2_vec_split x
      change f2Cons (xor (f.toFun x j) (f.toFun (tailHom.toFun (r'.toFun (proj.toFun (f.toFun x)))) j))
        (r'.toFun (proj.toFun (f.toFun x))) = x
      rw [hrt, hsplit]
      congr 1
      rw [← hsplit, hx_eq, f.map_add]
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hom_map_zero, (F2Vec n).zero_add]
        cases f.toFun (tailHom.toFun xt) j <;> rfl
      · simp only [↓reduceIte]
        change xor (xor (v0 j) (f.toFun (tailHom.toFun xt) j)) (f.toFun (tailHom.toFun xt) j) = true
        rw [hj]
        cases f.toFun (tailHom.toFun xt) j <;> rfl

private theorem f2_zero_dim_unique {d : Nat} (hd : d = 0) (x y : (F2Vec d).Carrier) : x = y := by
  subst hd
  funext i
  exact Fin.elim0 i

private theorem part3_q_all_inj : ∀ F : RepA3, IsInQ F → IsInjectiveInQ F := by
  intro F hF
  refine ⟨hF, fun U V hU hV i hi phi => ?_⟩
  rcases f2_left_inverse i.f2 hi.2.2 with ⟨r2, hr2⟩
  let ext : RepA3Hom V F :=
    { f0 := { toFun := fun _ => (F2Vec F.d0).zero
              map_add := fun _ _ => ((F2Vec F.d0).zero_add _).symm }
      f1 := { toFun := fun _ => (F2Vec F.d1).zero
              map_add := fun _ _ => ((F2Vec F.d1).zero_add _).symm }
      f2 := { toFun := fun z => phi.f2.toFun (r2.toFun z)
              map_add := fun z1 z2 => by rw [r2.map_add, phi.f2.map_add] }
      comm01 := fun _ => f2_zero_dim_unique hF.2 _ _
      comm12 := fun y => by
        have hy0 : y = (F2Vec V.d1).zero := f2_zero_dim_unique hV.2 y (F2Vec V.d1).zero
        rw [hy0, hom_map_zero, hom_map_zero, hom_map_zero] }
  refine ⟨ext, fun x => f2_zero_dim_unique hF.1 _ _,
               fun y => f2_zero_dim_unique hF.2 _ _,
               fun z => ?_⟩
  dsimp only [ext]
  rw [hr2 z]

private theorem part3_gamma_exact {F1 F2 F3 : RepA3}
    (i : RepA3Hom F1 F2) (p : RepA3Hom F2 F3)
    (hses : RepA3SES i p) (hQ1 : IsInQ F1) :
    IsShortExact (gammaMap i) (gammaMap p) := by
  have hp0_inj : ∀ x : (F2Vec F2.d0).Carrier, p.f0.toFun x = (F2Vec F3.d0).zero → x = (F2Vec F2.d0).zero := by
    intro x hx
    rcases (hses.1.2.1 x).mp hx with ⟨u, hu⟩
    have hu0 : u = (F2Vec F1.d0).zero := f2_zero_dim_unique hQ1.1 u _
    rw [← hu, hu0, hom_map_zero]
  have hp1_inj : ∀ y : (F2Vec F2.d1).Carrier, p.f1.toFun y = (F2Vec F3.d1).zero → y = (F2Vec F2.d1).zero := by
    intro y hy
    rcases (hses.2.1.2.1 y).mp hy with ⟨u, hu⟩
    have hu0 : u = (F2Vec F1.d1).zero := f2_zero_dim_unique hQ1.2 u _
    rw [← hu, hu0, hom_map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro a _
    exact Subtype.ext (f2_zero_dim_unique hQ1.1 a.val _)
  · intro b
    constructor
    · intro hb
      have hb0 : b.val = (F2Vec F2.d0).zero := hp0_inj b.val (congrArg Subtype.val hb)
      refine ⟨(gammaObj F1).zero, Subtype.ext ?_⟩
      dsimp only [gammaMap, gammaObj]
      rw [hom_map_zero, hb0]
    · rintro ⟨a, ha⟩
      have ha0 : a.val = (F2Vec F1.d0).zero := f2_zero_dim_unique hQ1.1 a.val _
      rw [← ha]
      apply Subtype.ext
      dsimp only [gammaMap, gammaObj]
      rw [ha0, hom_map_zero, hom_map_zero]
  · intro c
    rcases hses.1.2.2 c.val with ⟨b0, hb0⟩
    have hb_ker : F2.alpha.toFun b0 = (F2Vec F2.d1).zero := by
      apply hp1_inj
      rw [p.comm01, hb0, c.property]
    exact ⟨⟨b0, hb_ker⟩, Subtype.ext hb0⟩

private def injI0 : RepA3 where
  d0 := 1
  d1 := 0
  d2 := 0
  alpha := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  beta := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  comp_zero _ := funext fun i => Fin.elim0 i

private def injI1 : RepA3 where
  d0 := 1
  d1 := 1
  d2 := 0
  alpha := { toFun := fun x => x, map_add := fun _ _ => rfl }
  beta := { toFun := fun _ i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  comp_zero _ := funext fun i => Fin.elim0 i

private def injI2 : RepA3 where
  d0 := 0
  d1 := 1
  d2 := 1
  alpha := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  beta := { toFun := fun y => y, map_add := fun _ _ => rfl }
  comp_zero _ := rfl

private theorem injI0_is_injective : IsInjectiveRepA3 injI0 := by
  intro U V i hi phi
  rcases f2_left_inverse i.f0 hi.1 with ⟨r0, hr0⟩
  let ext : RepA3Hom V injI0 :=
    { f0 := { toFun := fun x => phi.f0.toFun (r0.toFun x)
              map_add := fun x y => by rw [r0.map_add, phi.f0.map_add] }
      f1 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
      f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
      comm01 := fun _ => funext fun j => Fin.elim0 j
      comm12 := fun _ => funext fun j => Fin.elim0 j }
  refine ⟨ext, fun x => ?_, fun _ => funext fun j => Fin.elim0 j, fun _ => funext fun j => Fin.elim0 j⟩
  dsimp only [ext]
  rw [hr0 x]

private theorem injI1_is_injective : IsInjectiveRepA3 injI1 := by
  intro U V i hi phi
  rcases f2_left_inverse i.f1 hi.2.1 with ⟨r1, hr1⟩
  let ext : RepA3Hom V injI1 :=
    { f0 := { toFun := fun x => phi.f1.toFun (r1.toFun (V.alpha.toFun x))
              map_add := fun x y => by rw [V.alpha.map_add, r1.map_add, phi.f1.map_add]; rfl }
      f1 := { toFun := fun y => phi.f1.toFun (r1.toFun y)
              map_add := fun y1 y2 => by rw [r1.map_add, phi.f1.map_add] }
      f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
      comm01 := fun _ => rfl
      comm12 := fun _ => funext fun j => Fin.elim0 j }
  refine ⟨ext, fun x => ?_, fun y => ?_, fun _ => funext fun j => Fin.elim0 j⟩
  · dsimp only [ext]
    rw [← i.comm01 x, hr1 (U.alpha.toFun x), phi.comm01 x]
    rfl
  · dsimp only [ext]
    rw [hr1 y]

private theorem injI2_is_injective : IsInjectiveRepA3 injI2 := by
  intro U V i hi phi
  rcases f2_left_inverse i.f2 hi.2.2 with ⟨r2, hr2⟩
  let ext : RepA3Hom V injI2 :=
    { f0 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
      f1 := { toFun := fun y => phi.f2.toFun (r2.toFun (V.beta.toFun y))
              map_add := fun y1 y2 => by rw [V.beta.map_add, r2.map_add, phi.f2.map_add]; rfl }
      f2 := { toFun := fun z => phi.f2.toFun (r2.toFun z)
              map_add := fun z1 z2 => by rw [r2.map_add, phi.f2.map_add] }
      comm01 := fun x => by
        dsimp only
        rw [V.comp_zero x, hom_map_zero, hom_map_zero]
        rfl
      comm12 := fun _ => rfl }
  refine ⟨ext, fun _ => funext fun j => Fin.elim0 j, fun y => ?_, fun z => ?_⟩
  · dsimp only [ext]
    rw [← i.comm12 y, hr2 (U.beta.toFun y), phi.comm12 y]
    rfl
  · dsimp only [ext]
    rw [hr2 z]

private def zeroAbGrp : AbGrp where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

private def part3_eps : RepA3Hom simpleS2 injI2 where
  f0 := { toFun := fun x => x, map_add := fun _ _ => rfl }
  f1 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f2 := { toFun := fun z => z, map_add := fun _ _ => rfl }
  comm01 _ := rfl
  comm12 _ := rfl

private def part3_d0 : RepA3Hom injI2 injI1 where
  f0 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def part3_d1 : RepA3Hom injI1 injI0 where
  f0 := { toFun := fun x => x, map_add := fun _ _ => rfl }
  f1 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := funext fun j => Fin.elim0 j
  comm12 _ := funext fun j => Fin.elim0 j

private def part3_q : RepA3Hom injI2 simpleS1 where
  f0 := { toFun := fun x => x, map_add := fun _ _ => rfl }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun _ j => Fin.elim0 j, map_add := fun _ _ => funext fun j => Fin.elim0 j }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def part3_j1 : RepA3Hom simpleS1 injI1 where
  f0 := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  f1 := { toFun := fun y => y, map_add := fun _ _ => rfl }
  f2 := { toFun := fun z => z, map_add := fun _ _ => rfl }
  comm01 _ := rfl
  comm12 _ := funext fun j => Fin.elim0 j

private def part3_gammaComplex : CochainComplex where
  obj
    | 0 => gammaObj injI2
    | 1 => gammaObj injI1
    | 2 => gammaObj injI0
    | _ + 3 => zeroAbGrp
  diff
    | 0 => gammaMap part3_d0
    | 1 => gammaMap part3_d1
    | _ + 2 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  d_comp_d
    | 0, x => by
        apply Subtype.ext
        funext i
        rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private def part3_gammaComplex1 : CochainComplex where
  obj
    | 0 => gammaObj injI1
    | 1 => gammaObj injI0
    | _ + 2 => zeroAbGrp
  diff
    | 0 => gammaMap part3_d1
    | _ + 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  d_comp_d
    | 0, _ => rfl
    | _ + 1, _ => rfl

private theorem part3_counterexample :
    (∀ F : RepA3, IsInQ F → IsInjectiveInQ F) ∧
    (∀ {F1 F2 F3 : RepA3} (i : RepA3Hom F1 F2) (p : RepA3Hom F2 F3),
      RepA3SES i p → IsInQ F1 → IsShortExact (gammaMap i) (gammaMap p)) ∧
    (IsInQ simpleS2 ∧ ¬ IsInQ simpleS1) ∧
    (∃ (I2 I1 I0 : RepA3)
       (eps : RepA3Hom simpleS2 I2) (d0 : RepA3Hom I2 I1) (d1 : RepA3Hom I1 I0)
       (q : RepA3Hom I2 simpleS1) (j1 : RepA3Hom simpleS1 I1),
      IsInjectiveRepA3 I2 ∧ IsInjectiveRepA3 I1 ∧ IsInjectiveRepA3 I0 ∧
      ¬ IsInQ I2 ∧
      eps.IsMono ∧ RepA3ExactAt eps d0 ∧ RepA3ExactAt d0 d1 ∧ d1.IsEpi ∧
      RepA3SES eps q ∧ j1.IsMono ∧ RepA3ExactAt j1 d1 ∧
      (∃ (C : CochainComplex)
         (h0 : C.obj 0 = gammaObj I2) (h1 : C.obj 1 = gammaObj I1) (h2 : C.obj 2 = gammaObj I0),
        (∀ x, h1 ▸ (C.diff 0).toFun (h0.symm ▸ x) = (gammaMap d0).toFun x) ∧
        (∀ y, h2 ▸ (C.diff 1).toFun (h1.symm ▸ y) = (gammaMap d1).toFun y) ∧
        (∀ k : Nat, IsTrivialAb (C.obj (k + 3))) ∧
        CohomVanishes C 0 ∧ CohomVanishes C 1 ∧ ¬ CohomVanishes C 2) ∧
      (∃ (C1 : CochainComplex)
         (h0 : C1.obj 0 = gammaObj I1) (h1 : C1.obj 1 = gammaObj I0),
        (∀ y, h1 ▸ (C1.diff 0).toFun (h0.symm ▸ y) = (gammaMap d1).toFun y) ∧
        (∀ k : Nat, IsTrivialAb (C1.obj (k + 2))) ∧
        CohomVanishes C1 0 ∧ ¬ CohomVanishes C1 1)) := by
  refine ⟨part3_q_all_inj, fun i p hses hQ1 => part3_gamma_exact i p hses hQ1, ?_, ?_⟩
  · exact ⟨⟨rfl, rfl⟩, fun h => Nat.noConfusion h.2⟩
  · refine ⟨injI2, injI1, injI0, part3_eps, part3_d0, part3_d1, part3_q, part3_j1,
            injI2_is_injective, injI1_is_injective, injI0_is_injective,
            fun h => Nat.noConfusion h.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- eps.IsMono
      exact ⟨fun x hx => hx, fun y _ => funext fun j => Fin.elim0 j, fun z hz => hz⟩
    · -- RepA3ExactAt eps d0
      refine ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩,
              fun y => ⟨fun hy => ⟨fun j => Fin.elim0 j, hy.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩,
              fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩⟩
    · -- RepA3ExactAt d0 d1
      refine ⟨fun x => ⟨fun hx => ⟨fun j => Fin.elim0 j, hx.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩,
              fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
              fun z => ⟨fun _ => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩, fun _ => funext fun j => Fin.elim0 j⟩⟩
    · -- d1.IsEpi
      exact ⟨fun x => ⟨x, rfl⟩, fun y => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩,
             fun z => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩⟩
    · -- RepA3SES eps q
      refine ⟨⟨fun x hx => hx, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩, fun z => ⟨z, rfl⟩⟩,
              ⟨fun y _ => funext fun j => Fin.elim0 j,
               fun y => ⟨fun hy => ⟨fun j => Fin.elim0 j, hy.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩,
               fun z => ⟨z, rfl⟩⟩,
              ⟨fun z hz => hz,
               fun z => ⟨fun _ => ⟨z, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
               fun z => ⟨fun _ => false, funext fun j => Fin.elim0 j⟩⟩⟩
    · -- j1.IsMono
      exact ⟨fun x _ => funext fun j => Fin.elim0 j, fun y hy => hy, fun z _ => funext fun j => Fin.elim0 j⟩
    · -- RepA3ExactAt j1 d1
      refine ⟨fun x => ⟨fun hx => ⟨fun j => Fin.elim0 j, hx.symm⟩, fun ⟨_, hu⟩ => hu.symm⟩,
              fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => funext fun j => Fin.elim0 j⟩,
              fun z => ⟨fun _ => ⟨fun j => Fin.elim0 j, funext fun j => Fin.elim0 j⟩,
                        fun _ => funext fun j => Fin.elim0 j⟩⟩
    · -- Complex C = Gamma(I2 -> I1 -> I0 -> 0)
      refine ⟨part3_gammaComplex, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
              fun _ x => by cases x; rfl, ?_, ?_, ?_⟩
      · intro x _
        exact Subtype.ext (funext fun j => Fin.elim0 j)
      · intro y _
        refine ⟨(gammaObj injI2).zero, Subtype.ext ?_⟩
        exact y.property.symm
      · intro hvan
        let nonZero : (gammaObj injI0).Carrier := ⟨fun _ => true, funext fun j => Fin.elim0 j⟩
        rcases hvan nonZero rfl with ⟨y, hy⟩
        have hy0 : y.val = (F2Vec 1).zero := y.property
        have hfalse : false = true := by
          have h1 : y.val ⟨0, Nat.zero_lt_one⟩ = true := congrFun (congrArg Subtype.val hy) ⟨0, Nat.zero_lt_one⟩
          rw [hy0] at h1
          exact h1
        exact Bool.noConfusion hfalse
    · -- Complex C1 = Gamma(I1 -> I0 -> 0)
      refine ⟨part3_gammaComplex1, rfl, rfl, fun _ => rfl,
              fun _ x => by cases x; rfl, ?_, ?_⟩
      · intro y _
        exact Subtype.ext y.property
      · intro hvan
        let nonZero : (gammaObj injI0).Carrier := ⟨fun _ => true, funext fun j => Fin.elim0 j⟩
        rcases hvan nonZero rfl with ⟨y, hy⟩
        have hy0 : y.val = (F2Vec 1).zero := y.property
        have hfalse : false = true := by
          have h1 : y.val ⟨0, Nat.zero_lt_one⟩ = true := congrFun (congrArg Subtype.val hy) ⟨0, Nat.zero_lt_one⟩
          rw [hy0] at h1
          exact h1
        exact Bool.noConfusion hfalse

/-! ## Section 3: Part 4 — Commutative Ring, Module & Localization Algebra -/

private theorem ring_add_zero (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_cancel_left (R : CommRing) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [R.add_left_neg]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) (R.add a c) := by rw [h]
    _ = R.add (R.add (R.neg a) a) c := (R.add_assoc _ _ _).symm
    _ = R.add R.zero c := by rw [R.add_left_neg]
    _ = c := R.zero_add c

private theorem ring_mul_one (R : CommRing) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CommRing) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply ring_cancel_left R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (R : CommRing) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ringPow_one (R : CommRing) (n : Nat) : ringPow R R.one n = R.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [ringPow]
      rw [ih, R.one_mul]

private theorem ringPow_add (R : CommRing) (a : R.Carrier) (m n : Nat) :
    ringPow R a (m + n) = R.mul (ringPow R a m) (ringPow R a n) := by
  induction n with
  | zero =>
      dsimp only [ringPow]
      rw [Nat.add_zero, ring_mul_one]
  | succ k ih =>
      change R.mul (ringPow R a (m + k)) a = R.mul (ringPow R a m) (R.mul (ringPow R a k) a)
      rw [ih, R.mul_assoc]

private theorem ringPow_mul (R : CommRing) (a b : R.Carrier) (n : Nat) :
    ringPow R (R.mul a b) n = R.mul (ringPow R a n) (ringPow R b n) := by
  induction n with
  | zero =>
      dsimp only [ringPow]
      exact (R.one_mul R.one).symm
  | succ k ih =>
      dsimp only [ringPow]
      rw [ih, R.mul_assoc, ← R.mul_assoc (ringPow R b k) a b, R.mul_comm (ringPow R b k) a,
          R.mul_assoc a, ← R.mul_assoc (ringPow R a k) a]

private theorem ringFinSum_mul_left (R : CommRing) (a : R.Carrier) {n : Nat}
    (g : Fin n → R.Carrier) :
    R.mul a (ringFinSum R g) = ringFinSum R (fun i => R.mul a (g i)) := by
  induction n with
  | zero => exact ring_mul_zero R a
  | succ k ih =>
      dsimp only [ringFinSum]
      rw [R.left_distrib, ih]

private theorem exists_pow_two_comb (R : CommRing) (a b : R.Carrier) :
    ∀ M N : Nat, ∃ u v : R.Carrier,
      R.add (R.mul u (ringPow R a M)) (R.mul v (ringPow R b N)) =
      ringPow R (R.add a b) (M + N) := by
  intro M
  induction M with
  | zero =>
      intro N
      refine ⟨ringPow R (R.add a b) N, R.zero, ?_⟩
      dsimp only [ringPow]
      rw [ring_mul_one, ring_zero_mul, ring_add_zero, Nat.zero_add]
  | succ m ihm =>
      intro N
      induction N with
      | zero =>
          refine ⟨R.zero, ringPow R (R.add a b) (m + 1), ?_⟩
          dsimp only [ringPow]
          rw [ring_zero_mul, R.zero_add, ring_mul_one]
      | succ n ihn =>
          rcases ihm (n + 1) with ⟨u1, v1, h1⟩
          rcases ihn with ⟨u2, v2, h2⟩
          refine ⟨R.add u1 (R.mul b u2), R.add (R.mul a v1) v2, ?_⟩
          have hpow : ringPow R (R.add a b) (m + 1 + (n + 1)) =
              R.add (R.mul a (ringPow R (R.add a b) (m + (n + 1))))
                    (R.mul b (ringPow R (R.add a b) (m + 1 + n))) := by
            have heq1 : m + 1 + (n + 1) = (m + (n + 1)) + 1 := by omega
            have heq2 : m + (n + 1) = m + 1 + n := by omega
            rw [heq1]
            change R.mul (ringPow R (R.add a b) (m + (n + 1))) (R.add a b) = _
            rw [R.mul_comm, ring_right_distrib]
            congr 1
            rw [heq2]
          rw [hpow, ← h1, ← h2, R.left_distrib, R.left_distrib,
              ring_right_distrib, ring_right_distrib]
          have ht1 : R.mul a (R.mul u1 (ringPow R a m)) =
              R.mul u1 (ringPow R a (m + 1)) := by
            change R.mul a (R.mul u1 (ringPow R a m)) = R.mul u1 (R.mul (ringPow R a m) a)
            rw [← R.mul_assoc, R.mul_comm a u1, R.mul_assoc, R.mul_comm a (ringPow R a m)]
          have ht2 : R.mul a (R.mul v1 (ringPow R b (n + 1))) =
              R.mul (R.mul a v1) (ringPow R b (n + 1)) :=
            (R.mul_assoc a v1 _).symm
          have ht3 : R.mul b (R.mul u2 (ringPow R a (m + 1))) =
              R.mul (R.mul b u2) (ringPow R a (m + 1)) :=
            (R.mul_assoc b u2 _).symm
          have ht4 : R.mul b (R.mul v2 (ringPow R b n)) =
              R.mul v2 (ringPow R b (n + 1)) := by
            change R.mul b (R.mul v2 (ringPow R b n)) = R.mul v2 (R.mul (ringPow R b n) b)
            rw [← R.mul_assoc, R.mul_comm b v2, R.mul_assoc, R.mul_comm b (ringPow R b n)]
          rw [ht1, ht2, ht3, ht4]
          rw [R.add_assoc, ← R.add_assoc (R.mul (R.mul b u2) _),
              R.add_comm (R.mul (R.mul b u2) _), R.add_assoc (R.mul (R.mul a v1) _),
              ← R.add_assoc]

private theorem exists_pow_sum_comb (R : CommRing) (N : Nat) :
    ∀ {r : Nat} (f c : Fin (r + 1) → R.Carrier),
      ∃ d : Fin (r + 1) → R.Carrier,
        ringFinSum R (fun i => R.mul (d i) (ringPow R (f i) N)) =
        ringPow R (ringFinSum R (fun i => R.mul (c i) (f i))) ((r + 1) * N) := by
  intro r
  induction r with
  | zero =>
      intro f c
      refine ⟨fun i => ringPow R (c i) N, ?_⟩
      dsimp only [ringFinSum]
      rw [R.zero_add, R.zero_add, Nat.one_mul, ringPow_mul]
  | succ k ih =>
      intro f c
      let A := ringFinSum R (fun i : Fin (k + 1) => R.mul (c i.castSucc) (f i.castSucc))
      let B := R.mul (c (Fin.last (k + 1))) (f (Fin.last (k + 1)))
      rcases ih (fun i : Fin (k + 1) => f i.castSucc) (fun i : Fin (k + 1) => c i.castSucc) with ⟨d', hd'⟩
      rcases exists_pow_two_comb R A B ((k + 1) * N) N with ⟨u, v, huv⟩
      let d : Fin (k + 2) → R.Carrier :=
        Fin.lastCases (R.mul v (ringPow R (c (Fin.last (k + 1))) N)) (fun i => R.mul u (d' i))
      refine ⟨d, ?_⟩
      have hmul_eq : (k + 2) * N = (k + 1) * N + N := Nat.succ_mul (k + 1) N
      rw [hmul_eq]
      change R.add (ringFinSum R (fun i : Fin (k + 1) => R.mul (d i.castSucc) (ringPow R (f i.castSucc) N)))
        (R.mul (d (Fin.last (k + 1))) (ringPow R (f (Fin.last (k + 1))) N)) = ringPow R (R.add A B) ((k + 1) * N + N)
      rw [← huv, ← hd', ringFinSum_mul_left]
      have hleft : ringFinSum R (fun i : Fin (k + 1) => R.mul (d i.castSucc) (ringPow R (f i.castSucc) N)) =
          ringFinSum R (fun i : Fin (k + 1) => R.mul u (R.mul (d' i) (ringPow R (f i.castSucc) N))) := by
        have hcongr : ∀ {m : Nat} (g1 g2 : Fin m → R.Carrier), (∀ i, g1 i = g2 i) →
            ringFinSum R g1 = ringFinSum R g2 := by
          intro m
          induction m with
          | zero => intro _ _ _; rfl
          | succ s ihs =>
              intro g1 g2 hg
              dsimp only [ringFinSum]
              rw [ihs _ _ (fun i => hg i.castSucc), hg (Fin.last s)]
        apply hcongr
        intro i
        dsimp only [d]
        rw [Fin.lastCases_castSucc, R.mul_assoc]
      have hright : R.mul (d (Fin.last (k + 1))) (ringPow R (f (Fin.last (k + 1))) N) = R.mul v (ringPow R B N) := by
        dsimp only [d, B]
        rw [Fin.lastCases_last, ringPow_mul, R.mul_assoc]
      rw [hleft, hright]

private theorem exists_pow_unit_comb (R : CommRing) {r : Nat} (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) (N : Nat) :
    ∃ d : Fin r → R.Carrier,
      ringFinSum R (fun i => R.mul (d i) (ringPow R (f i) N)) = R.one := by
  cases r with
  | zero =>
      rcases hcov with ⟨_, hc⟩
      exact ⟨fun i => Fin.elim0 i, hc⟩
  | succ k =>
      rcases hcov with ⟨c, hc⟩
      rcases exists_pow_sum_comb R N f c with ⟨d, hd⟩
      rw [hc, ringPow_one] at hd
      exact ⟨d, hd⟩

/-! ### Module & Localization Helpers -/

private theorem mod_add_zero {R : CommRing} (M : RMod R) (m : M.Carrier) : M.add m M.zero = m := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : CommRing} (M : RMod R) (m : M.Carrier) :
    M.add m (M.neg m) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_cancel_left {R : CommRing} (M : RMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  calc y = M.add M.zero y := (M.zero_add y).symm
    _ = M.add (M.add (M.neg x) x) y := by rw [M.add_left_neg]
    _ = M.add (M.neg x) (M.add x y) := M.add_assoc _ _ _
    _ = M.add (M.neg x) (M.add x z) := by rw [h]
    _ = M.add (M.add (M.neg x) x) z := (M.add_assoc _ _ _).symm
    _ = M.add M.zero z := by rw [M.add_left_neg]
    _ = z := M.zero_add z

private theorem mod_neg_add {R : CommRing} (M : RMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply mod_cancel_left M (x := M.add x y)
  rw [mod_add_right_neg]
  calc M.zero = M.add M.zero M.zero := (M.zero_add M.zero).symm
    _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by
          rw [mod_add_right_neg, mod_add_right_neg]
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := M.add_assoc _ _ _
    _ = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := by
          rw [← M.add_assoc (M.neg x) y, M.add_comm (M.neg x) y, M.add_assoc]
    _ = M.add (M.add x y) (M.add (M.neg x) (M.neg y)) := (M.add_assoc _ _ _).symm

private theorem mod_neg_zero {R : CommRing} (M : RMod R) : M.neg M.zero = M.zero :=
  mod_cancel_left M (by rw [mod_add_right_neg, M.zero_add])

private theorem mod_neg_neg {R : CommRing} (M : RMod R) (x : M.Carrier) : M.neg (M.neg x) = x :=
  mod_cancel_left M (by rw [mod_add_right_neg, M.add_left_neg])

private theorem mod_smul_zero {R : CommRing} (M : RMod R) (a : R.Carrier) :
    M.smul a M.zero = M.zero := by
  apply mod_cancel_left M (x := M.smul a M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem mod_zero_smul {R : CommRing} (M : RMod R) (m : M.Carrier) :
    M.smul R.zero m = M.zero := by
  apply mod_cancel_left M (x := M.smul R.zero m)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private theorem mod_smul_neg {R : CommRing} (M : RMod R) (a : R.Carrier) (m : M.Carrier) :
    M.smul a (M.neg m) = M.neg (M.smul a m) := by
  apply mod_cancel_left M (x := M.smul a m)
  rw [← M.smul_add, mod_add_right_neg, mod_smul_zero, mod_add_right_neg]

private theorem mod_sub_zero_iff {R : CommRing} (M : RMod R) (x y : M.Carrier) :
    M.add x (M.neg y) = M.zero ↔ x = y := by
  constructor
  · intro h
    calc x = M.add x M.zero := (mod_add_zero M x).symm
      _ = M.add x (M.add (M.neg y) y) := by rw [M.add_left_neg]
      _ = M.add (M.add x (M.neg y)) y := (M.add_assoc _ _ _).symm
      _ = M.add M.zero y := by rw [h]
      _ = y := M.zero_add y
  · intro h
    rw [h, mod_add_right_neg]

private theorem mod_smul_comm {R : CommRing} (M : RMod R) (a b : R.Carrier) (m : M.Carrier) :
    M.smul a (M.smul b m) = M.smul b (M.smul a m) := by
  rw [← M.mul_smul, R.mul_comm, M.mul_smul]

private theorem locRel_refl (R : CommRing) (M : RMod R) (g : R.Carrier) (p : M.Carrier × Nat) :
    LocRel R M g p p :=
  ⟨0, by rw [mod_add_right_neg, mod_smul_zero]⟩

private theorem locRel_symm {R : CommRing} {M : RMod R} {g : R.Carrier} {p q : M.Carrier × Nat}
    (h : LocRel R M g p q) : LocRel R M g q p := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hneg := congrArg M.neg ht
  rw [mod_neg_zero, ← mod_smul_neg, mod_neg_add, mod_neg_neg, M.add_comm] at hneg
  exact hneg

private theorem locRel_trans {R : CommRing} {M : RMod R} {g : R.Carrier}
    {p q w : M.Carrier × Nat} (h1 : LocRel R M g p q) (h2 : LocRel R M g q w) :
    LocRel R M g p w := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 + t2 + q.2, ?_⟩
  have ha : M.smul (ringPow R g t1) (M.smul (ringPow R g q.2) p.1) =
      M.smul (ringPow R g t1) (M.smul (ringPow R g p.2) q.1) := by
    rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at ht1
    exact ht1
  have hb : M.smul (ringPow R g t2) (M.smul (ringPow R g w.2) q.1) =
      M.smul (ringPow R g t2) (M.smul (ringPow R g q.2) w.1) := by
    rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at ht2
    exact ht2
  rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff]
  calc M.smul (ringPow R g (t1 + t2 + q.2)) (M.smul (ringPow R g w.2) p.1)
      = M.smul (ringPow R g t2) (M.smul (ringPow R g w.2)
          (M.smul (ringPow R g t1) (M.smul (ringPow R g q.2) p.1))) := by
        rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
        rw [mod_smul_comm M (ringPow R g q.2) (ringPow R g w.2),
            mod_smul_comm M (ringPow R g t2) (ringPow R g w.2),
            mod_smul_comm M (ringPow R g t1) (ringPow R g w.2),
            mod_smul_comm M (ringPow R g t1) (ringPow R g t2),
            mod_smul_comm M (ringPow R g w.2) (ringPow R g t2)]
    _ = M.smul (ringPow R g t2) (M.smul (ringPow R g w.2)
          (M.smul (ringPow R g t1) (M.smul (ringPow R g p.2) q.1))) := by rw [ha]
    _ = M.smul (ringPow R g t1) (M.smul (ringPow R g p.2)
          (M.smul (ringPow R g t2) (M.smul (ringPow R g w.2) q.1))) := by
        rw [mod_smul_comm M (ringPow R g w.2) (ringPow R g t1),
            mod_smul_comm M (ringPow R g t2) (ringPow R g t1),
            mod_smul_comm M (ringPow R g w.2) (ringPow R g p.2),
            mod_smul_comm M (ringPow R g t2) (ringPow R g p.2)]
    _ = M.smul (ringPow R g t1) (M.smul (ringPow R g p.2)
          (M.smul (ringPow R g t2) (M.smul (ringPow R g q.2) w.1))) := by rw [hb]
    _ = M.smul (ringPow R g (t1 + t2 + q.2)) (M.smul (ringPow R g p.2) w.1) := by
        rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
        rw [mod_smul_comm M (ringPow R g p.2) (ringPow R g t2),
            mod_smul_comm M (ringPow R g p.2) (ringPow R g q.2)]

private theorem loc_quot_eq_iff (R : CommRing) (M : RMod R) (g : R.Carrier)
    (p q : M.Carrier × Nat) :
    Quot.mk (LocRel R M g) p = Quot.mk (LocRel R M g) q ↔ LocRel R M g p q := by
  constructor
  · intro heq
    let P : LocMod R M g → Prop := Quot.lift (fun x => LocRel R M g p x)
      (fun x1 x2 hx => propext ⟨fun h1 => locRel_trans h1 hx, fun h2 => locRel_trans h2 (locRel_symm hx)⟩)
    have h : P (Quot.mk (LocRel R M g) p) = P (Quot.mk (LocRel R M g) q) := congrArg P heq
    exact h.mp (locRel_refl R M g p)
  · exact Quot.sound

private theorem locAddRaw_resp (R : CommRing) (M : RMod R) (g : R.Carrier)
    {p1 p2 q1 q2 : M.Carrier × Nat}
    (hp : LocRel R M g p1 p2) (hq : LocRel R M g q1 q2) :
    LocRel R M g (locAddRaw R M g p1 q1) (locAddRaw R M g p2 q2) := by
  rcases hp with ⟨tp, htp⟩
  rcases hq with ⟨tq, htq⟩
  refine ⟨tp + tq, ?_⟩
  rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at htp htq ⊢
  dsimp only [locAddRaw]
  rw [M.smul_add, M.smul_add, M.smul_add, M.smul_add]
  have h1 : M.smul (ringPow R g (tp + tq))
      (M.smul (ringPow R g (p2.2 + q2.2)) (M.smul (ringPow R g q1.2) p1.1)) =
      M.smul (ringPow R g (tp + tq))
      (M.smul (ringPow R g (p1.2 + q1.2)) (M.smul (ringPow R g q2.2) p2.1)) := by
    calc M.smul (ringPow R g (tp + tq))
            (M.smul (ringPow R g (p2.2 + q2.2)) (M.smul (ringPow R g q1.2) p1.1))
        = M.smul (ringPow R g tq) (M.smul (ringPow R g q2.2) (M.smul (ringPow R g q1.2)
            (M.smul (ringPow R g tp) (M.smul (ringPow R g p2.2) p1.1)))) := by
          rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
          rw [mod_smul_comm M (ringPow R g tp) (ringPow R g tq),
              mod_smul_comm M (ringPow R g p2.2) (ringPow R g q2.2),
              mod_smul_comm M (ringPow R g tp) (ringPow R g q2.2),
              mod_smul_comm M (ringPow R g p2.2) (ringPow R g q1.2),
              mod_smul_comm M (ringPow R g tp) (ringPow R g q1.2)]
      _ = M.smul (ringPow R g tq) (M.smul (ringPow R g q2.2) (M.smul (ringPow R g q1.2)
            (M.smul (ringPow R g tp) (M.smul (ringPow R g p1.2) p2.1)))) := by rw [htp]
      _ = M.smul (ringPow R g (tp + tq))
            (M.smul (ringPow R g (p1.2 + q1.2)) (M.smul (ringPow R g q2.2) p2.1)) := by
          rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
          rw [mod_smul_comm M (ringPow R g tp) (ringPow R g tq),
              mod_smul_comm M (ringPow R g p1.2) (ringPow R g q1.2),
              mod_smul_comm M (ringPow R g q2.2) (ringPow R g q1.2),
              mod_smul_comm M (ringPow R g q2.2) (ringPow R g tp),
              mod_smul_comm M (ringPow R g q1.2) (ringPow R g tp),
              mod_smul_comm M (ringPow R g q2.2) (ringPow R g p1.2)]
  have h2 : M.smul (ringPow R g (tp + tq))
      (M.smul (ringPow R g (p2.2 + q2.2)) (M.smul (ringPow R g p1.2) q1.1)) =
      M.smul (ringPow R g (tp + tq))
      (M.smul (ringPow R g (p1.2 + q1.2)) (M.smul (ringPow R g p2.2) q2.1)) := by
    calc M.smul (ringPow R g (tp + tq))
            (M.smul (ringPow R g (p2.2 + q2.2)) (M.smul (ringPow R g p1.2) q1.1))
        = M.smul (ringPow R g tp) (M.smul (ringPow R g p2.2) (M.smul (ringPow R g p1.2)
            (M.smul (ringPow R g tq) (M.smul (ringPow R g q2.2) q1.1)))) := by
          rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
          rw [mod_smul_comm M (ringPow R g tq) (ringPow R g p2.2),
              mod_smul_comm M (ringPow R g q2.2) (ringPow R g p1.2),
              mod_smul_comm M (ringPow R g tq) (ringPow R g p1.2)]
      _ = M.smul (ringPow R g tp) (M.smul (ringPow R g p2.2) (M.smul (ringPow R g p1.2)
            (M.smul (ringPow R g tq) (M.smul (ringPow R g q1.2) q2.1)))) := by rw [htq]
      _ = M.smul (ringPow R g (tp + tq))
            (M.smul (ringPow R g (p1.2 + q1.2)) (M.smul (ringPow R g p2.2) q2.1)) := by
          rw [ringPow_add, ringPow_add, M.mul_smul, M.mul_smul]
          rw [mod_smul_comm M (ringPow R g p2.2) (ringPow R g p1.2),
              mod_smul_comm M (ringPow R g p2.2) (ringPow R g tq),
              mod_smul_comm M (ringPow R g p1.2) (ringPow R g tq),
              mod_smul_comm M (ringPow R g p2.2) (ringPow R g q1.2)]
  rw [h1, h2]

private def locAbGrp (R : CommRing) (M : RMod R) (g : R.Carrier) : AbGrp where
  Carrier := LocMod R M g
  zero := Quot.mk (LocRel R M g) (M.zero, 0)
  add := Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk (LocRel R M g) (locAddRaw R M g p q))
      (fun _ _ hq => Quot.sound (locAddRaw_resp R M g (locRel_refl R M g p) hq)))
    (fun p1 p2 hp => funext fun y => by
      induction y using Quot.ind with
      | _ q => exact Quot.sound (locAddRaw_resp R M g hp (locRel_refl R M g q)))
  neg := Quot.lift (fun p => Quot.mk (LocRel R M g) (M.neg p.1, p.2))
    (fun _ _ ⟨t, ht⟩ => Quot.sound ⟨t, by
      dsimp only
      rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at ht
      rw [M.smul_add, mod_smul_neg, mod_smul_neg, mod_smul_neg, mod_smul_neg,
          mod_smul_neg, mod_sub_zero_iff, ht]⟩)
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ p =>
    induction b using Quot.ind with
    | _ q =>
    induction c using Quot.ind with
    | _ w =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, mod_sub_zero_iff]
    rw [M.smul_add, M.smul_add, M.smul_add, M.smul_add,
        M.smul_add, M.smul_add, M.add_assoc]
    have e1 : ∀ x : M.Carrier,
        M.smul (ringPow R g (p.2 + (q.2 + w.2))) (M.smul (ringPow R g w.2) (M.smul (ringPow R g q.2) x)) =
        M.smul (ringPow R g (p.2 + q.2 + w.2)) (M.smul (ringPow R g (q.2 + w.2)) x) := by
      intro x
      rw [Nat.add_assoc, ringPow_add R g q.2 w.2, M.mul_smul, mod_smul_comm M (ringPow R g w.2)]
    have e2 : ∀ x : M.Carrier,
        M.smul (ringPow R g (p.2 + (q.2 + w.2))) (M.smul (ringPow R g w.2) (M.smul (ringPow R g p.2) x)) =
        M.smul (ringPow R g (p.2 + q.2 + w.2)) (M.smul (ringPow R g p.2) (M.smul (ringPow R g w.2) x)) := by
      intro x
      rw [Nat.add_assoc, mod_smul_comm M (ringPow R g w.2)]
    have e3 : ∀ x : M.Carrier,
        M.smul (ringPow R g (p.2 + (q.2 + w.2))) (M.smul (ringPow R g (p.2 + q.2)) x) =
        M.smul (ringPow R g (p.2 + q.2 + w.2)) (M.smul (ringPow R g p.2) (M.smul (ringPow R g q.2) x)) := by
      intro x
      rw [Nat.add_assoc, ringPow_add R g p.2 q.2, M.mul_smul]
    rw [e1, e2, e3]
  zero_add a := by
    induction a using Quot.ind with
    | _ p =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, M.one_smul, mod_smul_zero, M.zero_add, Nat.zero_add, mod_add_right_neg]
  add_left_neg a := by
    induction a using Quot.ind with
    | _ p =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, M.one_smul, mod_smul_zero, mod_smul_neg, M.add_left_neg, mod_add_right_neg]
  add_comm a b := by
    induction a using Quot.ind with
    | _ p =>
    induction b using Quot.ind with
    | _ q =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, Nat.add_comm p.2 q.2, M.add_comm (M.smul (ringPow R g q.2) p.1), mod_add_right_neg]

private def locSmul (R : CommRing) (M : RMod R) (g a : R.Carrier) :
    AbHom (locAbGrp R M g) (locAbGrp R M g) where
  toFun := Quot.lift (fun p => Quot.mk (LocRel R M g) (M.smul a p.1, p.2))
    (fun _ _ ⟨t, ht⟩ => Quot.sound ⟨t, by
      rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at ht ⊢
      rw [mod_smul_comm M (ringPow R g _) a, mod_smul_comm M (ringPow R g t) a,
          mod_smul_comm M (ringPow R g _) a, mod_smul_comm M (ringPow R g t) a, ht]⟩)
  map_add x y := by
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, M.smul_add, mod_smul_comm M a (ringPow R g q.2),
        mod_smul_comm M a (ringPow R g p.2), mod_add_right_neg]

private theorem locSmul_one (R : CommRing) (M : RMod R) (g : R.Carrier) (x : LocMod R M g) :
    (locSmul R M g R.one).toFun x = x := by
  induction x using Quot.ind with
  | _ p =>
  dsimp only [locSmul]
  rw [M.one_smul]

private theorem locSmul_mul (R : CommRing) (M : RMod R) (g a b : R.Carrier) (x : LocMod R M g) :
    (locSmul R M g (R.mul a b)).toFun x =
    (locSmul R M g a).toFun ((locSmul R M g b).toFun x) := by
  induction x using Quot.ind with
  | _ p =>
  dsimp only [locSmul]
  rw [M.mul_smul]

private theorem locSmul_add_ring (R : CommRing) (M : RMod R) (g a b : R.Carrier) (x : LocMod R M g) :
    (locSmul R M g (R.add a b)).toFun x =
    (locAbGrp R M g).add ((locSmul R M g a).toFun x) ((locSmul R M g b).toFun x) := by
  induction x using Quot.ind with
  | _ p =>
  apply Quot.sound
  refine ⟨0, ?_⟩
  dsimp only [locAddRaw, ringPow]
  rw [M.one_smul, M.add_smul, ringPow_add, M.mul_smul, M.smul_add, mod_add_right_neg]

private theorem locSmul_finSum (R : CommRing) (M : RMod R) (g : R.Carrier) {n : Nat}
    (c : Fin n → R.Carrier) (x : LocMod R M g) :
    (locSmul R M g (ringFinSum R c)).toFun x =
    abFinSum (locAbGrp R M g) (fun i => (locSmul R M g (c i)).toFun x) := by
  induction n with
  | zero =>
      dsimp only [ringFinSum, abFinSum]
      induction x using Quot.ind with
      | _ p =>
      apply Quot.sound
      refine ⟨0, ?_⟩
      dsimp only [ringPow]
      rw [M.one_smul, M.one_smul, mod_zero_smul, mod_smul_zero, mod_add_right_neg]
  | succ k ih =>
      dsimp only [ringFinSum, abFinSum]
      rw [locSmul_add_ring, ih]

private def locRes (R : CommRing) (M : RMod R) {a b c : R.Carrier} (h : c = R.mul a b) :
    AbHom (locAbGrp R M a) (locAbGrp R M c) where
  toFun := Quot.lift (fun p => Quot.mk (LocRel R M c) (M.smul (ringPow R b p.2) p.1, p.2))
    (fun p q ⟨t, ht⟩ => Quot.sound ⟨t, by
      rw [h, ringPow_mul, ringPow_mul, ringPow_mul]
      rw [M.smul_add, mod_smul_neg, mod_sub_zero_iff] at ht ⊢
      have hL : M.smul (R.mul (ringPow R a t) (ringPow R b t))
          (M.smul (R.mul (ringPow R a q.2) (ringPow R b q.2)) (M.smul (ringPow R b p.2) p.1)) =
          M.smul (ringPow R b t) (M.smul (ringPow R b q.2) (M.smul (ringPow R b p.2)
            (M.smul (ringPow R a t) (M.smul (ringPow R a q.2) p.1)))) := by
        rw [M.mul_smul, M.mul_smul, mod_smul_comm M (ringPow R a t) (ringPow R b t),
            mod_smul_comm M (ringPow R a t) (ringPow R a q.2),
            mod_smul_comm M (ringPow R a t) (ringPow R b q.2),
            mod_smul_comm M (ringPow R a q.2) (ringPow R b q.2),
            mod_smul_comm M (ringPow R a t) (ringPow R b p.2),
            mod_smul_comm M (ringPow R a q.2) (ringPow R b p.2),
            mod_smul_comm M (ringPow R a q.2) (ringPow R a t)]
      have hR : M.smul (R.mul (ringPow R a t) (ringPow R b t))
          (M.smul (R.mul (ringPow R a p.2) (ringPow R b p.2)) (M.smul (ringPow R b q.2) q.1)) =
          M.smul (ringPow R b t) (M.smul (ringPow R b q.2) (M.smul (ringPow R b p.2)
            (M.smul (ringPow R a t) (M.smul (ringPow R a p.2) q.1)))) := by
        rw [M.mul_smul, M.mul_smul, mod_smul_comm M (ringPow R a t) (ringPow R b t),
            mod_smul_comm M (ringPow R a t) (ringPow R a p.2),
            mod_smul_comm M (ringPow R a t) (ringPow R b p.2),
            mod_smul_comm M (ringPow R a p.2) (ringPow R b p.2),
            mod_smul_comm M (ringPow R a t) (ringPow R b q.2),
            mod_smul_comm M (ringPow R a p.2) (ringPow R b q.2),
            mod_smul_comm M (ringPow R a p.2) (ringPow R a t),
            mod_smul_comm M (ringPow R b p.2) (ringPow R b q.2)]
      rw [hL, hR, ht]⟩)
  map_add x y := by
    induction x using Quot.ind with
    | _ p =>
    induction y using Quot.ind with
    | _ q =>
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [locAddRaw, ringPow]
    rw [M.one_smul, mod_sub_zero_iff]
    congr 1
    rw [h, ringPow_add R b p.2 q.2, M.smul_add, ringPow_mul, ringPow_mul,
        M.mul_smul, M.mul_smul, M.mul_smul, M.mul_smul]
    congr 1
    · rw [mod_smul_comm M (ringPow R b p.2) (ringPow R b q.2),
          mod_smul_comm M (ringPow R b p.2) (ringPow R a q.2),
          mod_smul_comm M (ringPow R b q.2) (ringPow R a q.2),
          mod_smul_comm M (ringPow R b q.2) (ringPow R b p.2)]
    · rw [mod_smul_comm M (ringPow R b q.2) (ringPow R a p.2),
          mod_smul_comm M (ringPow R b p.2) (ringPow R a p.2)]

private theorem locRes_smul (R : CommRing) (M : RMod R) {a b c : R.Carrier} (h : c = R.mul a b)
    (s : R.Carrier) (x : LocMod R M a) :
    (locRes R M h).toFun ((locSmul R M a s).toFun x) =
    (locSmul R M c s).toFun ((locRes R M h).toFun x) := by
  induction x using Quot.ind with
  | _ p =>
  dsimp only [locRes, locSmul]
  rw [mod_smul_comm]

private theorem locRes_zero_iff (R : CommRing) (M : RMod R) {a b c : R.Carrier} (h : c = R.mul a b)
    (x : LocMod R M a) :
    (locRes R M h).toFun x = (locAbGrp R M c).zero →
    ∃ t : Nat, (locSmul R M a (ringPow R b t)).toFun x = (locAbGrp R M a).zero := by
  induction x using Quot.ind with
  | _ p =>
  intro h0
  rcases (loc_quot_eq_iff R M c _ _).mp h0 with ⟨t, ht⟩
  dsimp only [ringPow] at ht
  rw [M.one_smul, mod_smul_zero, mod_neg_zero, mod_add_zero, h, ringPow_mul, M.mul_smul] at ht
  refine ⟨t + p.2, ?_⟩
  apply Quot.sound
  refine ⟨t, ?_⟩
  dsimp only [ringPow]
  rw [M.one_smul, mod_smul_zero, mod_neg_zero, mod_add_zero, ringPow_add, M.mul_smul]
  exact ht

private theorem locRes_comp (R : CommRing) (M : RMod R) {a b1 b2 c1 c2 : R.Carrier}
    (h1 : c1 = R.mul a b1) (h2 : c2 = R.mul c1 b2) (h3 : c2 = R.mul a (R.mul b1 b2))
    (x : LocMod R M a) :
    (locRes R M h2).toFun ((locRes R M h1).toFun x) = (locRes R M h3).toFun x := by
  induction x using Quot.ind with
  | _ p =>
  dsimp only [locRes]
  rw [ringPow_mul, M.mul_smul, mod_smul_comm]

private theorem locRes_eq_cast (R : CommRing) (M : RMod R) {a b1 b2 c : R.Carrier}
    (h1 : c = R.mul a b1) (h2 : c = R.mul a b2) (hb : b1 = b2) (x : LocMod R M a) :
    (locRes R M h1).toFun x = (locRes R M h2).toFun x := by
  subst hb
  rfl

private theorem locRes_congr_dom (R : CommRing) (M : RMod R) {a1 a2 b1 b2 c : R.Carrier}
    (ha : a1 = a2) (hb : b1 = b2) (h1 : c = R.mul a1 b1) (h2 : c = R.mul a2 b2)
    (x1 : LocMod R M a1) (x2 : LocMod R M a2) (hx : ha ▸ x1 = x2) :
    (locRes R M h1).toFun x1 = (locRes R M h2).toFun x2 := by
  subst ha; subst hb; subst hx; rfl

private theorem eq_rec_app {α β : Type} {P : β → Type} {f : α → β} (g : ∀ x, P (f x))
    {x y : α} (h : x = y) : congrArg f h ▸ g x = g y := by
  subst h; rfl

/-! ### Constructive Finite Enumeration & Quotient Lifting (Zero `Classical.choice`) -/

private def allFins : (r : Nat) → List (Fin r)
  | 0 => []
  | r + 1 => Fin.last r :: (allFins r).map Fin.castSucc

private theorem mem_allFins {r : Nat} (i : Fin r) : i ∈ allFins r := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      dsimp only [allFins]
      cases i using Fin.lastCases with
      | last => exact List.Mem.head _
      | cast j => exact List.Mem.tail _ (List.mem_map.mpr ⟨j, ih j, rfl⟩)

private def allFinTuples : (m r : Nat) → List (Fin m → Fin r)
  | 0, _ => [fun i => Fin.elim0 i]
  | m + 1, r =>
      (allFins r).flatMap (fun head =>
        (allFinTuples m r).map (fun tail => Fin.cases head tail))

private theorem mem_allFinTuples {m r : Nat} (tup : Fin m → Fin r) :
    tup ∈ allFinTuples m r := by
  induction m with
  | zero =>
      dsimp only [allFinTuples]
      have h : tup = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [h]
      exact List.Mem.head _
  | succ k ih =>
      dsimp only [allFinTuples]
      apply List.mem_flatMap.mpr
      refine ⟨tup ⟨0, Nat.zero_lt_succ k⟩, mem_allFins _, ?_⟩
      apply List.mem_map.mpr
      refine ⟨fun i : Fin k => tup i.succ, ih _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private def finTuple_decEq {m r : Nat} (t1 t2 : Fin m → Fin r) :
    Decidable (t1 = t2) := by
  induction m with
  | zero =>
      exact isTrue (funext fun i => Fin.elim0 i)
  | succ k ih =>
      have h0 : Decidable (t1 ⟨0, Nat.zero_lt_succ k⟩ = t2 ⟨0, Nat.zero_lt_succ k⟩) :=
        inferInstance
      have ht : Decidable ((fun i : Fin k => t1 i.succ) = (fun i : Fin k => t2 i.succ)) :=
        ih (fun i => t1 i.succ) (fun i => t2 i.succ)
      cases h0 with
      | isFalse hn0 =>
          exact isFalse (fun h => hn0 (congrFun h ⟨0, Nat.zero_lt_succ k⟩))
      | isTrue he0 =>
          cases ht with
          | isFalse hnt =>
              exact isFalse (fun h => hnt (funext fun i => congrFun h i.succ))
          | isTrue het =>
              exact isTrue (funext fun i => by
                cases i using Fin.cases with
                | zero => exact he0
                | succ j => exact congrFun het j)

private theorem fin_quot_lift {m r : Nat} {A : Type}
    {rel : (Fin m → Fin r) → A → A → Prop}
    (alpha : ∀ tup : Fin m → Fin r, Quot (rel tup)) (a0 : A) :
    ∀ L : List (Fin m → Fin r),
      ∃ reps : (Fin m → Fin r) → A,
        ∀ tup ∈ L, Quot.mk (rel tup) (reps tup) = alpha tup := by
  intro L
  induction L with
  | nil =>
      exact ⟨fun _ => a0, fun _ h => nomatch h⟩
  | cons x xs ih =>
      rcases ih with ⟨reps, hreps⟩
      have hx : ∃ ax : A, Quot.mk (rel x) ax = alpha x := by
        induction alpha x using Quot.ind with
        | _ ax => exact ⟨ax, rfl⟩
      rcases hx with ⟨ax, hax⟩
      refine ⟨fun t => if (finTuple_decEq t x).decide then ax else reps t, ?_⟩
      intro tup htup
      dsimp only
      cases htup with
      | head =>
          have hdec : (finTuple_decEq x x).decide = true := by
            cases h : finTuple_decEq x x with
            | isTrue _ => rfl
            | isFalse hn => exact absurd rfl hn
          rw [if_pos hdec]
          exact hax
      | tail _ hmem =>
          cases h : (finTuple_decEq tup x).decide with
          | true =>
              have heq : tup = x := by
                cases hd : finTuple_decEq tup x with
                | isTrue he => exact he
                | isFalse _ => rw [hd] at h; exact Bool.noConfusion h
              subst heq
              exact hax
          | false =>
              exact hreps tup hmem

private theorem fin_exists_max_nat {ι : Type} (P : ι → Nat → Prop)
    (hmono : ∀ x t1 t2, t1 ≤ t2 → P x t1 → P x t2) :
    ∀ L : List ι, (∀ x ∈ L, ∃ t : Nat, P x t) → ∃ T : Nat, ∀ x ∈ L, P x T := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, fun _ h => nomatch h⟩
  | cons x xs ih =>
      intro hall
      rcases hall x (List.Mem.head _) with ⟨tx, htx⟩
      rcases ih (fun y hy => hall y (List.Mem.tail _ hy)) with ⟨Txs, hTxs⟩
      refine ⟨Nat.max tx Txs, fun y hy => ?_⟩
      cases hy with
      | head => exact hmono x tx _ (Nat.le_max_left tx Txs) htx
      | tail _ hmem => exact hmono y Txs _ (Nat.le_max_right tx Txs) (hTxs y hmem)

/-! ### Simplicial `skipFin` Identities & `tupleProd` Factorization -/

private theorem ringFinProd_congr (R : CommRing) {n : Nat} {g1 g2 : Fin n → R.Carrier}
    (h : ∀ i, g1 i = g2 i) : ringFinProd R g1 = ringFinProd R g2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      dsimp only [ringFinProd]
      rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem skipFin_val {p : Nat} (j : Fin (p + 2)) (idx : Fin (p + 1)) :
    (skipFin j idx).val = if idx.val < j.val then idx.val else idx.val + 1 := by
  dsimp only [skipFin]
  split <;> rfl

private theorem ringFinProd_skip (R : CommRing) {p : Nat} (g : Fin (p + 2) → R.Carrier)
    (j : Fin (p + 2)) :
    ringFinProd R g = R.mul (ringFinProd R (fun idx : Fin (p + 1) => g (skipFin j idx))) (g j) := by
  induction p with
  | zero =>
      dsimp only [ringFinProd]
      cases j using Fin.cases with
      | zero =>
          have hs : skipFin (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) := rfl
          change R.mul (R.mul R.one (g 0)) (g 1) = R.mul (R.mul R.one (g (skipFin 0 0))) (g 0)
          rw [hs, R.one_mul, R.one_mul, R.mul_comm]
      | succ j1 =>
          have hj1 : j1 = 0 := Subsingleton.elim j1 0
          subst hj1
          have hs : skipFin (Fin.succ (0 : Fin 1)) (0 : Fin 1) = (0 : Fin 2) := rfl
          change R.mul (R.mul R.one (g 0)) (g (Fin.succ 0)) =
            R.mul (R.mul R.one (g (skipFin (Fin.succ 0) 0))) (g (Fin.succ 0))
          rw [hs]
  | succ k ih =>
      cases j using Fin.lastCases with
      | last =>
          change R.mul (ringFinProd R (fun i : Fin (k + 2) => g i.castSucc)) (g (Fin.last (k + 2))) =
            R.mul (ringFinProd R (fun idx : Fin (k + 2) => g (skipFin (Fin.last (k + 2)) idx))) (g (Fin.last (k + 2)))
          congr 1
          apply ringFinProd_congr R
          intro idx
          congr 1
          apply Fin.ext
          rw [skipFin_val, Fin.val_last, Fin.val_castSucc, if_pos idx.isLt]
      | cast j' =>
          have h1 : ringFinProd R g =
              R.mul (ringFinProd R (fun i : Fin (k + 2) => g i.castSucc)) (g (Fin.last (k + 2))) := rfl
          rw [h1, ih (fun i : Fin (k + 2) => g i.castSucc) j']
          have hlast_skip : skipFin j'.castSucc (Fin.last (k + 1)) = Fin.last (k + 2) := by
            apply Fin.ext
            rw [skipFin_val, Fin.val_last, Fin.val_castSucc, Fin.val_last]
            have hnot : ¬ (k + 1) < j'.val := by have := j'.isLt; omega
            rw [if_neg hnot]
          have hcast_skip : ∀ idx : Fin (k + 1),
              skipFin j'.castSucc idx.castSucc = (skipFin j' idx).castSucc := by
            intro idx
            apply Fin.ext
            rw [skipFin_val, Fin.val_castSucc, Fin.val_castSucc, Fin.val_castSucc, skipFin_val]
          have h2 : ringFinProd R (fun idx : Fin (k + 2) => g (skipFin j'.castSucc idx)) =
              R.mul (ringFinProd R (fun idx : Fin (k + 1) => g (skipFin j' idx).castSucc))
                    (g (Fin.last (k + 2))) := by
            change R.mul (ringFinProd R (fun idx : Fin (k + 1) => g (skipFin j'.castSucc idx.castSucc)))
              (g (skipFin j'.castSucc (Fin.last (k + 1)))) = _
            rw [hlast_skip]
            congr 1
            exact ringFinProd_congr R (fun idx => by rw [hcast_skip idx])
          rw [h2, R.mul_assoc, R.mul_comm (g j'.castSucc) (g (Fin.last (k + 2))), ← R.mul_assoc]

private theorem tupleProd_skip (R : CommRing) {r p : Nat} (f : Fin r → R.Carrier)
    (tup : Fin (p + 2) → Fin r) (j : Fin (p + 2)) :
    tupleProd R f tup =
    R.mul (tupleProd R f (fun idx => tup (skipFin j idx))) (f (tup j)) :=
  ringFinProd_skip R (fun k => f (tup k)) j

private theorem skipFin_skipFin {p : Nat} (j : Fin (p + 2)) (k : Fin (p + 3))
    (hjk : j.val < k.val) (idx : Fin (p + 1)) :
    skipFin k (skipFin j idx) =
    skipFin j.castSucc (skipFin ⟨k.val - 1, by have := k.isLt; omega⟩ idx) := by
  apply Fin.ext
  rw [skipFin_val, skipFin_val, skipFin_val, skipFin_val, Fin.val_castSucc]
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem skipFin_succ_zero {p : Nat} (idx : Fin (p + 1)) :
    skipFin (⟨0, Nat.zero_lt_succ (p + 1)⟩ : Fin (p + 2)) idx = idx.succ := by
  apply Fin.ext
  rw [skipFin_val]
  have hnot : ¬ idx.val < 0 := Nat.not_lt_zero idx.val
  rw [if_neg hnot]
  rfl

private theorem skipFin_zero_succ {p : Nat} (s : Fin (p + 2)) (idx : Fin (p + 1)) :
    skipFin s.succ idx.succ = (skipFin s idx).succ := by
  apply Fin.ext
  rw [skipFin_val, Fin.val_succ, Fin.val_succ, Fin.val_succ, skipFin_val]
  split <;> split <;> omega

/-! ### Canonical Čech Cochain Complex & Proof of `d ∘ d = 0` -/

private def cechObj (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (p : Nat) :
    AbGrp where
  Carrier := CechCochain R M f p
  zero := fun tup => (locAbGrp R M (tupleProd R f tup)).zero
  add α β := fun tup => (locAbGrp R M (tupleProd R f tup)).add (α tup) (β tup)
  neg α := fun tup => (locAbGrp R M (tupleProd R f tup)).neg (α tup)
  add_assoc α β γ := funext fun tup => (locAbGrp R M _).add_assoc (α tup) (β tup) (γ tup)
  zero_add α := funext fun tup => (locAbGrp R M _).zero_add (α tup)
  add_left_neg α := funext fun tup => (locAbGrp R M _).add_left_neg (α tup)
  add_comm α β := funext fun tup => (locAbGrp R M _).add_comm (α tup) (β tup)

private def cechDiff (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (p : Nat) :
    AbHom (cechObj R M f p) (cechObj R M f (p + 1)) where
  toFun α := fun tup =>
    abFinSum (locAbGrp R M (tupleProd R f tup))
      (fun j : Fin (p + 2) =>
        abAltSign (locAbGrp R M (tupleProd R f tup)) j.val
          ((locRes R M (tupleProd_skip R f tup j)).toFun (α (fun idx => tup (skipFin j idx)))))
  map_add α β := funext fun tup => by
    dsimp only [cechObj]
    rw [← abFinSum_add]
    apply abFinSum_congr
    intro j
    exact Eq.trans
      (congrArg (abAltSign (locAbGrp R M (tupleProd R f tup)) j.val)
        ((locRes R M (tupleProd_skip R f tup j)).map_add
          (α (fun idx => tup (skipFin j idx))) (β (fun idx => tup (skipFin j idx)))))
      (abAltSign_add (locAbGrp R M (tupleProd R f tup)) j.val _ _)

private theorem abFinSum_antisymm_zero (A : AbGrp) :
    ∀ {n : Nat} (g : Fin n → Fin (n + 1) → A.Carrier),
      (∀ (j : Fin n) (k : Fin (n + 1)) (hjk : j.val < k.val),
        g j k = A.neg (g ⟨k.val - 1, by have := k.isLt; omega⟩ j.castSucc)) →
      abFinSum A (fun k : Fin (n + 1) => abFinSum A (fun j : Fin n => g j k)) = A.zero := by
  intro n
  induction n with
  | zero =>
      intro g _
      dsimp only [abFinSum]
      exact A.zero_add A.zero
  | succ m ih =>
      intro g hanti
      -- Split outer sum at last index (Fin.last (m + 1)) and inner sum at last index (Fin.last m)
      have hsplit : abFinSum A (fun k : Fin (m + 2) => abFinSum A (fun j : Fin (m + 1) => g j k)) =
          A.add
            (abFinSum A (fun k : Fin (m + 1) => abFinSum A (fun j : Fin m => g j.castSucc k.castSucc)))
            (A.add
              (abFinSum A (fun k : Fin (m + 1) => g (Fin.last m) k.castSucc))
              (abFinSum A (fun j : Fin (m + 1) => g j (Fin.last (m + 1))))) := by
        change A.add (abFinSum A (fun k : Fin (m + 1) =>
            A.add (abFinSum A (fun j : Fin m => g j.castSucc k.castSucc)) (g (Fin.last m) k.castSucc)))
          (abFinSum A (fun j : Fin (m + 1) => g j (Fin.last (m + 1)))) = _
        rw [abFinSum_add, A.add_assoc]
      rw [hsplit]
      have hsub : abFinSum A (fun k : Fin (m + 1) => abFinSum A (fun j : Fin m => g j.castSucc k.castSucc)) =
          A.zero := by
        apply ih (fun j k => g j.castSucc k.castSucc)
        intro j k hjk
        exact hanti j.castSucc k.castSucc hjk
      rw [hsub, A.zero_add]
      have hpair : abFinSum A (fun j : Fin (m + 1) => g j (Fin.last (m + 1))) =
          A.neg (abFinSum A (fun k : Fin (m + 1) => g (Fin.last m) k.castSucc)) := by
        rw [← abFinSum_neg]
        apply abFinSum_congr
        intro j
        have hlt : j.val < (Fin.last (m + 1)).val := j.isLt
        have h1 := hanti j (Fin.last (m + 1)) hlt
        have hidx : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          apply Fin.ext
          dsimp only [Fin.last]
          omega
        rw [hidx] at h1
        exact h1
      rw [hpair, ab_add_right_neg]

private theorem abAltSign_comp (A : AbGrp) (a b : Nat) (x : A.Carrier) :
    abAltSign A a (abAltSign A b x) = abAltSign A (a + b) x := by
  dsimp only [abAltSign]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · rw [if_pos ha, if_pos hb, if_pos (by omega)]
  · rw [if_pos ha, if_neg hb, if_neg (by omega)]
  · rw [if_neg ha, if_pos hb, if_neg (by omega)]
  · rw [if_neg ha, if_neg hb, if_pos (by omega), ab_neg_neg]

private theorem abFinSum_altSign (A : AbGrp) (k : Nat) {n : Nat} (h : Fin n → A.Carrier) :
    abAltSign A k (abFinSum A h) = abFinSum A (fun j => abAltSign A k (h j)) := by
  induction n with
  | zero => exact abAltSign_zero A k
  | succ s ihs =>
      dsimp only [abFinSum]
      rw [abAltSign_add, ihs]

private theorem cech_d_comp_d (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier)
    (p : Nat) (α : CechCochain R M f p) :
    (cechDiff R M f (p + 1)).toFun ((cechDiff R M f p).toFun α) = (cechObj R M f (p + 2)).zero := by
  funext tup
  dsimp only [cechDiff, cechObj]
  let A := locAbGrp R M (tupleProd R f tup)
  have h1 : abFinSum A (fun k : Fin (p + 3) =>
      abAltSign A k.val ((locRes R M (tupleProd_skip R f tup k)).toFun
        (abFinSum (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin k idx))))
          (fun j : Fin (p + 2) =>
            abAltSign (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin k idx)))) j.val
              ((locRes R M (tupleProd_skip R f (fun idx => tup (skipFin k idx)) j)).toFun
                (α (fun idx => tup (skipFin k (skipFin j idx))))))))) =
      abFinSum A (fun k : Fin (p + 3) =>
        abFinSum A (fun j : Fin (p + 2) =>
          abAltSign A (k.val + j.val)
            ((locRes R M (tupleProd_skip R f tup k)).toFun
              ((locRes R M (tupleProd_skip R f (fun idx => tup (skipFin k idx)) j)).toFun
                (α (fun idx => tup (skipFin k (skipFin j idx)))))))) := by
    apply abFinSum_congr
    intro k
    rw [abFinSum_hom, abFinSum_altSign]
    apply abFinSum_congr
    intro j
    rw [abAltSign_hom, abAltSign_comp]
  rw [h1]
  apply abFinSum_antisymm_zero A
  intro j k hjk
  let k' : Fin (p + 2) := ⟨k.val - 1, by have := k.isLt; omega⟩
  have hskip : (fun idx : Fin (p + 1) => tup (skipFin k (skipFin j idx))) =
      (fun idx : Fin (p + 1) => tup (skipFin j.castSucc (skipFin k' idx))) :=
    funext fun idx => congrArg tup (skipFin_skipFin j k hjk idx)
  have hres_eq :
      (locRes R M (tupleProd_skip R f tup k)).toFun
        ((locRes R M (tupleProd_skip R f (fun idx => tup (skipFin k idx)) j)).toFun
          (α (fun idx => tup (skipFin k (skipFin j idx))))) =
      (locRes R M (tupleProd_skip R f tup j.castSucc)).toFun
        ((locRes R M (tupleProd_skip R f (fun idx => tup (skipFin j.castSucc idx)) k')).toFun
          (α (fun idx => tup (skipFin j.castSucc (skipFin k' idx))))) := by
    let t1 := fun idx : Fin (p + 1) => tup (skipFin k (skipFin j idx))
    let t2 := fun idx : Fin (p + 1) => tup (skipFin j.castSucc (skipFin k' idx))
    have hfk : f (tup (skipFin k j)) = f (tup j.castSucc) := by
      congr 2
      apply Fin.ext
      rw [skipFin_val, Fin.val_castSucc, if_pos hjk]
    have hfj : f (tup (skipFin j.castSucc k')) = f (tup k) := by
      congr 2
      apply Fin.ext
      rw [skipFin_val, Fin.val_castSucc]
      dsimp only [k']
      have hnot : ¬ k.val - 1 < j.val := by omega
      rw [if_neg hnot]
      omega
    have hprod1 : tupleProd R f tup =
        R.mul (tupleProd R f t1) (R.mul (f (tup (skipFin k j))) (f (tup k))) := by
      rw [tupleProd_skip R f tup k, tupleProd_skip R f (fun idx => tup (skipFin k idx)) j, R.mul_assoc]
    have hprod2 : tupleProd R f tup =
        R.mul (tupleProd R f t2) (R.mul (f (tup (skipFin j.castSucc k'))) (f (tup j.castSucc))) := by
      rw [tupleProd_skip R f tup j.castSucc,
          tupleProd_skip R f (fun idx => tup (skipFin j.castSucc idx)) k', R.mul_assoc]
    rw [locRes_comp R M (tupleProd_skip R f (fun idx => tup (skipFin k idx)) j)
          (tupleProd_skip R f tup k) hprod1,
        locRes_comp R M (tupleProd_skip R f (fun idx => tup (skipFin j.castSucc idx)) k')
          (tupleProd_skip R f tup j.castSucc) hprod2]
    have hmul_eq : R.mul (f (tup (skipFin k j))) (f (tup k)) =
        R.mul (f (tup (skipFin j.castSucc k'))) (f (tup j.castSucc)) := by
      rw [hfk, hfj, R.mul_comm]
    exact locRes_congr_dom R M (congrArg (tupleProd R f) hskip) hmul_eq hprod1 hprod2 (α t1) (α t2)
      (eq_rec_app (f := tupleProd R f) α hskip)
  rw [hres_eq]
  have hpar : k.val + j.val = (j.castSucc.val + k'.val) + 1 := by
    rw [Fin.val_castSucc]
    dsimp only [k']
    omega
  rw [hpar, abAltSign_succ]

private def cechComplex (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) :
    CochainComplex where
  obj p := cechObj R M f p
  diff p := cechDiff R M f p
  d_comp_d p α := cech_d_comp_d R M f p α

/-! ### Exactness of Augmented Čech Complex in All Degrees (Zero `Classical.choice`) -/

private theorem cech_aug_inj (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) (m1 m2 : M.Carrier)
    (heq : cechAug R M f m1 = cechAug R M f m2) : m1 = m2 := by
  have h1 : ∀ i : Fin r, ∃ t : Nat,
      M.smul (ringPow R (f i) t) (M.add m1 (M.neg m2)) = M.zero := by
    intro i
    let tup : Fin 1 → Fin r := fun _ => i
    have htup := congrFun heq tup
    rcases (loc_quot_eq_iff R M (tupleProd R f tup) _ _).mp htup with ⟨t, ht⟩
    have hp : tupleProd R f tup = f i := by
      dsimp only [tupleProd, ringFinProd, tup]
      exact R.one_mul (f i)
    rw [hp] at ht
    dsimp only [ringPow] at ht
    rw [M.one_smul, M.one_smul] at ht
    exact ⟨t, ht⟩
  have hmono : ∀ (i : Fin r) (t1 t2 : Nat), t1 ≤ t2 →
      M.smul (ringPow R (f i) t1) (M.add m1 (M.neg m2)) = M.zero →
      M.smul (ringPow R (f i) t2) (M.add m1 (M.neg m2)) = M.zero := by
    intro i t1 t2 hle h0
    have hadd : t2 = (t2 - t1) + t1 := by omega
    rw [hadd, ringPow_add, M.mul_smul, h0, mod_smul_zero]
  rcases fin_exists_max_nat (fun i t => M.smul (ringPow R (f i) t) (M.add m1 (M.neg m2)) = M.zero)
      hmono (allFins r) (fun i _ => h1 i) with ⟨T, hT⟩
  rcases exists_pow_unit_comb R f hcov T with ⟨d, hd⟩
  have hsum_zero : M.smul (ringFinSum R (fun i => R.mul (d i) (ringPow R (f i) T)))
      (M.add m1 (M.neg m2)) = M.zero := by
    have haux : ∀ {n : Nat} (g : Fin n → R.Carrier) (x : M.Carrier),
        (∀ i, M.smul (g i) x = M.zero) → M.smul (ringFinSum R g) x = M.zero := by
      intro n
      induction n with
      | zero => intro _ x _; exact mod_zero_smul M x
      | succ k ih =>
          intro g x hg
          dsimp only [ringFinSum]
          rw [M.add_smul, ih _ x (fun i => hg i.castSucc), hg (Fin.last k), M.zero_add]
    apply haux
    intro i
    rw [M.mul_smul, hT i (mem_allFins i), mod_smul_zero]
  rw [hd, M.one_smul] at hsum_zero
  exact (mod_sub_zero_iff M m1 m2).mp hsum_zero

private theorem cech_deg0_exact (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) (α : CechCochain R M f 0) :
    (cechDiff R M f 0).toFun α = (cechObj R M f 1).zero ↔
    ∃ m : M.Carrier, cechAug R M f m = α := by
  constructor
  · intro hcoc
    -- Step 1: Lift each α(k) to a representative (m_k, e_k)
    rcases fin_quot_lift (rel := fun tup => LocRel R M (tupleProd R f tup)) α (M.zero, 0)
        (allFinTuples 1 r) with ⟨reps, hreps⟩
    -- Step 2: Common exponent E across all k : Fin r
    rcases fin_exists_max_nat (fun k E => (reps (fun _ => k)).2 ≤ E)
        (fun _ _ _ hle h => Nat.le_trans h hle) (allFins r)
        (fun k _ => ⟨(reps (fun _ => k)).2, Nat.le_refl _⟩) with ⟨E, hE_mem⟩
    have hE : ∀ k : Fin r, (reps (fun _ => k)).2 ≤ E := fun k => hE_mem k (mem_allFins k)
    let mk : Fin r → M.Carrier := fun k =>
      M.smul (ringPow R (f k) (E - (reps (fun _ => k)).2)) (reps (fun _ => k)).1
    have hα_mk : ∀ k : Fin r,
        α (fun _ : Fin 1 => k) = Quot.mk (LocRel R M (tupleProd R f (fun _ : Fin 1 => k))) (mk k, E) := by
      intro k
      have hrep := hreps (fun _ : Fin 1 => k) (mem_allFinTuples _)
      rw [← hrep]
      apply Quot.sound
      refine ⟨0, ?_⟩
      have hprod : tupleProd R f (fun _ : Fin 1 => k) = f k := by
        dsimp only [tupleProd, ringFinProd]; exact R.one_mul (f k)
      rw [hprod]
      dsimp only [ringPow, mk]
      rw [M.one_smul, ← M.mul_smul, ← ringPow_add]
      have hadd : (reps (fun _ => k)).2 + (E - (reps (fun _ => k)).2) = E := by
        have := hE k; omega
      rw [hadd, mod_add_right_neg]
    -- Step 3: From d^0(α) = 0 on (k, j), get common annihilator power T
    have hpair : ∀ tup : Fin 2 → Fin r, ∃ t : Nat,
        M.smul (ringPow R (R.mul (f (tup 0)) (f (tup 1))) t)
          (M.add (M.smul (ringPow R (f (tup 0)) E) (mk (tup 1)))
                 (M.neg (M.smul (ringPow R (f (tup 1)) E) (mk (tup 0))))) = M.zero := by
      intro tup
      have h0 := congrFun hcoc tup
      dsimp only [cechDiff, cechObj, abFinSum, abAltSign] at h0
      rw [(locAbGrp R M _).zero_add] at h0
      have hsub : ((locRes R M (tupleProd_skip R f tup 0)).toFun (α (fun idx => tup (skipFin 0 idx)))) =
          ((locRes R M (tupleProd_skip R f tup 1)).toFun (α (fun idx => tup (skipFin 1 idx)))) := by
        apply ab_cancel_left (locAbGrp R M (tupleProd R f tup))
          (x := (locAbGrp R M (tupleProd R f tup)).neg
            ((locRes R M (tupleProd_skip R f tup 1)).toFun (α (fun idx => tup (skipFin 1 idx)))))
        rw [(locAbGrp R M _).add_left_neg, (locAbGrp R M _).add_comm]
        exact h0
      have hs0 : (fun idx : Fin 1 => tup (skipFin 0 idx)) = (fun _ => tup 1) :=
        funext fun idx => by
          have : idx = 0 := Fin.ext (by have := idx.isLt; omega)
          subst this; rfl
      have hs1 : (fun idx : Fin 1 => tup (skipFin 1 idx)) = (fun _ => tup 0) :=
        funext fun idx => by
          have : idx = 0 := Fin.ext (by have := idx.isLt; omega)
          subst this; rfl
      have htp0 : tupleProd R f tup = R.mul (tupleProd R f (fun _ : Fin 1 => tup 1)) (f (tup 0)) := by
        have h := tupleProd_skip R f tup 0
        rw [hs0] at h
        exact h
      have htp1 : tupleProd R f tup = R.mul (tupleProd R f (fun _ : Fin 1 => tup 0)) (f (tup 1)) := by
        have h := tupleProd_skip R f tup 1
        rw [hs1] at h
        exact h
      have hres0 : (locRes R M (tupleProd_skip R f tup 0)).toFun (α (fun idx => tup (skipFin 0 idx))) =
          Quot.mk (LocRel R M (tupleProd R f tup)) (M.smul (ringPow R (f (tup 0)) E) (mk (tup 1)), E) := by
        rw [locRes_congr_dom R M (congrArg (tupleProd R f) hs0) rfl (tupleProd_skip R f tup 0) htp0
              (α (fun idx => tup (skipFin 0 idx))) (α (fun _ : Fin 1 => tup 1))
              (eq_rec_app (f := tupleProd R f) α hs0), hα_mk (tup 1)]
        rfl
      have hres1 : (locRes R M (tupleProd_skip R f tup 1)).toFun (α (fun idx => tup (skipFin 1 idx))) =
          Quot.mk (LocRel R M (tupleProd R f tup)) (M.smul (ringPow R (f (tup 1)) E) (mk (tup 0)), E) := by
        rw [locRes_congr_dom R M (congrArg (tupleProd R f) hs1) rfl (tupleProd_skip R f tup 1) htp1
              (α (fun idx => tup (skipFin 1 idx))) (α (fun _ : Fin 1 => tup 0))
              (eq_rec_app (f := tupleProd R f) α hs1), hα_mk (tup 0)]
        rfl
      rw [hres0, hres1] at hsub
      rcases (loc_quot_eq_iff R M (tupleProd R f tup) _ _).mp hsub with ⟨t, ht⟩
      have htp : tupleProd R f tup = R.mul (f (tup 0)) (f (tup 1)) := by
        dsimp only [tupleProd, ringFinProd]
        rw [R.one_mul]; rfl
      rw [htp] at ht
      refine ⟨t + E, ?_⟩
      dsimp only at ht
      rw [← mod_smul_neg, ← M.smul_add, ← M.mul_smul, ← ringPow_add] at ht
      exact ht
    have hmono : ∀ (tup : Fin 2 → Fin r) (t1 t2 : Nat), t1 ≤ t2 →
        M.smul (ringPow R (R.mul (f (tup 0)) (f (tup 1))) t1)
          (M.add (M.smul (ringPow R (f (tup 0)) E) (mk (tup 1)))
                 (M.neg (M.smul (ringPow R (f (tup 1)) E) (mk (tup 0))))) = M.zero →
        M.smul (ringPow R (R.mul (f (tup 0)) (f (tup 1))) t2)
          (M.add (M.smul (ringPow R (f (tup 0)) E) (mk (tup 1)))
                 (M.neg (M.smul (ringPow R (f (tup 1)) E) (mk (tup 0))))) = M.zero := by
      intro tup t1 t2 hle h0
      have hadd : t2 = (t2 - t1) + t1 := by omega
      rw [hadd, ringPow_add, M.mul_smul, h0, mod_smul_zero]
    rcases fin_exists_max_nat _ hmono (allFinTuples 2 r) (fun tup _ => hpair tup) with ⟨T, hT⟩
    -- Step 4: Partition of unity ∑ d_k f_k^(T + E) = 1 and glued element m = ∑ d_k f_k^T m_k
    rcases exists_pow_unit_comb R f hcov (T + E) with ⟨d, hd⟩
    let Mgrp : AbGrp :=
      { Carrier := M.Carrier, zero := M.zero, add := M.add, neg := M.neg,
        add_assoc := M.add_assoc, zero_add := M.zero_add,
        add_left_neg := M.add_left_neg, add_comm := M.add_comm }
    let m : M.Carrier := abFinSum Mgrp (fun k => M.smul (R.mul (d k) (ringPow R (f k) T)) (mk k))
    refine ⟨m, funext fun tup => ?_⟩
    let j : Fin r := tup 0
    have htup_eq : tup = fun _ => j := funext fun idx => by
      have : idx = 0 := Fin.ext (by have := idx.isLt; omega)
      subst this; rfl
    rw [htup_eq]
    dsimp only [cechAug]
    rw [hα_mk j]
    apply Quot.sound
    refine ⟨T, ?_⟩
    have hprod : tupleProd R f (fun _ : Fin 1 => j) = f j := by
      dsimp only [tupleProd, ringFinProd]; exact R.one_mul (f j)
    rw [hprod]
    dsimp only [ringPow]
    rw [M.one_smul, M.smul_add, mod_smul_neg, mod_sub_zero_iff]
    have hsmul_sum : ∀ {n : Nat} (a : R.Carrier) (g : Fin n → M.Carrier),
        M.smul a (abFinSum Mgrp g) = abFinSum Mgrp (fun i => M.smul a (g i)) := by
      intro n a g
      induction n with
      | zero => exact mod_smul_zero M a
      | succ s ihs =>
          dsimp only [abFinSum, Mgrp]
          rw [M.smul_add, ihs]
    have hring_sum : ∀ {n : Nat} (c : Fin n → R.Carrier) (x : M.Carrier),
        M.smul (ringFinSum R c) x = abFinSum Mgrp (fun i => M.smul (c i) x) := by
      intro n c x
      induction n with
      | zero => exact mod_zero_smul M x
      | succ s ihs =>
          dsimp only [ringFinSum, abFinSum, Mgrp]
          rw [M.add_smul, ihs]
    rw [hsmul_sum, hsmul_sum]
    have hrhs : M.smul (ringPow R (f j) T) (mk j) =
        M.smul (ringFinSum R (fun k => R.mul (d k) (ringPow R (f k) (T + E))))
          (M.smul (ringPow R (f j) T) (mk j)) := by
      rw [hd, M.one_smul]
    rw [hrhs, hring_sum]
    apply abFinSum_congr Mgrp
    intro k
    have hkj := hT (Fin.cases k (fun _ => j)) (mem_allFinTuples _)
    rw [ringPow_mul, M.mul_smul, M.smul_add, mod_smul_neg, M.smul_add, mod_smul_neg, mod_sub_zero_iff] at hkj
    have hkj' : M.smul (ringPow R (f j) T) (M.smul (ringPow R (f j) E)
          (M.smul (ringPow R (f k) T) (mk k))) =
        M.smul (ringPow R (f k) T) (M.smul (ringPow R (f k) E)
          (M.smul (ringPow R (f j) T) (mk j))) := by
      calc M.smul (ringPow R (f j) T) (M.smul (ringPow R (f j) E)
              (M.smul (ringPow R (f k) T) (mk k)))
          = M.smul (ringPow R (f k) T) (M.smul (ringPow R (f j) T)
              (M.smul (ringPow R (f j) E) (mk k))) := by
            rw [mod_smul_comm M (ringPow R (f j) E) (ringPow R (f k) T),
                mod_smul_comm M (ringPow R (f j) T) (ringPow R (f k) T)]
        _ = M.smul (ringPow R (f k) T) (M.smul (ringPow R (f j) T)
              (M.smul (ringPow R (f k) E) (mk j))) := hkj.symm
        _ = M.smul (ringPow R (f k) T) (M.smul (ringPow R (f k) E)
              (M.smul (ringPow R (f j) T) (mk j))) := by
            rw [mod_smul_comm M (ringPow R (f j) T) (ringPow R (f k) E)]
    rw [M.mul_smul, M.mul_smul, ringPow_add, M.mul_smul]
    rw [mod_smul_comm M (ringPow R (f j) E) (d k),
        mod_smul_comm M (ringPow R (f j) T) (d k), hkj']
  · rintro ⟨m, rfl⟩
    funext tup
    dsimp only [cechDiff, cechObj, abFinSum]
    rw [(locAbGrp R M _).zero_add]
    change (locAbGrp R M (tupleProd R f tup)).add
      ((locRes R M (tupleProd_skip R f tup 0)).toFun (cechAug R M f m (fun idx => tup (skipFin 0 idx))))
      ((locAbGrp R M (tupleProd R f tup)).neg
        ((locRes R M (tupleProd_skip R f tup 1)).toFun (cechAug R M f m (fun idx => tup (skipFin 1 idx))))) =
      (locAbGrp R M (tupleProd R f tup)).zero
    have h0 : ((locRes R M (tupleProd_skip R f tup 0)).toFun (cechAug R M f m (fun idx => tup (skipFin 0 idx)))) =
        ((locRes R M (tupleProd_skip R f tup 1)).toFun (cechAug R M f m (fun idx => tup (skipFin 1 idx)))) := rfl
    rw [h0, ab_add_right_neg]

private theorem cech_higher_exact (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier)
    (hcov : IsUnitCover R f) (p : Nat) :
    CohomVanishes (cechComplex R M f) (p + 1) := by
  intro α hcoc
  -- Step 1: Lift α to representatives and pick common exponent E
  rcases fin_quot_lift (rel := fun tup => LocRel R M (tupleProd R f tup)) α (M.zero, 0)
      (allFinTuples (p + 2) r) with ⟨reps, hreps⟩
  rcases fin_exists_max_nat (fun tup E => (reps tup).2 ≤ E)
      (fun _ _ _ hle h => Nat.le_trans h hle) (allFinTuples (p + 2) r)
      (fun tup _ => ⟨(reps tup).2, Nat.le_refl _⟩) with ⟨E, hE⟩
  let mRep : (Fin (p + 2) → Fin r) → M.Carrier := fun tup =>
    M.smul (ringPow R (tupleProd R f tup) (E - (reps tup).2)) (reps tup).1
  have hα_rep : ∀ tup : Fin (p + 2) → Fin r,
      α tup = Quot.mk (LocRel R M (tupleProd R f tup)) (mRep tup, E) := by
    intro tup
    rw [← hreps tup (mem_allFinTuples tup)]
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [ringPow, mRep]
    rw [M.one_smul, ← M.mul_smul, ← ringPow_add]
    have hadd : (reps tup).2 + (E - (reps tup).2) = E := by
      have := hE tup (mem_allFinTuples tup); omega
    rw [hadd, mod_add_right_neg]
  -- Step 2: Define γ(k)(tup) = mRep(k :: tup) / f_tup^E ∈ M_{f_tup}
  let consTup : ∀ {m : Nat}, Fin r → (Fin m → Fin r) → (Fin (m + 1) → Fin r) :=
    fun k tup => Fin.cases k tup
  have hcons_prod : ∀ {m : Nat} (k : Fin r) (tup : Fin (m + 1) → Fin r),
      tupleProd R f (consTup k tup) = R.mul (tupleProd R f tup) (f k) := by
    intro m k tup
    have h := tupleProd_skip R f (consTup k tup) ⟨0, Nat.zero_lt_succ (m + 1)⟩
    have hskip : (fun idx : Fin (m + 1) => consTup k tup (skipFin ⟨0, Nat.zero_lt_succ (m + 1)⟩ idx)) = tup :=
      funext fun idx => by rw [skipFin_succ_zero]; rfl
    rw [hskip] at h
    exact h
  let gamma : Fin r → CechCochain R M f p := fun k tup =>
    Quot.mk (LocRel R M (tupleProd R f tup)) (mRep (consTup k tup), E)
  have hgamma_res : ∀ (k : Fin r) (tup : Fin (p + 1) → Fin r),
      (locRes R M (hcons_prod k tup)).toFun (gamma k tup) =
      (locSmul R M (tupleProd R f (consTup k tup)) (ringPow R (f k) E)).toFun (α (consTup k tup)) := by
    intro k tup
    rw [hα_rep (consTup k tup)]
    rfl
  -- Step 3: For each (k, tup), w(k, tup) = f_k^E α(tup) - d(gamma k)(tup) maps to 0 in M_{f_tup * f_k}
  let w : Fin r → (tup : Fin (p + 2) → Fin r) → LocMod R M (tupleProd R f tup) := fun k tup =>
    (locAbGrp R M (tupleProd R f tup)).add
      ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup))
      ((locAbGrp R M (tupleProd R f tup)).neg ((cechDiff R M f p).toFun (gamma k) tup))
  have hw_res_zero : ∀ (k : Fin r) (tup : Fin (p + 2) → Fin r),
      (locRes R M (hcons_prod k tup)).toFun (w k tup) =
      (locAbGrp R M (tupleProd R f (consTup k tup))).zero := by
    intro k tup
    let big := tupleProd R f (consTup k tup)
    let Abig := locAbGrp R M big
    have hcoc_kt := congrFun hcoc (consTup k tup)
    dsimp only [cechComplex, cechDiff, cechObj] at hcoc_kt
    rw [abFinSum_succ_first] at hcoc_kt
    -- First term of hcoc_kt is res_0(α(tup)), remaining terms are ∑ (-1)^(s+1) res_{s+1}(α(k :: ∂_s tup))
    have hfirst : abAltSign Abig 0
        ((locRes R M (tupleProd_skip R f (consTup k tup) ⟨0, Nat.zero_lt_succ (p + 2)⟩)).toFun
          (α (fun idx => consTup k tup (skipFin ⟨0, Nat.zero_lt_succ (p + 2)⟩ idx)))) =
        (locRes R M (hcons_prod k tup)).toFun (α tup) := by
      dsimp only [abAltSign]
      have hskip : (fun idx : Fin (p + 2) => consTup k tup (skipFin ⟨0, Nat.zero_lt_succ (p + 2)⟩ idx)) = tup :=
        funext fun idx => by rw [skipFin_succ_zero]; rfl
      -- Direct proof via hskip
      have hres_eq :
          (locRes R M (tupleProd_skip R f (consTup k tup) ⟨0, Nat.zero_lt_succ (p + 2)⟩)).toFun
            (α (fun idx => consTup k tup (skipFin ⟨0, Nat.zero_lt_succ (p + 2)⟩ idx))) =
          (locRes R M (hcons_prod k tup)).toFun (α tup) := by
        generalize h1 : tupleProd_skip R f (consTup k tup) ⟨0, Nat.zero_lt_succ (p + 2)⟩ = p1
        generalize h2 : hcons_prod k tup = p2
        clear h1 h2
        revert p1
        rw [hskip]
        intro p1
        exact locRes_eq_cast R M p1 p2 rfl (α tup)
      exact hres_eq
    have hsmul_coc := congrArg (locSmul R M big (ringPow R (f k) E)).toFun hcoc_kt
    rw [hom_map_zero, (locSmul R M big _).map_add, hfirst, ← locRes_smul] at hsmul_coc
    rw [abFinSum_hom] at hsmul_coc
    have htail : abFinSum Abig (fun s : Fin (p + 2) =>
        (locSmul R M big (ringPow R (f k) E)).toFun
          (abAltSign Abig s.succ.val
            ((locRes R M (tupleProd_skip R f (consTup k tup) s.succ)).toFun
              (α (fun idx => consTup k tup (skipFin s.succ idx)))))) =
        Abig.neg ((locRes R M (hcons_prod k tup)).toFun ((cechDiff R M f p).toFun (gamma k) tup)) := by
      dsimp only [cechDiff]
      rw [abFinSum_hom, ← abFinSum_neg]
      apply abFinSum_congr Abig
      intro s
      rw [abAltSign_hom, abAltSign_hom (locRes R M (hcons_prod k tup)), Fin.val_succ, abAltSign_succ Abig s.val]
      congr 2
      have hskip_s : (fun idx : Fin (p + 2) => consTup k tup (skipFin s.succ idx)) =
          consTup k (fun idx : Fin (p + 1) => tup (skipFin s idx)) := by
        funext idx
        cases idx using Fin.cases with
        | zero =>
            have h0 : skipFin s.succ (0 : Fin (p + 2)) = (0 : Fin (p + 3)) := by
              apply Fin.ext
              dsimp only [skipFin]
              have hlt : (0 : Fin (p + 2)).val < s.succ.val := Nat.zero_lt_succ s.val
              rw [if_pos hlt]; rfl
            rw [h0]; rfl
        | succ idx' =>
            rw [skipFin_zero_succ s idx']
            rfl
      have hterm_smul : (locSmul R M big (ringPow R (f k) E)).toFun
          ((locRes R M (tupleProd_skip R f (consTup k tup) s.succ)).toFun
            (α (fun idx => consTup k tup (skipFin s.succ idx)))) =
          (locRes R M (tupleProd_skip R f (consTup k tup) s.succ)).toFun
            ((locSmul R M (tupleProd R f (fun idx => consTup k tup (skipFin s.succ idx)))
              (ringPow R (f k) E)).toFun (α (fun idx => consTup k tup (skipFin s.succ idx)))) :=
        (locRes_smul R M _ _ _).symm
      rw [hterm_smul]
      have hres_comm :
          (locRes R M (tupleProd_skip R f (consTup k tup) s.succ)).toFun
            ((locSmul R M (tupleProd R f (fun idx => consTup k tup (skipFin s.succ idx)))
              (ringPow R (f k) E)).toFun (α (fun idx => consTup k tup (skipFin s.succ idx)))) =
          (locRes R M (hcons_prod k tup)).toFun
            ((locRes R M (tupleProd_skip R f tup s)).toFun (gamma k (fun idx => tup (skipFin s idx)))) := by
        let sub := fun idx : Fin (p + 1) => tup (skipFin s idx)
        generalize hp1 : tupleProd_skip R f (consTup k tup) s.succ = p1
        clear hp1
        revert p1
        rw [hskip_s]
        intro p1
        rw [← hgamma_res k sub]
        have hc1 : big = R.mul (tupleProd R f sub) (R.mul (f k) (f (consTup k tup s.succ))) := by
          dsimp only [big]
          rw [p1, hcons_prod k sub, R.mul_assoc]
        have hc2 : big = R.mul (tupleProd R f sub) (R.mul (f (tup s)) (f k)) := by
          dsimp only [big]
          rw [hcons_prod k tup, tupleProd_skip R f tup s, R.mul_assoc]
        rw [locRes_comp R M (hcons_prod k sub) p1 hc1,
            locRes_comp R M (tupleProd_skip R f tup s) (hcons_prod k tup) hc2]
        exact locRes_eq_cast R M hc1 hc2 (R.mul_comm (f k) (f (tup s))) (gamma k sub)
      exact hres_comm
    rw [htail] at hsmul_coc
    change (locRes R M (hcons_prod k tup)).toFun
      ((locAbGrp R M (tupleProd R f tup)).add
        ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup))
        ((locAbGrp R M (tupleProd R f tup)).neg ((cechDiff R M f p).toFun (gamma k) tup))) = _
    have hres_add := (locRes R M (hcons_prod k tup)).map_add
      ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup))
      ((locAbGrp R M (tupleProd R f tup)).neg ((cechDiff R M f p).toFun (gamma k) tup))
    have hres_neg := hom_map_neg (locRes R M (hcons_prod k tup))
      ((cechDiff R M f p).toFun (gamma k) tup)
    rw [hres_add, hres_neg]
    exact hsmul_coc
  -- Step 4: Annihilator power T uniform over all (k, tup)
  have ht_ex : ∀ kt : Fin (p + 3) → Fin r, ∃ t : Nat,
      (locSmul R M (tupleProd R f (fun i => kt i.succ)) (ringPow R (f (kt 0)) t)).toFun
        (w (kt 0) (fun i => kt i.succ)) =
      (locAbGrp R M (tupleProd R f (fun i => kt i.succ))).zero := by
    intro kt
    exact locRes_zero_iff R M (hcons_prod (kt 0) (fun i => kt i.succ))
      (w (kt 0) (fun i => kt i.succ)) (hw_res_zero (kt 0) (fun i => kt i.succ))
  have ht_mono : ∀ (kt : Fin (p + 3) → Fin r) (t1 t2 : Nat), t1 ≤ t2 →
      (locSmul R M (tupleProd R f (fun i => kt i.succ)) (ringPow R (f (kt 0)) t1)).toFun
        (w (kt 0) (fun i => kt i.succ)) =
      (locAbGrp R M (tupleProd R f (fun i => kt i.succ))).zero →
      (locSmul R M (tupleProd R f (fun i => kt i.succ)) (ringPow R (f (kt 0)) t2)).toFun
        (w (kt 0) (fun i => kt i.succ)) =
      (locAbGrp R M (tupleProd R f (fun i => kt i.succ))).zero := by
    intro kt t1 t2 hle h0
    have hadd : t2 = (t2 - t1) + t1 := by omega
    rw [hadd, ringPow_add, locSmul_mul, h0, hom_map_zero]
  rcases fin_exists_max_nat _ ht_mono (allFinTuples (p + 3) r) (fun kt _ => ht_ex kt) with ⟨T, hT⟩
  -- Step 5: Partition of unity ∑ d_k f_k^(T + E) = 1 and β = ∑ d_k f_k^T γ(k)
  rcases exists_pow_unit_comb R f hcov (T + E) with ⟨d, hd⟩
  let β : CechCochain R M f p := fun tup =>
    abFinSum (locAbGrp R M (tupleProd R f tup))
      (fun k : Fin r =>
        (locSmul R M (tupleProd R f tup) (R.mul (d k) (ringPow R (f k) T))).toFun (gamma k tup))
  refine ⟨β, funext fun tup => ?_⟩
  let Atup := locAbGrp R M (tupleProd R f tup)
  dsimp only [cechComplex, cechDiff, β]
  have hpush_res : abFinSum Atup (fun j : Fin (p + 2) =>
      abAltSign Atup j.val ((locRes R M (tupleProd_skip R f tup j)).toFun
        (abFinSum (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx))))
          (fun k : Fin r =>
            (locSmul R M (tupleProd R f (fun idx => tup (skipFin j idx)))
              (R.mul (d k) (ringPow R (f k) T))).toFun
              (gamma k (fun idx => tup (skipFin j idx))))))) =
      abFinSum Atup (fun k : Fin r =>
        (locSmul R M (tupleProd R f tup) (R.mul (d k) (ringPow R (f k) T))).toFun
          ((cechDiff R M f p).toFun (gamma k) tup)) := by
    have h1 : abFinSum Atup (fun j : Fin (p + 2) =>
        abAltSign Atup j.val ((locRes R M (tupleProd_skip R f tup j)).toFun
          (abFinSum (locAbGrp R M (tupleProd R f (fun idx => tup (skipFin j idx))))
            (fun k : Fin r =>
              (locSmul R M (tupleProd R f (fun idx => tup (skipFin j idx)))
                (R.mul (d k) (ringPow R (f k) T))).toFun
                (gamma k (fun idx => tup (skipFin j idx))))))) =
        abFinSum Atup (fun j : Fin (p + 2) =>
          abFinSum Atup (fun k : Fin r =>
            (locSmul R M (tupleProd R f tup) (R.mul (d k) (ringPow R (f k) T))).toFun
              (abAltSign Atup j.val
                ((locRes R M (tupleProd_skip R f tup j)).toFun
                  (gamma k (fun idx => tup (skipFin j idx))))))) := by
      apply abFinSum_congr Atup
      intro j
      rw [abFinSum_hom]
      have hpush_alt : ∀ (n : Nat) (h : Fin n → Atup.Carrier),
          abAltSign Atup j.val (abFinSum Atup h) = abFinSum Atup (fun i => abAltSign Atup j.val (h i)) := by
        intro n h
        induction n with
        | zero => exact abAltSign_zero Atup j.val
        | succ s ihs =>
            dsimp only [abFinSum]
            rw [abAltSign_add, ihs]
      rw [hpush_alt]
      apply abFinSum_congr Atup
      intro k
      rw [locRes_smul, ← abAltSign_hom]
    rw [h1, abFinSum_swap]
    apply abFinSum_congr Atup
    intro k
    dsimp only [cechDiff]
    rw [abFinSum_hom]
  rw [hpush_res]
  have hterm : ∀ k : Fin r,
      (locSmul R M (tupleProd R f tup) (R.mul (d k) (ringPow R (f k) T))).toFun
        ((cechDiff R M f p).toFun (gamma k) tup) =
      (locSmul R M (tupleProd R f tup) (R.mul (d k) (ringPow R (f k) (T + E)))).toFun (α tup) := by
    intro k
    have hkT := hT (consTup k tup) (mem_allFinTuples _)
    have hkt0 : consTup k tup 0 = k := rfl
    have hkts : (fun i : Fin (p + 2) => consTup k tup i.succ) = tup := rfl
    rw [hkt0, hkts] at hkT
    change (locSmul R M (tupleProd R f tup) (ringPow R (f k) T)).toFun
      ((locAbGrp R M (tupleProd R f tup)).add
        ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup))
        ((locAbGrp R M (tupleProd R f tup)).neg ((cechDiff R M f p).toFun (gamma k) tup))) =
      (locAbGrp R M (tupleProd R f tup)).zero at hkT
    have hmap_add := (locSmul R M (tupleProd R f tup) (ringPow R (f k) T)).map_add
      ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup))
      ((locAbGrp R M (tupleProd R f tup)).neg ((cechDiff R M f p).toFun (gamma k) tup))
    have hmap_neg := hom_map_neg (locSmul R M (tupleProd R f tup) (ringPow R (f k) T))
      ((cechDiff R M f p).toFun (gamma k) tup)
    rw [hmap_add, hmap_neg] at hkT
    have heq_w : (locSmul R M (tupleProd R f tup) (ringPow R (f k) T)).toFun
        ((cechDiff R M f p).toFun (gamma k) tup) =
        (locSmul R M (tupleProd R f tup) (ringPow R (f k) T)).toFun
          ((locSmul R M (tupleProd R f tup) (ringPow R (f k) E)).toFun (α tup)) := by
      apply ab_cancel_left Atup
        (x := Atup.neg ((locSmul R M (tupleProd R f tup) (ringPow R (f k) T)).toFun
          ((cechDiff R M f p).toFun (gamma k) tup)))
      rw [Atup.add_left_neg, Atup.add_comm]
      exact hkT.symm
    rw [locSmul_mul, heq_w, ← locSmul_mul, ← ringPow_add, ← locSmul_mul]
  rw [abFinSum_congr Atup hterm, ← locSmul_finSum, hd, locSmul_one]

private theorem part4_non_noetherian_cech :
    ∀ (R : CommRing) (M : RMod R) (r : Nat) (f : Fin r → R.Carrier),
      IsUnitCover R f →
      ∃ (C : CochainComplex) (locGrp : R.Carrier → AbGrp),
        (∀ g : R.Carrier, (locGrp g).Carrier = LocMod R M g) ∧
        (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g),
          (eqg ▸ (locGrp g).zero : LocMod R M g) = Quot.mk (LocRel R M g) (M.zero, 0)) ∧
        (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g) (m1 m2 : M.Carrier) (k1 k2 : Nat),
          (eqg ▸ (locGrp g).add (eqg.symm ▸ (Quot.mk (LocRel R M g) (m1, k1) : LocMod R M g))
                                (eqg.symm ▸ (Quot.mk (LocRel R M g) (m2, k2) : LocMod R M g)) : LocMod R M g) =
          Quot.mk (LocRel R M g) (locAddRaw R M g (m1, k1) (m2, k2))) ∧
        (∀ p : Nat, (C.obj p).Carrier = CechCochain R M f p) ∧
        (∀ (p : Nat) (eqp : (C.obj p).Carrier = CechCochain R M f p)
           (eqp1 : (C.obj (p + 1)).Carrier = CechCochain R M f (p + 1))
           (alpha : CechCochain R M f p) (tup : Fin (p + 2) → Fin r)
           (eqt : (locGrp (tupleProd R f tup)).Carrier = LocMod R M (tupleProd R f tup))
           (reps : Fin (p + 2) → M.Carrier × Nat),
          (∀ j : Fin (p + 2),
            alpha (fun idx => tup (skipFin j idx)) =
            Quot.mk (LocRel R M (tupleProd R f (fun idx => tup (skipFin j idx)))) (reps j)) →
          (eqp1 ▸ (C.diff p).toFun (eqp.symm ▸ alpha) : CechCochain R M f (p + 1)) tup =
          (eqt ▸ abFinSum (locGrp (tupleProd R f tup))
            (fun j : Fin (p + 2) =>
              abAltSign (locGrp (tupleProd R f tup)) j.val
                (eqt.symm ▸ (Quot.mk (LocRel R M (tupleProd R f tup))
                  (M.smul (ringPow R (f (tup j)) (reps j).2) (reps j).1, (reps j).2) :
                    LocMod R M (tupleProd R f tup)))) : LocMod R M (tupleProd R f tup))) ∧
        (∀ (m1 m2 : M.Carrier),
          cechAug R M f m1 = cechAug R M f m2 → m1 = m2) ∧
        (∀ (alpha : CechCochain R M f 0) (eq0 : (C.obj 0).Carrier = CechCochain R M f 0),
          (C.diff 0).toFun (eq0.symm ▸ alpha) = (C.obj 1).zero ↔
          ∃ m : M.Carrier, cechAug R M f m = alpha) ∧
        (∀ p : Nat, CohomVanishes C (p + 1)) := by
  intro R M r f hcov
  refine ⟨cechComplex R M f, locAbGrp R M, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl,
          fun _ => rfl, ?_, cech_aug_inj R M f hcov, ?_, cech_higher_exact R M f hcov⟩
  · intro p eqp eqp1 alpha tup eqt reps hreps
    have heqp : eqp = rfl := rfl
    have heqp1 : eqp1 = rfl := rfl
    have heqt : eqt = rfl := rfl
    subst heqp; subst heqp1; subst heqt
    dsimp only [cechComplex, cechDiff]
    apply abFinSum_congr (locAbGrp R M (tupleProd R f tup))
    intro j
    rw [hreps j]
    rfl
  · intro alpha eq0
    have heq0 : eq0 = rfl := rfl
    subst heq0
    exact cech_deg0_exact R M f hcov alpha

/-! ## Main Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_260687.main := by
  exact ⟨part1_deg1_vanishing,
         part2_noetherian_induction,
         part3_counterexample,
         part4_non_noetherian_cech⟩
