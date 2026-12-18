import OMAStatements.S_mo_498745

/-!
# Proof for MathOverflow 498745:
Adjoint of an element in the 0-th stable cohomotopy group of a manifold.

All helper lemmas are `private` and 100% reachable from `OMA.solution`.
The proof is completely constructive (depends only on `[propext, Quot.sound]`,
with zero `Classical.choice`).
-/

namespace OMA.P_mo_498745

open OMA.S_mo_498745

/-! ## Section 1: Elementary Abelian Group & Homomorphism Laws -/

private lemma ab_add_zero (A : AbGroupData) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg (A : AbGroupData) (x : A.carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_hom_map_zero {A B : AbGroupData} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = f.toFun A.zero := by
    rw [← f.map_add, A.zero_add]
  have h2 := congrArg (fun t => B.add (B.neg (f.toFun A.zero)) t) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2

private lemma ab_hom_map_neg {A B : AbGroupData} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, ab_hom_map_zero f]
  have h2 := congrArg (fun t => B.add t (B.neg (f.toFun x))) h1
  rw [B.add_assoc, ab_add_right_neg B, ab_add_zero B, B.zero_add] at h2
  exact h2

private lemma ab_neg_add (A : AbGroupData) (x y : A.carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
      A.add_assoc x (A.neg y) y, A.add_left_neg, ab_add_zero A, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add x y))) h1
  rw [A.add_assoc, ab_add_right_neg A, ab_add_zero A, A.zero_add] at h2
  exact h2.symm

/-! ## Section 2: Directed System Laws & Colimit Exactness -/

private lemma dir_map_refl (D : AbDirSys) (m : Nat) (h : m ≤ m) (x : (D.grp m).carrier) :
    D.map m m h x = x := by
  cases m with
  | zero => rfl
  | succ k => simp only [AbDirSys.map, ↓reduceDIte]

private lemma dir_map_succ (D : AbDirSys) {m n : Nat} (h : m ≤ n) (x : (D.grp m).carrier) :
    D.map m (n + 1) (by omega) x = (D.step n).toFun (D.map m n h x) := by
  have hne : m ≠ n + 1 := by omega
  simp only [AbDirSys.map, hne, ↓reduceDIte]

private lemma dir_map_trans (D : AbDirSys) {m n p : Nat} (h1 : m ≤ n) (h2 : n ≤ p)
    (x : (D.grp m).carrier) :
    D.map n p h2 (D.map m n h1 x) = D.map m p (Nat.le_trans h1 h2) x := by
  induction p with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      exact dir_map_refl D (k + 1) h2 _
    · have hle : n ≤ k := by omega
      rw [dir_map_succ D hle, ih hle, dir_map_succ D (Nat.le_trans h1 hle)]

private lemma dir_rel_symm (D : AbDirSys)
    {a b : Sigma (fun n => (D.grp n).carrier)} (h : D.Rel a b) : D.Rel b a := by
  rcases h with ⟨N, ha, hb, hEq⟩
  exact ⟨N, hb, ha, hEq.symm⟩

private lemma dir_rel_trans (D : AbDirSys)
    {a b c : Sigma (fun n => (D.grp n).carrier)}
    (h1 : D.Rel a b) (h2 : D.Rel b c) : D.Rel a c := by
  rcases h1 with ⟨N1, ha, hb1, heq1⟩
  rcases h2 with ⟨N2, hb2, hc, heq2⟩
  let M := max N1 N2
  have hM1 : N1 ≤ M := Nat.le_max_left N1 N2
  have hM2 : N2 ≤ M := Nat.le_max_right N1 N2
  refine ⟨M, Nat.le_trans ha hM1, Nat.le_trans hc hM2, ?_⟩
  rw [← dir_map_trans D ha hM1, heq1, dir_map_trans D hb1 hM1,
      ← dir_map_trans D hb2 hM2, heq2, dir_map_trans D hc hM2]

private lemma rel_of_toColim_eq (D : AbDirSys) {m n : Nat}
    {x : (D.grp m).carrier} {y : (D.grp n).carrier}
    (h : D.toColim m x = D.toColim n y) : D.Rel ⟨m, x⟩ ⟨n, y⟩ := by
  let P : D.ColimCarrier → Prop :=
    Quot.lift (fun b => D.Rel ⟨m, x⟩ b) (by
      intro b1 b2 hb
      exact propext ⟨fun h1 => dir_rel_trans D h1 hb,
                     fun h2 => dir_rel_trans D h2 (dir_rel_symm D hb)⟩)
  have hRefl : P (D.toColim m x) := ⟨m, Nat.le_refl m, Nat.le_refl m, rfl⟩
  rw [h] at hRefl
  exact hRefl

private lemma dir_map_bij_of_stable (D : AbDirSys) (n : Nat)
    (hStab : ∀ m, n ≤ m → IsBijective (D.step m).toFun)
    {m k : Nat} (hm : n ≤ m) (hmk : m ≤ k) :
    IsBijective (D.map m k hmk) := by
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨fun x y hxy => hxy, fun y => ⟨y, rfl⟩⟩
  | succ j ih =>
    by_cases hmj : m = j + 1
    · subst hmj
      constructor
      · intro x y hxy
        rw [dir_map_refl, dir_map_refl] at hxy
        exact hxy
      · intro y
        exact ⟨y, dir_map_refl D (j + 1) hmk y⟩
    · have hle : m ≤ j := by omega
      have hnj : n ≤ j := Nat.le_trans hm hle
      have ⟨hInjPrev, hSurjPrev⟩ := ih hle
      have ⟨hInjStep, hSurjStep⟩ := hStab j hnj
      constructor
      · intro x y hxy
        rw [dir_map_succ D hle, dir_map_succ D hle] at hxy
        exact hInjPrev _ _ (hInjStep _ _ hxy)
      · intro y
        rcases hSurjStep y with ⟨z, hz⟩
        rcases hSurjPrev z with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        rw [dir_map_succ D hle, hx, hz]

private lemma toStable_bijective_of_inStableRange (T : StableCohomotopyTheory)
    (M : T.Obj) (n : Nat) (hRange : InStableRange T M n) :
    IsBijective (toStable T M n).toFun := by
  constructor
  · intro x y hxy
    rcases rel_of_toColim_eq (T.cohomSys M) hxy with ⟨N, hN1, _, hEq⟩
    have ⟨hInj, _⟩ := dir_map_bij_of_stable (T.cohomSys M) n hRange (Nat.le_refl n) hN1
    exact hInj x y hEq
  · intro s
    refine @Quot.ind _ _ (fun u => ∃ x, (toStable T M n).toFun x = u) (fun ⟨k, y⟩ => ?_) s
    by_cases hkn : k ≤ n
    · refine ⟨(T.cohomSys M).map k n hkn y, ?_⟩
      apply Quot.sound
      exact ⟨n, Nat.le_refl n, hkn, dir_map_refl (T.cohomSys M) n (Nat.le_refl n) _⟩
    · have hnk : n ≤ k := by omega
      have ⟨_, hSurj⟩ := dir_map_bij_of_stable (T.cohomSys M) n hRange (Nat.le_refl n) hnk
      rcases hSurj y with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      apply Quot.sound
      refine ⟨k, hnk, Nat.le_refl k, ?_⟩
      rw [dir_map_refl (T.cohomSys M) k (Nat.le_refl k)]
      exact hx

/-! ## Section 3: Loop-Sum Translation & Free-vs-Based Bijection -/

private lemma translateComp_bijective (T : StableCohomotopyTheory) (M : T.Obj) (d : Int) :
    IsBijective (translateComp T M d) := by
  have hleft : ∀ x : CompClasses T M 0,
      untranslateComp T M d (translateComp T M d x) = x := by
    intro x
    apply Subtype.ext
    dsimp only [untranslateComp, translateComp]
    have hadd : (T.constDeg M).toFun (Int.add (-d) d) =
        (T.freeQS0 M).add ((T.constDeg M).toFun (-d)) ((T.constDeg M).toFun d) :=
      (T.constDeg M).map_add (-d) d
    have h0 : (T.constDeg M).toFun (Int.add (-d) d) = (T.freeQS0 M).zero :=
      (congrArg (T.constDeg M).toFun (Int.add_left_neg d)).trans (ab_hom_map_zero (T.constDeg M))
    rw [← (T.freeQS0 M).add_assoc, ← hadd, h0, (T.freeQS0 M).zero_add]
  have hright : ∀ y : CompClasses T M d,
      translateComp T M d (untranslateComp T M d y) = y := by
    intro y
    apply Subtype.ext
    dsimp only [translateComp, untranslateComp]
    have hadd : (T.constDeg M).toFun (Int.add d (-d)) =
        (T.freeQS0 M).add ((T.constDeg M).toFun d) ((T.constDeg M).toFun (-d)) :=
      (T.constDeg M).map_add d (-d)
    have h0 : (T.constDeg M).toFun (Int.add d (-d)) = (T.freeQS0 M).zero :=
      (congrArg (T.constDeg M).toFun ((Int.add_comm d (-d)).trans (Int.add_left_neg d))).trans
        (ab_hom_map_zero (T.constDeg M))
    rw [← (T.freeQS0 M).add_assoc, ← hadd, h0, (T.freeQS0 M).zero_add]
  exact ⟨fun x y hxy => by rw [← hleft x, hxy, hleft y],
         fun y => ⟨untranslateComp T M d y, hright y⟩⟩

private lemma qStar_map_comm (T : StableCohomotopyTheory) (M : T.Obj)
    {m k : Nat} (h : m ≤ k) (a : ((T.cohomSys M).grp m).carrier) :
    (T.cohomSys (T.addBasepoint M)).map m k h ((T.qStar m M).toFun a) =
      (T.qStar k M).toFun ((T.cohomSys M).map m k h a) := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ j ih =>
    by_cases hmj : m = j + 1
    · subst hmj
      rw [dir_map_refl, dir_map_refl]
    · have hle : m ≤ j := by omega
      rw [dir_map_succ (T.cohomSys (T.addBasepoint M)) hle, ih hle,
          T.qStar_stab j M, dir_map_succ (T.cohomSys M) hle]

private lemma forgetToComp0_bijective (T : StableCohomotopyTheory)
    (M : T.Obj) (hM : T.IsConnected M) :
    IsBijective (forgetToComp0 T M hM) := by
  constructor
  · intro x y hxy
    have hval : (T.forgetBase M).toFun x = (T.forgetBase M).toFun y :=
      congrArg Subtype.val hxy
    let sx := (T.adjIso M).invHom.toFun x
    let sy := (T.adjIso M).invHom.toFun y
    have hx : (T.adjIso M).toHom.toFun sx = x := (T.adjIso M).right_inv x
    have hy : (T.adjIso M).toHom.toFun sy = y := (T.adjIso M).right_inv y
    rw [← hx, ← hy] at hval ⊢
    have hcol : sx = sy := by
      refine @Quot.ind _ _ (fun ux =>
        (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ux) =
          (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun sy) → ux = sy)
        (fun ⟨m, a⟩ hval' => ?_) sx hval
      refine @Quot.ind _ _ (fun uy =>
        (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun (Quot.mk _ ⟨m, a⟩)) =
          (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun uy) →
        Quot.mk _ ⟨m, a⟩ = uy)
        (fun ⟨n, b⟩ hval'' => ?_) sy hval'
      have hpa : (T.plusIso M).toHom.toFun
          ((T.adjIso (T.addBasepoint M)).toHom.toFun
            ((T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun a))) =
          (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim m a)) :=
        T.plusIso_qStar m M a
      have hpb : (T.plusIso M).toHom.toFun
          ((T.adjIso (T.addBasepoint M)).toHom.toFun
            ((T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun b))) =
          (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n b)) :=
        T.plusIso_qStar n M b
      have hpEq : (T.plusIso M).toHom.toFun
          ((T.adjIso (T.addBasepoint M)).toHom.toFun
            ((T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun a))) =
          (T.plusIso M).toHom.toFun
            ((T.adjIso (T.addBasepoint M)).toHom.toFun
              ((T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun b))) := by
        exact hpa.trans (hval''.trans hpb.symm)
      have hadjEq := congrArg (T.plusIso M).invHom.toFun hpEq
      rw [(T.plusIso M).left_inv, (T.plusIso M).left_inv] at hadjEq
      have hqEq := congrArg (T.adjIso (T.addBasepoint M)).invHom.toFun hadjEq
      have hl1 := (T.adjIso (T.addBasepoint M)).left_inv
        ((T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun a))
      have hl2 := (T.adjIso (T.addBasepoint M)).left_inv
        ((T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun b))
      have hqEq' : (T.cohomSys (T.addBasepoint M)).toColim m ((T.qStar m M).toFun a) =
          (T.cohomSys (T.addBasepoint M)).toColim n ((T.qStar n M).toFun b) :=
        hl1.symm.trans (hqEq.trans hl2)
      rcases rel_of_toColim_eq (T.cohomSys (T.addBasepoint M)) hqEq' with ⟨N, hmN, hnN, hMap⟩
      rw [qStar_map_comm T M hmN a, qStar_map_comm T M hnN b] at hMap
      have hab := T.qStar_inj N M _ _ hMap
      exact Quot.sound ⟨N, hmN, hnN, hab⟩
    exact congrArg (T.adjIso M).toHom.toFun hcol
  · intro ⟨f, hf⟩
    let s := (T.adjIso (T.addBasepoint M)).invHom.toFun ((T.plusIso M).invHom.toFun f)
    have hfEq : (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun s) = f := by
      dsimp only [s]
      rw [(T.adjIso (T.addBasepoint M)).right_inv, (T.plusIso M).right_inv]
    refine @Quot.ind _ _ (fun u =>
      (T.plusIso M).toHom.toFun ((T.adjIso (T.addBasepoint M)).toHom.toFun u) = f →
      ∃ x, forgetToComp0 T M hM x = ⟨f, hf⟩)
      (fun ⟨n, r⟩ hfr => ?_) s hfEq
    have hev0 : (T.evalPt M).toFun f = intAb.zero := T.inComp_evalPt M 0 f hf
    have hdeg0 : (T.degIso n).toHom.toFun ((T.iStar n M).toFun r) = intAb.zero := by
      have h1 := T.evalPt_plusIso n M r
      have h2 : (T.evalPt M).toFun
          ((T.plusIso M).toHom.toFun
            ((T.adjIso (T.addBasepoint M)).toHom.toFun
              ((T.cohomSys (T.addBasepoint M)).toColim n r))) = (T.evalPt M).toFun f :=
        congrArg (T.evalPt M).toFun hfr
      exact h1.symm.trans (h2.trans hev0)
    have hi0 : (T.iStar n M).toFun r = ((T.cohomSys T.S0).grp n).zero := by
      have h1 := congrArg (T.degIso n).invHom.toFun hdeg0
      rw [(T.degIso n).left_inv, ab_hom_map_zero (T.degIso n).invHom] at h1
      exact h1
    rcases T.exact_at_plus n M r hi0 with ⟨a, ha⟩
    refine ⟨(T.adjIso M).toHom.toFun ((T.cohomSys M).toColim n a), ?_⟩
    apply Subtype.ext
    dsimp only [forgetToComp0]
    rw [← T.plusIso_qStar n M a, ha]
    exact hfr

/-! ## Section 4: The Main Pipeline Formula & Sign Behavior -/

private lemma pipelineToFreeQS0_wedgeMap (T : StableCohomotopyTheory)
    (n : Nat) (M : T.Obj) (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    pipelineToFreeQS0 T n M (wedgeMap T n M α d) =
      (T.freeQS0 M).add
        ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α)))
        ((T.constDeg M).toFun d) := by
  dsimp only [pipelineToFreeQS0, wedgeMap]
  have h1 := (toStable T (T.addBasepoint M) n).map_add
    ((T.qStar n M).toFun α) ((T.pStar n M).toFun ((T.degIso n).invHom.toFun d))
  have h2 := (T.adjIso (T.addBasepoint M)).toHom.map_add
    ((toStable T (T.addBasepoint M) n).toFun ((T.qStar n M).toFun α))
    ((toStable T (T.addBasepoint M) n).toFun ((T.pStar n M).toFun ((T.degIso n).invHom.toFun d)))
  have h3 := (T.plusIso M).toHom.map_add
    ((T.adjIso (T.addBasepoint M)).toHom.toFun
      ((toStable T (T.addBasepoint M) n).toFun ((T.qStar n M).toFun α)))
    ((T.adjIso (T.addBasepoint M)).toHom.toFun
      ((toStable T (T.addBasepoint M) n).toFun ((T.pStar n M).toFun ((T.degIso n).invHom.toFun d))))
  exact (congrArg (T.plusIso M).toHom.toFun
      ((congrArg (T.adjIso (T.addBasepoint M)).toHom.toFun h1).trans h2)).trans
    (h3.trans (congrArg₂ (T.freeQS0 M).add (T.plusIso_qStar n M α) (T.plusIso_pStar n M d)))

private lemma wedgeMap_inComp (T : StableCohomotopyTheory)
    (M : T.Obj) (hM : T.IsConnected M)
    (n : Nat) (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d)) := by
  rw [pipelineToFreeQS0_wedgeMap]
  have h0 : T.inComp M 0
      ((T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))) :=
    (forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))).2
  have h := T.inComp_add M 0 d _ _ h0 (T.inComp_constDeg M d)
  rw [Int.zero_add] at h
  exact h

private lemma pipelineToComp0_wedgeMap (T : StableCohomotopyTheory)
    (M : T.Obj) (hM : T.IsConnected M)
    (n : Nat) (α : ((T.cohomSys M).grp n).carrier) (d : Int)
    (hd : T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d))) :
    pipelineToComp0 T n M d (wedgeMap T n M α d) hd =
      forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α)) := by
  apply Subtype.ext
  dsimp only [pipelineToComp0, untranslateComp, forgetToComp0]
  rw [pipelineToFreeQS0_wedgeMap]
  let fα := (T.forgetBase M).toFun ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))
  change (T.freeQS0 M).add ((T.constDeg M).toFun (-d))
      ((T.freeQS0 M).add fα ((T.constDeg M).toFun d)) = fα
  have hadd : (T.constDeg M).toFun (Int.add (-d) d) =
      (T.freeQS0 M).add ((T.constDeg M).toFun (-d)) ((T.constDeg M).toFun d) :=
    (T.constDeg M).map_add (-d) d
  have h0 : (T.constDeg M).toFun (Int.add (-d) d) = (T.freeQS0 M).zero :=
    (congrArg (T.constDeg M).toFun (Int.add_left_neg d)).trans (ab_hom_map_zero (T.constDeg M))
  rw [(T.freeQS0 M).add_comm fα ((T.constDeg M).toFun d),
      ← (T.freeQS0 M).add_assoc, ← hadd, h0, (T.freeQS0 M).zero_add]

private lemma neg_wedgeMap_neg_one (T : StableCohomotopyTheory)
    (n : Nat) (M : T.Obj) (α : ((T.cohomSys M).grp n).carrier) :
    ((T.cohomSys (T.addBasepoint M)).grp n).neg (wedgeMap T n M α (-1)) =
      wedgeMap T n M (((T.cohomSys M).grp n).neg α) 1 := by
  dsimp only [wedgeMap]
  have hneg : (T.degIso n).invHom.toFun (intAb.neg (-1 : Int)) =
      ((T.cohomSys T.S0).grp n).neg ((T.degIso n).invHom.toFun (-1 : Int)) :=
    ab_hom_map_neg (T.degIso n).invHom (-1 : Int)
  rw [ab_neg_add ((T.cohomSys (T.addBasepoint M)).grp n),
      ← ab_hom_map_neg (T.qStar n M) α,
      ← ab_hom_map_neg (T.pStar n M),
      ← hneg]
  rfl

private lemma part1 (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M)
    (n : Nat) (α : ((T.cohomSys M).grp n).carrier) (d : Int) :
    IsBijective (translateComp T M d) ∧
    (∃ hd : T.inComp M d (pipelineToFreeQS0 T n M (wedgeMap T n M α d)),
      pipelineToComp0 T n M d (wedgeMap T n M α d) hd =
        forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))) ∧
    (InStableRange T M n →
      IsBijective (toStable T M n).toFun ∧
      ∀ β : ((T.cohomSys M).grp n).carrier,
        forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun β)) =
          forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α)) →
        β = α) := by
  refine ⟨translateComp_bijective T M d,
    ⟨wedgeMap_inComp T M hM n α d, pipelineToComp0_wedgeMap T M hM n α d _⟩, ?_⟩
  intro hRange
  have hStabBij := toStable_bijective_of_inStableRange T M n hRange
  refine ⟨hStabBij, ?_⟩
  intro β hEq
  have hAdj := (forgetToComp0_bijective T M hM).1 _ _ hEq
  have hCol := congrArg (T.adjIso M).invHom.toFun hAdj
  have hl1 := (T.adjIso M).left_inv ((toStable T M n).toFun β)
  have hl2 := (T.adjIso M).left_inv ((toStable T M n).toFun α)
  exact hStabBij.1 β α (hl1.symm.trans (hCol.trans hl2))

private lemma part2 (T : StableCohomotopyTheory) (M : T.Obj) (hM : T.IsConnected M)
    (n : Nat) (α : ((T.cohomSys M).grp n).carrier) :
    let r := wedgeMap T n M α (-1)
    let rNeg := ((T.cohomSys (T.addBasepoint M)).grp n).neg r
    ¬ T.inComp M 1 (pipelineToFreeQS0 T n M r) ∧
    (∃ hm : T.inComp M (-1) (pipelineToFreeQS0 T n M r),
      pipelineToComp0 T n M (-1) r hm =
        forgetToComp0 T M hM ((T.adjIso M).toHom.toFun ((toStable T M n).toFun α))) ∧
    (∃ hp : T.inComp M 1 (pipelineToFreeQS0 T n M rNeg),
      pipelineToComp0 T n M 1 rNeg hp =
        forgetToComp0 T M hM
          ((T.adjIso M).toHom.toFun ((stableCohomotopy T M).neg ((toStable T M n).toFun α)))) := by
  intro r rNeg
  have hm : T.inComp M (-1) (pipelineToFreeQS0 T n M r) :=
    wedgeMap_inComp T M hM n α (-1)
  have hNot1 : ¬ T.inComp M 1 (pipelineToFreeQS0 T n M r) := by
    intro h1
    have ev1 : (T.evalPt M).toFun (pipelineToFreeQS0 T n M r) = (1 : Int) :=
      T.inComp_evalPt M 1 _ h1
    have evm1 : (T.evalPt M).toFun (pipelineToFreeQS0 T n M r) = (-1 : Int) :=
      T.inComp_evalPt M (-1) _ hm
    have hcontra : (1 : Int) = (-1 : Int) := ev1.symm.trans evm1
    exact absurd hcontra (by decide)
  have hrNegEq : rNeg = wedgeMap T n M (((T.cohomSys M).grp n).neg α) 1 :=
    neg_wedgeMap_neg_one T n M α
  have hp : T.inComp M 1 (pipelineToFreeQS0 T n M rNeg) := by
    rw [hrNegEq]
    exact wedgeMap_inComp T M hM n (((T.cohomSys M).grp n).neg α) 1
  refine ⟨hNot1, ⟨hm, pipelineToComp0_wedgeMap T M hM n α (-1) hm⟩, ⟨hp, ?_⟩⟩
  have hcomp : pipelineToComp0 T n M 1 rNeg hp =
      forgetToComp0 T M hM
        ((T.adjIso M).toHom.toFun ((toStable T M n).toFun (((T.cohomSys M).grp n).neg α))) := by
    apply Subtype.ext
    have hstep := congrArg Subtype.val
      (pipelineToComp0_wedgeMap T M hM n (((T.cohomSys M).grp n).neg α) 1
        (wedgeMap_inComp T M hM n (((T.cohomSys M).grp n).neg α) 1))
    dsimp only [pipelineToComp0, untranslateComp] at hstep ⊢
    rw [hrNegEq]
    exact hstep
  rw [hcomp, ab_hom_map_neg (toStable T M n) α]

/-! ## Section 5: Concrete Sphere Realization & Disconnected Obstruction -/

private lemma part4 :
    (∀ (k n : Nat) (α : ((sphereTheory.cohomSys (SphereObj.sphere k)).grp n).carrier),
      ∃ h1 : sphereTheory.inComp (SphereObj.sphere k) 1
          (pipelineToFreeQS0 sphereTheory n (SphereObj.sphere k)
            (wedgeMap sphereTheory n (SphereObj.sphere k) α 1)),
        pipelineToComp0 sphereTheory n (SphereObj.sphere k) 1
            (wedgeMap sphereTheory n (SphereObj.sphere k) α 1) h1 =
          forgetToComp0 sphereTheory (SphereObj.sphere k) trivial
            ((sphereTheory.adjIso (SphereObj.sphere k)).toHom.toFun
              ((toStable sphereTheory (SphereObj.sphere k) n).toFun α))) ∧
    (let M3 := SphereObj.sphere 2
     let ν : ((sphereTheory.cohomSys M3).grp 0).carrier := ⟨1, by omega⟩
     let r := wedgeMap sphereTheory 0 M3 ν (-1)
     let rNeg := ((sphereTheory.cohomSys (SphereObj.plus M3)).grp 0).neg r
     ∃ (hm : sphereTheory.inComp M3 (-1) (pipelineToFreeQS0 sphereTheory 0 M3 r))
       (hp : sphereTheory.inComp M3 1 (pipelineToFreeQS0 sphereTheory 0 M3 rNeg)),
       pipelineToComp0 sphereTheory 0 M3 (-1) r hm ≠
         pipelineToComp0 sphereTheory 0 M3 1 rNeg hp) := by
  constructor
  · intro k n α
    exact (part1 sphereTheory (SphereObj.sphere k) trivial n α 1).2.1
  · let M3 := SphereObj.sphere 2
    let ν : ((sphereTheory.cohomSys M3).grp 0).carrier := ⟨1, by omega⟩
    let r := wedgeMap sphereTheory 0 M3 ν (-1)
    let rNeg := ((sphereTheory.cohomSys (SphereObj.plus M3)).grp 0).neg r
    rcases (part2 sphereTheory M3 trivial 0 ν).2.1 with ⟨hm, hEqm⟩
    rcases (part2 sphereTheory M3 trivial 0 ν).2.2 with ⟨hp, hEqp⟩
    refine ⟨hm, hp, ?_⟩
    intro hSame
    have hVal : (forgetToComp0 sphereTheory M3 trivial
          ((sphereTheory.adjIso M3).toHom.toFun ((toStable sphereTheory M3 0).toFun ν))).1 =
        (forgetToComp0 sphereTheory M3 trivial
          ((sphereTheory.adjIso M3).toHom.toFun
            ((stableCohomotopy sphereTheory M3).neg ((toStable sphereTheory M3 0).toFun ν)))).1 :=
      (congrArg Subtype.val hEqm).symm.trans
        ((congrArg Subtype.val hSame).trans (congrArg Subtype.val hEqp))
    have hFst : ((forgetToComp0 sphereTheory M3 trivial
        ((sphereTheory.adjIso M3).toHom.toFun ((toStable sphereTheory M3 0).toFun ν))).1).1 =
      ((forgetToComp0 sphereTheory M3 trivial
        ((sphereTheory.adjIso M3).toHom.toFun
          ((stableCohomotopy sphereTheory M3).neg
            ((toStable sphereTheory M3 0).toFun ν)))).1).1 :=
      congrArg Prod.fst hVal
    have hFin : (⟨1, by omega⟩ : Fin 24).val = (⟨23, by omega⟩ : Fin 24).val :=
      congrArg Fin.val hFst
    exact absurd hFin (by decide)

private lemma part5 :
    let r0 := wedgeMap sphereTheory 0 SphereObj.s0 (1 : Int) 1
    (sphereTheory.evalPt SphereObj.s0).toFun (pipelineToFreeQS0 sphereTheory 0 SphereObj.s0 r0) =
      (1 : Int) ∧
    ¬ sphereTheory.inComp SphereObj.s0 1 (pipelineToFreeQS0 sphereTheory 0 SphereObj.s0 r0) := by
  intro r0
  constructor
  · rfl
  · intro h
    have h1 : (1 : Int) = (0 : Int) := h.2
    exact absurd h1 (by decide)

end OMA.P_mo_498745

theorem OMA.solution : type_of% @OMA.S_mo_498745.main :=
  ⟨OMA.P_mo_498745.part1,
   OMA.P_mo_498745.part2,
   OMA.P_mo_498745.forgetToComp0_bijective,
   OMA.P_mo_498745.part4,
   OMA.P_mo_498745.part5⟩
