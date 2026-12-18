import OMAStatements.S_mo_326029
import Mathlib.Init

open OMA.S_mo_326029

namespace OMA.P_mo_326029

/-! ## Section 1: Extensionality, Poset Nerves, Quasi-Categories, and Joyal Fibrations -/

private theorem monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f with | mk ff fm =>
    cases g with | mk gf gm =>
      have hfun : ff = gf := funext h
      subst hfun
      rfl

private theorem ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f with | mk ff fn =>
    cases g with | mk gf gn =>
      have hfun : ff = gf := funext fun n => funext fun x => h n x
      subst hfun
      rfl

private theorem nerveSimplex_ext {P : Poset} {n : Nat} {s t : NerveSimplex P n}
    (h : ∀ i, s.vertex i = t.vertex i) : s = t := by
  cases s with | mk sv sm =>
    cases t with | mk tv tm =>
      have hfun : sv = tv := funext h
      subst hfun
      rfl

private theorem limSimplex_ext {F : InvTower} {k : Nat} {x y : LimSimplex F k}
    (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x with | mk xv xc =>
    cases y with | mk yv yc =>
      have hfun : xv = yv := funext h
      subst hfun
      rfl

private def ssetIsoRefl (X : SSet) : SSetIso X X where
  toHom := ssetId X
  invHom := ssetId X
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

private theorem poset_le_of_step {P : Poset} {n : Nat} (v : Fin n → P.carrier)
    (hstep : ∀ (t : Nat) (ht : t + 1 < n),
      P.le (v ⟨t, Nat.lt_of_succ_lt ht⟩) (v ⟨t + 1, ht⟩)) :
    ∀ {a b : Fin n}, a.val ≤ b.val → P.le (v a) (v b) := by
  intro a b hab
  have hgen : ∀ (d : Nat) (x y : Fin n), y.val = x.val + d → P.le (v x) (v y) := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this
      exact P.le_refl _
    | succ d ih =>
      intro x y hxy
      let mid : Fin n := ⟨x.val + d, by omega⟩
      have h1 : P.le (v x) (v mid) := ih x mid rfl
      have h2 : P.le (v mid) (v y) := by
        have hy : y = ⟨x.val + d + 1, by omega⟩ := Fin.ext hxy
        rw [hy]
        exact hstep (x.val + d) (by omega)
      exact P.le_trans h1 h2
  exact hgen (b.val - a.val) a b (by omega)

private theorem nerve_horn_filler {P : Poset} {m : Nat} {i : Fin (m + 3)}
    (h : InnerHorn (nerve P) m i) :
    ∃ σ : (nerve P).obj (m + 2),
      ∀ (j : Fin (m + 3)) (hj : j ≠ i), (nerve P).map (faceMono j) σ = h.faces j hj := by
  let j0 : Fin (m + 3) := ⟨0, Nat.zero_lt_succ _⟩
  let jLast : Fin (m + 3) := ⟨m + 2, Nat.lt_succ_self _⟩
  have hj0 : j0 ≠ i := fun heq => by
    have hv := congrArg Fin.val heq; dsimp [j0] at hv; have := h.inner_low; omega
  have hjLast : jLast ≠ i := fun heq => by
    have hv := congrArg Fin.val heq; dsimp [jLast] at hv; have := h.inner_high; omega
  let v : Fin (m + 3) → P.carrier := fun t =>
    if ht : t.val = 0 then
      (h.faces jLast hjLast).vertex ⟨0, Nat.zero_lt_succ _⟩
    else
      (h.faces j0 hj0).vertex ⟨t.val - 1, by omega⟩
  have hv_face : ∀ (j : Fin (m + 3)) (hj : j ≠ i) (k : Fin (m + 2)),
      (h.faces j hj).vertex k = v ((faceMono j).toFun k) := by
    intro j hj k
    dsimp only [v]
    split
    · rename_i hfk0
      have hk0 : k.val = 0 := by
        dsimp [faceMono] at hfk0
        split at hfk0
        · exact hfk0
        · dsimp only at hfk0; omega
      have hjpos : 0 < j.val := by
        dsimp [faceMono] at hfk0
        split at hfk0
        · rename_i hlt; dsimp only at hfk0 hlt; omega
        · dsimp only at hfk0; omega
      have hkfin : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
      subst hkfin
      match Nat.decEq j.val (m + 2) with
      | isTrue hjlast =>
        have hjfin : j = jLast := Fin.ext hjlast
        subst hjfin
        rfl
      | isFalse hjne =>
        have hjlt : j.val < jLast.val := by dsimp [jLast]; omega
        have hcomp := h.compat j jLast hjlt hj hjLast
        have hval := congrArg (fun s => s.vertex ⟨0, Nat.zero_lt_succ _⟩) hcomp
        dsimp [nerve, faceMono, jLast] at hval
        simp [hjpos] at hval
        exact hval.symm
    · rename_i hfkne
      match Nat.decEq j.val 0 with
      | isTrue hjz =>
        have hjfin : j = j0 := Fin.ext hjz
        subst hjfin
        apply congrArg (h.faces j0 hj0).vertex
        apply Fin.ext
        dsimp [faceMono, j0]
      | isFalse hjnz =>
        have hjgt : j0.val < j.val := Nat.pos_of_ne_zero hjnz
        have hkpos : 0 < k.val := by
          dsimp [faceMono] at hfkne
          split at hfkne
          · dsimp only at hfkne; omega
          · rename_i hge; omega
        have hcomp := h.compat j0 j hjgt hj0 hj
        let idx : Fin (m + 1) := ⟨k.val - 1, by omega⟩
        have hval := congrArg (fun s => s.vertex idx) hcomp
        dsimp [nerve, faceMono] at hval
        have hlt_lhs : ¬ (idx.val < j0.val) := by dsimp [j0]; omega
        rw [if_neg hlt_lhs] at hval
        have h1 : (⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ : Fin (m + 2)) = k := by
          apply Fin.ext; dsimp [idx]; omega
        rw [h1] at hval
        match Nat.decLt k.val j.val with
        | isTrue hkj =>
          have hlt_rhs : idx.val < j.val - 1 := by dsimp [idx]; omega
          rw [if_pos hlt_rhs] at hval
          have h2 : (⟨idx.val, Nat.lt_trans idx.isLt (Nat.lt_succ_self (m + 1))⟩ : Fin (m + 2)) =
              ⟨((faceMono j).toFun k).val - 1, by omega⟩ := by
            apply Fin.ext; dsimp [idx, faceMono]; rw [if_pos hkj]
          rw [h2] at hval
          exact hval
        | isFalse hge =>
          have hlt_rhs : ¬ (idx.val < j.val - 1) := by dsimp [idx]; omega
          rw [if_neg hlt_rhs] at hval
          have h2 : (⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ : Fin (m + 2)) =
              ⟨((faceMono j).toFun k).val - 1, by omega⟩ := by
            apply Fin.ext; dsimp [idx, faceMono]; rw [if_neg hge]; dsimp only; omega
          rw [← h2, h1]
          exact hval
  have hv_mono : ∀ {a b : Fin (m + 3)}, a.val ≤ b.val → P.le (v a) (v b) := by
    apply poset_le_of_step v
    intro t ht
    match t with
    | 0 =>
      have h0 := hv_face jLast hjLast ⟨0, by omega⟩
      have h1 := hv_face jLast hjLast ⟨1, by omega⟩
      have hf0 : (faceMono jLast).toFun ⟨0, by omega⟩ = ⟨0, Nat.lt_of_succ_lt ht⟩ :=
        Fin.ext (by dsimp [faceMono, jLast])
      have hf1 : (faceMono jLast).toFun ⟨1, by omega⟩ = ⟨1, ht⟩ :=
        Fin.ext (by dsimp [faceMono, jLast])
      rw [hf0] at h0; rw [hf1] at h1
      rw [← h0, ← h1]
      exact (h.faces jLast hjLast).mono (Nat.zero_le 1)
    | t' + 1 =>
      have h0 := hv_face j0 hj0 ⟨t', by omega⟩
      have h1 := hv_face j0 hj0 ⟨t' + 1, by omega⟩
      have hf0 : (faceMono j0).toFun ⟨t', by omega⟩ = ⟨t' + 1, Nat.lt_of_succ_lt ht⟩ :=
        Fin.ext (by dsimp [faceMono, j0])
      have hf1 : (faceMono j0).toFun ⟨t' + 1, by omega⟩ = ⟨t' + 2, ht⟩ :=
        Fin.ext (by dsimp [faceMono, j0])
      rw [hf0] at h0; rw [hf1] at h1
      rw [← h0, ← h1]
      exact (h.faces j0 hj0).mono (by dsimp only; omega)
  refine ⟨⟨v, hv_mono⟩, ?_⟩
  intro j hj
  apply nerveSimplex_ext
  intro k
  exact (hv_face j hj k).symm

private theorem nerve_isQuasiCategory (P : Poset) : IsQuasiCategory (nerve P) :=
  fun _ _ h => nerve_horn_filler h

private theorem nerve_iso1_eq (P : Poset) (e : (nerve P).obj 1) (he : IsIso1 (nerve P) e) :
    e.vertex ⟨0, by decide⟩ = e.vertex ⟨1, by decide⟩ := by
  rcases he with ⟨e', α, _, hα2, hα0, hα1, _, _, _⟩
  have he0 : α.vertex ⟨0, by decide⟩ = e.vertex ⟨0, by decide⟩ :=
    congrArg (fun s => s.vertex ⟨0, by decide⟩) hα2
  have he1 : α.vertex ⟨1, by decide⟩ = e.vertex ⟨1, by decide⟩ :=
    congrArg (fun s => s.vertex ⟨1, by decide⟩) hα2
  have he'0 : α.vertex ⟨1, by decide⟩ = e'.vertex ⟨0, by decide⟩ :=
    congrArg (fun s => s.vertex ⟨0, by decide⟩) hα0
  have he'1 : α.vertex ⟨2, by decide⟩ = e'.vertex ⟨1, by decide⟩ :=
    congrArg (fun s => s.vertex ⟨1, by decide⟩) hα0
  have hdiag : α.vertex ⟨2, by decide⟩ = e.vertex ⟨0, by decide⟩ :=
    congrArg (fun s => s.vertex ⟨1, by decide⟩) hα1
  have hle1 : P.le (e.vertex ⟨0, by decide⟩) (e.vertex ⟨1, by decide⟩) :=
    e.mono (by decide)
  have hle2 : P.le (e.vertex ⟨1, by decide⟩) (e.vertex ⟨0, by decide⟩) := by
    rw [← he1, he'0, ← hdiag, he'1]
    exact e'.mono (by decide)
  exact P.le_antisymm hle1 hle2

private theorem nerve_degen_isIso1 (P : Poset) (x : (nerve P).obj 0) :
    IsIso1 (nerve P) ((nerve P).map (toZeroMono 1) x) :=
  ⟨(nerve P).map (toZeroMono 1) x, (nerve P).map (toZeroMono 2) x, (nerve P).map (toZeroMono 2) x,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem nerveMap_isJoyalFibration {P Q : Poset} (φ : PosetHom P Q) :
    IsJoyalFibration (nerveMap φ) := by
  constructor
  · intro m i h τ hτ
    rcases nerve_horn_filler h with ⟨σ, hσ⟩
    refine ⟨σ, ?_, hσ⟩
    apply nerveSimplex_ext
    intro t
    let j0 : Fin (m + 3) := ⟨0, Nat.zero_lt_succ _⟩
    let jLast : Fin (m + 3) := ⟨m + 2, Nat.lt_succ_self _⟩
    have hj0 : j0 ≠ i := fun heq => by
      have hv := congrArg Fin.val heq; dsimp [j0] at hv; have := h.inner_low; omega
    have hjLast : jLast ≠ i := fun heq => by
      have hv := congrArg Fin.val heq; dsimp [jLast] at hv; have := h.inner_high; omega
    match Nat.decEq t.val 0 with
    | isTrue ht0 =>
      have htfin : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht0
      subst htfin
      have h1 := congrArg (fun s => s.vertex ⟨0, Nat.zero_lt_succ _⟩) (hσ jLast hjLast)
      have h2 := congrArg (fun s => s.vertex ⟨0, Nat.zero_lt_succ _⟩) (hτ jLast hjLast)
      dsimp [nerve, nerveMap, faceMono, jLast] at h1 h2 ⊢
      rw [h1, ← h2]
    | isFalse htnz =>
      have h1 := congrArg (fun s => s.vertex ⟨t.val - 1, by omega⟩) (hσ j0 hj0)
      have h2 := congrArg (fun s => s.vertex ⟨t.val - 1, by omega⟩) (hτ j0 hj0)
      dsimp [nerve, nerveMap, faceMono, j0] at h1 h2 ⊢
      have hfin : (⟨t.val - 1 + 1, by omega⟩ : Fin (m + 3)) = t := Fin.ext (by dsimp only; omega)
      rw [hfin] at h1 h2
      rw [h1, ← h2]
  · intro x e he hdom
    have heq := nerve_iso1_eq Q e he
    have hv0 : e.vertex ⟨0, by decide⟩ = φ.toFun (x.vertex ⟨0, by decide⟩) :=
      congrArg (fun s => s.vertex ⟨0, by decide⟩) hdom
    refine ⟨(nerve P).map (toZeroMono 1) x, nerve_degen_isIso1 P x,
      nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl), ?_⟩
    apply nerveSimplex_ext
    intro i
    match i with
    | ⟨0, _⟩ => exact hv0.symm
    | ⟨1, _⟩ => exact (heq.symm.trans hv0).symm

/-! ## Section 2: Constructive `Ex` and `Ex^∞` Analysis on 0-Simplices, 1-Simplices, and `π₀` -/

private def sd0Sub : NonemptySubset 0 where
  mem := fun _ => true
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

private theorem sd0Sub_unique (s : NonemptySubset 0) : s = sd0Sub := by
  apply (SdPoset 0).le_antisymm
  · intro _ _; rfl
  · intro i _
    rcases s.nonempty with ⟨j, hj⟩
    have hij : i = j := Fin.ext (by omega)
    rw [hij]
    exact hj

private def sd0Vertex : (Sd 0).obj 0 where
  vertex := fun _ => sd0Sub
  mono := fun _ _ h => h

private def exEval0 {X : SSet} (φ : (Ex X).obj 0) : X.obj 0 :=
  φ.toFun 0 sd0Vertex

private theorem exEval0_exUnit (X : SSet) (x : X.obj 0) :
    exEval0 ((exUnit X).toFun 0 x) = x := by
  dsimp [exEval0, exUnit]
  have hid :
      ({ toFun := fun i => (lastVertex (sd0Vertex.vertex i)).val,
         mono := fun h => (lastVertex _).property.2 _ (sd0Vertex.mono h _ (lastVertex _).property.1) } :
        MonoMap 0 0) = monoId 0 := by
    apply monoMap_ext
    intro i
    apply Fin.ext
    omega
  rw [hid, X.map_id]

private theorem exUnit_exEval0 (X : SSet) (φ : (Ex X).obj 0) :
    (exUnit X).toFun 0 (exEval0 φ) = φ := by
  apply ssetHom_ext
  intro k s
  have hs : s = (Sd 0).map (toZeroMono k) sd0Vertex := by
    apply nerveSimplex_ext
    intro i
    exact sd0Sub_unique (s.vertex i)
  have hm :
      ({ toFun := fun i => (lastVertex (s.vertex i)).val,
         mono := fun h => (lastVertex _).property.2 _ (s.mono h _ (lastVertex _).property.1) } :
        MonoMap k 0) = toZeroMono k := by
    apply monoMap_ext
    intro i
    apply Fin.ext
    omega
  dsimp [exUnit, exEval0]
  rw [hm, ← φ.naturality (toZeroMono k) sd0Vertex, ← hs]

private def exIterEval0 : (m : Nat) → {X : SSet} → (ExIter m X).obj 0 → X.obj 0
  | 0, _, x => x
  | m + 1, _, φ => exIterEval0 m (exEval0 φ)

private def exIterUnit : (m : Nat) → (X : SSet) → SSetHom X (ExIter m X)
  | 0, X => ssetId X
  | m + 1, X => ssetComp (exUnit (ExIter m X)) (exIterUnit m X)

private theorem exIterEval0_step (m : Nat) (X : SSet) (x : (ExIter m X).obj 0) :
    exIterEval0 (m + 1) ((exUnit (ExIter m X)).toFun 0 x) = exIterEval0 m x := by
  dsimp [exIterEval0]
  rw [exEval0_exUnit]

private theorem exIterEval0_unit (m : Nat) (X : SSet) (x : X.obj 0) :
    exIterEval0 m ((exIterUnit m X).toFun 0 x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [exIterUnit, ssetComp]
    rw [exIterEval0_step, ih]

private theorem exIterUnit_eval0 (m : Nat) (X : SSet) (x : (ExIter m X).obj 0) :
    (exIterUnit m X).toFun 0 (exIterEval0 m x) = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (exUnit (ExIter m X)).toFun 0 ((exIterUnit m X).toFun 0 (exIterEval0 m (exEval0 x))) = x
    rw [ih (exEval0 x)]
    exact exUnit_exEval0 (ExIter m X) x

private theorem exIterEval0_natural (m : Nat) {X Y : SSet} (f : SSetHom X Y)
    (x : (ExIter m X).obj 0) :
    exIterEval0 m ((ExIterMap m f).toFun 0 x) = f.toFun 0 (exIterEval0 m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact ih (exEval0 x)

private def exInfEval0 {X : SSet} : (ExInf X).obj 0 → X.obj 0 :=
  Quot.lift (fun p => exIterEval0 p.1 p.2) (by
    intro a b hab
    cases hab with
    | step k x => exact (exIterEval0_step k X x).symm)

private theorem exInf_step_iter (X : SSet) (n : Nat) :
    ∀ (m : Nat) (x : X.obj n),
      Quot.mk (ExInfRel X n) ⟨0, x⟩ = Quot.mk (ExInfRel X n) ⟨m, (exIterUnit m X).toFun n x⟩
  | 0, _ => rfl
  | m + 1, x =>
    (exInf_step_iter X n m x).trans (Quot.sound (ExInfRel.step m ((exIterUnit m X).toFun n x)))

private theorem exInfUnit_eval0 (X : SSet) (q : (ExInf X).obj 0) :
    (exInfUnit X).toFun 0 (exInfEval0 q) = q := by
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨m, x⟩
    exact (exInf_step_iter X 0 m (exIterEval0 m x)).trans
      (congrArg (fun z => Quot.mk (ExInfRel X 0) ⟨m, z⟩) (exIterUnit_eval0 m X x))

private theorem exInfEval0_natural {X Y : SSet} (f : SSetHom X Y) (q : (ExInf X).obj 0) :
    exInfEval0 ((ExInfMap f).toFun 0 q) = f.toFun 0 (exInfEval0 q) := by
  induction q using Quot.ind with
  | _ p => exact exIterEval0_natural p.1 f p.2

/-- The three nonempty subsets `{0}`, `{1}`, `{0, 1}` in `SdPoset 1`. -/
private def sub0 : NonemptySubset 1 where
  mem := fun i => decide (i.val = 0)
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

private def sub1 : NonemptySubset 1 where
  mem := fun i => decide (i.val = 1)
  nonempty := ⟨⟨1, by decide⟩, rfl⟩

private def sub01 : NonemptySubset 1 where
  mem := fun _ => true
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

private def sd1LeftEdge : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sub0 else sub01
  mono := by
    intro a b hab i hi
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hi
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact hi

private def sd1RightEdge : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sub1 else sub01
  mono := by
    intro a b hab i hi
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => exact hi
    | ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hab; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact hi

private theorem sdMap_face1_sd0 :
    (SdMap (faceMono (m := 0) (1 : Fin 2))).toFun 0 sd0Vertex =
      (Sd 1).map (faceMono (1 : Fin 2)) sd1LeftEdge := by
  apply nerveSimplex_ext
  intro i
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  apply (SdPoset 1).le_antisymm
  · intro j hj
    dsimp only [SdMap, nerveMap, sdPosetMap] at hj
    rcases (finAny _).property.mp hj with ⟨a, ha⟩
    have ha0 : a = 0 := Fin.ext (by omega)
    subst ha0
    dsimp [sd0Vertex, sd0Sub, faceMono] at ha
    have hja : (0 : Fin 2) = j := of_decide_eq_true ha
    subst hja; rfl
  · intro j hj
    have hj0 : j = 0 := Fin.ext (of_decide_eq_true hj)
    subst hj0
    dsimp only [SdMap, nerveMap, sdPosetMap]
    exact (finAny _).property.mpr ⟨0, rfl⟩

private theorem sdMap_face0_sd0 :
    (SdMap (faceMono (m := 0) (0 : Fin 2))).toFun 0 sd0Vertex =
      (Sd 1).map (faceMono (1 : Fin 2)) sd1RightEdge := by
  apply nerveSimplex_ext
  intro i
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  apply (SdPoset 1).le_antisymm
  · intro j hj
    dsimp only [SdMap, nerveMap, sdPosetMap] at hj
    rcases (finAny _).property.mp hj with ⟨a, ha⟩
    have ha0 : a = 0 := Fin.ext (by omega)
    subst ha0
    dsimp [sd0Vertex, sd0Sub, faceMono] at ha
    have hja : (1 : Fin 2) = j := of_decide_eq_true ha
    subst hja; rfl
  · intro j hj
    have hj1 : j = 1 := Fin.ext (of_decide_eq_true hj)
    subst hj1
    dsimp only [SdMap, nerveMap, sdPosetMap]
    exact (finAny _).property.mpr ⟨0, rfl⟩

private theorem sd1_mid_eq :
    (Sd 1).map (faceMono (0 : Fin 2)) sd1LeftEdge =
      (Sd 1).map (faceMono (0 : Fin 2)) sd1RightEdge := by
  apply nerveSimplex_ext
  intro i
  rfl

private theorem ex_edge_pi0 {X : SSet} {u v : (Ex X).obj 0} (h : EdgeRel (Ex X) u v) :
    Quot.mk (EdgeRel X) (exEval0 u) = Quot.mk (EdgeRel X) (exEval0 v) := by
  rcases h with ⟨φ, hu, hv⟩
  let e0 : X.obj 1 := φ.toFun 1 sd1LeftEdge
  let e1 : X.obj 1 := φ.toFun 1 sd1RightEdge
  have hd1_e0 : X.map (faceMono (1 : Fin 2)) e0 = exEval0 u := by
    rw [← φ.naturality, ← sdMap_face1_sd0]
    exact congrArg exEval0 hu
  have hd1_e1 : X.map (faceMono (1 : Fin 2)) e1 = exEval0 v := by
    rw [← φ.naturality, ← sdMap_face0_sd0]
    exact congrArg exEval0 hv
  have hd0_eq : X.map (faceMono (0 : Fin 2)) e0 = X.map (faceMono (0 : Fin 2)) e1 := by
    rw [← φ.naturality, ← φ.naturality, sd1_mid_eq]
  have hstep1 : Quot.mk (EdgeRel X) (exEval0 u) =
      Quot.mk (EdgeRel X) (X.map (faceMono (0 : Fin 2)) e0) :=
    Quot.sound ⟨e0, hd1_e0, rfl⟩
  have hstep2 : Quot.mk (EdgeRel X) (exEval0 v) =
      Quot.mk (EdgeRel X) (X.map (faceMono (0 : Fin 2)) e1) :=
    Quot.sound ⟨e1, hd1_e1, rfl⟩
  rw [hstep1, hstep2, hd0_eq]

private theorem exIter_edge_pi0 :
    ∀ (m : Nat) {X : SSet} {u v : (ExIter m X).obj 0},
      EdgeRel (ExIter m X) u v →
      Quot.mk (EdgeRel X) (exIterEval0 m u) = Quot.mk (EdgeRel X) (exIterEval0 m v)
  | 0, _, _, _, h => Quot.sound h
  | m + 1, X, u, v, h => by
    have h1 : Quot.mk (EdgeRel (ExIter m X)) (exEval0 u) =
        Quot.mk (EdgeRel (ExIter m X)) (exEval0 v) := ex_edge_pi0 h
    let liftM : Pi0 (ExIter m X) → Pi0 X :=
      Quot.lift (fun a => Quot.mk (EdgeRel X) (exIterEval0 m a)) (fun _ _ hab => exIter_edge_pi0 m hab)
    exact congrArg liftM h1

private theorem exInf_edge_pi0 {X : SSet} {u v : (ExInf X).obj 0} (h : EdgeRel (ExInf X) u v) :
    Quot.mk (EdgeRel X) (exInfEval0 u) = Quot.mk (EdgeRel X) (exInfEval0 v) := by
  rcases h with ⟨q, hu, hv⟩
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨m, e⟩
    have hu' : exInfEval0 u = exIterEval0 m ((ExIter m X).map (faceMono (1 : Fin 2)) e) := by
      rw [← hu]; rfl
    have hv' : exInfEval0 v = exIterEval0 m ((ExIter m X).map (faceMono (0 : Fin 2)) e) := by
      rw [← hv]; rfl
    rw [hu', hv']
    exact exIter_edge_pi0 m ⟨e, rfl, rfl⟩

private def pi0ExInfInv (X : SSet) : Pi0 (ExInf X) → Pi0 X :=
  Quot.lift (fun q => Quot.mk (EdgeRel X) (exInfEval0 q)) (fun _ _ h => exInf_edge_pi0 h)

private theorem pi0ExInfInv_unit (X : SSet) (c : Pi0 X) :
    pi0ExInfInv X (pi0Map (exInfUnit X) c) = c := by
  induction c using Quot.ind with
  | _ x => rfl

private theorem unit_pi0ExInfInv (X : SSet) (c : Pi0 (ExInf X)) :
    pi0Map (exInfUnit X) (pi0ExInfInv X c) = c := by
  induction c using Quot.ind with
  | _ q =>
    change Quot.mk (EdgeRel (ExInf X)) ((exInfUnit X).toFun 0 (exInfEval0 q)) =
      Quot.mk (EdgeRel (ExInf X)) q
    rw [exInfUnit_eval0]

private theorem exInfUnit_isPi0Bijection (X : SSet) : IsPi0Bijection (exInfUnit X) := by
  constructor
  · intro a b hab
    rw [← pi0ExInfInv_unit X a, ← pi0ExInfInv_unit X b, hab]
  · intro y
    exact ⟨pi0ExInfInv X y, unit_pi0ExInfInv X y⟩

/-- Glue a cospan `e0 : u → w ← v : e1` (`d0 e0 = d0 e1`) in `X` into a 1-simplex of `Ex(X)`. -/
private def exGlue {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono (0 : Fin 2)) e0 = X.map (faceMono (0 : Fin 2)) e1) :
    (Ex X).obj 1 where
  toFun := fun k s =>
    if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = false then
      X.map { toFun := fun i =>
                if (s.vertex i).mem ⟨1, by decide⟩ = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
              mono := fun hab => by
                split
                · rename_i ha
                  have hb := s.mono hab ⟨1, by decide⟩ ha
                  rw [if_pos hb]
                  exact Nat.le_refl 1
                · exact Nat.zero_le _ } e0
    else if (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = false then
      X.map { toFun := fun i =>
                if (s.vertex i).mem ⟨0, by decide⟩ = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
              mono := fun hab => by
                split
                · rename_i ha
                  have hb := s.mono hab ⟨0, by decide⟩ ha
                  rw [if_pos hb]
                  exact Nat.le_refl 1
                · exact Nat.zero_le _ } e1
    else
      X.map (toZeroMono k) (X.map (faceMono (0 : Fin 2)) e0)
  naturality := fun {m n} f s => by
    dsimp only [Sd, nerve]
    have hconst1 : ∀ (k : Nat),
        X.map { toFun := fun _ => (⟨1, by decide⟩ : Fin 2), mono := fun _ => Nat.le_refl 1 } e0 =
          X.map (toZeroMono k) (X.map (faceMono (0 : Fin 2)) e0) := fun k => by
      rw [← X.map_comp]; rfl
    have hconst1' : ∀ (k : Nat),
        X.map { toFun := fun _ => (⟨1, by decide⟩ : Fin 2), mono := fun _ => Nat.le_refl 1 } e1 =
          X.map (toZeroMono k) (X.map (faceMono (0 : Fin 2)) e0) := fun k => by
      rw [hmid, ← X.map_comp]; rfl
    rcases Bool.eq_false_or_eq_true ((s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨1, by decide⟩) with hs01 | hs01
    · have hsf1 : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩ = true :=
        s.mono (Nat.zero_le _) ⟨1, by decide⟩ hs01
      rcases Bool.eq_false_or_eq_true ((s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨0, by decide⟩) with hs00 | hs00
      · have hsf0 : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true :=
          s.mono (Nat.zero_le _) ⟨0, by decide⟩ hs00
        simp only [hs01, hsf1, hs00, hsf0, Bool.true_eq_false, ↓reduceIte]
        rw [← X.map_comp (toZeroMono n) f]
        rfl
      · rcases Bool.eq_false_or_eq_true ((s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩) with hsf0 | hsf0
        · simp only [hs01, hsf1, hs00, hsf0, Bool.true_eq_false, ↓reduceIte]
          rw [← X.map_comp _ f]
          have hm0 : ∀ i : Fin (m + 1), (s.vertex (f.toFun i)).mem ⟨0, by decide⟩ = true := fun i =>
            s.mono (f.mono (Nat.zero_le i.val)) ⟨0, by decide⟩ hsf0
          have hEq :
              monoComp
                { toFun := fun i => if (s.vertex i).mem ⟨0, by decide⟩ = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
                  mono := fun hab => by
                    split
                    · rename_i ha; rw [if_pos (s.mono hab ⟨0, by decide⟩ ha)]; exact Nat.le_refl 1
                    · exact Nat.zero_le _ }
                f =
              { toFun := fun _ => (⟨1, by decide⟩ : Fin 2), mono := fun _ => Nat.le_refl 1 } := by
            apply monoMap_ext; intro i; dsimp only [monoComp]; rw [if_pos (hm0 i)]
          rw [hEq, hconst1' m]
        · simp only [hs01, hsf1, hs00, hsf0, Bool.true_eq_false, ↓reduceIte]
          rw [← X.map_comp]
          rfl
    · rcases Bool.eq_false_or_eq_true ((s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨1, by decide⟩) with hsf1 | hsf1
      · have hs00 : (s.vertex ⟨0, Nat.zero_lt_succ n⟩).mem ⟨0, by decide⟩ = true := by
          rcases (s.vertex ⟨0, Nat.zero_lt_succ n⟩).nonempty with ⟨j, hj⟩
          match j with
          | ⟨0, _⟩ => exact hj
          | ⟨1, _⟩ => rw [hs01] at hj; exact Bool.noConfusion hj
        have hsf0 : (s.vertex (f.toFun ⟨0, Nat.zero_lt_succ m⟩)).mem ⟨0, by decide⟩ = true :=
          s.mono (Nat.zero_le _) ⟨0, by decide⟩ hs00
        simp only [hs01, hsf1, hsf0, Bool.true_eq_false, ↓reduceIte]
        rw [← X.map_comp _ f]
        have hm1 : ∀ i : Fin (m + 1), (s.vertex (f.toFun i)).mem ⟨1, by decide⟩ = true := fun i =>
          s.mono (f.mono (Nat.zero_le i.val)) ⟨1, by decide⟩ hsf1
        have hEq :
            monoComp
              { toFun := fun i => if (s.vertex i).mem ⟨1, by decide⟩ = true then ⟨1, by decide⟩ else ⟨0, by decide⟩
                mono := fun hab => by
                  split
                  · rename_i ha; rw [if_pos (s.mono hab ⟨1, by decide⟩ ha)]; exact Nat.le_refl 1
                  · exact Nat.zero_le _ }
              f =
            { toFun := fun _ => (⟨1, by decide⟩ : Fin 2), mono := fun _ => Nat.le_refl 1 } := by
          apply monoMap_ext; intro i; dsimp only [monoComp]; rw [if_pos (hm1 i)]
        rw [hEq, hconst1 m]
      · simp only [hs01, hsf1, ↓reduceIte]
        rw [← X.map_comp]
        rfl

private theorem exGlue_d1 {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono (0 : Fin 2)) e0 = X.map (faceMono (0 : Fin 2)) e1) :
    exEval0 ((Ex X).map (faceMono (1 : Fin 2)) (exGlue e0 e1 hmid)) =
      X.map (faceMono (1 : Fin 2)) e0 := by
  dsimp only [exEval0, Ex, ssetComp]
  rw [sdMap_face1_sd0]
  dsimp [exGlue, Sd, nerve, faceMono, sd1LeftEdge, sub0]
  congr 1
  apply monoMap_ext
  intro i
  match i with
  | ⟨0, _⟩ => rfl

private theorem exGlue_d0 {X : SSet} (e0 e1 : X.obj 1)
    (hmid : X.map (faceMono (0 : Fin 2)) e0 = X.map (faceMono (0 : Fin 2)) e1) :
    exEval0 ((Ex X).map (faceMono (0 : Fin 2)) (exGlue e0 e1 hmid)) =
      X.map (faceMono (1 : Fin 2)) e1 := by
  dsimp only [exEval0, Ex, ssetComp]
  rw [sdMap_face0_sd0]
  dsimp [exGlue, Sd, nerve, faceMono, sd1RightEdge, sub1]
  congr 1
  apply monoMap_ext
  intro i
  match i with
  | ⟨0, _⟩ => rfl

private def exRev {X : SSet} (e : X.obj 1) : (Ex X).obj 1 :=
  exGlue (X.map (toZeroMono 1) (X.map (faceMono (0 : Fin 2)) e)) e (by
    rw [← X.map_comp]
    have hid : monoComp (toZeroMono 1) (faceMono (0 : Fin 2)) = monoId 0 := by
      apply monoMap_ext; intro i; apply Fin.ext; omega
    rw [hid, X.map_id])

private theorem exRev_d1 {X : SSet} (e : X.obj 1) :
    exEval0 ((Ex X).map (faceMono (1 : Fin 2)) (exRev e)) =
      X.map (faceMono (0 : Fin 2)) e := by
  dsimp only [exRev]
  rw [exGlue_d1, ← X.map_comp]
  have hid : monoComp (toZeroMono 1) (faceMono (1 : Fin 2)) = monoId 0 := by
    apply monoMap_ext; intro i; apply Fin.ext; omega
  rw [hid, X.map_id]

private theorem exRev_d0 {X : SSet} (e : X.obj 1) :
    exEval0 ((Ex X).map (faceMono (0 : Fin 2)) (exRev e)) =
      X.map (faceMono (1 : Fin 2)) e := by
  dsimp only [exRev]
  rw [exGlue_d0]

private theorem exUnit_d1 (X : SSet) (e : X.obj 1) :
    exEval0 ((Ex X).map (faceMono (1 : Fin 2)) ((exUnit X).toFun 1 e)) =
      X.map (faceMono (1 : Fin 2)) e := by
  rw [← (exUnit X).naturality, exEval0_exUnit]

private theorem exUnit_d0 (X : SSet) (e : X.obj 1) :
    exEval0 ((Ex X).map (faceMono (0 : Fin 2)) ((exUnit X).toFun 1 e)) =
      X.map (faceMono (0 : Fin 2)) e := by
  rw [← (exUnit X).naturality, exEval0_exUnit]

private def exComp {X : SSet} (e1 e2 : X.obj 1)
    (h : X.map (faceMono (0 : Fin 2)) e1 = X.map (faceMono (1 : Fin 2)) e2) :
    (Ex (Ex X)).obj 1 :=
  exGlue ((exUnit X).toFun 1 e1) (exRev e2) (by
    rw [← exUnit_exEval0 X ((Ex X).map (faceMono (0 : Fin 2)) ((exUnit X).toFun 1 e1)),
        ← exUnit_exEval0 X ((Ex X).map (faceMono (0 : Fin 2)) (exRev e2)),
        exUnit_d0, exRev_d0, h])

private theorem exComp_d1 {X : SSet} (e1 e2 : X.obj 1)
    (h : X.map (faceMono (0 : Fin 2)) e1 = X.map (faceMono (1 : Fin 2)) e2) :
    exEval0 (exEval0 ((Ex (Ex X)).map (faceMono (1 : Fin 2)) (exComp e1 e2 h))) =
      X.map (faceMono (1 : Fin 2)) e1 := by
  dsimp only [exComp]
  rw [exGlue_d1, exUnit_d1]

private theorem exComp_d0 {X : SSet} (e1 e2 : X.obj 1)
    (h : X.map (faceMono (0 : Fin 2)) e1 = X.map (faceMono (1 : Fin 2)) e2) :
    exEval0 (exEval0 ((Ex (Ex X)).map (faceMono (0 : Fin 2)) (exComp e1 e2 h))) =
      X.map (faceMono (0 : Fin 2)) e2 := by
  dsimp only [exComp]
  rw [exGlue_d0, exRev_d1]

/-! ## Section 3: Constant Tower Positive Contrast -/

private def constTowerIso (X : SSet) : SSetIso X (towerLim (constTower X)) where
  toHom :=
    { toFun := fun _ x => { val := fun _ => x, compat := fun _ => rfl }
      naturality := fun _ _ => rfl }
  invHom := towerLimProj (constTower X) 0
  left_inv := fun _ _ => rfl
  right_inv := fun _ y => by
    apply limSimplex_ext
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (y.compat n).symm

private theorem constTower_isPi0Bijection (P : Poset) :
    IsInjectivelyFibrantTower (constTower (nerve P)) ∧
    IsPi0Bijection (exInfLimMap (constTower (nerve P))) := by
  constructor
  · refine ⟨fun _ => nerve_isQuasiCategory P, fun _ => ?_⟩
    have hid : (constTower (nerve P)).proj 0 = nerveMap { toFun := fun x => x, mono := fun h => h } :=
      rfl
    exact nerveMap_isJoyalFibration { toFun := fun x => x, mono := fun h => h }
  · let X := nerve P
    let invHom : SSetHom (towerLim (exInfTower (constTower X))) (ExInf (towerLim (constTower X))) :=
      ssetComp (ExInfMap (constTowerIso X).toHom) (towerLimProj (exInfTower (constTower X)) 0)
    have hcomp1 : ∀ (q : (ExInf (towerLim (constTower X))).obj 0),
        invHom.toFun 0 ((exInfLimMap (constTower X)).toFun 0 q) = q := by
      intro q
      have hev : exInfEval0 (invHom.toFun 0 ((exInfLimMap (constTower X)).toFun 0 q)) =
          exInfEval0 q := by
        dsimp only [invHom, ssetComp]
        rw [exInfEval0_natural (constTowerIso X).toHom]
        change (constTowerIso X).toHom.toFun 0
          (exInfEval0 (X := (constTower X).obj 0)
            ((ExInfMap (towerLimProj (constTower X) 0)).toFun 0 q)) = exInfEval0 q
        rw [exInfEval0_natural (towerLimProj (constTower X) 0)]
        exact (constTowerIso X).right_inv 0 (exInfEval0 q)
      rw [← exInfUnit_eval0 _ (invHom.toFun 0 ((exInfLimMap (constTower X)).toFun 0 q)), hev,
          exInfUnit_eval0]
    have hcomp2 : ∀ (y : (towerLim (exInfTower (constTower X))).obj 0),
        (exInfLimMap (constTower X)).toFun 0 (invHom.toFun 0 y) = y := by
      intro y
      apply limSimplex_ext
      intro n
      have hyn : y.val n = y.val 0 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          have hstep := y.compat n
          have hid : ∀ (k : Nat) (q : (ExInf X).obj k),
              (ExInfMap (ssetId X)).toFun k q = q := by
            intro k q
            induction q using Quot.ind with
            | _ p =>
              rcases p with ⟨m, z⟩
              change Quot.mk (ExInfRel X k) ⟨m, (ExIterMap m (ssetId X)).toFun k z⟩ =
                Quot.mk (ExInfRel X k) ⟨m, z⟩
              have hiterId : ∀ (m' r : Nat) (z' : (ExIter m' X).obj r),
                  (ExIterMap m' (ssetId X)).toFun r z' = z' := by
                intro m'
                induction m' with
                | zero => intro _ _; rfl
                | succ m' ihM =>
                  intro r φ
                  apply ssetHom_ext
                  intro a s
                  exact ihM a (φ.toFun a s)
              rw [hiterId m k z]
          dsimp [exInfTower, constTower] at hstep
          rw [hid 0 (y.val (n + 1))] at hstep
          exact hstep.trans ih
      rw [hyn]
      rw [← exInfUnit_eval0 X (((exInfLimMap (constTower X)).toFun 0 (invHom.toFun 0 y)).val n),
          ← exInfUnit_eval0 X (y.val 0)]
      congr 1
      change exInfEval0 (X := (constTower X).obj n)
          ((ExInfMap (towerLimProj (constTower X) n)).toFun 0 (invHom.toFun 0 y)) =
        exInfEval0 (y.val 0)
      rw [exInfEval0_natural (towerLimProj (constTower X) n)]
      dsimp only [invHom, ssetComp]
      rw [exInfEval0_natural (constTowerIso X).toHom]
      rfl
    constructor
    · intro a b hab
      have hinv : ∀ c : Pi0 (ExInf (towerLim (constTower X))),
          pi0Map invHom (pi0Map (exInfLimMap (constTower X)) c) = c := by
        intro c
        induction c using Quot.ind with
        | _ q =>
          change Quot.mk _ (invHom.toFun 0 ((exInfLimMap (constTower X)).toFun 0 q)) = Quot.mk _ q
          rw [hcomp1 q]
      rw [← hinv a, ← hinv b, hab]
    · intro y
      refine ⟨pi0Map invHom y, ?_⟩
      induction y using Quot.ind with
      | _ z =>
        change Quot.mk _ ((exInfLimMap (constTower X)).toFun 0 (invHom.toFun 0 z)) = Quot.mk _ z
        rw [hcomp2 z]

/-! ## Section 4: Thomason-Cisinski Finite Zigzag Poset Tower -/

/-- The finite zigzag poset `P_k` on `2k + 1` elements:
`0 → 1 ← 2 → 3 ← ⋯ → 2k - 1 ← 2k`. -/
private def ZigzagPoset (k : Nat) : Poset where
  carrier := Fin (2 * k + 1)
  le := fun x y => x = y ∨ (x.val % 2 = 0 ∧ (y.val = x.val + 1 ∨ x.val = y.val + 1))
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hxy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy, _⟩
      · exact Or.inr ⟨hx, hxy⟩
      · omega
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with rfl | ⟨hx, hxy⟩
    · rfl
    · rcases hyx with rfl | ⟨hy, _⟩
      · rfl
      · omega

private def ProdPoset (n : Nat) : Poset where
  carrier := ∀ k : Fin n, Fin (2 * k.val + 1)
  le := fun u v => ∀ k : Fin n, (ZigzagPoset k.val).le (u k) (v k)
  le_refl := fun _ k => (ZigzagPoset k.val).le_refl _
  le_trans := fun h1 h2 k => (ZigzagPoset k.val).le_trans (h1 k) (h2 k)
  le_antisymm := fun h1 h2 => funext fun k => (ZigzagPoset k.val).le_antisymm (h1 k) (h2 k)

private def prodCard : Nat → Nat
  | 0 => 1
  | n + 1 => prodCard n * (2 * n + 1)

private def encodeProd : (n : Nat) → (∀ k : Fin n, Fin (2 * k.val + 1)) → Fin (prodCard n)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, u =>
    let rest := encodeProd n (fun k => u ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
    let last := u ⟨n, Nat.lt_succ_self n⟩
    ⟨rest.val * (2 * n + 1) + last.val, by
      dsimp [prodCard]
      have h1 : (rest.val + 1) * (2 * n + 1) ≤ prodCard n * (2 * n + 1) :=
        Nat.mul_le_mul_right (2 * n + 1) rest.isLt
      have h2 : rest.val * (2 * n + 1) + last.val < (rest.val + 1) * (2 * n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left last.isLt _
      exact Nat.lt_of_lt_of_le h2 h1⟩

private def decodeProd : (n : Nat) → Fin (prodCard n) → (∀ k : Fin n, Fin (2 * k.val + 1))
  | 0, _ => fun k => Fin.elim0 k
  | n + 1, idx =>
    let q : Fin (prodCard n) :=
      ⟨idx.val / (2 * n + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
    let r : Fin (2 * n + 1) := ⟨idx.val % (2 * n + 1), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
    let prev := decodeProd n q
    fun k =>
      if hk : k.val < n then
        prev ⟨k.val, hk⟩
      else
        have heq : k.val = n := by omega
        ⟨r.val, by rw [heq]; exact r.isLt⟩

private theorem decode_encodeProd :
    ∀ (n : Nat) (u : ∀ k : Fin n, Fin (2 * k.val + 1)),
      decodeProd n (encodeProd n u) = u
  | 0, _ => funext fun k => Fin.elim0 k
  | n + 1, u => by
    funext k
    dsimp [decodeProd, encodeProd]
    have hpos : 0 < 2 * n + 1 := Nat.zero_lt_succ _
    have hdiv : ((encodeProd n (fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * (2 * n + 1) +
        (u ⟨n, Nat.lt_succ_self n⟩).val) / (2 * n + 1) =
        (encodeProd n (fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (u ⟨n, Nat.lt_succ_self n⟩).isLt,
          Nat.add_zero]
    have hmod : ((encodeProd n (fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * (2 * n + 1) +
        (u ⟨n, Nat.lt_succ_self n⟩).val) % (2 * n + 1) =
        (u ⟨n, Nat.lt_succ_self n⟩).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (u ⟨n, Nat.lt_succ_self n⟩).isLt]
    split
    · rename_i hk
      have hq : (⟨((encodeProd n (fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val * (2 * n + 1) +
          (u ⟨n, Nat.lt_succ_self n⟩).val) / (2 * n + 1),
          Nat.div_lt_of_lt_mul (by
            have hlt := (encodeProd (n + 1) u).isLt
            dsimp [prodCard, encodeProd] at hlt
            rw [Nat.mul_comm (prodCard n) (2 * n + 1)] at hlt
            exact hlt)⟩ : Fin (prodCard n)) =
          encodeProd n (fun j => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := Fin.ext hdiv
      rw [hq, decode_encodeProd n]
    · rename_i hge
      have hklt := k.isLt
      have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      subst hkn
      apply Fin.ext
      exact hmod

private theorem encode_decodeProd :
    ∀ (n : Nat) (idx : Fin (prodCard n)),
      encodeProd n (decodeProd n idx) = idx
  | 0, idx => Fin.ext (by dsimp [encodeProd]; have := idx.isLt; dsimp [prodCard] at this; omega)
  | n + 1, idx => by
    apply Fin.ext
    dsimp [encodeProd, decodeProd]
    have hfn : (fun k : Fin n =>
        if hk : k.val < n then decodeProd n ⟨idx.val / (2 * n + 1),
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩ ⟨k.val, hk⟩
        else ⟨idx.val % (2 * n + 1), by omega⟩) =
        decodeProd n ⟨idx.val / (2 * n + 1),
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩ := by
      funext k
      rw [dif_pos k.isLt]
    rw [hfn, encode_decodeProd n, dif_neg (Nat.lt_irrefl n)]
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val (2 * n + 1)

private def ProdFinPoset (n : Nat) : FinPoset where
  toPoset := ProdPoset n
  card := prodCard n
  toFin := encodeProd n
  fromFin := decodeProd n
  left_inv := decode_encodeProd n
  right_inv := encode_decodeProd n

private def prodProj (n : Nat) : PosetHom (ProdPoset (n + 1)) (ProdPoset n) where
  toFun := fun u k => u ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  mono := fun h k => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩

/-- The Thomason-Cisinski injectively fibrant inverse tower of nerves of finite zigzag posets. -/
private def thomasonTower : InvTower where
  obj := fun n => nerve (ProdPoset n)
  proj := fun n => nerveMap (prodProj n)

private theorem thomasonTower_fibrant : IsInjectivelyFibrantTower thomasonTower :=
  ⟨fun n => nerve_isQuasiCategory (ProdPoset n),
   fun n => nerveMap_isJoyalFibration (prodProj n)⟩

private theorem thomasonTower_finite_posets :
    ∀ n : Nat, ∃ P : FinPoset, Nonempty (SSetIso (thomasonTower.obj n) (nerve P.toPoset)) :=
  fun n => ⟨ProdFinPoset n, ⟨ssetIsoRefl (nerve (ProdPoset n))⟩⟩

/-! ## Section 5: `π₀(lim Ex^∞(thomasonTower))` Is a Singleton -/

/-- Push a simplex `s` up by `d` stages via iterated `exUnit`. -/
private def exUnitIter {X : SSet} {r : Nat} :
    (m d : Nat) → (ExIter m X).obj r → (ExIter (m + d) X).obj r
  | _, 0, x => x
  | m, d + 1, x => (exUnit (ExIter (m + d) X)).toFun r (exUnitIter m d x)

private theorem exUnitIter_map {X : SSet} {r1 r2 : Nat} (α : MonoMap r1 r2) :
    ∀ (m d : Nat) (x : (ExIter m X).obj r2),
      (ExIter (m + d) X).map α (exUnitIter m d x) = exUnitIter m d ((ExIter m X).map α x)
  | _, 0, _ => rfl
  | m, d + 1, x => by
    dsimp [exUnitIter]
    change (Ex (ExIter (m + d) X)).map α ((exUnit (ExIter (m + d) X)).toFun r2 (exUnitIter m d x)) =
      (exUnit (ExIter (m + d) X)).toFun r1 (exUnitIter m d ((ExIter m X).map α x))
    rw [← (exUnit (ExIter (m + d) X)).naturality α (exUnitIter m d x),
        exUnitIter_map α m d x]

private theorem exUnitIter_eval0 {X : SSet} :
    ∀ (m d : Nat) (x : (ExIter m X).obj 0),
      exIterEval0 (m + d) (exUnitIter m d x) = exIterEval0 m x
  | _, 0, _ => rfl
  | m, d + 1, x => by
    change exIterEval0 ((m + d) + 1) ((exUnit (ExIter (m + d) X)).toFun 0 (exUnitIter m d x)) = exIterEval0 m x
    rw [exIterEval0_step, exUnitIter_eval0 m d x]

private theorem exUnitIter_add {X : SSet} {r : Nat} (m d1 : Nat) :
    ∀ (d2 : Nat) (x : (ExIter m X).obj r),
      exUnitIter (m + d1) d2 (exUnitIter m d1 x) =
        cast (by rw [Nat.add_assoc]) (exUnitIter m (d1 + d2) x)
  | 0, _ => rfl
  | d2 + 1, x => by
    dsimp [exUnitIter]
    rw [exUnitIter_add m d1 d2 x]
    have hcast : ∀ {a b : Nat} (heq : a = b) (y : (ExIter a X).obj r),
        (exUnit (ExIter b X)).toFun r (cast (by rw [heq]) y) =
          cast (by rw [heq]) ((exUnit (ExIter a X)).toFun r y) := by
      intro a b heq y; subst heq; rfl
    exact hcast (Nat.add_assoc m d1 d2).symm (exUnitIter m (d1 + d2) x)

private theorem exInf_eq_exUnitIter (X : SSet) (r : Nat) (m : Nat) :
    ∀ (d : Nat) (x : (ExIter m X).obj r),
      Quot.mk (ExInfRel X r) ⟨m, x⟩ = Quot.mk (ExInfRel X r) ⟨m + d, exUnitIter m d x⟩
  | 0, _ => rfl
  | d + 1, x =>
    (exInf_eq_exUnitIter X r m d x).trans (Quot.sound (ExInfRel.step (m + d) (exUnitIter m d x)))

/-- 1-simplex `a → b` in `nerve (ZigzagPoset k)` given `a ≤ b`. -/
private def zigzagEdge {k : Nat} (a b : Fin (2 * k + 1)) (hab : (ZigzagPoset k).le a b) :
    (nerve (ZigzagPoset k)).obj 1 where
  vertex := fun i => if i.val = 0 then a else b
  mono := by
    intro x y hxy
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (ZigzagPoset k).le_refl _
    | ⟨0, _⟩, ⟨1, _⟩ => exact hab
    | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hxy; omega
    | ⟨1, _⟩, ⟨1, _⟩ => exact (ZigzagPoset k).le_refl _

private def zigzagVert0 (k : Nat) (a : Fin (2 * k + 1)) : (nerve (ZigzagPoset k)).obj 0 where
  vertex := fun _ => a
  mono := fun _ => (ZigzagPoset k).le_refl _

/-- Explicit 1-simplex in `Ex^{2 d}(N(P_k))` from `0` to `a` whenever `a.val ≤ d`. -/
private def zigzagPathAux (k : Nat) :
    (d : Nat) → (a : Fin (2 * k + 1)) → a.val ≤ d →
    { e : (ExIter (2 * d) (nerve (ZigzagPoset k))).obj 1 //
      exIterEval0 (2 * d) ((ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (1 : Fin 2)) e) =
        zigzagVert0 k ⟨0, Nat.zero_lt_succ _⟩ ∧
      exIterEval0 (2 * d) ((ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (0 : Fin 2)) e) =
        zigzagVert0 k a }
  | 0, a, ha =>
    have ha0 : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; omega)
    ⟨zigzagEdge ⟨0, Nat.zero_lt_succ _⟩ a (Or.inl ha0.symm),
     ⟨nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl),
      nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl)⟩⟩
  | d + 1, a, ha =>
    if hle : a.val ≤ d then
      let prev := zigzagPathAux k d a hle
      let e' : (ExIter (2 * (d + 1)) (nerve (ZigzagPoset k))).obj 1 :=
        exUnitIter (2 * d) 2 prev.val
      ⟨e', by
        constructor
        · change exIterEval0 (2 * d + 2) ((ExIter (2 * d + 2) _).map (faceMono (1 : Fin 2)) (exUnitIter (2 * d) 2 prev.val)) = _
          rw [exUnitIter_map, exUnitIter_eval0]
          exact prev.property.1
        · change exIterEval0 (2 * d + 2) ((ExIter (2 * d + 2) _).map (faceMono (0 : Fin 2)) (exUnitIter (2 * d) 2 prev.val)) = _
          rw [exUnitIter_map, exUnitIter_eval0]
          exact prev.property.2⟩
    else
      have ha_eq : a.val = d + 1 := by omega
      let a' : Fin (2 * k + 1) := ⟨d, by omega⟩
      let prev := zigzagPathAux k d a' (Nat.le_refl d)
      if hpar : d % 2 = 0 then
        have hstep : (ZigzagPoset k).le a' a := Or.inr ⟨hpar, Or.inl ha_eq⟩
        let edge0 := zigzagEdge a' a hstep
        let edgeM : (ExIter (2 * d) (nerve (ZigzagPoset k))).obj 1 :=
          (exIterUnit (2 * d) (nerve (ZigzagPoset k))).toFun 1 edge0
        have hjoin :
            (ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (0 : Fin 2)) prev.val =
            (ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (1 : Fin 2)) edgeM := by
          rw [← exIterUnit_eval0 (2 * d) _ ((ExIter (2 * d) _).map (faceMono (0 : Fin 2)) prev.val),
              ← exIterUnit_eval0 (2 * d) _ ((ExIter (2 * d) _).map (faceMono (1 : Fin 2)) edgeM),
              prev.property.2]
          congr 1
          dsimp [edgeM]
          rw [← (exIterUnit (2 * d) (nerve (ZigzagPoset k))).naturality, exIterEval0_unit]
          exact nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl)
        let res : (ExIter (2 * (d + 1)) (nerve (ZigzagPoset k))).obj 1 :=
          exComp prev.val edgeM hjoin
        ⟨res, by
          constructor
          · change exIterEval0 (2 * d) (exEval0 (exEval0 ((Ex (Ex (ExIter (2 * d) _))).map (faceMono (1 : Fin 2)) res))) = _
            rw [exComp_d1]
            exact prev.property.1
          · change exIterEval0 (2 * d) (exEval0 (exEval0 ((Ex (Ex (ExIter (2 * d) _))).map (faceMono (0 : Fin 2)) res))) = _
            rw [exComp_d0]
            dsimp [edgeM]
            rw [← (exIterUnit (2 * d) (nerve (ZigzagPoset k))).naturality, exIterEval0_unit]
            exact nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl)⟩
      else
        have ha_even : a.val % 2 = 0 := by omega
        have hstep : (ZigzagPoset k).le a a' := Or.inr ⟨ha_even, Or.inr ha_eq⟩
        let edge0 := zigzagEdge a a' hstep
        let edgeM : (ExIter (2 * d) (nerve (ZigzagPoset k))).obj 1 :=
          (exIterUnit (2 * d) (nerve (ZigzagPoset k))).toFun 1 edge0
        have hmid :
            (ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (0 : Fin 2)) prev.val =
            (ExIter (2 * d) (nerve (ZigzagPoset k))).map (faceMono (0 : Fin 2)) edgeM := by
          rw [← exIterUnit_eval0 (2 * d) _ ((ExIter (2 * d) _).map (faceMono (0 : Fin 2)) prev.val),
              ← exIterUnit_eval0 (2 * d) _ ((ExIter (2 * d) _).map (faceMono (0 : Fin 2)) edgeM),
              prev.property.2]
          congr 1
          dsimp [edgeM]
          rw [← (exIterUnit (2 * d) (nerve (ZigzagPoset k))).naturality, exIterEval0_unit]
          exact nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl)
        let glued : (ExIter (2 * d + 1) (nerve (ZigzagPoset k))).obj 1 :=
          exGlue prev.val edgeM hmid
        let res : (ExIter (2 * (d + 1)) (nerve (ZigzagPoset k))).obj 1 :=
          (exUnit (ExIter (2 * d + 1) (nerve (ZigzagPoset k)))).toFun 1 glued
        ⟨res, by
          constructor
          · change exIterEval0 (2 * d + 2) ((Ex (ExIter (2 * d + 1) _)).map (faceMono (1 : Fin 2)) res) = _
            dsimp [res]
            rw [← (exUnit (ExIter (2 * d + 1) _)).naturality, exIterEval0_step]
            change exIterEval0 (2 * d) (exEval0 ((Ex (ExIter (2 * d) _)).map (faceMono (1 : Fin 2)) glued)) = _
            rw [exGlue_d1]
            exact prev.property.1
          · change exIterEval0 (2 * d + 2) ((Ex (ExIter (2 * d + 1) _)).map (faceMono (0 : Fin 2)) res) = _
            dsimp [res]
            rw [← (exUnit (ExIter (2 * d + 1) _)).naturality, exIterEval0_step]
            change exIterEval0 (2 * d) (exEval0 ((Ex (ExIter (2 * d) _)).map (faceMono (0 : Fin 2)) glued)) = _
            rw [exGlue_d0]
            dsimp [edgeM]
            rw [← (exIterUnit (2 * d) (nerve (ZigzagPoset k))).naturality, exIterEval0_unit]
            exact nerveSimplex_ext (fun i => by match i with | ⟨0, _⟩ => rfl)⟩

private def exIterCast {X : SSet} {r a b : Nat} (h : a = b)
    (z : (ExIter a X).obj r) : (ExIter b X).obj r :=
  h ▸ z

private theorem exIterCast_eval0_face {X : SSet} {a b : Nat} (h : a = b)
    (j : Fin 2) (z : (ExIter a X).obj 1) :
    exIterEval0 b ((ExIter b X).map (faceMono j) (exIterCast h z)) =
      exIterEval0 a ((ExIter a X).map (faceMono j) z) := by
  subst h; rfl

private theorem exUnitIter_exIterCast {X : SSet} {r a b : Nat} (h : a = b) (d : Nat)
    (z : (ExIter a X).obj r) :
    exUnitIter b d (exIterCast h z) = exIterCast (congrArg (· + d) h) (exUnitIter a d z) := by
  subst h; rfl

private theorem exIterCast_trans {X : SSet} {r a b c : Nat} (h1 : a = b) (h2 : b = c)
    (z : (ExIter a X).obj r) :
    exIterCast h2 (exIterCast h1 z) = exIterCast (h1.trans h2) z := by
  subst h1; subst h2; rfl

private theorem exIterCast_exUnitIter_eq {X : SSet} {r m d1 d2 c : Nat}
    (hd : d1 = d2) (h1 : m + d1 = c) (h2 : m + d2 = c) (z : (ExIter m X).obj r) :
    exIterCast h1 (exUnitIter m d1 z) = exIterCast h2 (exUnitIter m d2 z) := by
  subst hd; rfl

/-- Canonical 1-simplex in `Ex^{4 k}(N(P_k))` from `0` to `a`. -/
private def zigzagPath (k : Nat) (a : Fin (2 * k + 1)) :
    (ExIter (4 * k) (nerve (ZigzagPoset k))).obj 1 :=
  exIterCast (show 2 * (2 * k) = 4 * k by omega)
    (zigzagPathAux k (2 * k) a (Nat.le_of_lt_succ a.isLt)).val

private theorem zigzagPath_d1 (k : Nat) (a : Fin (2 * k + 1)) :
    exIterEval0 (4 * k) ((ExIter (4 * k) (nerve (ZigzagPoset k))).map (faceMono (1 : Fin 2)) (zigzagPath k a)) =
      zigzagVert0 k ⟨0, Nat.zero_lt_succ _⟩ := by
  dsimp only [zigzagPath]
  rw [exIterCast_eval0_face]
  exact (zigzagPathAux k (2 * k) a (Nat.le_of_lt_succ a.isLt)).property.1

private theorem zigzagPath_d0 (k : Nat) (a : Fin (2 * k + 1)) :
    exIterEval0 (4 * k) ((ExIter (4 * k) (nerve (ZigzagPoset k))).map (faceMono (0 : Fin 2)) (zigzagPath k a)) =
      zigzagVert0 k a := by
  dsimp only [zigzagPath]
  rw [exIterCast_eval0_face]
  exact (zigzagPathAux k (2 * k) a (Nat.le_of_lt_succ a.isLt)).property.2

/-- Bundled coordinatewise assembly of `Ex^M` across `ProdPoset n` together with functoriality. -/
private structure ExIterProdAssm (M : Nat) where
  assemble : (n r : Nat) →
    (∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r) →
    (ExIter M (nerve (ProdPoset n))).obj r
  map_eq : ∀ (n r1 r2 : Nat) (α : MonoMap r1 r2)
    (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r2),
    (ExIter M (nerve (ProdPoset n))).map α (assemble n r2 φ) =
      assemble n r1 (fun k => (ExIter M (nerve (ZigzagPoset k.val))).map α (φ k))

private def exIterProdAssm : (M : Nat) → ExIterProdAssm M
  | 0 =>
    { assemble := fun _ _ φ =>
        { vertex := fun i k => (φ k).vertex i
          mono := fun hab k => (φ k).mono hab }
      map_eq := fun _ _ _ _ _ => rfl }
  | M + 1 =>
    let prev := exIterProdAssm M
    { assemble := fun n r φ =>
        { toFun := fun j s => prev.assemble n j (fun k => (φ k).toFun j s)
          naturality := fun α s => by
            have hfn : (fun k => (φ k).toFun _ ((Sd r).map α s)) =
                (fun k => (ExIter M (nerve (ZigzagPoset k.val))).map α ((φ k).toFun _ s)) :=
              funext fun k => (φ k).naturality α s
            rw [hfn, ← prev.map_eq] }
      map_eq := fun n r1 r2 α φ => by
        apply ssetHom_ext
        intro j s
        rfl }

private def exIterProdAssemble (M n r : Nat)
    (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r) :
    (ExIter M (nerve (ProdPoset n))).obj r :=
  (exIterProdAssm M).assemble n r φ

private theorem exIterProdAssemble_map (M n r1 r2 : Nat) (α : MonoMap r1 r2)
    (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r2) :
    (ExIter M (nerve (ProdPoset n))).map α (exIterProdAssemble M n r2 φ) =
      exIterProdAssemble M n r1 (fun k => (ExIter M (nerve (ZigzagPoset k.val))).map α (φ k)) :=
  (exIterProdAssm M).map_eq n r1 r2 α φ

private theorem exIterProdAssemble_exUnit :
    ∀ (M n r : Nat) (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r),
      (exUnit (ExIter M (nerve (ProdPoset n)))).toFun r (exIterProdAssemble M n r φ) =
        exIterProdAssemble (M + 1) n r
          (fun k => (exUnit (ExIter M (nerve (ZigzagPoset k.val)))).toFun r (φ k)) := by
  intro M n r φ
  apply ssetHom_ext
  intro j s
  dsimp [exUnit, exIterProdAssemble, exIterProdAssm]
  exact exIterProdAssemble_map M n j r _ φ

private theorem exIterProdAssemble_exUnitIter (M : Nat) :
    ∀ (d n r : Nat) (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj r),
      exUnitIter M d (exIterProdAssemble M n r φ) =
        exIterProdAssemble (M + d) n r (fun k => exUnitIter M d (φ k))
  | 0, _, _, _ => rfl
  | d + 1, n, r, φ => by
    dsimp [exUnitIter]
    rw [exIterProdAssemble_exUnitIter M d n r φ, exIterProdAssemble_exUnit]
    rfl

private theorem exIterProdAssemble_proj :
    ∀ (M n r : Nat) (φ : ∀ k : Fin (n + 1), (ExIter M (nerve (ZigzagPoset k.val))).obj r),
      (ExIterMap M (nerveMap (prodProj n))).toFun r (exIterProdAssemble M (n + 1) r φ) =
        exIterProdAssemble M n r (fun k => φ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
  | 0, _, _, _ => rfl
  | M + 1, n, r, φ => by
    apply ssetHom_ext
    intro j s
    dsimp [ExIterMap, ExMap, ssetComp, exIterProdAssemble, exIterProdAssm]
    exact exIterProdAssemble_proj M n j (fun k => (φ k).toFun j s)

private theorem exIterProdAssemble_eval0 :
    ∀ (M n : Nat) (φ : ∀ k : Fin n, (ExIter M (nerve (ZigzagPoset k.val))).obj 0),
      exIterEval0 M (exIterProdAssemble M n 0 φ) =
        { vertex := fun i k => (exIterEval0 M (φ k)).vertex i
          mono := fun hab k => (exIterEval0 M (φ k)).mono hab }
  | 0, _, _ => rfl
  | M + 1, n, φ => by
    dsimp [exIterEval0, exEval0, exIterProdAssemble, exIterProdAssm]
    exact exIterProdAssemble_eval0 M n (fun k => exEval0 (φ k))

private def baseZeroVert (n : Nat) : (thomasonTower.obj n).obj 0 where
  vertex := fun _ _ => ⟨0, Nat.zero_lt_succ _⟩
  mono := fun _ k => (ZigzagPoset k.val).le_refl _

private def baseZeroLim : (towerLim (exInfTower thomasonTower)).obj 0 where
  val := fun n => (exInfUnit (thomasonTower.obj n)).toFun 0 (baseZeroVert n)
  compat := fun _ => rfl

private theorem thomason_lim_exInf_connected :
    ∃ c₀ : Pi0 (towerLim (exInfTower thomasonTower)),
      ∀ c : Pi0 (towerLim (exInfTower thomasonTower)), c = c₀ := by
  refine ⟨Quot.mk (EdgeRel _) baseZeroLim, ?_⟩
  intro c
  induction c using Quot.ind with
  | _ x =>
    let u : ∀ k : Nat, Fin (2 * k + 1) := fun k =>
      (exInfEval0 (x.val (k + 1))).vertex ⟨0, by decide⟩ ⟨k, Nat.lt_succ_self k⟩
    have hu_compat : ∀ (n : Nat) (k : Fin n),
        (exInfEval0 (x.val n)).vertex ⟨0, by decide⟩ k = u k.val := by
      intro n
      induction n with
      | zero => intro k; exact Fin.elim0 k
      | succ n ih =>
        intro k
        match Nat.decLt k.val n with
        | isTrue hk =>
          have hstep := x.compat n
          have hev := congrArg exInfEval0 hstep
          dsimp [exInfTower] at hev
          rw [exInfEval0_natural] at hev
          have hcoord := congrFun (congrArg (fun s => s.vertex ⟨0, by decide⟩) hev) ⟨k.val, hk⟩
          dsimp [thomasonTower, nerveMap, prodProj] at hcoord
          exact hcoord.trans (ih ⟨k.val, hk⟩)
        | isFalse hge =>
          have hklt := k.isLt
          have hkn : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
          subst hkn
          rfl
    let edgeAt : ∀ n : Nat, (ExIter (4 * n) (nerve (ProdPoset n))).obj 1 := fun n =>
      exIterProdAssemble (4 * n) n 1 (fun k =>
        exIterCast (Nat.add_sub_cancel' (Nat.mul_le_mul_left 4 (Nat.le_of_lt k.isLt)))
          (exUnitIter (4 * k.val) (4 * n - 4 * k.val) (zigzagPath k.val (u k.val))))
    let γ : (towerLim (exInfTower thomasonTower)).obj 1 :=
      { val := fun n => Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n, edgeAt n⟩
        compat := fun n => by
          dsimp [exInfTower]
          change Quot.mk (ExInfRel (thomasonTower.obj n) 1)
              ⟨4 * (n + 1), (ExIterMap (4 * (n + 1)) (thomasonTower.proj n)).toFun 1 (edgeAt (n + 1))⟩ =
            Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n, edgeAt n⟩
          have hstep : Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n, edgeAt n⟩ =
              Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n + 4, exUnitIter (4 * n) 4 (edgeAt n)⟩ :=
            exInf_eq_exUnitIter (thomasonTower.obj n) 1 (4 * n) 4 (edgeAt n)
          rw [hstep]
          refine congrArg (fun z => Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * (n + 1), z⟩) ?_
          dsimp only [edgeAt, thomasonTower]
          rw [exIterProdAssemble_proj, exIterProdAssemble_exUnitIter]
          apply congrArg (exIterProdAssemble (4 * (n + 1)) n 1)
          funext k
          have hsub : (4 * n - 4 * k.val) + 4 = 4 * (n + 1) - 4 * k.val := by
            have := k.isLt; omega
          rw [exUnitIter_exIterCast]
          have hadd : exUnitIter (4 * k.val + (4 * n - 4 * k.val)) 4
              (exUnitIter (4 * k.val) (4 * n - 4 * k.val) (zigzagPath k.val (u k.val))) =
              exIterCast (Nat.add_assoc _ _ _).symm
                (exUnitIter (4 * k.val) ((4 * n - 4 * k.val) + 4) (zigzagPath k.val (u k.val))) := by
            have h := exUnitIter_add (4 * k.val) (4 * n - 4 * k.val) 4 (zigzagPath k.val (u k.val))
            rw [h]
            have hcastEq : ∀ {a b : Nat} (heq : a = b) (z : (ExIter a (nerve (ZigzagPoset k.val))).obj 1),
                cast (by rw [heq]) z = exIterCast heq z := by
              intro a b heq z; subst heq; rfl
            exact hcastEq (Nat.add_assoc _ _ _).symm _
          rw [hadd, exIterCast_trans]
          exact exIterCast_exUnitIter_eq hsub.symm _ _ _ }
    have hd1 : (towerLim (exInfTower thomasonTower)).map (faceMono (1 : Fin 2)) γ = baseZeroLim := by
      apply limSimplex_ext
      intro n
      dsimp [towerLim, exInfTower, baseZeroLim, γ]
      rw [← exInfUnit_eval0 _ ((ExInf (thomasonTower.obj n)).map (faceMono (1 : Fin 2))
            (Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n, edgeAt n⟩))]
      congr 1
      change exIterEval0 (4 * n) ((ExIter (4 * n) (nerve (ProdPoset n))).map (faceMono (1 : Fin 2)) (edgeAt n)) =
        baseZeroVert n
      dsimp only [edgeAt]
      rw [exIterProdAssemble_map, exIterProdAssemble_eval0]
      apply nerveSimplex_ext
      intro i
      funext k
      dsimp only
      rw [exIterCast_eval0_face, exUnitIter_map, exUnitIter_eval0, zigzagPath_d1]
      rfl
    have hd0 : (towerLim (exInfTower thomasonTower)).map (faceMono (0 : Fin 2)) γ = x := by
      apply limSimplex_ext
      intro n
      dsimp [towerLim, exInfTower, γ]
      rw [← exInfUnit_eval0 _ ((ExInf (thomasonTower.obj n)).map (faceMono (0 : Fin 2))
            (Quot.mk (ExInfRel (thomasonTower.obj n) 1) ⟨4 * n, edgeAt n⟩)),
          ← exInfUnit_eval0 _ (x.val n)]
      congr 1
      change exIterEval0 (4 * n) ((ExIter (4 * n) (nerve (ProdPoset n))).map (faceMono (0 : Fin 2)) (edgeAt n)) =
        exInfEval0 (x.val n)
      dsimp only [edgeAt]
      rw [exIterProdAssemble_map, exIterProdAssemble_eval0]
      apply nerveSimplex_ext
      intro i
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi0
      funext k
      dsimp only
      rw [exIterCast_eval0_face, exUnitIter_map, exUnitIter_eval0, zigzagPath_d0]
      exact (hu_compat n k).symm
    exact (Quot.sound ⟨γ, hd1, hd0⟩).symm

/-! ## Section 6: Distinct Components in `π₀(Ex^∞(lim thomasonTower))` -/

private def limCoord (u : (towerLim thomasonTower).obj 0) (k : Nat) : Nat :=
  ((u.val (k + 1)).vertex ⟨0, by decide⟩ ⟨k, Nat.lt_succ_self k⟩).val

private def natDist (a b : Nat) : Nat := (a - b) + (b - a)

private theorem natDist_refl (a : Nat) : natDist a a = 0 := by
  dsimp [natDist]; omega

private theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by
  dsimp [natDist]; omega

private theorem natDist_tri (a b c : Nat) : natDist a c ≤ natDist a b + natDist b c := by
  dsimp [natDist]; omega

private def BoundedDiff (u v : (towerLim thomasonTower).obj 0) : Prop :=
  ∃ B : Nat, ∀ k : Nat, natDist (limCoord u k) (limCoord v k) ≤ B

private theorem boundedDiff_refl (u : (towerLim thomasonTower).obj 0) : BoundedDiff u u :=
  ⟨0, fun k => by rw [natDist_refl]; exact Nat.le_refl 0⟩

private theorem boundedDiff_symm {u v : (towerLim thomasonTower).obj 0}
    (h : BoundedDiff u v) : BoundedDiff v u := by
  rcases h with ⟨B, hB⟩
  exact ⟨B, fun k => by rw [natDist_symm]; exact hB k⟩

private theorem boundedDiff_trans {u v w : (towerLim thomasonTower).obj 0}
    (h1 : BoundedDiff u v) (h2 : BoundedDiff v w) : BoundedDiff u w := by
  rcases h1 with ⟨B1, hB1⟩
  rcases h2 with ⟨B2, hB2⟩
  refine ⟨B1 + B2, fun k => ?_⟩
  exact Nat.le_trans (natDist_tri _ _ _) (Nat.add_le_add (hB1 k) (hB2 k))

private theorem boundedDiff_of_edge {u v : (towerLim thomasonTower).obj 0}
    (h : EdgeRel (towerLim thomasonTower) u v) : BoundedDiff u v := by
  rcases h with ⟨e, hu, hv⟩
  refine ⟨1, fun k => ?_⟩
  have hle := (e.val (k + 1)).mono (a := ⟨0, by decide⟩) (b := ⟨1, by decide⟩) (by decide) ⟨k, Nat.lt_succ_self k⟩
  have h0 : (e.val (k + 1)).vertex ⟨0, by decide⟩ ⟨k, Nat.lt_succ_self k⟩ =
      (u.val (k + 1)).vertex ⟨0, by decide⟩ ⟨k, Nat.lt_succ_self k⟩ :=
    congrFun (congrArg (fun s => s.vertex ⟨0, by decide⟩) (congrArg (fun x => x.val (k + 1)) hu))
      ⟨k, Nat.lt_succ_self k⟩
  have h1 : (e.val (k + 1)).vertex ⟨1, by decide⟩ ⟨k, Nat.lt_succ_self k⟩ =
      (v.val (k + 1)).vertex ⟨0, by decide⟩ ⟨k, Nat.lt_succ_self k⟩ :=
    congrFun (congrArg (fun s => s.vertex ⟨0, by decide⟩) (congrArg (fun x => x.val (k + 1)) hv))
      ⟨k, Nat.lt_succ_self k⟩
  rw [h0, h1] at hle
  dsimp [ZigzagPoset, limCoord, natDist] at hle ⊢
  rcases hle with heq | ⟨_, hstep | hstep⟩
  · have hv := congrArg Fin.val heq; omega
  · omega
  · omega

private theorem boundedDiff_of_pi0_eq {u v : (towerLim thomasonTower).obj 0}
    (h : Quot.mk (EdgeRel (towerLim thomasonTower)) u =
         Quot.mk (EdgeRel (towerLim thomasonTower)) v) :
    BoundedDiff u v := by
  let inv : Pi0 (towerLim thomasonTower) → Prop :=
    Quot.lift (fun w => BoundedDiff u w) (fun a b hab =>
      propext ⟨fun hua => boundedDiff_trans hua (boundedDiff_of_edge hab),
               fun hub => boundedDiff_trans hub (boundedDiff_symm (boundedDiff_of_edge hab))⟩)
  have hiu : inv (Quot.mk _ u) := boundedDiff_refl u
  rw [h] at hiu
  exact hiu

private def vZero : (towerLim thomasonTower).obj 0 where
  val := fun n => baseZeroVert n
  compat := fun _ => rfl

private def vEnd : (towerLim thomasonTower).obj 0 where
  val := fun _ =>
    { vertex := fun _ k => ⟨2 * k.val, Nat.lt_succ_self _⟩
      mono := fun _ k => (ZigzagPoset k.val).le_refl _ }
  compat := fun _ => rfl

private theorem thomason_counterexample :
    ∃ F : InvTower,
      IsInjectivelyFibrantTower F ∧
      (∀ n : Nat, ∃ P : FinPoset, Nonempty (SSetIso (F.obj n) (nerve P.toPoset))) ∧
      (∃ c₀ : Pi0 (towerLim (exInfTower F)), ∀ c : Pi0 (towerLim (exInfTower F)), c = c₀) ∧
      (∃ u v : Pi0 (ExInf (towerLim F)),
        u ≠ v ∧ pi0Map (exInfLimMap F) u = pi0Map (exInfLimMap F) v) ∧
      ¬ IsPi0Bijection (exInfLimMap F) := by
  refine ⟨thomasonTower, thomasonTower_fibrant, thomasonTower_finite_posets,
    thomason_lim_exInf_connected, ?_, ?_⟩
  · let u : Pi0 (ExInf (towerLim thomasonTower)) :=
      pi0Map (exInfUnit (towerLim thomasonTower)) (Quot.mk (EdgeRel _) vZero)
    let v : Pi0 (ExInf (towerLim thomasonTower)) :=
      pi0Map (exInfUnit (towerLim thomasonTower)) (Quot.mk (EdgeRel _) vEnd)
    have hne : u ≠ v := by
      intro heq
      have hpi0 : Quot.mk (EdgeRel (towerLim thomasonTower)) vZero =
          Quot.mk (EdgeRel (towerLim thomasonTower)) vEnd :=
        congrArg (pi0ExInfInv (towerLim thomasonTower)) heq
      rcases boundedDiff_of_pi0_eq hpi0 with ⟨B, hB⟩
      have hbad := hB (B + 1)
      dsimp [limCoord, vZero, vEnd, baseZeroVert, natDist] at hbad
      omega
    have hsame : pi0Map (exInfLimMap thomasonTower) u = pi0Map (exInfLimMap thomasonTower) v := by
      rcases thomason_lim_exInf_connected with ⟨c0, hc0⟩
      rw [hc0 (pi0Map (exInfLimMap thomasonTower) u), hc0 (pi0Map (exInfLimMap thomasonTower) v)]
    exact ⟨u, v, hne, hsame⟩
  · intro ⟨hinj, _⟩
    let u : Pi0 (ExInf (towerLim thomasonTower)) :=
      pi0Map (exInfUnit (towerLim thomasonTower)) (Quot.mk (EdgeRel _) vZero)
    let v : Pi0 (ExInf (towerLim thomasonTower)) :=
      pi0Map (exInfUnit (towerLim thomasonTower)) (Quot.mk (EdgeRel _) vEnd)
    have hsame : pi0Map (exInfLimMap thomasonTower) u = pi0Map (exInfLimMap thomasonTower) v := by
      rcases thomason_lim_exInf_connected with ⟨c0, hc0⟩
      rw [hc0 (pi0Map (exInfLimMap thomasonTower) u), hc0 (pi0Map (exInfLimMap thomasonTower) v)]
    have heq : u = v := hinj u v hsame
    have hpi0 : Quot.mk (EdgeRel (towerLim thomasonTower)) vZero =
        Quot.mk (EdgeRel (towerLim thomasonTower)) vEnd :=
      congrArg (pi0ExInfInv (towerLim thomasonTower)) heq
    rcases boundedDiff_of_pi0_eq hpi0 with ⟨B, hB⟩
    have hbad := hB (B + 1)
    dsimp [limCoord, vZero, vEnd, baseZeroVert, natDist] at hbad
    omega

private theorem main_proof : type_of% @OMA.S_mo_326029.main :=
  ⟨thomason_counterexample, exInfUnit_isPi0Bijection, constTower_isPi0Bijection⟩

end OMA.P_mo_326029

theorem OMA.solution : type_of% @OMA.S_mo_326029.main :=
  OMA.P_mo_326029.main_proof
