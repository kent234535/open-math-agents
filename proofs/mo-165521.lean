import OMAStatements.S_mo_165521

open OMA.S_mo_165521

/-!
# Proof of mo-165521

We prove all three parts of `OMA.S_mo_165521.main`:
1. Affirmative vanishing theorem by descending induction from Grothendieck vanishing using
   extension to `X`, Serre global generation by line bundles, and exactness of cohomology.
2. Dimension-shifting isomorphism `H^q(U, F) ≅ H^{q+1}(U, K)` for `q ≥ 1`.
3. Sharpness of Grothendieck vanishing via a completely constructive model of
   finite-dimensional `F₂[x]/(x²)`-modules and `Ext^q_{F₂[x]/(x²)}(F₂, -)`.
-/

/-! ## Section 1: General Abelian Group and Cohomology Lemmas -/

private theorem ab_eq_of_add_neg_eq_zero (A : AbGroup) {x y : A.carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 : A.add (A.add x (A.neg y)) y = A.add A.zero y := congrArg (fun z => A.add z y) h
  rw [A.add_assoc, A.add_comm (A.neg y) y, A.add_neg_cancel, A.add_zero, A.zero_add] at h1
  exact h1

private theorem ab_hom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg_cancel, f.map_zero]
  have h2 : B.add (B.neg (f.toFun x)) (B.add (f.toFun x) (f.toFun (A.neg x))) =
      B.add (B.neg (f.toFun x)) B.zero :=
    congrArg (fun z => B.add (B.neg (f.toFun x)) z) h1
  rw [← B.add_assoc, B.add_comm (B.neg (f.toFun x)) (f.toFun x), B.add_neg_cancel,
    B.zero_add, B.add_zero] at h2
  exact h2

private theorem exact_trivial_middle (S : UnboundedProjectiveComplementSystem)
    {K E F : S.ShU} (hse : S.ShortExactU K E F) (q : Nat)
    (hK : IsTrivial (S.H q K)) (hF : IsTrivial (S.H q F)) :
    IsTrivial (S.H q E) := by
  rcases S.les hse with ⟨i, p, _, hip, _, _⟩
  intro e
  have hp : (p q).toFun e = (S.H q F).zero := hF ((p q).toFun e)
  rcases (hip q e).mp hp with ⟨k, hk⟩
  rw [← hk, hK k, (i q).map_zero]

private theorem directSum_line_trivial (S : UnboundedProjectiveComplementSystem)
    (q : Nat) (hL : ∀ L : S.LineX, IsTrivial (S.H q (S.res (S.ofLineX L)))) :
    ∀ Ls : List S.LineX, IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX))))
  | [] => by
    show IsTrivial (S.H q (S.res S.zeroX))
    rw [S.res_zero]
    exact S.H_zero q
  | L :: Ls => by
    show IsTrivial (S.H q (S.res (S.oplusX (S.ofLineX L) (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))))
    rw [S.res_oplus]
    exact exact_trivial_middle S (S.biproduct_exactU _ _) q (hL L) (directSum_line_trivial S q hL Ls)

private theorem exists_line_resolution_U (S : UnboundedProjectiveComplementSystem) (F : S.ShU) :
    ∃ (Ls : List S.LineX) (K : S.ShU),
      S.ShortExactU K (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX))) F := by
  rcases S.extend F with ⟨Ftilde, hFtilde⟩
  rcases S.serre_gen Ftilde with ⟨Ls, Ktilde, hse⟩
  refine ⟨Ls, S.res Ktilde, ?_⟩
  have hseU := S.res_exact Ktilde (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)) Ftilde hse
  rw [hFtilde] at hseU
  exact hseU

private theorem vanishing_step (S : UnboundedProjectiveComplementSystem) (q : Nat)
    (hL : ∀ L : S.LineX, IsTrivial (S.H q (S.res (S.ofLineX L))))
    (hnext : ∀ G : S.ShU, IsTrivial (S.H (q + 1) G)) :
    ∀ F : S.ShU, IsTrivial (S.H q F) := by
  intro F
  rcases exists_line_resolution_U S F with ⟨Ls, K, hse⟩
  rcases S.les hse with ⟨_, p, δ, _, hpδ, _⟩
  have hE : IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
    directSum_line_trivial S q hL Ls
  intro x
  have hδ : (δ q).toFun x = (S.H (q + 1) K).zero := hnext K ((δ q).toFun x)
  rcases (hpδ q x).mp hδ with ⟨e, he⟩
  rw [← he, hE e, (p q).map_zero]

private theorem part1_aux (S : UnboundedProjectiveComplementSystem)
    (d : Nat) (hd : ∀ q : Nat, d < q → ∀ F : S.ShU, IsTrivial (S.H q F))
    (q0 : Nat) (hL : LineBundleVanishingFrom S q0) :
    ∀ k : Nat, ∀ q : Nat, q0 ≤ q → d + 1 ≤ q + k → ∀ F : S.ShU, IsTrivial (S.H q F)
  | 0, q, _, hq, F => by
    rw [Nat.add_zero] at hq
    exact hd q hq F
  | k + 1, q, hq0, hq, F => by
    have hq1 : q0 ≤ q + 1 := Nat.le_succ_of_le hq0
    have hqk : d + 1 ≤ (q + 1) + k := by
      rw [Nat.succ_add, ← Nat.add_succ]
      exact hq
    have hnext : ∀ G : S.ShU, IsTrivial (S.H (q + 1) G) :=
      part1_aux S d hd q0 hL k (q + 1) hq1 hqk
    exact vanishing_step S q (hL q hq0) hnext F

private theorem part1 (S : UnboundedProjectiveComplementSystem)
    (hfin : HasFiniteCohomologicalDim S)
    (q0 : Nat) (hL : LineBundleVanishingFrom S q0)
    (q : Nat) (hq : q0 ≤ q) (F : S.ShU) : IsTrivial (S.H q F) := by
  rcases hfin with ⟨d, hd⟩
  exact part1_aux S d hd q0 hL (d + 1) q hq (Nat.le_add_left (d + 1) q) F

private theorem part2 (S : UnboundedProjectiveComplementSystem)
    (hL : LineBundleVanishingFrom S 1)
    (q : Nat) (hq : 1 ≤ q) (F : S.ShU) :
    ∃ (K : S.ShU) (φ : AbHom (S.H q F) (S.H (q + 1) K)), IsIso φ := by
  rcases exists_line_resolution_U S F with ⟨Ls, K, hse⟩
  rcases S.les hse with ⟨i, p, δ, _, hpδ, hδi⟩
  have hEq : IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
    directSum_line_trivial S q (hL q hq) Ls
  have hEq1 : IsTrivial (S.H (q + 1) (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
    directSum_line_trivial S (q + 1) (hL (q + 1) (Nat.le_succ_of_le hq)) Ls
  refine ⟨K, δ q, ?_, ?_⟩
  · intro x y hxy
    have hsub : (δ q).toFun ((S.H q F).add x ((S.H q F).neg y)) = (S.H (q + 1) K).zero := by
      rw [(δ q).map_add, ab_hom_map_neg, hxy, (S.H (q + 1) K).add_neg_cancel]
    rcases (hpδ q ((S.H q F).add x ((S.H q F).neg y))).mp hsub with ⟨e, he⟩
    have h0 : (S.H q F).add x ((S.H q F).neg y) = (S.H q F).zero := by
      rw [← he, hEq e, (p q).map_zero]
    exact ab_eq_of_add_neg_eq_zero (S.H q F) h0
  · intro k
    have hi : (i (q + 1)).toFun k = (S.H (q + 1) _).zero := hEq1 ((i (q + 1)).toFun k)
    exact (hδi q k).mp hi

/-! ## Section 2: Constructive F₂-Vector Spaces and Dual-Number Modules -/

private abbrev Vec (n : Nat) : Type := Fin n → Bool

private def vzero {n : Nat} : Vec n := fun _ => false

private def vadd {n : Nat} (u v : Vec n) : Vec n := fun i => xor (u i) (v i)

private theorem vadd_assoc {n : Nat} (a b c : Vec n) :
    vadd (vadd a b) c = vadd a (vadd b c) := by
  funext i
  simp only [vadd]
  cases a i <;> cases b i <;> cases c i <;> rfl

private theorem vzero_add {n : Nat} (a : Vec n) : vadd vzero a = a := by
  funext i
  simp only [vadd, vzero]
  cases a i <;> rfl

private theorem vadd_zero {n : Nat} (a : Vec n) : vadd a vzero = a := by
  funext i
  simp only [vadd, vzero]
  cases a i <;> rfl

private theorem vadd_comm {n : Nat} (a b : Vec n) : vadd a b = vadd b a := by
  funext i
  simp only [vadd]
  cases a i <;> cases b i <;> rfl

private theorem vadd_self {n : Nat} (a : Vec n) : vadd a a = vzero := by
  funext i
  simp only [vadd, vzero]
  cases a i <;> rfl

private theorem vadd_eq_zero_iff {n : Nat} (a b : Vec n) : vadd a b = vzero ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi : xor (a i) (b i) = false := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi <;> rfl
  · intro h
    rw [h]
    exact vadd_self b

private def vcons {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def vtail {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

private theorem vcons_eta {n : Nat} (v : Vec (n + 1)) :
    vcons (v ⟨0, Nat.zero_lt_succ n⟩) (vtail v) = v := by
  funext i
  rcases i with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ m => rfl

private def vecEq : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => true
  | n + 1, u, v =>
    (u ⟨0, Nat.zero_lt_succ n⟩ == v ⟨0, Nat.zero_lt_succ n⟩) && vecEq (vtail u) (vtail v)

private theorem vecEq_eq_true : ∀ {n : Nat} (u v : Vec n), vecEq u v = true ↔ u = v
  | 0, u, v => by
    constructor
    · intro _
      funext i
      exact Fin.elim0 i
    · intro _
      rfl
  | n + 1, u, v => by
    constructor
    · intro h
      have h' : (u ⟨0, Nat.zero_lt_succ n⟩ == v ⟨0, Nat.zero_lt_succ n⟩) = true ∧
          vecEq (vtail u) (vtail v) = true := Bool.and_eq_true_iff.mp h
      have h0 : u ⟨0, Nat.zero_lt_succ n⟩ = v ⟨0, Nat.zero_lt_succ n⟩ := beq_iff_eq.mp h'.1
      have ht : vtail u = vtail v := (vecEq_eq_true (vtail u) (vtail v)).mp h'.2
      rw [← vcons_eta u, ← vcons_eta v, h0, ht]
    · intro h
      subst h
      have h0 : (u ⟨0, Nat.zero_lt_succ n⟩ == u ⟨0, Nat.zero_lt_succ n⟩) = true := beq_self_eq_true _
      have ht : vecEq (vtail u) (vtail u) = true := (vecEq_eq_true (vtail u) (vtail u)).mpr rfl
      exact Bool.and_eq_true_iff.mpr ⟨h0, ht⟩

private def allVecs : (n : Nat) → List (Vec n)
  | 0 => [vzero]
  | n + 1 => (allVecs n).map (vcons false) ++ (allVecs n).map (vcons true)

private theorem mem_allVecs : ∀ (n : Nat) (v : Vec n), v ∈ allVecs n
  | 0, v => by
    have hv : v = vzero := by
      funext i
      exact Fin.elim0 i
    rw [hv]
    exact List.Mem.head []
  | n + 1, v => by
    have ih : vtail v ∈ allVecs n := mem_allVecs n (vtail v)
    rw [← vcons_eta v]
    cases v ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      exact List.mem_append_left _ (List.mem_map_of_mem ih)
    | true =>
      exact List.mem_append_right _ (List.mem_map_of_mem ih)

private def findInList {α : Type} (P : α → Bool) :
    (l : List α) → (∃ a, a ∈ l ∧ P a = true) → { a : α // P a = true }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; exact List.not_mem_nil hm)
  | a :: l, h =>
    if ha : P a = true then ⟨a, ha⟩
    else
      findInList P l (by
        rcases h with ⟨x, hm, hx⟩
        cases hm with
        | head => exact False.elim (ha hx)
        | tail _ hmem => exact ⟨x, hmem, hx⟩)

private def findVec {n : Nat} (P : Vec n → Bool) (h : ∃ v : Vec n, P v = true) :
    { v : Vec n // P v = true } :=
  findInList P (allVecs n) (by rcases h with ⟨v, hv⟩; exact ⟨v, mem_allVecs n v, hv⟩)

private def vLeft {m n : Nat} (v : Vec (m + n)) : Vec m :=
  fun i => v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

private def vRight {m n : Nat} (v : Vec (m + n)) : Vec n :=
  fun i => v ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩

private def vAppend {m n : Nat} (u : Vec m) (v : Vec n) : Vec (m + n) :=
  fun i =>
    if h : i.1 < m then u ⟨i.1, h⟩
    else v ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.2⟩

private theorem vLeft_vAppend {m n : Nat} (u : Vec m) (v : Vec n) :
    vLeft (vAppend u v) = u := by
  funext i
  simp [vLeft, vAppend, i.2]

private theorem vRight_vAppend {m n : Nat} (u : Vec m) (v : Vec n) :
    vRight (vAppend u v) = v := by
  funext i
  have hnot : ¬ (m + i.1 < m) := Nat.not_lt.mpr (Nat.le_add_right m i.1)
  simp [vRight, vAppend, hnot]

private theorem vAppend_vLeft_vRight {m n : Nat} (w : Vec (m + n)) :
    vAppend (vLeft w) (vRight w) = w := by
  funext i
  simp only [vAppend]
  split
  · rfl
  · rename_i h
    have hsub : m + (i.1 - m) = i.1 := Nat.add_sub_of_le (Nat.le_of_not_lt h)
    simp only [vRight, hsub]

private theorem vAppend_vzero {m n : Nat} :
    vAppend (vzero : Vec m) (vzero : Vec n) = vzero := by
  funext i
  simp only [vAppend, vzero]
  split <;> rfl

private theorem vAppend_vadd {m n : Nat} (u1 u2 : Vec m) (v1 v2 : Vec n) :
    vAppend (vadd u1 u2) (vadd v1 v2) = vadd (vAppend u1 v1) (vAppend u2 v2) := by
  funext i
  simp only [vAppend, vadd]
  split <;> rfl

private theorem vLeft_vadd {m n : Nat} (w1 w2 : Vec (m + n)) :
    vLeft (vadd w1 w2) = vadd (vLeft w1) (vLeft w2) := by
  funext i
  rfl

private theorem vRight_vadd {m n : Nat} (w1 w2 : Vec (m + n)) :
    vRight (vadd w1 w2) = vadd (vRight w1) (vRight w2) := by
  funext i
  rfl

/-- A finite-dimensional module over the dual numbers `F₂[x]/(x²)`. -/
private structure F2DualMod where
  dim : Nat
  act : Vec dim → Vec dim
  act_zero : act vzero = vzero
  act_add : ∀ u v, act (vadd u v) = vadd (act u) (act v)
  act_sq : ∀ v, act (act v) = vzero

private def zeroMod : F2DualMod where
  dim := 0
  act := fun _ => vzero
  act_zero := rfl
  act_add := fun _ _ => by funext i; exact Fin.elim0 i
  act_sq := fun _ => rfl

private def ringAct (v : Vec 2) : Vec 2 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => v ⟨0, Nat.zero_lt_succ 1⟩

private def ringMod : F2DualMod where
  dim := 2
  act := ringAct
  act_zero := by
    funext i
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  act_add := fun u v => by
    funext i
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  act_sq := fun v => by
    funext i
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl

private def f2Mod : F2DualMod where
  dim := 1
  act := fun _ => vzero
  act_zero := rfl
  act_add := fun _ _ => by funext i; rfl
  act_sq := fun _ => rfl

private def oplusMod (M N : F2DualMod) : F2DualMod where
  dim := M.dim + N.dim
  act := fun w => vAppend (M.act (vLeft w)) (N.act (vRight w))
  act_zero := by
    have hL : vLeft (vzero : Vec (M.dim + N.dim)) = vzero := rfl
    have hR : vRight (vzero : Vec (M.dim + N.dim)) = vzero := rfl
    rw [hL, hR, M.act_zero, N.act_zero, vAppend_vzero]
  act_add := fun u v => by
    rw [vLeft_vadd, vRight_vadd, M.act_add, N.act_add, vAppend_vadd]
  act_sq := fun w => by
    rw [vLeft_vAppend, vRight_vAppend, M.act_sq, N.act_sq, vAppend_vzero]

private structure ModHom (M N : F2DualMod) where
  toFun : Vec M.dim → Vec N.dim
  map_zero : toFun vzero = vzero
  map_add : ∀ u v, toFun (vadd u v) = vadd (toFun u) (toFun v)
  map_act : ∀ v, toFun (M.act v) = N.act (toFun v)

private def ModShortExact (K E F : F2DualMod) : Prop :=
  ∃ (i : ModHom K E) (p : ModHom E F),
    (∀ x y, i.toFun x = i.toFun y → x = y) ∧
    (∀ f, ∃ e, p.toFun e = f) ∧
    (∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e)

private theorem biproduct_mod_exact (M N : F2DualMod) :
    ModShortExact M (oplusMod M N) N := by
  let i : ModHom M (oplusMod M N) := {
    toFun := fun u => vAppend u vzero
    map_zero := vAppend_vzero
    map_add := fun u v => by
      change vAppend (m := M.dim) (n := N.dim) (vadd u v) vzero =
        vadd (vAppend (m := M.dim) (n := N.dim) u vzero) (vAppend (m := M.dim) (n := N.dim) v vzero)
      rw [← vAppend_vadd, vadd_zero]
    map_act := fun u => by
      change vAppend (M.act u) vzero = vAppend (M.act (vLeft (vAppend u vzero))) (N.act (vRight (vAppend u vzero)))
      rw [vLeft_vAppend, vRight_vAppend, N.act_zero]
  }
  let p : ModHom (oplusMod M N) N := {
    toFun := vRight
    map_zero := rfl
    map_add := vRight_vadd
    map_act := fun w => by
      change vRight (vAppend (M.act (vLeft w)) (N.act (vRight w))) = N.act (vRight w)
      rw [vRight_vAppend]
  }
  refine ⟨i, p, ?_, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg vLeft hxy
    simpa [i, vLeft_vAppend] using h
  · intro f
    exact ⟨vAppend vzero f, vRight_vAppend vzero f⟩
  · intro e
    constructor
    · intro he
      refine ⟨vLeft e, ?_⟩
      change vAppend (vLeft e) vzero = e
      rw [← he]
      exact vAppend_vLeft_vRight e
    · rintro ⟨k, rfl⟩
      exact vRight_vAppend k vzero

/-! ### Free resolution `0 → M → R^n → M → 0` for any `F2DualMod` -/

private def freeMod (n : Nat) : F2DualMod :=
  directSum zeroMod oplusMod ((List.replicate n ()).map (fun _ => ringMod))

private def toPair : (n : Nat) → Vec (freeMod n).dim → Vec n × Vec n
  | 0, _ => (vzero, vzero)
  | n + 1, w =>
    let u0 := (vLeft (m := 2) (n := (freeMod n).dim) w) ⟨0, Nat.zero_lt_succ 1⟩
    let v0 := (vLeft (m := 2) (n := (freeMod n).dim) w) ⟨1, Nat.lt_succ_self 1⟩
    let rest := toPair n (vRight (m := 2) (n := (freeMod n).dim) w)
    (vcons u0 rest.1, vcons v0 rest.2)

private def vec2 (a b : Bool) : Vec 2 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b

private def ofPair : (n : Nat) → Vec n × Vec n → Vec (freeMod n).dim
  | 0, _ => vzero
  | n + 1, (u, v) =>
    vAppend (m := 2) (n := (freeMod n).dim)
      (vec2 (u ⟨0, Nat.zero_lt_succ n⟩) (v ⟨0, Nat.zero_lt_succ n⟩))
      (ofPair n (vtail u, vtail v))

private theorem toPair_ofPair : ∀ (n : Nat) (p : Vec n × Vec n), toPair n (ofPair n p) = p
  | 0, (u, v) => by
    have hu : vzero = u := by funext i; exact Fin.elim0 i
    have hv : vzero = v := by funext i; exact Fin.elim0 i
    exact Prod.ext hu hv
  | n + 1, (u, v) => by
    simp only [toPair, ofPair, vLeft_vAppend, vRight_vAppend, toPair_ofPair n]
    refine Prod.ext ?_ ?_
    · exact vcons_eta u
    · exact vcons_eta v

private theorem ofPair_toPair : ∀ (n : Nat) (w : Vec (freeMod n).dim),
    ofPair n (toPair n w) = w
  | 0, w => by
    funext i
    exact Fin.elim0 i
  | n + 1, w => by
    have h2 : vec2 (vLeft (m := 2) (n := (freeMod n).dim) w ⟨0, Nat.zero_lt_succ 1⟩)
        (vLeft (m := 2) (n := (freeMod n).dim) w ⟨1, Nat.lt_succ_self 1⟩) =
        vLeft (m := 2) (n := (freeMod n).dim) w := by
      funext i
      rcases i with ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    change vAppend (m := 2) (n := (freeMod n).dim)
      (vec2 (vLeft (m := 2) (n := (freeMod n).dim) w ⟨0, Nat.zero_lt_succ 1⟩)
        (vLeft (m := 2) (n := (freeMod n).dim) w ⟨1, Nat.lt_succ_self 1⟩))
      (ofPair n (toPair n (vRight (m := 2) (n := (freeMod n).dim) w))) = w
    rw [h2, ofPair_toPair n]
    exact vAppend_vLeft_vRight (m := 2) (n := (freeMod n).dim) w

private theorem ofPair_zero : ∀ (n : Nat), ofPair n (vzero, vzero) = vzero
  | 0 => rfl
  | n + 1 => by
    change vAppend (vec2 false false) (ofPair n (vzero, vzero)) = vzero
    have h2 : vec2 false false = vzero := by
      funext i
      rcases i with ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h2, ofPair_zero n, vAppend_vzero]

private theorem ofPair_add : ∀ (n : Nat) (u1 u2 v1 v2 : Vec n),
    ofPair n (vadd u1 u2, vadd v1 v2) = vadd (ofPair n (u1, v1)) (ofPair n (u2, v2))
  | 0, _, _, _, _ => rfl
  | n + 1, u1, u2, v1, v2 => by
    change vAppend (vec2 (xor (u1 _) (u2 _)) (xor (v1 _) (v2 _)))
        (ofPair n (vadd (vtail u1) (vtail u2), vadd (vtail v1) (vtail v2))) =
      vadd (vAppend (vec2 (u1 _) (v1 _)) (ofPair n (vtail u1, vtail v1)))
        (vAppend (vec2 (u2 _) (v2 _)) (ofPair n (vtail u2, vtail v2)))
    have h2 : vec2 (xor (u1 ⟨0, Nat.zero_lt_succ n⟩) (u2 ⟨0, Nat.zero_lt_succ n⟩))
        (xor (v1 ⟨0, Nat.zero_lt_succ n⟩) (v2 ⟨0, Nat.zero_lt_succ n⟩)) =
        vadd (vec2 (u1 ⟨0, Nat.zero_lt_succ n⟩) (v1 ⟨0, Nat.zero_lt_succ n⟩))
          (vec2 (u2 ⟨0, Nat.zero_lt_succ n⟩) (v2 ⟨0, Nat.zero_lt_succ n⟩)) := by
      funext i
      rcases i with ⟨k, hk⟩
      match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [h2, ofPair_add n, vAppend_vadd]

private theorem toPair_zero (n : Nat) : toPair n vzero = (vzero, vzero) := by
  rw [← ofPair_zero n, toPair_ofPair]

private theorem toPair_add (n : Nat) (w1 w2 : Vec (freeMod n).dim) :
    toPair n (vadd w1 w2) = (vadd (toPair n w1).1 (toPair n w2).1,
      vadd (toPair n w1).2 (toPair n w2).2) := by
  have h : vadd w1 w2 = ofPair n (vadd (toPair n w1).1 (toPair n w2).1,
      vadd (toPair n w1).2 (toPair n w2).2) := by
    rw [ofPair_add, ofPair_toPair, ofPair_toPair]
  rw [h, toPair_ofPair]

private theorem toPair_act : ∀ (n : Nat) (w : Vec (freeMod n).dim),
    toPair n ((freeMod n).act w) = (vzero, (toPair n w).1)
  | 0, _ => rfl
  | n + 1, w => by
    change (vcons (vLeft (m := 2) (n := (freeMod n).dim)
          (vAppend (m := 2) (n := (freeMod n).dim)
            (ringAct (vLeft (m := 2) (n := (freeMod n).dim) w))
            ((freeMod n).act (vRight (m := 2) (n := (freeMod n).dim) w))) ⟨0, Nat.zero_lt_succ 1⟩)
        (toPair n (vRight (m := 2) (n := (freeMod n).dim)
          (vAppend (m := 2) (n := (freeMod n).dim)
            (ringAct (vLeft (m := 2) (n := (freeMod n).dim) w))
            ((freeMod n).act (vRight (m := 2) (n := (freeMod n).dim) w))))).1,
      vcons (vLeft (m := 2) (n := (freeMod n).dim)
          (vAppend (m := 2) (n := (freeMod n).dim)
            (ringAct (vLeft (m := 2) (n := (freeMod n).dim) w))
            ((freeMod n).act (vRight (m := 2) (n := (freeMod n).dim) w))) ⟨1, Nat.lt_succ_self 1⟩)
        (toPair n (vRight (m := 2) (n := (freeMod n).dim)
          (vAppend (m := 2) (n := (freeMod n).dim)
            (ringAct (vLeft (m := 2) (n := (freeMod n).dim) w))
            ((freeMod n).act (vRight (m := 2) (n := (freeMod n).dim) w))))).2) =
      (vzero, vcons (vLeft (m := 2) (n := (freeMod n).dim) w ⟨0, Nat.zero_lt_succ 1⟩)
        (toPair n (vRight (m := 2) (n := (freeMod n).dim) w)).1)
    rw [vLeft_vAppend, vRight_vAppend]
    have ih := toPair_act n (vRight (m := 2) (n := (freeMod n).dim) w)
    rw [ih]
    refine Prod.ext ?_ ?_
    · funext i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ m => rfl
    · rfl

private theorem ofPair_act (n : Nat) (u v : Vec n) :
    (freeMod n).act (ofPair n (u, v)) = ofPair n (vzero, u) := by
  rw [← ofPair_toPair n ((freeMod n).act (ofPair n (u, v))), toPair_act, toPair_ofPair]

private theorem serre_gen_mod (M : F2DualMod) :
    ∃ (Ls : List Unit) (K : F2DualMod),
      ModShortExact K (directSum zeroMod oplusMod (Ls.map (fun _ => ringMod))) M := by
  refine ⟨List.replicate M.dim (), M, ?_⟩
  change ModShortExact M (freeMod M.dim) M
  let i : ModHom M (freeMod M.dim) := {
    toFun := fun v => ofPair M.dim (M.act v, v)
    map_zero := by rw [M.act_zero, ofPair_zero]
    map_add := fun u v => by rw [M.act_add, ofPair_add]
    map_act := fun v => by rw [M.act_sq, ofPair_act]
  }
  let p : ModHom (freeMod M.dim) M := {
    toFun := fun w => vadd (toPair M.dim w).1 (M.act (toPair M.dim w).2)
    map_zero := by rw [toPair_zero, M.act_zero, vadd_zero]
    map_add := fun w1 w2 => by
      rw [toPair_add, M.act_add]
      funext j
      simp only [vadd]
      cases (toPair M.dim w1).1 j <;> cases (toPair M.dim w2).1 j <;>
        cases M.act (toPair M.dim w1).2 j <;> cases M.act (toPair M.dim w2).2 j <;> rfl
    map_act := fun w => by
      rw [toPair_act, vzero_add, M.act_add, M.act_sq, vadd_zero]
  }
  refine ⟨i, p, ?_, ?_, ?_⟩
  · intro x y hxy
    have h := congrArg (fun w => (toPair M.dim w).2) hxy
    simpa [i, toPair_ofPair] using h
  · intro m
    refine ⟨ofPair M.dim (m, vzero), ?_⟩
    change vadd (toPair M.dim (ofPair M.dim (m, vzero))).1
        (M.act (toPair M.dim (ofPair M.dim (m, vzero))).2) = m
    rw [toPair_ofPair, M.act_zero, vadd_zero]
  · intro w
    constructor
    · intro hw
      refine ⟨(toPair M.dim w).2, ?_⟩
      change ofPair M.dim (M.act (toPair M.dim w).2, (toPair M.dim w).2) = w
      have h1 : (toPair M.dim w).1 = M.act (toPair M.dim w).2 :=
        (vadd_eq_zero_iff _ _).mp hw
      rw [← h1]
      exact ofPair_toPair M.dim w
    · rintro ⟨k, rfl⟩
      change vadd (toPair M.dim (ofPair M.dim (M.act k, k))).1
          (M.act (toPair M.dim (ofPair M.dim (M.act k, k))).2) = vzero
      rw [toPair_ofPair, vadd_self]

/-! ### Cohomology `Ext^q_{F₂[x]/(x²)}(F₂, M)` and its Long Exact Sequence -/

private abbrev Ker (M : F2DualMod) : Type := { v : Vec M.dim // M.act v = vzero }

private def kerZero (M : F2DualMod) : Ker M := ⟨vzero, M.act_zero⟩

private def kerAdd (M : F2DualMod) (a b : Ker M) : Ker M :=
  ⟨vadd a.1 b.1, by rw [M.act_add, a.2, b.2, vadd_zero]⟩

private def H0 (M : F2DualMod) : AbGroup where
  carrier := Ker M
  zero := kerZero M
  add := kerAdd M
  neg := id
  add_assoc := fun a b c => Subtype.ext (vadd_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (vzero_add a.1)
  add_zero := fun a => Subtype.ext (vadd_zero a.1)
  add_comm := fun a b => Subtype.ext (vadd_comm a.1 b.1)
  add_neg_cancel := fun a => Subtype.ext (vadd_self a.1)

private def imRel (M : F2DualMod) (a b : Ker M) : Prop :=
  ∃ v : Vec M.dim, vadd a.1 b.1 = M.act v

private theorem imRel_refl (M : F2DualMod) (a : Ker M) : imRel M a a :=
  ⟨vzero, by rw [vadd_self, M.act_zero]⟩

private theorem imRel_symm (M : F2DualMod) {a b : Ker M} (h : imRel M a b) : imRel M b a := by
  rcases h with ⟨v, hv⟩
  exact ⟨v, by rw [vadd_comm, hv]⟩

private theorem imRel_trans (M : F2DualMod) {a b c : Ker M}
    (h1 : imRel M a b) (h2 : imRel M b c) : imRel M a c := by
  rcases h1 with ⟨v1, hv1⟩
  rcases h2 with ⟨v2, hv2⟩
  refine ⟨vadd v1 v2, ?_⟩
  rw [M.act_add, ← hv1, ← hv2]
  funext i
  simp only [vadd]
  cases a.1 i <;> cases b.1 i <;> cases c.1 i <;> rfl

private theorem imRel_add_left (M : F2DualMod) {a1 a2 : Ker M} (b : Ker M)
    (h : imRel M a1 a2) : imRel M (kerAdd M a1 b) (kerAdd M a2 b) := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [← hv]
  change vadd (vadd a1.1 b.1) (vadd a2.1 b.1) = vadd a1.1 a2.1
  funext i
  simp only [vadd]
  cases a1.1 i <;> cases a2.1 i <;> cases b.1 i <;> rfl

private theorem imRel_add_right (M : F2DualMod) (a : Ker M) {b1 b2 : Ker M}
    (h : imRel M b1 b2) : imRel M (kerAdd M a b1) (kerAdd M a b2) := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  rw [← hv]
  change vadd (vadd a.1 b1.1) (vadd a.1 b2.1) = vadd b1.1 b2.1
  funext i
  simp only [vadd]
  cases a.1 i <;> cases b1.1 i <;> cases b2.1 i <;> rfl

private def hposAdd (M : F2DualMod) (x y : Quot (imRel M)) : Quot (imRel M) :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk (imRel M) (kerAdd M a b))
      (fun _ _ h => Quot.sound (imRel_add_right M a h)) y)
    (fun _ _ h => Quot.inductionOn y fun b => Quot.sound (imRel_add_left M b h)) x

private def Hpos (M : F2DualMod) : AbGroup where
  carrier := Quot (imRel M)
  zero := Quot.mk (imRel M) (kerZero M)
  add := hposAdd M
  neg := id
  add_assoc := fun x y z =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c =>
      congrArg (Quot.mk (imRel M)) (Subtype.ext (vadd_assoc a.1 b.1 c.1))
  zero_add := fun x =>
    Quot.inductionOn x fun a => congrArg (Quot.mk (imRel M)) (Subtype.ext (vzero_add a.1))
  add_zero := fun x =>
    Quot.inductionOn x fun a => congrArg (Quot.mk (imRel M)) (Subtype.ext (vadd_zero a.1))
  add_comm := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      congrArg (Quot.mk (imRel M)) (Subtype.ext (vadd_comm a.1 b.1))
  add_neg_cancel := fun x =>
    Quot.inductionOn x fun a => congrArg (Quot.mk (imRel M)) (Subtype.ext (vadd_self a.1))

private theorem quot_eq_iff (M : F2DualMod) (a b : Ker M) :
    Quot.mk (imRel M) a = Quot.mk (imRel M) b ↔ imRel M a b := by
  constructor
  · intro h
    let P : Quot (imRel M) → Prop :=
      Quot.lift (fun x => imRel M a x)
        (fun _ _ hr => propext ⟨fun h1 => imRel_trans M h1 hr, fun h1 => imRel_trans M h1 (imRel_symm M hr)⟩)
    have hP : P (Quot.mk (imRel M) a) = P (Quot.mk (imRel M) b) := congrArg P h
    exact hP.mp (imRel_refl M a)
  · exact Quot.sound

private theorem quot_eq_zero_iff (M : F2DualMod) (a : Ker M) :
    Quot.mk (imRel M) a = (Hpos M).zero ↔ ∃ v : Vec M.dim, a.1 = M.act v := by
  change Quot.mk (imRel M) a = Quot.mk (imRel M) (kerZero M) ↔ _
  rw [quot_eq_iff]
  constructor
  · rintro ⟨v, hv⟩
    change vadd a.1 vzero = M.act v at hv
    rw [vadd_zero] at hv
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change vadd a.1 vzero = M.act v
    rw [vadd_zero]
    exact hv

private def modH (q : Nat) (M : F2DualMod) : AbGroup :=
  match q with
  | 0 => H0 M
  | _ + 1 => Hpos M

private def mapKer {M N : F2DualMod} (f : ModHom M N) (a : Ker M) : Ker N :=
  ⟨f.toFun a.1, by rw [← f.map_act, a.2, f.map_zero]⟩

private def mapH0 {M N : F2DualMod} (f : ModHom M N) : AbHom (H0 M) (H0 N) where
  toFun := mapKer f
  map_zero := Subtype.ext f.map_zero
  map_add := fun a b => Subtype.ext (f.map_add a.1 b.1)

private def mapHpos {M N : F2DualMod} (f : ModHom M N) : AbHom (Hpos M) (Hpos N) where
  toFun := Quot.lift (fun a => Quot.mk (imRel N) (mapKer f a)) (by
    intro a b ⟨v, hv⟩
    apply Quot.sound
    refine ⟨f.toFun v, ?_⟩
    change vadd (f.toFun a.1) (f.toFun b.1) = N.act (f.toFun v)
    rw [← f.map_add, hv, f.map_act])
  map_zero := congrArg (Quot.mk (imRel N)) (Subtype.ext f.map_zero)
  map_add := fun x y =>
    Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
      congrArg (Quot.mk (imRel N)) (Subtype.ext (f.map_add a.1 b.1))

private def mapModH {M N : F2DualMod} (f : ModHom M N) : (q : Nat) → AbHom (modH q M) (modH q N)
  | 0 => mapH0 f
  | _ + 1 => mapHpos f

/-- Constructive Snake Lemma connecting map on kernel representatives. -/
private def connectKer {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e)
    (f : Ker F) : Ker K :=
  let eSub := findVec (fun e => vecEq (p.toFun e) f.1) (by
    rcases hp f.1 with ⟨e, he⟩
    exact ⟨e, (vecEq_eq_true _ _).mpr he⟩)
  have he : p.toFun eSub.1 = f.1 := (vecEq_eq_true _ _).mp eSub.2
  have hpe : p.toFun (E.act eSub.1) = vzero := by
    rw [p.map_act, he, f.2]
  let kSub := findVec (fun k => vecEq (i.toFun k) (E.act eSub.1)) (by
    rcases (hex (E.act eSub.1)).mp hpe with ⟨k, hk⟩
    exact ⟨k, (vecEq_eq_true _ _).mpr hk⟩)
  have hk : i.toFun kSub.1 = E.act eSub.1 := (vecEq_eq_true _ _).mp kSub.2
  ⟨kSub.1, hi _ _ (by rw [i.map_act, hk, E.act_sq, i.map_zero])⟩

private theorem connectKer_spec {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e)
    (f : Ker F) :
    ∃ e : Vec E.dim, p.toFun e = f.1 ∧ i.toFun (connectKer i p hi hp hex f).1 = E.act e := by
  let eSub := findVec (fun e => vecEq (p.toFun e) f.1) (by
    rcases hp f.1 with ⟨e, he⟩
    exact ⟨e, (vecEq_eq_true _ _).mpr he⟩)
  have he : p.toFun eSub.1 = f.1 := (vecEq_eq_true _ _).mp eSub.2
  have hpe : p.toFun (E.act eSub.1) = vzero := by
    rw [p.map_act, he, f.2]
  let kSub := findVec (fun k => vecEq (i.toFun k) (E.act eSub.1)) (by
    rcases (hex (E.act eSub.1)).mp hpe with ⟨k, hk⟩
    exact ⟨k, (vecEq_eq_true _ _).mpr hk⟩)
  exact ⟨eSub.1, he, (vecEq_eq_true _ _).mp kSub.2⟩

private theorem connectKer_unique_mod_im {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e)
    {e1 e2 : Vec E.dim} {k1 k2 : Ker K}
    (hp12 : ∃ u : Vec E.dim, vadd (p.toFun e1) (p.toFun e2) = F.act (p.toFun u))
    (hk1 : i.toFun k1.1 = E.act e1) (hk2 : i.toFun k2.1 = E.act e2) :
    imRel K k1 k2 := by
  rcases hp12 with ⟨u, hu⟩
  have hker : p.toFun (vadd (vadd e1 e2) (E.act u)) = vzero := by
    rw [p.map_add, p.map_add, p.map_act, hu, vadd_self]
  rcases (hex _).mp hker with ⟨k0, hk0⟩
  refine ⟨k0, hi _ _ ?_⟩
  rw [i.map_add, i.map_act, hk1, hk2, hk0, E.act_add, E.act_add, E.act_sq, vadd_zero]

private def connectH0 {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    AbHom (H0 F) (Hpos K) where
  toFun := fun f => Quot.mk (imRel K) (connectKer i p hi hp hex f)
  map_zero := by
    rcases connectKer_spec i p hi hp hex (kerZero F) with ⟨e, he, hk⟩
    apply Quot.sound
    exact connectKer_unique_mod_im i p hi hex (e1 := e) (e2 := vzero)
      ⟨vzero, by
        rw [he, p.map_zero, F.act_zero]
        exact vadd_self vzero⟩
      hk (by
        change i.toFun vzero = E.act vzero
        rw [i.map_zero, E.act_zero])
  map_add := fun f1 f2 => by
    rcases connectKer_spec i p hi hp hex f1 with ⟨e1, he1, hk1⟩
    rcases connectKer_spec i p hi hp hex f2 with ⟨e2, he2, hk2⟩
    rcases connectKer_spec i p hi hp hex (kerAdd F f1 f2) with ⟨e12, he12, hk12⟩
    apply Quot.sound
    exact connectKer_unique_mod_im i p hi hex (e1 := e12) (e2 := vadd e1 e2)
      ⟨vzero, by
        rw [he12, p.map_add, he1, he2, p.map_zero, F.act_zero]
        exact vadd_self (vadd f1.1 f2.1)⟩
      hk12 (by
        change i.toFun (vadd (connectKer i p hi hp hex f1).1 (connectKer i p hi hp hex f2).1) = E.act (vadd e1 e2)
        rw [i.map_add, hk1, hk2, E.act_add])

private def connectHpos {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    AbHom (Hpos F) (Hpos K) where
  toFun := Quot.lift (fun f => Quot.mk (imRel K) (connectKer i p hi hp hex f)) (by
    intro f1 f2 ⟨w, hw⟩
    rcases hp w with ⟨u, hu⟩
    rcases connectKer_spec i p hi hp hex f1 with ⟨e1, he1, hk1⟩
    rcases connectKer_spec i p hi hp hex f2 with ⟨e2, he2, hk2⟩
    apply Quot.sound
    exact connectKer_unique_mod_im i p hi hex
      ⟨u, by rw [he1, he2, hu, hw]⟩ hk1 hk2)
  map_zero := (connectH0 i p hi hp hex).map_zero
  map_add := fun x y =>
    Quot.inductionOn x fun f1 => Quot.inductionOn y fun f2 =>
      (connectH0 i p hi hp hex).map_add f1 f2

private def connectModH {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    (q : Nat) → AbHom (modH q F) (modH (q + 1) K)
  | 0 => connectH0 i p hi hp hex
  | _ + 1 => connectHpos i p hi hp hex

private theorem exact_ip_H0 {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    Exact (mapH0 i) (mapH0 p) := by
  intro e
  constructor
  · intro hpe
    have hpe' : p.toFun e.1 = vzero := congrArg Subtype.val hpe
    rcases (hex e.1).mp hpe' with ⟨k, hk⟩
    have hk0 : K.act k = vzero := hi _ _ (by rw [i.map_act, hk, e.2, i.map_zero])
    exact ⟨⟨k, hk0⟩, Subtype.ext hk⟩
  · rintro ⟨k, rfl⟩
    exact Subtype.ext ((hex (i.toFun k.1)).mpr ⟨k.1, rfl⟩)

private theorem exact_ip_Hpos {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    Exact (mapHpos i) (mapHpos p) := by
  intro x
  refine Quot.inductionOn x fun e => ?_
  constructor
  · intro hpe
    rcases (quot_eq_zero_iff F (mapKer p e)).mp hpe with ⟨w, hw⟩
    change p.toFun e.1 = F.act w at hw
    rcases hp w with ⟨u, hu⟩
    have hker : p.toFun (vadd e.1 (E.act u)) = vzero := by
      rw [p.map_add, p.map_act, hu, hw, vadd_self]
    rcases (hex _).mp hker with ⟨k, hk⟩
    have hk0 : K.act k = vzero := hi _ _ (by
      rw [i.map_act, hk, E.act_add, e.2, E.act_sq, vadd_zero, i.map_zero])
    refine ⟨Quot.mk (imRel K) ⟨k, hk0⟩, Quot.sound ?_⟩
    refine ⟨u, ?_⟩
    change vadd (i.toFun k) e.1 = E.act u
    rw [hk]
    funext j
    simp only [vadd]
    cases e.1 j <;> cases E.act u j <;> rfl
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun k hk => ?_) hy
    rw [← hk]
    change Quot.mk (imRel F) (mapKer p (mapKer i k)) = (Hpos F).zero
    apply (quot_eq_zero_iff F _).mpr
    exact ⟨vzero, by rw [F.act_zero]; exact (hex _).mpr ⟨k.1, rfl⟩⟩

private theorem exact_pδ_ker {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e)
    (f : Ker F) :
    Quot.mk (imRel K) (connectKer i p hi hp hex f) = (Hpos K).zero ↔
      ∃ e : Ker E, p.toFun e.1 = f.1 := by
  rcases connectKer_spec i p hi hp hex f with ⟨e, he, hk⟩
  rw [quot_eq_zero_iff]
  constructor
  · rintro ⟨k0, hk0⟩
    have he' : E.act (vadd e (i.toFun k0)) = vzero := by
      rw [E.act_add, ← i.map_act, ← hk0, hk, vadd_self]
    refine ⟨⟨vadd e (i.toFun k0), he'⟩, ?_⟩
    rw [p.map_add, he, (hex _).mpr ⟨k0, rfl⟩, vadd_zero]
  · rintro ⟨e0, he0⟩
    have hker : p.toFun (vadd e e0.1) = vzero := by
      rw [p.map_add, he, he0, vadd_self]
    rcases (hex _).mp hker with ⟨k0, hk0⟩
    refine ⟨k0, hi _ _ ?_⟩
    rw [hk, i.map_act, hk0, E.act_add, e0.2, vadd_zero]

private theorem exact_pδ_H0 {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    Exact (mapH0 p) (connectH0 i p hi hp hex) := by
  intro f
  change Quot.mk (imRel K) (connectKer i p hi hp hex f) = (Hpos K).zero ↔ _
  rw [exact_pδ_ker i p hi hp hex f]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e, Subtype.ext he⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e, rfl⟩

private theorem exact_pδ_Hpos {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) :
    Exact (mapHpos p) (connectHpos i p hi hp hex) := by
  intro x
  refine Quot.inductionOn x fun f => ?_
  constructor
  · intro hδ
    rcases (exact_pδ_ker i p hi hp hex f).mp hδ with ⟨e, he⟩
    exact ⟨Quot.mk (imRel E) e, congrArg (Quot.mk (imRel F)) (Subtype.ext he)⟩
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun e he => ?_) hy
    rw [← he]
    exact (exact_pδ_ker i p hi hp hex (mapKer p e)).mpr ⟨e, rfl⟩

private theorem exact_δi_Hpos {K E F : F2DualMod} (i : ModHom K E) (p : ModHom E F)
    (hi : ∀ x y, i.toFun x = i.toFun y → x = y)
    (hp : ∀ f, ∃ e, p.toFun e = f)
    (hex : ∀ e, p.toFun e = vzero ↔ ∃ k, i.toFun k = e) (q : Nat) :
    Exact (connectModH i p hi hp hex q) (mapHpos i) := by
  intro x
  refine Quot.inductionOn x fun k => ?_
  constructor
  · intro hik
    rcases (quot_eq_zero_iff E (mapKer i k)).mp hik with ⟨e, he⟩
    have hf : F.act (p.toFun e) = vzero := by
      rw [← p.map_act, ← he]
      exact (hex _).mpr ⟨k.1, rfl⟩
    let f : Ker F := ⟨p.toFun e, hf⟩
    rcases connectKer_spec i p hi hp hex f with ⟨e', he', hk'⟩
    have hrel : imRel K (connectKer i p hi hp hex f) k :=
      connectKer_unique_mod_im i p hi hex
        ⟨vzero, by rw [he', p.map_zero, F.act_zero]; exact vadd_self (p.toFun e)⟩
        hk' he
    cases q with
    | zero => exact ⟨f, Quot.sound hrel⟩
    | succ _ => exact ⟨Quot.mk (imRel F) f, Quot.sound hrel⟩
  · rintro ⟨y, hy⟩
    have hfromKer : ∀ f : Ker F, Quot.mk (imRel K) (connectKer i p hi hp hex f) = Quot.mk (imRel K) k →
        (mapHpos i).toFun (Quot.mk (imRel K) k) = (Hpos E).zero := by
      intro f hf
      rw [← hf]
      rcases connectKer_spec i p hi hp hex f with ⟨e, _, hk'⟩
      exact (quot_eq_zero_iff E _).mpr ⟨e, hk'⟩
    cases q with
    | zero => exact hfromKer y hy
    | succ _ => exact Quot.inductionOn y (fun f hf => hfromKer f hf) hy

private theorem modH_les {K E F : F2DualMod} (hse : ModShortExact K E F) :
    ∃ (i : ∀ q : Nat, AbHom (modH q K) (modH q E))
      (p : ∀ q : Nat, AbHom (modH q E) (modH q F))
      (δ : ∀ q : Nat, AbHom (modH q F) (modH (q + 1) K)),
      (∀ q : Nat, Exact (i q) (p q)) ∧
      (∀ q : Nat, Exact (p q) (δ q)) ∧
      (∀ q : Nat, Exact (δ q) (i (q + 1))) := by
  rcases hse with ⟨i, p, hi, hp, hex⟩
  refine ⟨mapModH i, mapModH p, connectModH i p hi hp hex, ?_, ?_, ?_⟩
  · intro q
    cases q with
    | zero => exact exact_ip_H0 i p hi hex
    | succ _ => exact exact_ip_Hpos i p hi hp hex
  · intro q
    cases q with
    | zero => exact exact_pδ_H0 i p hi hp hex
    | succ _ => exact exact_pδ_Hpos i p hi hp hex
  · intro q
    exact exact_δi_Hpos i p hi hp hex q

private theorem modH_zero_trivial (q : Nat) : IsTrivial (modH q zeroMod) := by
  cases q with
  | zero =>
    intro x
    apply Subtype.ext
    funext i
    exact Fin.elim0 i
  | succ _ =>
    intro x
    refine Quot.inductionOn x fun a => ?_
    apply congrArg (Quot.mk (imRel zeroMod))
    apply Subtype.ext
    funext i
    exact Fin.elim0 i

private theorem modH_ring_trivial (q : Nat) (hq : 1 ≤ q) : IsTrivial (modH q ringMod) := by
  cases q with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hq)
  | succ _ =>
    intro x
    refine Quot.inductionOn x fun a => ?_
    apply (quot_eq_zero_iff ringMod a).mpr
    have h0 : a.1 ⟨0, Nat.zero_lt_succ 1⟩ = false := congrFun a.2 ⟨1, Nat.lt_succ_self 1⟩
    refine ⟨vec2 (a.1 ⟨1, Nat.lt_succ_self 1⟩) false, ?_⟩
    funext i
    rcases i with ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => rfl

private theorem modH_f2_nontrivial (q : Nat) (hq : 1 ≤ q) : ¬ IsTrivial (modH q f2Mod) := by
  cases q with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hq)
  | succ _ =>
    intro htriv
    let oneF2 : Ker f2Mod := ⟨fun _ => true, rfl⟩
    have heq : Quot.mk (imRel f2Mod) oneF2 = (Hpos f2Mod).zero :=
      htriv (Quot.mk (imRel f2Mod) oneF2)
    rcases (quot_eq_zero_iff f2Mod oneF2).mp heq with ⟨v, hv⟩
    have hfalse : true = false := congrFun hv ⟨0, Nat.zero_lt_succ 0⟩
    exact Bool.noConfusion hfalse

private def dualNumberSystem : UnboundedProjectiveComplementSystem where
  ShX := F2DualMod
  ShU := F2DualMod
  LineX := Unit
  ofLineX := fun _ => ringMod
  zeroX := zeroMod
  oplusX := oplusMod
  ShortExactX := ModShortExact
  zeroU := zeroMod
  oplusU := oplusMod
  ShortExactU := ModShortExact
  res := id
  res_zero := rfl
  res_oplus := fun _ _ => rfl
  res_exact := fun _ _ _ h => h
  extend := fun F => ⟨F, rfl⟩
  serre_gen := serre_gen_mod
  biproduct_exactU := biproduct_mod_exact
  H := modH
  H_zero := modH_zero_trivial
  les := fun hse => modH_les hse

private theorem part3 :
    ∃ (S : UnboundedProjectiveComplementSystem),
      LineBundleVanishingFrom S 1 ∧
      ∃ (F : S.ShU), ∀ q : Nat, 1 ≤ q → ¬ IsTrivial (S.H q F) := by
  refine ⟨dualNumberSystem, ?_, f2Mod, ?_⟩
  · intro q hq _
    exact modH_ring_trivial q hq
  · intro q hq
    exact modH_f2_nontrivial q hq

theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  exact ⟨part1, part2, part3⟩
