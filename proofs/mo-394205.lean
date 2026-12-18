import OMAStatements.S_mo_394205

/-!
# Proof of `mo-394205` (Weak Trace Interpretability, Trace Definability, and Superstability)

Constructive (zero `Classical.choice`) first-principles proof of `OMA.S_mo_394205.main`:
1. Structural properties of `WeaklyTraceInterprets`, `WeaklyTraceInterpretsParam`,
   and `TraceDefines` (implication, reflexivity, transitivity of `TraceDefines`,
   and isomorphism invariance).
2. Stability transfer under `TraceDefines` and the exact equivalence
   `HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct`.
3. Full quantifier elimination, strong minimality, and constructive stability
   (via a finite symmetric-pair pigeonhole induction) of `PureInfSet = (ℕ, ∅)`.
4. Negative resolution of Question 1 and failure of transitivity for weak trace
   interpretability via `PureInfSet`, `PairOrderGraph`, and `NatOrderStruct`.
-/

namespace OMA.S_mo_394205

/-! ### Auxiliary tuple and formula-renaming lemmas -/

private def liftMap {n m : Nat} (σ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  fun i =>
    if h : i.val < n then ⟨(σ ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (σ ⟨i.val, h⟩).isLt⟩
    else ⟨m, Nat.lt_succ_self m⟩

private def renameForm {Sg : RelSig} :
    {n m : Nat} → (Fin n → Fin m) → Form Sg n → Form Sg m
  | _, _, σ, Form.eq i j => Form.eq (σ i) (σ j)
  | _, _, σ, Form.rel r args => Form.rel r (fun k => σ (args k))
  | _, _, _, Form.bot => Form.bot
  | _, _, σ, Form.imp φ ψ => Form.imp (renameForm σ φ) (renameForm σ ψ)
  | _, _, σ, Form.ex φ => Form.ex (renameForm (liftMap σ) φ)

private theorem snocVal_liftMap {α : Type} {n m : Nat} (σ : Fin n → Fin m)
    (v : Fin m → α) (a : α) :
    (fun i : Fin (n + 1) => snocVal v a (liftMap σ i)) =
      snocVal (fun i : Fin n => v (σ i)) a := by
  funext i
  unfold snocVal liftMap
  dsimp only
  if h : i.val < n then
    rw [dif_pos h, dif_pos h]
    rw [dif_pos (σ ⟨i.val, h⟩).isLt]
  else
    rw [dif_neg h, dif_neg h]
    rw [dif_neg (Nat.lt_irrefl m)]

private theorem evalForm_rename {Sg : RelSig} (M : RelStruct Sg) :
    ∀ {n m : Nat} (σ : Fin n → Fin m) (φ : Form Sg n) (v : Fin m → M.Carrier),
      evalForm M (renameForm σ φ) v ↔ evalForm M φ (fun i => v (σ i))
  | _, _, _, Form.eq _ _, _ => Iff.rfl
  | _, _, _, Form.rel _ _, _ => Iff.rfl
  | _, _, _, Form.bot, _ => Iff.rfl
  | _, _, σ, Form.imp φ ψ, v =>
      imp_congr (evalForm_rename M σ φ v) (evalForm_rename M σ ψ v)
  | _, _, σ, Form.ex φ, v => by
      unfold renameForm evalForm
      constructor
      · intro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h1 := (evalForm_rename M (liftMap σ) φ (snocVal v a)).mp ha
        rw [snocVal_liftMap] at h1
        exact h1
      · intro ⟨a, ha⟩
        refine ⟨a, ?_⟩
        apply (evalForm_rename M (liftMap σ) φ (snocVal v a)).mpr
        rw [snocVal_liftMap]
        exact ha

private theorem flattenTuple_apply {α : Type} {k n : Nat} (hn : 0 < n)
    (t : Fin k → Fin n → α) (i : Fin k) (j : Fin n) :
    have hlt : i.val * n + j.val < k * n := by
      have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt (i.val * n)
      have h2 : i.val * n + n = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
      have h3 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.isLt
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3
    flattenTuple hn t ⟨i.val * n + j.val, hlt⟩ = t i j := by
  unfold flattenTuple
  dsimp only
  have hdiv : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hi : (⟨(i.val * n + j.val) / n, by rw [Nat.div_lt_iff_lt_mul hn]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n)) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n i.isLt)⟩ : Fin k) = i :=
    Fin.ext hdiv
  have hj : (⟨(i.val * n + j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j :=
    Fin.ext hmod
  rw [hi, hj]

private theorem flattenTuple_inj {α : Type} {k n : Nat} (hn : 0 < n)
    {t1 t2 : Fin k → Fin n → α} (h : flattenTuple hn t1 = flattenTuple hn t2) :
    t1 = t2 := by
  funext i j
  have hlt : i.val * n + j.val < k * n := by
    have h1 : i.val * n + j.val < (i.val + 1) * n := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right n i.isLt)
  have happ := congrFun h ⟨i.val * n + j.val, hlt⟩
  rw [flattenTuple_apply hn t1 i j, flattenTuple_apply hn t2 i j] at happ
  exact happ

private theorem flattenTuple_assoc {α : Type} {k n2 n1 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (t : Fin k → Fin n2 → Fin n1 → α) (idx : Nat)
    (hL : idx < (k * n2) * n1) (hR : idx < k * (n2 * n1)) :
    flattenTuple hn1 (fun ij => t ⟨ij.val / n2, (Nat.div_lt_iff_lt_mul hn2).mpr ij.isLt⟩
      ⟨ij.val % n2, Nat.mod_lt ij.val hn2⟩) ⟨idx, hL⟩ =
    flattenTuple (Nat.mul_pos hn2 hn1) (fun i => flattenTuple hn1 (t i)) ⟨idx, hR⟩ := by
  unfold flattenTuple
  dsimp only
  have hdiv : (idx / n1) / n2 = idx / (n2 * n1) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm n1 n2]
  have hrem_div : (idx % (n2 * n1)) / n1 = (idx / n1) % n2 := by
    have h1 : idx = (idx / (n2 * n1)) * (n2 * n1) + idx % (n2 * n1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod idx (n2 * n1)).symm
    have hmul : (idx / (n2 * n1)) * (n2 * n1) = ((idx / (n2 * n1)) * n2) * n1 := by
      rw [Nat.mul_assoc]
    have h2 : idx / n1 = (idx / (n2 * n1)) * n2 + (idx % (n2 * n1)) / n1 :=
      calc idx / n1
          = ((idx / (n2 * n1)) * (n2 * n1) + idx % (n2 * n1)) / n1 := congrArg (· / n1) h1
        _ = (idx % (n2 * n1) + n1 * ((idx / (n2 * n1)) * n2)) / n1 := by
            rw [hmul, Nat.add_comm, Nat.mul_comm ((idx / (n2 * n1)) * n2) n1]
        _ = (idx % (n2 * n1)) / n1 + (idx / (n2 * n1)) * n2 := Nat.add_mul_div_left _ _ hn1
        _ = (idx / (n2 * n1)) * n2 + (idx % (n2 * n1)) / n1 := Nat.add_comm _ _
    have hlt : (idx % (n2 * n1)) / n1 < n2 := by
      rw [Nat.div_lt_iff_lt_mul hn1]
      exact Nat.mod_lt idx (Nat.mul_pos hn2 hn1)
    rw [h2, Nat.add_comm, Nat.mul_comm (idx / (n2 * n1)) n2, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hlt]
  have hrem_mod : (idx % (n2 * n1)) % n1 = idx % n1 := by
    have h1 : idx = (idx / (n2 * n1)) * (n2 * n1) + idx % (n2 * n1) := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod idx (n2 * n1)).symm
    have hmul : (idx / (n2 * n1)) * (n2 * n1) = ((idx / (n2 * n1)) * n2) * n1 := by
      rw [Nat.mul_assoc]
    calc (idx % (n2 * n1)) % n1
        = (idx % (n2 * n1) + n1 * ((idx / (n2 * n1)) * n2)) % n1 := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = ((idx / (n2 * n1)) * (n2 * n1) + idx % (n2 * n1)) % n1 := by
          rw [hmul, Nat.add_comm, Nat.mul_comm ((idx / (n2 * n1)) * n2) n1]
      _ = idx % n1 := congrArg (· % n1) h1.symm
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hrem_div.symm
  · exact Fin.ext hrem_mod.symm

/-! ### Part 1: Structural properties of `TraceDefines` and `WeaklyTraceInterprets` -/

private theorem traceDefines_imp_wtiParam {SgM SgN : RelSig}
    (M : RelStruct SgM) (N : RelStruct SgN) :
    TraceDefines M N → WeaklyTraceInterpretsParam M N := by
  intro ⟨n, hn, f, hfinj, htd⟩
  refine ⟨n, hn, f, hfinj, fun r => ?_⟩
  let ψ : Form SgN (SgN.arity r + 0) :=
    Form.rel r (fun i => ⟨i.val, i.isLt⟩)
  rcases htd (SgN.arity r) 0 Fin.elim0 ψ with ⟨pM, cM, φ, hφ⟩
  refine ⟨pM, cM, φ, fun t => ?_⟩
  have h1 := hφ t
  have h2 : evalForm N ψ (appendVal t Fin.elim0) ↔ N.interp r t := by
    unfold ψ evalForm appendVal
    dsimp only
    have heq : (fun k : Fin (SgN.arity r) =>
        if h : k.val < SgN.arity r then t ⟨k.val, h⟩
        else Fin.elim0 ⟨k.val - SgN.arity r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt⟩) = t := by
      funext k
      rw [dif_pos k.isLt]
    rw [heq]
  exact h2.symm.trans h1

private theorem wti_imp_wtiParam {SgM SgN : RelSig}
    (M : RelStruct SgM) (N : RelStruct SgN) :
    WeaklyTraceInterprets M N → WeaklyTraceInterpretsParam M N := by
  intro ⟨n, hn, f, hfinj, hwti⟩
  refine ⟨n, hn, f, hfinj, fun r => ?_⟩
  rcases hwti r with ⟨φ, hφ⟩
  let σ : Fin (SgN.arity r * n) → Fin (SgN.arity r * n + 0) :=
    fun i => ⟨i.val, i.isLt⟩
  refine ⟨0, Fin.elim0, renameForm σ φ, fun t => ?_⟩
  rw [evalForm_rename]
  have heq : (fun i : Fin (SgN.arity r * n) =>
      appendVal (flattenTuple hn (fun j => f (t j))) Fin.elim0 (σ i)) =
      flattenTuple hn (fun j => f (t j)) := by
    funext i
    unfold appendVal σ
    dsimp only
    rw [dif_pos i.isLt]
  rw [heq]
  exact hφ t

private theorem evalForm_iso_inv {Sg : RelSig} {M N : RelStruct Sg} (e : StructIso M N) :
    ∀ {n : Nat} (φ : Form Sg n) (v : Fin n → N.Carrier),
      evalForm N φ v ↔ evalForm M φ (fun i => e.invFun (v i))
  | _, Form.eq i j, v => by
      unfold evalForm
      constructor
      · intro h; exact congrArg e.invFun h
      · intro h
        have h1 := congrArg e.toFun h
        rw [e.right_inv, e.right_inv] at h1
        exact h1
  | _, Form.rel r args, v => by
      unfold evalForm
      have h1 := e.map_rel r (fun k => e.invFun (v (args k)))
      have heq : (fun k => e.toFun (e.invFun (v (args k)))) = fun k => v (args k) :=
        funext (fun k => e.right_inv (v (args k)))
      rw [heq] at h1
      exact h1.symm
  | _, Form.bot, _ => Iff.rfl
  | _, Form.imp φ ψ, v =>
      imp_congr (evalForm_iso_inv e φ v) (evalForm_iso_inv e ψ v)
  | _, Form.ex φ, v => by
      unfold evalForm
      constructor
      · intro ⟨b, hb⟩
        refine ⟨e.invFun b, ?_⟩
        have h1 := (evalForm_iso_inv e φ (snocVal v b)).mp hb
        have heq : (fun i => e.invFun (snocVal v b i)) = snocVal (fun i => e.invFun (v i)) (e.invFun b) := by
          funext i; unfold snocVal; split <;> rfl
        rw [heq] at h1
        exact h1
      · intro ⟨a, ha⟩
        refine ⟨e.toFun a, ?_⟩
        apply (evalForm_iso_inv e φ (snocVal v (e.toFun a))).mpr
        have heq : (fun i => e.invFun (snocVal v (e.toFun a) i)) = snocVal (fun i => e.invFun (v i)) a := by
          funext i; unfold snocVal; split
          · rfl
          · exact e.left_inv a
        rw [heq]
        exact ha

private theorem structIso_traceDefines_wti {Sg : RelSig} {M N : RelStruct Sg}
    (e : StructIso M N) :
    TraceDefines M N ∧ WeaklyTraceInterprets M N := by
  let f : N.Carrier → Fin 1 → M.Carrier := fun y _ => e.invFun y
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h1 := congrFun hab ⟨0, Nat.zero_lt_succ 0⟩
    have h2 := congrArg e.toFun h1
    rw [e.right_inv, e.right_inv] at h2
    exact h2
  have hflat : ∀ {k : Nat} (t : Fin k → N.Carrier) (i : Fin k),
      flattenTuple (Nat.zero_lt_succ 0) (fun j => f (t j)) ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩ =
        e.invFun (t i) := by
    intro k t i
    unfold flattenTuple f
    dsimp only
    exact congrArg (fun j => e.invFun (t j)) (Fin.ext (Nat.div_one i.val))
  constructor
  · refine ⟨1, Nat.zero_lt_succ 0, f, hfinj, fun k pN cN ψ => ?_⟩
    let σ : Fin (k + pN) → Fin (k * 1 + pN) :=
      fun i => ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩
    refine ⟨pN, fun j => e.invFun (cN j), renameForm σ ψ, fun t => ?_⟩
    rw [evalForm_rename, evalForm_iso_inv e ψ]
    have heq : (fun i : Fin (k + pN) =>
        appendVal (flattenTuple (Nat.zero_lt_succ 0) (fun j => f (t j)))
          (fun j => e.invFun (cN j)) (σ i)) =
        fun i => e.invFun (appendVal t cN i) := by
      funext i
      unfold appendVal σ
      dsimp only
      if h : i.val < k then
        have h1 : i.val < k * 1 := by rw [Nat.mul_one]; exact h
        rw [dif_pos h1, dif_pos h]
        exact hflat t ⟨i.val, h⟩
      else
        have h1 : ¬ (i.val < k * 1) := by rw [Nat.mul_one]; exact h
        rw [dif_neg h1, dif_neg h]
        exact congrArg (fun j => e.invFun (cN j)) (Fin.ext (by dsimp only; rw [Nat.mul_one]))
    rw [heq]
  · refine ⟨1, Nat.zero_lt_succ 0, f, hfinj, fun r => ?_⟩
    let φ : Form Sg (Sg.arity r * 1) :=
      Form.rel r (fun i => ⟨i.val, by rw [Nat.mul_one]; exact i.isLt⟩)
    refine ⟨φ, fun t => ?_⟩
    unfold φ evalForm
    have heq : (fun k => flattenTuple (Nat.zero_lt_succ 0) (fun j => f (t j))
        ⟨k.val, by rw [Nat.mul_one]; exact k.isLt⟩) = fun k => e.invFun (t k) :=
      funext (fun k => hflat t k)
    rw [heq]
    have h1 := e.map_rel r (fun k => e.invFun (t k))
    have h2 : (fun k => e.toFun (e.invFun (t k))) = t := funext (fun k => e.right_inv (t k))
    rw [h2] at h1
    exact h1.symm

private theorem traceDefines_trans {Sg1 Sg2 Sg3 : RelSig}
    (M1 : RelStruct Sg1) (M2 : RelStruct Sg2) (M3 : RelStruct Sg3) :
    TraceDefines M1 M2 → TraceDefines M2 M3 → TraceDefines M1 M3 := by
  intro ⟨n1, hn1, f1, hf1inj, htd1⟩ ⟨n2, hn2, f2, hf2inj, htd2⟩
  let hn : 0 < n2 * n1 := Nat.mul_pos hn2 hn1
  let f : M3.Carrier → Fin (n2 * n1) → M1.Carrier :=
    fun z => flattenTuple hn1 (fun j => f1 (f2 z j))
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h1 := flattenTuple_inj hn1 hab
    apply hf2inj
    funext j
    exact hf1inj _ _ (congrFun h1 j)
  refine ⟨n2 * n1, hn, f, hfinj, fun k p3 c3 ψ3 => ?_⟩
  rcases htd2 k p3 c3 ψ3 with ⟨p2, c2, φ2, hφ2⟩
  rcases htd1 (k * n2) p2 c2 φ2 with ⟨p1, c1, φ1, hφ1⟩
  let σ : Fin ((k * n2) * n1 + p1) → Fin (k * (n2 * n1) + p1) :=
    fun i => ⟨i.val, by rw [← Nat.mul_assoc]; exact i.isLt⟩
  refine ⟨p1, c1, renameForm σ φ1, fun t => ?_⟩
  rw [evalForm_rename]
  have hstep1 := hφ2 t
  have hstep2 := hφ1 (flattenTuple hn2 (fun i => f2 (t i)))
  have heq : (fun idx : Fin ((k * n2) * n1 + p1) =>
      appendVal (flattenTuple hn (fun i => f (t i))) c1 (σ idx)) =
      appendVal (flattenTuple hn1 (fun ij => f1 (flattenTuple hn2 (fun i => f2 (t i)) ij))) c1 := by
    funext idx
    unfold appendVal σ
    dsimp only
    if h : idx.val < (k * n2) * n1 then
      have h' : idx.val < k * (n2 * n1) := by rw [← Nat.mul_assoc]; exact h
      rw [dif_pos h', dif_pos h]
      exact (flattenTuple_assoc hn1 hn2 (fun i j => f1 (f2 (t i) j)) idx.val h h').symm
    else
      have h' : ¬ (idx.val < k * (n2 * n1)) := by rw [← Nat.mul_assoc]; exact h
      rw [dif_neg h', dif_neg h]
      exact congrArg c1 (Fin.ext (congrArg (idx.val - ·) (Nat.mul_assoc k n2 n1).symm))
  rw [heq]
  exact hstep1.trans hstep2

/-! ### Part 2: Stability transfer & order-property characterization -/

private theorem traceDefines_isStable {SgM SgN : RelSig}
    (M : RelStruct SgM) (N : RelStruct SgN) :
    TraceDefines M N → IsStable M → IsStable N := by
  intro ⟨nM, hnM, f, _hfinj, htd⟩ hstabM ⟨nN, hnN, pN, cN, φN, aN, haN⟩
  apply hstabM
  rcases htd (2 * nN) pN cN φN with ⟨pM, cM, φM, hφM⟩
  let hn : 0 < nN * nM := Nat.mul_pos hnN hnM
  let aM : Nat → Fin (nN * nM) → M.Carrier :=
    fun i => flattenTuple hnM (fun j => f (aN i j))
  let σ : Fin ((2 * nN) * nM + pM) → Fin (2 * (nN * nM) + pM) :=
    fun idx => ⟨idx.val, by rw [← Nat.mul_assoc]; exact idx.isLt⟩
  refine ⟨nN * nM, hn, pM, cM, renameForm σ φM, aM, fun i j => ?_⟩
  rw [evalForm_rename]
  have h1 := haN i j
  have h2 := hφM (flattenTuple hnN (fun k : Fin 2 => if k.val = 0 then aN i else aN j))
  have heq : (fun idx : Fin ((2 * nN) * nM + pM) =>
      appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then aM i else aM j)) cM (σ idx)) =
      appendVal (flattenTuple hnM (fun kj => f (flattenTuple hnN (fun k : Fin 2 => if k.val = 0 then aN i else aN j) kj))) cM := by
    funext idx
    unfold appendVal σ
    dsimp only
    if h : idx.val < (2 * nN) * nM then
      have h' : idx.val < 2 * (nN * nM) := by rw [← Nat.mul_assoc]; exact h
      rw [dif_pos h', dif_pos h]
      have haux := flattenTuple_assoc hnM hnN
        (fun (k : Fin 2) (r : Fin nN) => f ((if k.val = 0 then aN i else aN j) r))
        idx.val h h'
      have hR : (fun k : Fin 2 => flattenTuple hnM (fun r : Fin nN => f ((if k.val = 0 then aN i else aN j) r))) =
          (fun k : Fin 2 => if k.val = 0 then aM i else aM j) := by
        funext k
        split <;> rfl
      rw [hR] at haux
      exact haux.symm
    else
      have h' : ¬ (idx.val < 2 * (nN * nM)) := by rw [← Nat.mul_assoc]; exact h
      rw [dif_neg h', dif_neg h]
      exact congrArg cM (Fin.ext (congrArg (idx.val - ·) (Nat.mul_assoc 2 nN nM).symm))
  rw [heq]
  exact h1.trans h2

private theorem hasOrderProperty_iff_wtiParam_natOrder {Sg : RelSig} (M : RelStruct Sg) :
    HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct := by
  constructor
  · intro ⟨n, hn, p, c, φ, a, ha⟩
    have hainj : ∀ i j, a i = a j → i = j := by
      intro i j hij
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · have h1 := (ha i j).mp hlt
        rw [hij] at h1
        exact False.elim (Nat.lt_irrefl j ((ha j j).mpr h1))
      · exact heq
      · have h1 := (ha j i).mp hgt
        rw [hij] at h1
        exact False.elim (Nat.lt_irrefl j ((ha j j).mpr h1))
    refine ⟨n, hn, a, hainj, fun () => ⟨p, c, φ, fun t => ?_⟩⟩
    have hpair : (fun k : Fin 2 => a (t k)) =
        (fun k : Fin 2 => if k.val = 0 then a (t ⟨0, Nat.zero_lt_succ 1⟩) else a (t ⟨1, Nat.lt_succ_self 1⟩)) := by
      funext ⟨vk, hvk⟩
      cases vk with
      | zero => rfl
      | succ vk1 =>
          cases vk1 with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hvk)))
    change Nat.lt (t ⟨0, Nat.zero_lt_succ 1⟩) (t ⟨1, Nat.lt_succ_self 1⟩) ↔
      evalForm M φ (appendVal (flattenTuple hn (fun k => a (t k))) c)
    rw [hpair]
    exact ha (t ⟨0, Nat.zero_lt_succ 1⟩) (t ⟨1, Nat.lt_succ_self 1⟩)
  · intro ⟨n, hn, f, _hfinj, hwti⟩
    rcases hwti () with ⟨p, c, φ, hφ⟩
    refine ⟨n, hn, p, c, φ, f, fun i j => ?_⟩
    have h1 := hφ (fun k : Fin 2 => if k.val = 0 then i else j)
    have hf : (fun k : Fin 2 => f (if k.val = 0 then i else j)) =
        (fun k : Fin 2 => if k.val = 0 then f i else f j) := by
      funext ⟨vk, _⟩
      cases vk <;> rfl
    change i < j ↔ evalForm M φ (appendVal (flattenTuple hn (fun k : Fin 2 => f (if k.val = 0 then i else j))) c) at h1
    rw [hf] at h1
    exact h1

/-! ### Part 3: Quantifier elimination, strong minimality, and stability of `PureInfSet` -/

private def formNot {Sg : RelSig} {n : Nat} (φ : Form Sg n) : Form Sg n :=
  Form.imp φ Form.bot

private def formTop {Sg : RelSig} {n : Nat} : Form Sg n :=
  Form.imp Form.bot Form.bot

private def formOr {Sg : RelSig} {n : Nat} (φ ψ : Form Sg n) : Form Sg n :=
  Form.imp (formNot φ) ψ

private def formAnd {Sg : RelSig} {n : Nat} (φ ψ : Form Sg n) : Form Sg n :=
  formNot (Form.imp φ (formNot ψ))

private def evalQFBool : {n : Nat} → (φ : Form EmptySig n) → IsQF φ → (Fin n → Nat) → Bool
  | _, Form.eq i j, _, v => v i == v j
  | _, Form.rel e _, _, _ => Empty.elim e
  | _, Form.bot, _, _ => false
  | _, Form.imp φ ψ, hqf, v => !(evalQFBool φ hqf.1 v) || evalQFBool ψ hqf.2 v
  | _, Form.ex _, hqf, _ => False.elim hqf

private theorem evalQFBool_iff :
    ∀ {n : Nat} (φ : Form EmptySig n) (hqf : IsQF φ) (v : Fin n → Nat),
      evalQFBool φ hqf v = true ↔ evalForm PureInfSet φ v
  | _, Form.eq i j, _, v => by
      dsimp only [evalQFBool, evalForm]
      exact beq_iff_eq
  | _, Form.rel e _, _, _ => Empty.elim e
  | _, Form.bot, _, _ => ⟨fun h => Bool.noConfusion h, fun h => False.elim h⟩
  | _, Form.imp φ ψ, hqf, v => by
      dsimp only [evalQFBool, evalForm]
      have ih1 := evalQFBool_iff φ hqf.1 v
      have ih2 := evalQFBool_iff ψ hqf.2 v
      cases h1 : evalQFBool φ hqf.1 v <;> cases h2 : evalQFBool ψ hqf.2 v
      · constructor
        · intro _ hφ; exact False.elim (Bool.noConfusion (h1.symm.trans (ih1.mpr hφ)))
        · intro _; rfl
      · constructor
        · intro _ _; exact ih2.mp h2
        · intro _; rfl
      · constructor
        · intro h; exact Bool.noConfusion h
        · intro himp; exact False.elim (Bool.noConfusion (h2.symm.trans (ih2.mpr (himp (ih1.mp h1)))))
      · constructor
        · intro _ _; exact ih2.mp h2
        · intro _; rfl
  | _, Form.ex _, hqf, _ => False.elim hqf

private theorem evalQF_dec {n : Nat} (φ : Form EmptySig n) (hqf : IsQF φ) (v : Fin n → Nat) :
    evalForm PureInfSet φ v ∨ ¬ evalForm PureInfSet φ v := by
  cases hb : evalQFBool φ hqf v with
  | true => exact Or.inl ((evalQFBool_iff φ hqf v).mp hb)
  | false => exact Or.inr (fun h => Bool.noConfusion (hb.symm.trans ((evalQFBool_iff φ hqf v).mpr h)))

private theorem evalForm_formOr_qf {n : Nat} {φ ψ : Form EmptySig n}
    (hφ : IsQF φ) (v : Fin n → Nat) :
    evalForm PureInfSet (formOr φ ψ) v ↔
      (evalForm PureInfSet φ v ∨ evalForm PureInfSet ψ v) := by
  dsimp only [formOr, formNot, evalForm]
  constructor
  · intro himp
    cases evalQF_dec φ hφ v with
    | inl h => exact Or.inl h
    | inr hn => exact Or.inr (himp hn)
  · intro hor hn
    cases hor with
    | inl h => exact False.elim (hn h)
    | inr h => exact h

private def substLastVar {n : Nat} (k : Fin n) : Form EmptySig (n + 1) → Form EmptySig n :=
  renameForm (fun i : Fin (n + 1) => if h : i.val < n then ⟨i.val, h⟩ else k)

private theorem substLastVar_isQF {n : Nat} (k : Fin n) :
    ∀ {φ : Form EmptySig (n + 1)}, IsQF φ → IsQF (substLastVar k φ)
  | Form.eq _ _, _ => trivial
  | Form.rel e _, _ => Empty.elim e
  | Form.bot, _ => trivial
  | Form.imp _ _, h => ⟨substLastVar_isQF k h.1, substLastVar_isQF k h.2⟩
  | Form.ex _, h => False.elim h

private theorem evalForm_substLastVar {n : Nat} (k : Fin n) (φ : Form EmptySig (n + 1))
    (v : Fin n → Nat) :
    evalForm PureInfSet (substLastVar k φ) v ↔ evalForm PureInfSet φ (snocVal v (v k)) := by
  have hren := evalForm_rename PureInfSet
    (fun i : Fin (n + 1) => if h : i.val < n then ⟨i.val, h⟩ else k) φ v
  have heq : (fun i : Fin (n + 1) => v (if h : i.val < n then ⟨i.val, h⟩ else k)) =
      snocVal v (v k) := by
    funext i
    unfold snocVal
    split <;> rfl
  rw [heq] at hren
  exact hren

private def substLastFresh {n : Nat} : Form EmptySig (n + 1) → Form EmptySig n
  | Form.eq i j =>
      if hi : i.val < n then
        if hj : j.val < n then Form.eq ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else Form.bot
      else
        if _hj : j.val < n then Form.bot
        else formTop
  | Form.rel e _ => Empty.elim e
  | Form.bot => Form.bot
  | Form.imp φ ψ => Form.imp (substLastFresh φ) (substLastFresh ψ)
  | Form.ex _ => Form.bot

private theorem substLastFresh_isQF {n : Nat} :
    ∀ {φ : Form EmptySig (n + 1)}, IsQF φ → IsQF (substLastFresh φ)
  | Form.eq i j, _ => by
      unfold substLastFresh
      split
      · split <;> trivial
      · split <;> trivial
  | Form.rel e _, _ => Empty.elim e
  | Form.bot, _ => by unfold substLastFresh; trivial
  | Form.imp _ _, h => by unfold substLastFresh; exact ⟨substLastFresh_isQF h.1, substLastFresh_isQF h.2⟩
  | Form.ex _, h => False.elim h

private theorem evalForm_substLastFresh {n : Nat} :
    ∀ (φ : Form EmptySig (n + 1)), IsQF φ →
      ∀ (v : Fin n → Nat) (a : Nat), (∀ i : Fin n, a ≠ v i) →
        (evalForm PureInfSet (substLastFresh φ) v ↔ evalForm PureInfSet φ (snocVal v a))
  | Form.eq i j, _, v, a, hfresh => by
      if hi : i.val < n then
        if hj : j.val < n then
          have h1 : substLastFresh (Form.eq i j) = Form.eq ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
            unfold substLastFresh; rw [dif_pos hi, dif_pos hj]
          have h2 : snocVal v a i = v ⟨i.val, hi⟩ := dif_pos hi
          have h3 : snocVal v a j = v ⟨j.val, hj⟩ := dif_pos hj
          change evalForm PureInfSet (substLastFresh (Form.eq i j)) (v : Fin n → PureInfSet.Carrier) ↔
            (snocVal v a i = snocVal v a j)
          rw [h1, h2, h3]; exact Iff.rfl
        else
          have h1 : substLastFresh (Form.eq i j) = Form.bot := by
            unfold substLastFresh; rw [dif_pos hi, dif_neg hj]
          have h2 : snocVal v a i = v ⟨i.val, hi⟩ := dif_pos hi
          have h3 : snocVal v a j = a := dif_neg hj
          change evalForm PureInfSet (substLastFresh (Form.eq i j)) (v : Fin n → PureInfSet.Carrier) ↔
            (snocVal v a i = snocVal v a j)
          rw [h1, h2, h3]
          exact ⟨fun h => False.elim h, fun h => hfresh ⟨i.val, hi⟩ h.symm⟩
      else
        if hj : j.val < n then
          have h1 : substLastFresh (Form.eq i j) = Form.bot := by
            unfold substLastFresh; rw [dif_neg hi, dif_pos hj]
          have h2 : snocVal v a i = a := dif_neg hi
          have h3 : snocVal v a j = v ⟨j.val, hj⟩ := dif_pos hj
          change evalForm PureInfSet (substLastFresh (Form.eq i j)) (v : Fin n → PureInfSet.Carrier) ↔
            (snocVal v a i = snocVal v a j)
          rw [h1, h2, h3]
          exact ⟨fun h => False.elim h, fun h => hfresh ⟨j.val, hj⟩ h⟩
        else
          have h1 : substLastFresh (Form.eq i j) = formTop := by
            unfold substLastFresh; rw [dif_neg hi, dif_neg hj]
          have h2 : snocVal v a i = a := dif_neg hi
          have h3 : snocVal v a j = a := dif_neg hj
          change evalForm PureInfSet (substLastFresh (Form.eq i j)) (v : Fin n → PureInfSet.Carrier) ↔
            (snocVal v a i = snocVal v a j)
          rw [h1, h2, h3]
          exact ⟨fun _ => rfl, fun _ h => h⟩
  | Form.rel e _, _, _, _, _ => Empty.elim e
  | Form.bot, _, _, _, _ => by unfold substLastFresh; exact Iff.rfl
  | Form.imp φ ψ, hqf, v, a, hfresh => by
      unfold substLastFresh
      exact imp_congr (evalForm_substLastFresh φ hqf.1 v a hfresh)
        (evalForm_substLastFresh ψ hqf.2 v a hfresh)
  | Form.ex _, hqf, _, _, _ => False.elim hqf

private def bigOrFin {n : Nat} : (m : Nat) → (Fin m → Form EmptySig n) → Form EmptySig n
  | 0, _ => Form.bot
  | m + 1, fs => formOr (fs ⟨m, Nat.lt_succ_self m⟩) (bigOrFin m (fun i => fs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private theorem bigOrFin_isQF {n : Nat} :
    ∀ (m : Nat) (fs : Fin m → Form EmptySig n),
      (∀ i, IsQF (fs i)) → IsQF (bigOrFin m fs)
  | 0, _, _ => trivial
  | m + 1, fs, h =>
      ⟨⟨h ⟨m, Nat.lt_succ_self m⟩, trivial⟩,
       bigOrFin_isQF m (fun i => fs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun _ => h _)⟩

private theorem evalForm_bigOrFin {n : Nat} :
    ∀ (m : Nat) (fs : Fin m → Form EmptySig n),
      (∀ i, IsQF (fs i)) → ∀ (v : Fin n → Nat),
        evalForm PureInfSet (bigOrFin m fs) v ↔ ∃ i : Fin m, evalForm PureInfSet (fs i) v
  | 0, _, _, _ => ⟨fun h => False.elim h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | m + 1, fs, hqf, v => by
      unfold bigOrFin
      rw [evalForm_formOr_qf (hqf ⟨m, Nat.lt_succ_self m⟩) v,
          evalForm_bigOrFin m (fun i => fs ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hqf _) v]
      constructor
      · intro hor
        cases hor with
        | inl hm => exact ⟨⟨m, Nat.lt_succ_self m⟩, hm⟩
        | inr h => rcases h with ⟨i, hi⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · intro ⟨i, hi⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
        | inl hlt => exact Or.inr ⟨⟨i.val, hlt⟩, hi⟩
        | inr heq =>
            have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heq
            rw [hieq] at hi
            exact Or.inl hi

private def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, v => Nat.max (v ⟨n, Nat.lt_succ_self n⟩) (maxFin (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

private theorem le_maxFin : ∀ {n : Nat} (v : Fin n → Nat) (i : Fin n), v i ≤ maxFin v
  | 0, _, i => Fin.elim0 i
  | n + 1, v, i => by
      unfold maxFin
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
          exact Nat.le_trans (le_maxFin (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩)
            (Nat.le_max_right _ _)
      | inr heq =>
          have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
          rw [hieq]
          exact Nat.le_max_left _ _

private theorem eq_or_fresh_fin :
    ∀ {n : Nat} (v : Fin n → Nat) (a : Nat),
      (∃ i : Fin n, a = v i) ∨ (∀ i : Fin n, a ≠ v i)
  | 0, _, _ => Or.inr (fun i => Fin.elim0 i)
  | n + 1, v, a => by
      if h : a = v ⟨n, Nat.lt_succ_self n⟩ then
        exact Or.inl ⟨⟨n, Nat.lt_succ_self n⟩, h⟩
      else
        cases eq_or_fresh_fin (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) a with
        | inl hj0 => rcases hj0 with ⟨j, hj⟩; exact Or.inl ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
        | inr hfr =>
            refine Or.inr (fun i => ?_)
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
            | inl hlt => exact hfr ⟨i.val, hlt⟩
            | inr heq =>
                have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
                rw [hieq]
                exact h

private def qeForm : {n : Nat} → Form EmptySig n → Form EmptySig n
  | _, Form.eq i j => Form.eq i j
  | _, Form.rel e _ => Empty.elim e
  | _, Form.bot => Form.bot
  | _, Form.imp φ ψ => Form.imp (qeForm φ) (qeForm ψ)
  | n, Form.ex φ =>
      let ψ := qeForm φ
      formOr (substLastFresh ψ) (bigOrFin n (fun k => substLastVar k ψ))

private theorem qeForm_isQF : ∀ {n : Nat} (φ : Form EmptySig n), IsQF (qeForm φ)
  | _, Form.eq _ _ => trivial
  | _, Form.rel e _ => Empty.elim e
  | _, Form.bot => trivial
  | _, Form.imp φ ψ => ⟨qeForm_isQF φ, qeForm_isQF ψ⟩
  | n, Form.ex φ =>
      ⟨⟨substLastFresh_isQF (qeForm_isQF φ), trivial⟩,
       bigOrFin_isQF n (fun k => substLastVar k (qeForm φ)) (fun k => substLastVar_isQF k (qeForm_isQF φ))⟩

private theorem evalForm_qeForm :
    ∀ {n : Nat} (φ : Form EmptySig n) (v : Fin n → Nat),
      evalForm PureInfSet φ v ↔ evalForm PureInfSet (qeForm φ) v
  | _, Form.eq _ _, _ => Iff.rfl
  | _, Form.rel e _, _ => Empty.elim e
  | _, Form.bot, _ => Iff.rfl
  | _, Form.imp φ ψ, v =>
      imp_congr (evalForm_qeForm φ v) (evalForm_qeForm ψ v)
  | n, Form.ex φ, v => by
      unfold qeForm
      dsimp only
      have hqf := qeForm_isQF φ
      rw [evalForm_formOr_qf (substLastFresh_isQF hqf) v,
          evalForm_bigOrFin n (fun k => substLastVar k (qeForm φ)) (fun k => substLastVar_isQF k hqf) v]
      constructor
      · intro ⟨a, ha⟩
        have ha' := (evalForm_qeForm φ (snocVal v a)).mp ha
        cases eq_or_fresh_fin v a with
        | inl hk0 =>
            rcases hk0 with ⟨k, hk⟩
            refine Or.inr ⟨k, ?_⟩
            rw [evalForm_substLastVar, ← hk]
            exact ha'
        | inr hfr =>
            refine Or.inl ?_
            exact (evalForm_substLastFresh (qeForm φ) hqf v a hfr).mpr ha'
      · intro hor
        cases hor with
        | inl hfr =>
            let a0 := maxFin v + 1
            have ha0 : ∀ i : Fin n, a0 ≠ v i := fun i h =>
              Nat.not_lt_of_le (le_maxFin v i) (h ▸ Nat.lt_succ_self (maxFin v))
            refine ⟨a0, (evalForm_qeForm φ (snocVal v a0)).mpr ?_⟩
            exact (evalForm_substLastFresh (qeForm φ) hqf v a0 ha0).mp hfr
        | inr hk0 =>
            rcases hk0 with ⟨k, hk⟩
            refine ⟨v k, (evalForm_qeForm φ (snocVal v (v k))).mpr ?_⟩
            exact (evalForm_substLastVar k (qeForm φ) v).mp hk

private theorem evalQF_eq_congr :
    ∀ {n : Nat} (φ : Form EmptySig n), IsQF φ →
      ∀ (v1 v2 : Fin n → Nat),
        (∀ i j : Fin n, v1 i = v1 j ↔ v2 i = v2 j) →
        (evalForm PureInfSet φ v1 ↔ evalForm PureInfSet φ v2)
  | _, Form.eq i j, _, _, _, heq => heq i j
  | _, Form.rel e _, _, _, _, _ => Empty.elim e
  | _, Form.bot, _, _, _, _ => Iff.rfl
  | _, Form.imp φ ψ, hqf, v1, v2, heq =>
      imp_congr (evalQF_eq_congr φ hqf.1 v1 v2 heq) (evalQF_eq_congr ψ hqf.2 v1 v2 heq)
  | _, Form.ex _, hqf, _, _, _ => False.elim hqf

private def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

private theorem le_listMax : ∀ (L : List Nat) (x : Nat), x ∈ L → x ≤ listMax L
  | [], _, h => False.elim (List.not_mem_nil h)
  | y :: ys, x, h => by
      unfold listMax
      cases List.mem_cons.mp h with
      | inl hxy => rw [hxy]; exact Nat.le_max_left y (listMax ys)
      | inr hxs => exact Nat.le_trans (le_listMax ys x hxs) (Nat.le_max_right y (listMax ys))

private def listOfFin : {p : Nat} → (Fin p → Nat) → List Nat
  | 0, _ => []
  | p + 1, c => c ⟨p, Nat.lt_succ_self p⟩ :: listOfFin (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem mem_listOfFin :
    ∀ {p : Nat} (c : Fin p → Nat) (x : Nat),
      x ∈ listOfFin c ↔ ∃ j : Fin p, c j = x
  | 0, _, _ => ⟨fun h => False.elim (List.not_mem_nil h), fun ⟨j, _⟩ => Fin.elim0 j⟩
  | p + 1, c, x => by
      unfold listOfFin
      rw [List.mem_cons, mem_listOfFin]
      constructor
      · intro hor
        cases hor with
        | inl h => exact ⟨⟨p, Nat.lt_succ_self p⟩, h.symm⟩
        | inr hj0 => rcases hj0 with ⟨j, hj⟩; exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩
      · intro ⟨j, hj⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with
        | inl hlt => exact Or.inr ⟨⟨j.val, hlt⟩, hj⟩
        | inr heq =>
            have hjeq : j = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext heq
            rw [hjeq] at hj
            exact Or.inl hj.symm

private theorem pureInfSet_isStronglyMinimal : IsStronglyMinimal PureInfSet := by
  refine ⟨⟨(0 : Nat)⟩, fun L => ⟨listMax L + 1, fun h => Nat.not_lt_of_le (le_listMax L _ h) (Nat.lt_succ_self _)⟩, ?_⟩
  intro p c φ
  let L := listOfFin c
  let x0 := listMax L + 1
  have hx0 : ∀ j : Fin p, x0 ≠ c j := fun j h =>
    Nat.not_lt_of_le (le_listMax L x0 ((mem_listOfFin c x0).mpr ⟨j, h.symm⟩)) (Nat.lt_succ_self _)
  let ψ := qeForm φ
  have hqf := qeForm_isQF φ
  have hfresh_congr : ∀ x : Nat, x ∉ L →
      (evalForm PureInfSet φ (appendVal (fun _ : Fin 1 => (x : PureInfSet.Carrier)) c) ↔
       evalForm PureInfSet φ (appendVal (fun _ : Fin 1 => (x0 : PureInfSet.Carrier)) c)) := by
    intro x hx
    have hxn : ∀ j : Fin p, x ≠ c j := fun j h => hx ((mem_listOfFin c x).mpr ⟨j, h.symm⟩)
    refine (evalForm_qeForm φ _).trans ((evalQF_eq_congr ψ hqf _ _ ?_).trans (evalForm_qeForm φ _).symm)
    intro i j
    let f1 : Fin (1 + p) → Nat := appendVal (fun _ : Fin 1 => x) c
    let f2 : Fin (1 + p) → Nat := appendVal (fun _ : Fin 1 => x0) c
    change (f1 i = f1 j) ↔ (f2 i = f2 j)
    if hi : i.val < 1 then
      have hix : f1 i = x := dif_pos hi
      have hix0 : f2 i = x0 := dif_pos hi
      if hj : j.val < 1 then
        have hjx : f1 j = x := dif_pos hj
        have hjx0 : f2 j = x0 := dif_pos hj
        rw [hix, hjx, hix0, hjx0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      else
        have hjx : f1 j = c ⟨j.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩ := dif_neg hj
        have hjx0 : f2 j = c ⟨j.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩ := dif_neg hj
        rw [hix, hjx, hix0, hjx0]
        exact ⟨fun h => False.elim (hxn _ h), fun h => False.elim (hx0 _ h)⟩
    else
      have hix : f1 i = c ⟨i.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩ := dif_neg hi
      have hix0 : f2 i = c ⟨i.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩ := dif_neg hi
      if hj : j.val < 1 then
        have hjx : f1 j = x := dif_pos hj
        have hjx0 : f2 j = x0 := dif_pos hj
        rw [hix, hjx, hix0, hjx0]
        exact ⟨fun h => False.elim (hxn _ h.symm), fun h => False.elim (hx0 _ h.symm)⟩
      else
        have hjx : f1 j = c ⟨j.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩ := dif_neg hj
        have hjx0 : f2 j = c ⟨j.val - 1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.isLt⟩ := dif_neg hj
        rw [hix, hjx, hix0, hjx0]
  refine ⟨L, ?_⟩
  cases evalQF_dec ψ hqf (appendVal (fun _ => x0) c) with
  | inl htrue =>
      refine Or.inr (fun x hx => ?_)
      exact (hfresh_congr x hx).mpr ((evalForm_qeForm φ _).mpr htrue)
  | inr hfalse =>
      refine Or.inl (fun x hsat => ?_)
      if hx : x ∈ L then
        exact hx
      else
        exact False.elim (hfalse ((evalForm_qeForm φ _).mp ((hfresh_congr x hx).mp hsat)))

/-! ### Constructive Finite Symmetric Pair Lemma & Stability of `PureInfSet` -/

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨n, Nat.lt_succ_self n⟩]

private theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
      unfold finList
      rw [List.mem_append]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
          refine Or.inl (List.mem_map.mpr ⟨⟨i.val, hlt⟩, mem_finList ⟨i.val, hlt⟩, rfl⟩)
      | inr heq =>
          exact Or.inr (List.mem_singleton.mpr (Fin.ext heq))

private theorem finList_length : ∀ (n : Nat), (finList n).length = n
  | 0 => rfl
  | n + 1 => by
      unfold finList
      rw [List.length_append, List.length_map, finList_length n]
      rfl

private def listStrictlyInc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ listStrictlyInc xs

private theorem listStrictlyInc_filter (p : Nat → Bool) :
    ∀ {L : List Nat}, listStrictlyInc L → listStrictlyInc (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hhead, htail⟩ => by
      unfold List.filter
      cases p x with
      | false => exact listStrictlyInc_filter p htail
      | true =>
          exact ⟨fun y hy => hhead y (List.mem_filter.mp hy).1,
                 listStrictlyInc_filter p htail⟩

private def iotaList : Nat → List Nat
  | 0 => []
  | n + 1 => iotaList n ++ [n]

private theorem iotaList_length : ∀ n, (iotaList n).length = n
  | 0 => rfl
  | n + 1 => by unfold iotaList; rw [List.length_append, iotaList_length n]; rfl

private theorem mem_iotaList : ∀ {n x : Nat}, x ∈ iotaList n ↔ x < n
  | 0, _ => ⟨fun h => False.elim (List.not_mem_nil h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | n + 1, x => by
      unfold iotaList
      rw [List.mem_append, List.mem_singleton, mem_iotaList]
      exact ⟨fun h => h.elim Nat.lt_succ_of_lt (fun heq => heq ▸ Nat.lt_succ_self n),
             fun h => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)⟩

private theorem iotaList_strictlyInc : ∀ n, listStrictlyInc (iotaList n)
  | 0 => trivial
  | n + 1 => by
      unfold iotaList
      have haux : ∀ (L : List Nat) (m : Nat),
          listStrictlyInc L → (∀ x ∈ L, x < m) → listStrictlyInc (L ++ [m]) := by
        intro L
        induction L with
        | nil => intro _ _ _; exact ⟨fun _ h => False.elim (List.not_mem_nil h), trivial⟩
        | cons a as ih =>
            intro m ⟨ha, has⟩ hlt
            refine ⟨fun y hy => ?_, ih m has (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
            cases List.mem_append.mp hy with
            | inl h1 => exact ha y h1
            | inr h2 =>
                rw [List.mem_singleton.mp h2]
                exact hlt a List.mem_cons_self
      exact haux (iotaList n) n (iotaList_strictlyInc n) (fun x hx => mem_iotaList.mp hx)

private theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := length_filter_add_not p xs
      cases hp : p x <;> simp [hp] <;> omega

private theorem list_pigeonhole_boolKey {α : Type} :
    ∀ (L B : Nat) (xs : List α) (key : α → List Bool),
      (∀ x ∈ xs, (key x).length = L) →
      2 ^ L * B + 1 ≤ xs.length →
      ∃ k : List Bool, B + 1 ≤ (xs.filter (fun x => key x == k)).length
  | 0, B, xs, key, hlen, hsize => by
      refine ⟨[], ?_⟩
      have hfilt : ∀ (ys : List α), (∀ y ∈ ys, (key y).length = 0) →
          ys.filter (fun x => key x == []) = ys := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons x ys ih =>
            intro hyl
            have h0 : key x = [] := List.eq_nil_of_length_eq_zero (hyl x List.mem_cons_self)
            unfold List.filter
            rw [h0]
            exact congrArg (List.cons x) (ih (fun y hy => hyl y (List.mem_cons_of_mem x hy)))
      rw [hfilt xs hlen]
      have hpow : 2 ^ 0 = 1 := rfl
      rw [hpow, Nat.one_mul] at hsize
      exact hsize
  | L + 1, B, xs, key, hlen, hsize => by
      let headB : α → Bool := fun x => match key x with | b :: _ => b | [] => false
      let xsT := xs.filter headB
      let xsF := xs.filter (fun x => !headB x)
      have hsum := length_filter_add_not headB xs
      have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      have hbranch : 2 ^ L * B + 1 ≤ xsT.length ∨ 2 ^ L * B + 1 ≤ xsF.length := by
        unfold xsT xsF
        have h2 : 2 ^ (L + 1) * B = 2 ^ L * B + 2 ^ L * B := by
          rw [hpow, Nat.mul_right_comm, Nat.mul_two]
        omega
      cases hbranch with
      | inl hT =>
          have hlenT : ∀ x ∈ xsT, (key x).tail.length = L := by
            intro x hx
            have h1 := hlen x (List.mem_filter.mp hx).1
            cases hk : key x with
            | nil => rw [hk] at h1; exact Nat.noConfusion h1
            | cons b bs => rw [hk] at h1; exact Nat.succ.inj h1
          rcases list_pigeonhole_boolKey L B xsT (fun x => (key x).tail) hlenT hT with ⟨kt, hkt⟩
          refine ⟨true :: kt, ?_⟩
          have hfilt : xs.filter (fun x => key x == true :: kt) =
              xsT.filter (fun x => (key x).tail == kt) := by
            unfold xsT
            rw [List.filter_filter]
            apply List.filter_congr
            intro x hx
            have h1 := hlen x hx
            cases hk : key x with
            | nil => rw [hk] at h1; exact Nat.noConfusion h1
            | cons b bs =>
                unfold headB
                rw [hk]
                cases b <;> simp
          rw [hfilt]
          exact hkt
      | inr hF =>
          have hlenF : ∀ x ∈ xsF, (key x).tail.length = L := by
            intro x hx
            have h1 := hlen x (List.mem_filter.mp hx).1
            cases hk : key x with
            | nil => rw [hk] at h1; exact Nat.noConfusion h1
            | cons b bs => rw [hk] at h1; exact Nat.succ.inj h1
          rcases list_pigeonhole_boolKey L B xsF (fun x => (key x).tail) hlenF hF with ⟨kf, hkf⟩
          refine ⟨false :: kf, ?_⟩
          have hfilt : xs.filter (fun x => key x == false :: kf) =
              xsF.filter (fun x => (key x).tail == kf) := by
            unfold xsF
            rw [List.filter_filter]
            apply List.filter_congr
            intro x hx
            have h1 := hlen x hx
            cases hk : key x with
            | nil => rw [hk] at h1; exact Nat.noConfusion h1
            | cons b bs =>
                unfold headB
                rw [hk]
                cases b <;> simp
          rw [hfilt]
          exact hkf

private theorem list_pigeonhole_mem {α β : Type} (P : α → β → Bool) :
    ∀ (cands : List β) (B : Nat) (xs : List α),
      (∀ x ∈ xs, ∃ b ∈ cands, P x b = true) →
      cands.length * B + 1 ≤ xs.length →
      ∃ b ∈ cands, B + 1 ≤ (xs.filter (fun x => P x b)).length
  | [], B, xs, hcov, hsize => by
      cases xs with
      | nil => exact False.elim (Nat.not_lt_zero _ hsize)
      | cons x _ =>
          rcases hcov x List.mem_cons_self with ⟨_, hb, _⟩
          exact False.elim (List.not_mem_nil hb)
  | b :: bs, B, xs, hcov, hsize => by
      if h : B + 1 ≤ (xs.filter (fun x => P x b)).length then
        exact ⟨b, List.mem_cons_self, h⟩
      else
        let xs' := xs.filter (fun x => !P x b)
        have hsum := length_filter_add_not (fun x => P x b) xs
        have hsize' : bs.length * B + 1 ≤ xs'.length := by
          unfold xs'
          have hlen : (b :: bs).length = bs.length + 1 := rfl
          rw [hlen, Nat.succ_mul] at hsize
          omega
        have hcov' : ∀ x ∈ xs', ∃ b' ∈ bs, P x b' = true := by
          intro x hx
          have hmem := List.mem_filter.mp hx
          rcases hcov x hmem.1 with ⟨b', hb', hp⟩
          cases List.mem_cons.mp hb' with
          | inl heq =>
              rw [heq] at hp
              rw [hp] at hmem
              exact Bool.noConfusion hmem.2
          | inr htail => exact ⟨b', htail, hp⟩
        rcases list_pigeonhole_mem P bs B xs' hcov' hsize' with ⟨b', hb', hlen'⟩
        refine ⟨b', List.mem_cons_of_mem b hb', ?_⟩
        have hle : ∀ (L : List α),
            ((L.filter (fun x => !P x b)).filter (fun x => P x b')).length ≤
              (L.filter (fun x => P x b')).length := by
          intro L
          induction L with
          | nil => exact Nat.le_refl 0
          | cons x L ih =>
              cases h1 : P x b <;> cases h2 : P x b'
              · rw [List.filter_cons, h1, Bool.not_false, if_pos rfl,
                    List.filter_cons, h2, if_neg Bool.false_ne_true,
                    List.filter_cons, h2, if_neg Bool.false_ne_true]
                exact ih
              · rw [List.filter_cons, h1, Bool.not_false, if_pos rfl,
                    List.filter_cons, h2, if_pos rfl,
                    List.filter_cons, h2, if_pos rfl,
                    List.length_cons, List.length_cons]
                exact Nat.succ_le_succ ih
              · rw [List.filter_cons, h1, Bool.not_true, if_neg Bool.false_ne_true,
                    List.filter_cons, h2, if_neg Bool.false_ne_true]
                exact ih
              · rw [List.filter_cons, h1, Bool.not_true, if_neg Bool.false_ne_true,
                    List.filter_cons, h2, if_pos rfl, List.length_cons]
                exact Nat.le_succ_of_le ih
        exact Nat.le_trans hlen' (hle xs)

private def oneTypeKey {n : Nat} (c : List Nat) (u : Fin n → Nat) : List Bool :=
  ((finList n).flatMap (fun x => (finList n).map (fun y => u x == u y))) ++
  ((finList n).flatMap (fun x => c.map (fun w => u x == w)))

private theorem list_flatMap_length_const {α β : Type} (k : Nat) (f : α → List β)
    (hf : ∀ x, (f x).length = k) :
    ∀ (L : List α), (L.flatMap f).length = L.length * k
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, hf x, list_flatMap_length_const k f hf xs,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem oneTypeKey_length {n : Nat} (c : List Nat) (u : Fin n → Nat) :
    (oneTypeKey c u).length = n * n + n * c.length := by
  unfold oneTypeKey
  rw [List.length_append,
      list_flatMap_length_const n _ (fun _ => by rw [List.length_map, finList_length]),
      list_flatMap_length_const c.length _ (fun _ => List.length_map _),
      finList_length]

private theorem flatMap_eq_imp_elem_eq {α β : Type} (k : Nat) (f g : α → List β)
    (hf : ∀ x, (f x).length = k) (hg : ∀ x, (g x).length = k) :
    ∀ (L : List α), L.flatMap f = L.flatMap g → ∀ x ∈ L, f x = g x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: as, h, x, hx => by
      simp only [List.flatMap_cons] at h
      have hlen : (f a).length = (g a).length := (hf a).trans (hg a).symm
      have hsplit := List.append_inj h hlen
      cases List.mem_cons.mp hx with
      | inl hxa => rw [hxa]; exact hsplit.1
      | inr hxs => exact flatMap_eq_imp_elem_eq k f g hf hg as hsplit.2 x hxs

private theorem map_eq_imp_elem_eq {α β : Type} (f g : α → β) :
    ∀ (L : List α), L.map f = L.map g → ∀ x ∈ L, f x = g x
  | [], _, _, hx => False.elim (List.not_mem_nil hx)
  | a :: as, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases List.mem_cons.mp hx with
      | inl hxa => rw [hxa]; exact h.1
      | inr hxs => exact map_eq_imp_elem_eq f g as h.2 x hxs

private theorem oneTypeKey_eq_spec {n : Nat} (c : List Nat) (u v : Fin n → Nat)
    (h : oneTypeKey c u = oneTypeKey c v) :
    (∀ x y : Fin n, u x = u y ↔ v x = v y) ∧
    (∀ (x : Fin n) (w : Nat), w ∈ c → (u x = w ↔ v x = w)) := by
  unfold oneTypeKey at h
  have hlenL : ((finList n).flatMap (fun x => (finList n).map (fun y => u x == u y))).length =
      ((finList n).flatMap (fun x => (finList n).map (fun y => v x == v y))).length := by
    rw [list_flatMap_length_const n _ (fun _ => by rw [List.length_map, finList_length]),
        list_flatMap_length_const n _ (fun _ => by rw [List.length_map, finList_length])]
  have hsplit := List.append_inj h hlenL
  constructor
  · intro x y
    have hx := flatMap_eq_imp_elem_eq n _ _
      (fun _ => by rw [List.length_map, finList_length])
      (fun _ => by rw [List.length_map, finList_length])
      (finList n) hsplit.1 x (mem_finList x)
    have hxy := map_eq_imp_elem_eq _ _ (finList n) hx y (mem_finList y)
    rw [← beq_iff_eq, hxy, beq_iff_eq]
  · intro x w hw
    have hx := flatMap_eq_imp_elem_eq c.length _ _
      (fun _ => List.length_map _) (fun _ => List.length_map _)
      (finList n) hsplit.2 x (mem_finList x)
    have hxw := map_eq_imp_elem_eq _ _ c hx w hw
    rw [← beq_iff_eq, hxw, beq_iff_eq]

private def symmBound (n : Nat) : Nat → Nat → Nat
  | 0, _ => 2
  | k + 1, clen =>
      let bNext := symmBound n k (clen + 1)
      2 ^ (n * n + n * clen) * ((n * n) * bNext + 1) + 1

private theorem unfixed_count_strict_dec {n : Nat} (fixed : Fin n → Bool) (x0 : Fin n)
    (hx0 : fixed x0 = false) :
    ((finList n).filter (fun x => !(if x == x0 then true else fixed x))).length + 1 ≤
      ((finList n).filter (fun x => !fixed x)).length := by
  have haux : ∀ (L : List (Fin n)), x0 ∈ L →
      (L.filter (fun x => !(if x == x0 then true else fixed x))).length + 1 ≤
        (L.filter (fun x => !fixed x)).length := by
    intro L hmem
    induction L with
    | nil => exact False.elim (List.not_mem_nil hmem)
    | cons a as ih =>
        have hle_tail : ∀ (M : List (Fin n)),
            (M.filter (fun x => !(if x == x0 then true else fixed x))).length ≤
              (M.filter (fun x => !fixed x)).length := by
          intro M
          induction M with
          | nil => exact Nat.le_refl 0
          | cons b bs ihM =>
              cases hbx : (b == x0) <;> cases hfb : fixed b
              · rw [List.filter_cons, hbx, if_neg Bool.false_ne_true, hfb, Bool.not_false, if_pos rfl,
                    List.filter_cons, hfb, Bool.not_false, if_pos rfl,
                    List.length_cons, List.length_cons]
                exact Nat.succ_le_succ ihM
              · rw [List.filter_cons, hbx, if_neg Bool.false_ne_true, hfb, Bool.not_true, if_neg Bool.false_ne_true,
                    List.filter_cons, hfb, Bool.not_true, if_neg Bool.false_ne_true]
                exact ihM
              · rw [List.filter_cons, hbx, if_pos rfl, Bool.not_true, if_neg Bool.false_ne_true,
                    List.filter_cons, hfb, Bool.not_false, if_pos rfl, List.length_cons]
                exact Nat.le_succ_of_le ihM
              · rw [List.filter_cons, hbx, if_pos rfl, Bool.not_true, if_neg Bool.false_ne_true,
                    List.filter_cons, hfb, Bool.not_true, if_neg Bool.false_ne_true]
                exact ihM
        cases List.mem_cons.mp hmem with
        | inl hax =>
            subst hax
            have htail := hle_tail as
            rw [List.filter_cons, beq_self_eq_true, if_pos rfl, Bool.not_true, if_neg Bool.false_ne_true,
                List.filter_cons, hx0, Bool.not_false, if_pos rfl, List.length_cons]
            exact Nat.succ_le_succ htail
        | inr has =>
            have hih := ih has
            cases hax : (a == x0) <;> cases hfa : fixed a
            · rw [List.filter_cons, hax, if_neg Bool.false_ne_true, hfa, Bool.not_false, if_pos rfl,
                  List.filter_cons, hfa, Bool.not_false, if_pos rfl,
                  List.length_cons, List.length_cons]
              exact Nat.succ_le_succ hih
            · rw [List.filter_cons, hax, if_neg Bool.false_ne_true, hfa, Bool.not_true, if_neg Bool.false_ne_true,
                  List.filter_cons, hfa, Bool.not_true, if_neg Bool.false_ne_true]
              exact hih
            · rw [List.filter_cons, hax, if_pos rfl, Bool.not_true, if_neg Bool.false_ne_true,
                  List.filter_cons, hfa, Bool.not_false, if_pos rfl, List.length_cons]
              exact Nat.le_succ_of_le hih
            · rw [List.filter_cons, hax, if_pos rfl, Bool.not_true, if_neg Bool.false_ne_true,
                  List.filter_cons, hfa, Bool.not_true, if_neg Bool.false_ne_true]
              exact hih
  exact haux (finList n) (mem_finList x0)

private theorem exists_symm_pair_aux {n : Nat} (a : Nat → Fin n → Nat) :
    ∀ (k : Nat) (c : List Nat) (fixed : Fin n → Bool) (L : List Nat),
      ((finList n).filter (fun x => !fixed x)).length ≤ k →
      listStrictlyInc L →
      (∀ i ∈ L, ∀ j ∈ L, ∀ x : Fin n, fixed x = true → a i x = a j x) →
      (∀ i ∈ L, ∀ x : Fin n, fixed x = true → a i x ∈ c) →
      symmBound n k c.length ≤ L.length →
      ∃ i j : Nat, i ∈ L ∧ j ∈ L ∧ i < j ∧
        (∀ x y : Fin n, a i x = a i y ↔ a j x = a j y) ∧
        (∀ x : Fin n, ∀ w ∈ c, a i x = w ↔ a j x = w) ∧
        (∀ x y : Fin n, a i x = a j y ↔ a j x = a i y)
  | 0, c, fixed, L, hcnt, hinc, hconst, _hinc_c, hlen => by
      cases L with
      | nil => unfold symmBound at hlen; simp only [List.length] at hlen; omega
      | cons i rest =>
          cases rest with
          | nil => unfold symmBound at hlen; simp only [List.length] at hlen; omega
          | cons j tail =>
              have hij : i < j := hinc.1 j List.mem_cons_self
              have hall : ∀ x : Fin n, fixed x = true := by
                intro x
                cases hfx : fixed x with
                | true => rfl
                | false =>
                    have hmem : x ∈ (finList n).filter (fun y => !fixed y) :=
                      List.mem_filter.mpr ⟨mem_finList x, by rw [hfx]; rfl⟩
                    have hpos : 0 < ((finList n).filter (fun y => !fixed y)).length :=
                      List.length_pos_of_mem hmem
                    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hpos hcnt))
              have haeq : a i = a j :=
                funext (fun x => hconst i List.mem_cons_self j (List.mem_cons_of_mem i List.mem_cons_self) x (hall x))
              refine ⟨i, j, List.mem_cons_self, List.mem_cons_of_mem i List.mem_cons_self, hij, ?_, ?_, ?_⟩
              · intro x y; rw [haeq]
              · intro x w _; rw [haeq]
              · intro x y; rw [haeq]
  | k + 1, c, fixed, L, hcnt, hinc, hconst, hinc_c, hlen => by
      let bNext := symmBound n k (c.length + 1)
      let B1 := (n * n) * bNext + 1
      have hlen_key : ∀ i ∈ L, (oneTypeKey c (a i)).length = n * n + n * c.length :=
        fun i _ => oneTypeKey_length c (a i)
      rcases list_pigeonhole_boolKey (n * n + n * c.length) B1 L (fun i => oneTypeKey c (a i))
        hlen_key hlen with ⟨key0, hkey0⟩
      let L1 := L.filter (fun i => oneTypeKey c (a i) == key0)
      have hkey0' : B1 + 1 ≤ L1.length := hkey0
      have hL1_inc : listStrictlyInc L1 := listStrictlyInc_filter _ hinc
      cases hL1_eq : L1 with
      | nil =>
          rw [hL1_eq] at hkey0'
          exact False.elim (Nat.not_lt_zero _ hkey0')
      | cons i0 rest =>
          have hi0_mem : i0 ∈ L1 := by rw [hL1_eq]; exact List.mem_cons_self
          have hi0_L : i0 ∈ L := (List.mem_filter.mp hi0_mem).1
          have hi0_key : oneTypeKey c (a i0) = key0 := beq_iff_eq.mp (List.mem_filter.mp hi0_mem).2
          have hrest_sub : ∀ j ∈ rest, j ∈ L1 := fun j hj => by
            rw [hL1_eq]; exact List.mem_cons_of_mem i0 hj
          have hrest_L : ∀ j ∈ rest, j ∈ L := fun j hj => (List.mem_filter.mp (hrest_sub j hj)).1
          have hrest_lt : ∀ j ∈ rest, i0 < j := by
            rw [hL1_eq] at hL1_inc
            exact hL1_inc.1
          have hrest_inc : listStrictlyInc rest := by
            rw [hL1_eq] at hL1_inc
            exact hL1_inc.2
          have hrest_len : (n * n) * bNext + 1 ≤ rest.length := by
            rw [hL1_eq] at hkey0'
            exact Nat.le_of_succ_le_succ hkey0'
          let unfixed := (finList n).filter (fun x => !fixed x)
          let pairs : List (Fin n × Fin n) := unfixed.flatMap (fun x => unfixed.map (fun y => (x, y)))
          let hits : Nat → (Fin n × Fin n) → Bool := fun j p => a j p.1 == a i0 p.2
          let good : Nat → Bool := fun j => !(pairs.any (fun p => hits j p))
          cases hgood : rest.filter good with
          | cons j0 _ =>
              have hj0_mem : j0 ∈ rest.filter good := by rw [hgood]; exact List.mem_cons_self
              have hj0_rest : j0 ∈ rest := (List.mem_filter.mp hj0_mem).1
              have hj0_L : j0 ∈ L := hrest_L j0 hj0_rest
              have hj0_key : oneTypeKey c (a j0) = key0 :=
                beq_iff_eq.mp (List.mem_filter.mp (hrest_sub j0 hj0_rest)).2
              have h1type := oneTypeKey_eq_spec c (a i0) (a j0) (hi0_key.trans hj0_key.symm)
              have hdisj : ∀ x y : Fin n, fixed x = false → fixed y = false → a j0 x ≠ a i0 y := by
                intro x y hfx hfy heq
                have hx_u : x ∈ unfixed := List.mem_filter.mpr ⟨mem_finList x, by rw [hfx]; rfl⟩
                have hy_u : y ∈ unfixed := List.mem_filter.mpr ⟨mem_finList y, by rw [hfy]; rfl⟩
                have hp_mem : (x, y) ∈ pairs :=
                  List.mem_flatMap.mpr ⟨x, hx_u, List.mem_map.mpr ⟨y, hy_u, rfl⟩⟩
                have hany : pairs.any (fun p => hits j0 p) = true :=
                  List.any_eq_true.mpr ⟨(x, y), hp_mem, beq_iff_eq.mpr heq⟩
                have hgf : good j0 = false := by unfold good; rw [hany]; rfl
                have hgt : good j0 = true := (List.mem_filter.mp hj0_mem).2
                exact Bool.noConfusion (hgf.symm.trans hgt)
              refine ⟨i0, j0, hi0_L, hj0_L, hrest_lt j0 hj0_rest, h1type.1, h1type.2, ?_⟩
              intro x y
              cases hfx : fixed x with
              | true =>
                  have hx_eq : a i0 x = a j0 x := hconst i0 hi0_L j0 hj0_L x hfx
                  have hx_c : a i0 x ∈ c := hinc_c i0 hi0_L x hfx
                  rw [← hx_eq]
                  have hsym := h1type.2 y (a i0 x) hx_c
                  exact ⟨fun h => (hsym.mpr h.symm).symm, fun h => (hsym.mp h.symm).symm⟩
              | false =>
                  cases hfy : fixed y with
                  | true =>
                      have hy_eq : a i0 y = a j0 y := hconst i0 hi0_L j0 hj0_L y hfy
                      have hy_c : a i0 y ∈ c := hinc_c i0 hi0_L y hfy
                      rw [← hy_eq]
                      exact h1type.2 x (a i0 y) hy_c
                  | false =>
                      exact ⟨fun h => False.elim (hdisj y x hfy hfx h.symm),
                             fun h => False.elim (hdisj x y hfx hfy h)⟩
          | nil =>
              have hcov : ∀ j ∈ rest, ∃ p ∈ pairs, hits j p = true := by
                intro j hj
                cases hany : pairs.any (fun p => hits j p) with
                | true => exact List.any_eq_true.mp hany
                | false =>
                    have hj_good : j ∈ rest.filter good :=
                      List.mem_filter.mpr ⟨hj, by unfold good; rw [hany]; rfl⟩
                    rw [hgood] at hj_good
                    exact False.elim (List.not_mem_nil hj_good)
              have hpairs_le : pairs.length ≤ n * n := by
                have hunf_le : unfixed.length ≤ n := by
                  have h1 : unfixed.length ≤ (finList n).length := List.length_filter_le _ _
                  rw [finList_length] at h1
                  exact h1
                have hp_len : pairs.length = unfixed.length * unfixed.length := by
                  unfold pairs
                  exact list_flatMap_length_const unfixed.length _ (fun _ => List.length_map _) unfixed
                rw [hp_len]
                exact Nat.mul_le_mul hunf_le hunf_le
              have hsize_p : pairs.length * bNext + 1 ≤ rest.length :=
                Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right bNext hpairs_le)) hrest_len
              rcases list_pigeonhole_mem hits pairs bNext rest hcov hsize_p with ⟨⟨x0, y0⟩, hp0, hlen2⟩
              have hx0_u : x0 ∈ unfixed := by
                rcases List.mem_flatMap.mp hp0 with ⟨x, hx, hmap⟩
                rcases List.mem_map.mp hmap with ⟨y, _, heq⟩
                cases heq
                exact hx
              have hx0_false : fixed x0 = false := by
                have h := (List.mem_filter.mp hx0_u).2
                cases hf : fixed x0 with
                | false => rfl
                | true => rw [hf] at h; exact Bool.noConfusion h
              let L2 := rest.filter (fun j => hits j (x0, y0))
              let fixed' : Fin n → Bool := fun x => if x == x0 then true else fixed x
              let c' : List Nat := a i0 y0 :: c
              have hcnt' : ((finList n).filter (fun x => !fixed' x)).length ≤ k := by
                unfold fixed'
                have hdec := unfixed_count_strict_dec fixed x0 hx0_false
                omega
              have hL2_inc : listStrictlyInc L2 := listStrictlyInc_filter _ hrest_inc
              have hL2_const : ∀ i ∈ L2, ∀ j ∈ L2, ∀ x : Fin n, fixed' x = true → a i x = a j x := by
                intro i hi j hj x hfx
                unfold fixed' at hfx
                if hxx0 : x = x0 then
                  subst hxx0
                  have hi_hit : a i x = a i0 y0 := beq_iff_eq.mp (List.mem_filter.mp hi).2
                  have hj_hit : a j x = a i0 y0 := beq_iff_eq.mp (List.mem_filter.mp hj).2
                  exact hi_hit.trans hj_hit.symm
                else
                  have hbeq : (x == x0) = false := beq_false_of_ne hxx0
                  rw [hbeq] at hfx
                  exact hconst i (hrest_L i (List.mem_filter.mp hi).1)
                    j (hrest_L j (List.mem_filter.mp hj).1) x hfx
              have hL2_inc_c : ∀ i ∈ L2, ∀ x : Fin n, fixed' x = true → a i x ∈ c' := by
                intro i hi x hfx
                unfold fixed' at hfx
                if hxx0 : x = x0 then
                  subst hxx0
                  have hi_hit : a i x = a i0 y0 := beq_iff_eq.mp (List.mem_filter.mp hi).2
                  rw [hi_hit]
                  exact List.mem_cons_self
                else
                  have hbeq : (x == x0) = false := beq_false_of_ne hxx0
                  rw [hbeq] at hfx
                  exact List.mem_cons_of_mem _ (hinc_c i (hrest_L i (List.mem_filter.mp hi).1) x hfx)
              have hL2_len : symmBound n k c'.length ≤ L2.length :=
                Nat.le_trans (Nat.le_succ _) hlen2
              rcases exists_symm_pair_aux a k c' fixed' L2 hcnt' hL2_inc hL2_const hL2_inc_c hL2_len with
                ⟨i, j, hi, hj, hij, h1, h2, h3⟩
              exact ⟨i, j, hrest_L i (List.mem_filter.mp hi).1, hrest_L j (List.mem_filter.mp hj).1,
                hij, h1, fun x w hw => h2 x w (List.mem_cons_of_mem _ hw), h3⟩

private theorem pureInfSet_isStable : IsStable PureInfSet := by
  intro ⟨n, hn, p, c, φ, a, ha⟩
  let ψ := qeForm φ
  have hqf := qeForm_isQF φ
  let cList := listOfFin c
  let N := symmBound n n cList.length
  let L := iotaList N
  have hcnt : ((finList n).filter (fun _ => !false)).length ≤ n := by
    have h1 : ((finList n).filter (fun _ => !false)).length ≤ (finList n).length :=
      List.length_filter_le _ _
    rw [finList_length] at h1
    exact h1
  have hlen : symmBound n n cList.length ≤ L.length := by
    rw [iotaList_length]
    exact Nat.le_refl _
  rcases exists_symm_pair_aux a n cList (fun _ => false) L hcnt (iotaList_strictlyInc N)
    (fun _ _ _ _ _ h => Bool.noConfusion h)
    (fun _ _ _ h => Bool.noConfusion h) hlen with
    ⟨i, j, _hi, _hj, hij, h1, h2, h3⟩
  let vij := appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then a i else a j)) c
  let vji := appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then a j else a i)) c
  have hdiag : ∀ r s : Fin (2 * n + p), vij r = vij s ↔ vji r = vji s := by
    intro r s
    unfold vij vji appendVal
    if hr : r.val < 2 * n then
      rw [dif_pos hr, dif_pos hr]
      let xr : Fin n := ⟨r.val % n, Nat.mod_lt r.val hn⟩
      if hs : s.val < 2 * n then
        rw [dif_pos hs, dif_pos hs]
        let xs : Fin n := ⟨s.val % n, Nat.mod_lt s.val hn⟩
        unfold flattenTuple
        dsimp only
        if hdr : r.val / n = 0 then
          rw [if_pos hdr, if_pos hdr]
          if hds : s.val / n = 0 then
            rw [if_pos hds, if_pos hds]
            exact h1 xr xs
          else
            rw [if_neg hds, if_neg hds]
            exact h3 xr xs
        else
          rw [if_neg hdr, if_neg hdr]
          if hds : s.val / n = 0 then
            rw [if_pos hds, if_pos hds]
            exact ⟨fun h => (h3 xs xr).mp h.symm |>.symm, fun h => (h3 xs xr).mpr h.symm |>.symm⟩
          else
            rw [if_neg hds, if_neg hds]
            exact (h1 xr xs).symm
      else
        rw [dif_neg hs, dif_neg hs]
        let q : Fin p := ⟨s.val - 2 * n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hs) s.isLt⟩
        have hqc : c q ∈ cList := (mem_listOfFin c (c q)).mpr ⟨q, rfl⟩
        unfold flattenTuple
        dsimp only
        if hdr : r.val / n = 0 then
          rw [if_pos hdr, if_pos hdr]
          exact h2 xr (c q) hqc
        else
          rw [if_neg hdr, if_neg hdr]
          exact (h2 xr (c q) hqc).symm
    else
      rw [dif_neg hr, dif_neg hr]
      let qr : Fin p := ⟨r.val - 2 * n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hr) r.isLt⟩
      if hs : s.val < 2 * n then
        rw [dif_pos hs, dif_pos hs]
        let xs : Fin n := ⟨s.val % n, Nat.mod_lt s.val hn⟩
        have hqc : c qr ∈ cList := (mem_listOfFin c (c qr)).mpr ⟨qr, rfl⟩
        unfold flattenTuple
        dsimp only
        if hds : s.val / n = 0 then
          rw [if_pos hds, if_pos hds]
          exact ⟨fun h => (h2 xs (c qr) hqc).mp h.symm |>.symm, fun h => (h2 xs (c qr) hqc).mpr h.symm |>.symm⟩
        else
          rw [if_neg hds, if_neg hds]
          exact ⟨fun h => (h2 xs (c qr) hqc).mpr h.symm |>.symm, fun h => (h2 xs (c qr) hqc).mp h.symm |>.symm⟩
      else
        rw [dif_neg hs, dif_neg hs]
  have hsat_ij : evalForm PureInfSet φ vij := (ha i j).mp hij
  have hsat_ji : evalForm PureInfSet φ vji :=
    (evalForm_qeForm φ vji).mpr ((evalQF_eq_congr ψ hqf vij vji hdiag).mp ((evalForm_qeForm φ vij).mp hsat_ij))
  exact Nat.lt_asymm hij ((ha j i).mpr hsat_ji)

/-! ### Part 4: Negative resolution of Question 1 & failure of transitivity for WTI -/

private theorem pureInfSet_wti_pairOrderGraph :
    WeaklyTraceInterprets PureInfSet PairOrderGraph := by
  let f : PairOrderGraph.Carrier → Fin 2 → Nat :=
    fun p k => if k.val = 0 then p.val.1 else p.val.2
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h0 : a.val.1 = b.val.1 := congrFun hab ⟨0, Nat.zero_lt_succ 1⟩
    have h1 : a.val.2 = b.val.2 := congrFun hab ⟨1, Nat.lt_succ_self 1⟩
    exact Subtype.ext (Prod.ext h0 h1)
  refine ⟨2, Nat.zero_lt_succ 1, f, hfinj, fun () => ?_⟩
  refine ⟨Form.eq ⟨1, by decide⟩ ⟨2, by decide⟩, fun t => ?_⟩
  unfold PairOrderGraph evalForm flattenTuple f
  dsimp only
  exact Iff.rfl

private theorem pairOrderGraph_wti_natOrder :
    WeaklyTraceInterprets PairOrderGraph NatOrderStruct := by
  let f : Nat → Fin 1 → PairOrderGraph.Carrier :=
    fun k _ => ⟨(2 * k, 2 * k + 1), Nat.lt_succ_self (2 * k)⟩
  have hfinj : ∀ a b, f a = f b → a = b := by
    intro a b hab
    have h1 := congrArg (fun p : PairOrderGraph.Carrier => p.val.1) (congrFun hab ⟨0, Nat.zero_lt_succ 0⟩)
    dsimp only [f] at h1
    omega
  refine ⟨1, Nat.zero_lt_succ 0, f, hfinj, fun () => ?_⟩
  let e02 : Form BinRelSig (2 * 1 + 1) :=
    Form.rel () (fun k => if k.val = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩)
  let e21 : Form BinRelSig (2 * 1 + 1) :=
    Form.rel () (fun k => if k.val = 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩)
  refine ⟨Form.ex (formAnd e02 e21), fun t => ?_⟩
  let i : Nat := t ⟨0, Nat.zero_lt_succ 1⟩
  let j : Nat := t ⟨1, Nat.lt_succ_self 1⟩
  show i < j ↔ ∃ w : PairOrderGraph.Carrier,
    evalForm PairOrderGraph (formAnd e02 e21)
      (snocVal (flattenTuple (Nat.zero_lt_succ 0) (fun k => f (t k))) w)
  have hand_iff : ∀ w : PairOrderGraph.Carrier,
      evalForm PairOrderGraph (formAnd e02 e21)
        (snocVal (flattenTuple (Nat.zero_lt_succ 0) (fun k => f (t k))) w) ↔
      (2 * i + 1 = w.val.1 ∧ w.val.2 = 2 * j) := by
    intro w
    unfold formAnd formNot e02 e21 evalForm PairOrderGraph snocVal flattenTuple f
    dsimp only
    constructor
    · intro h
      if h1 : 2 * i + 1 = w.val.1 then
        if h2 : w.val.2 = 2 * j then
          exact ⟨h1, h2⟩
        else
          exact False.elim (h (fun _ hw2 => h2 hw2))
      else
        exact False.elim (h (fun hw1 _ => h1 hw1))
    · intro ⟨h1, h2⟩ himp
      exact himp h1 h2
  constructor
  · intro hij
    refine ⟨⟨(2 * i + 1, 2 * j), by omega⟩, ?_⟩
    exact (hand_iff _).mpr ⟨rfl, rfl⟩
  · intro ⟨w, hw⟩
    rcases (hand_iff w).mp hw with ⟨h1, h2⟩
    have hlt := w.property
    omega

end OMA.S_mo_394205

theorem OMA.solution : type_of% @OMA.S_mo_394205.main := by
  have hP1 :
      (∀ {SgM SgN : OMA.S_mo_394205.RelSig}
        (M : OMA.S_mo_394205.RelStruct SgM) (N : OMA.S_mo_394205.RelStruct SgN),
        OMA.S_mo_394205.TraceDefines M N → OMA.S_mo_394205.WeaklyTraceInterpretsParam M N) ∧
      (∀ {SgM SgN : OMA.S_mo_394205.RelSig}
        (M : OMA.S_mo_394205.RelStruct SgM) (N : OMA.S_mo_394205.RelStruct SgN),
        OMA.S_mo_394205.WeaklyTraceInterprets M N → OMA.S_mo_394205.WeaklyTraceInterpretsParam M N) ∧
      (∀ {Sg : OMA.S_mo_394205.RelSig} (M : OMA.S_mo_394205.RelStruct Sg),
        OMA.S_mo_394205.TraceDefines M M ∧ OMA.S_mo_394205.WeaklyTraceInterprets M M) ∧
      (∀ {Sg1 Sg2 Sg3 : OMA.S_mo_394205.RelSig}
        (M1 : OMA.S_mo_394205.RelStruct Sg1) (M2 : OMA.S_mo_394205.RelStruct Sg2)
        (M3 : OMA.S_mo_394205.RelStruct Sg3),
        OMA.S_mo_394205.TraceDefines M1 M2 → OMA.S_mo_394205.TraceDefines M2 M3 →
          OMA.S_mo_394205.TraceDefines M1 M3) ∧
      (∀ {Sg : OMA.S_mo_394205.RelSig} {M N : OMA.S_mo_394205.RelStruct Sg},
        Nonempty (OMA.S_mo_394205.StructIso M N) →
          OMA.S_mo_394205.TraceDefines M N ∧ OMA.S_mo_394205.WeaklyTraceInterprets M N) :=
    ⟨fun M N => OMA.S_mo_394205.traceDefines_imp_wtiParam M N,
     fun M N => OMA.S_mo_394205.wti_imp_wtiParam M N,
     fun _ => OMA.S_mo_394205.structIso_traceDefines_wti
       ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩,
     fun M1 M2 M3 => OMA.S_mo_394205.traceDefines_trans M1 M2 M3,
     fun ⟨e⟩ => OMA.S_mo_394205.structIso_traceDefines_wti e⟩
  have hP2 :
      (∀ {SgM SgN : OMA.S_mo_394205.RelSig}
        (M : OMA.S_mo_394205.RelStruct SgM) (N : OMA.S_mo_394205.RelStruct SgN),
        OMA.S_mo_394205.TraceDefines M N → OMA.S_mo_394205.IsStable M → OMA.S_mo_394205.IsStable N) ∧
      (∀ {Sg : OMA.S_mo_394205.RelSig} (M : OMA.S_mo_394205.RelStruct Sg),
        OMA.S_mo_394205.HasOrderProperty M ↔
          OMA.S_mo_394205.WeaklyTraceInterpretsParam M OMA.S_mo_394205.NatOrderStruct) :=
    ⟨fun M N => OMA.S_mo_394205.traceDefines_isStable M N,
     fun M => OMA.S_mo_394205.hasOrderProperty_iff_wtiParam_natOrder M⟩
  have hP3 :
      (∀ (n : Nat) (φ : OMA.S_mo_394205.Form OMA.S_mo_394205.EmptySig n),
        ∃ ψ : OMA.S_mo_394205.Form OMA.S_mo_394205.EmptySig n,
          OMA.S_mo_394205.IsQF ψ ∧
          ∀ v, OMA.S_mo_394205.evalForm OMA.S_mo_394205.PureInfSet φ v ↔
               OMA.S_mo_394205.evalForm OMA.S_mo_394205.PureInfSet ψ v) ∧
      OMA.S_mo_394205.IsStronglyMinimal OMA.S_mo_394205.PureInfSet ∧
      OMA.S_mo_394205.IsStable OMA.S_mo_394205.PureInfSet :=
    ⟨fun _ φ => ⟨OMA.S_mo_394205.qeForm φ, OMA.S_mo_394205.qeForm_isQF φ,
        fun v => OMA.S_mo_394205.evalForm_qeForm φ v⟩,
     OMA.S_mo_394205.pureInfSet_isStronglyMinimal,
     OMA.S_mo_394205.pureInfSet_isStable⟩
  have hOrdPair : OMA.S_mo_394205.HasOrderProperty OMA.S_mo_394205.PairOrderGraph :=
    (OMA.S_mo_394205.hasOrderProperty_iff_wtiParam_natOrder _).mpr
      (OMA.S_mo_394205.wti_imp_wtiParam _ _ OMA.S_mo_394205.pairOrderGraph_wti_natOrder)
  have hNotTD : ¬ OMA.S_mo_394205.TraceDefines OMA.S_mo_394205.PureInfSet OMA.S_mo_394205.PairOrderGraph :=
    fun htd => OMA.S_mo_394205.traceDefines_isStable _ _ htd OMA.S_mo_394205.pureInfSet_isStable hOrdPair
  have hNotWTINat :
      ¬ OMA.S_mo_394205.WeaklyTraceInterpretsParam OMA.S_mo_394205.PureInfSet OMA.S_mo_394205.NatOrderStruct :=
    fun hwti => OMA.S_mo_394205.pureInfSet_isStable
      ((OMA.S_mo_394205.hasOrderProperty_iff_wtiParam_natOrder _).mpr hwti)
  exact ⟨hP1, hP2, hP3,
    ⟨OMA.S_mo_394205.pureInfSet_wti_pairOrderGraph,
     hOrdPair,
     hNotTD,
     OMA.S_mo_394205.pairOrderGraph_wti_natOrder,
     hNotWTINat,
     ⟨OMA.S_mo_394205.EmptySig, OMA.S_mo_394205.BinRelSig,
      OMA.S_mo_394205.PureInfSet, OMA.S_mo_394205.PairOrderGraph,
      OMA.S_mo_394205.pureInfSet_isStronglyMinimal,
      OMA.S_mo_394205.pureInfSet_isStable,
      OMA.S_mo_394205.pureInfSet_wti_pairOrderGraph,
      fun hstab => hstab hOrdPair,
      hNotTD⟩⟩⟩
