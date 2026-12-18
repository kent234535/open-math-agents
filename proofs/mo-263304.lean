import OMAStatements.S_mo_263304

-- Problem: K-theory spectrum of the category of finite groups (mo-263304)
-- Constructive (zero Classical.choice) first-principles proof of OMA.S_mo_263304.main.

open OMA.S_mo_263304

/-! ## Section 1: Elementary `Fin` Pigeonhole & List Combinatorics -/

private theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n),
    (∀ x y, f x = f y → x = y) → m ≤ n
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ m⟩)
  | m + 1, n + 1, f, h => by
    let last := f ⟨m, Nat.lt_succ_self m⟩
    let g : Fin m → Fin n := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hy : y.val < last.val then
        ⟨y.val, by omega⟩
      else
        ⟨y.val - 1, by
          have hne : y ≠ last := fun heq => by
            have := h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ heq
            have : i.val = m := congrArg Fin.val this
            omega
          have hne_val : y.val ≠ last.val := fun hv => hne (Fin.ext hv)
          omega⟩
    have hg : ∀ x y : Fin m, g x = g y → x = y := by
      intro x y hxy
      have hne_x : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val ≠ last.val := fun hv => by
        have := h ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext hv)
        have : x.val = m := congrArg Fin.val this
        omega
      have hne_y : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val ≠ last.val := fun hv => by
        have := h ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ ⟨m, Nat.lt_succ_self m⟩ (Fin.ext hv)
        have : y.val = m := congrArg Fin.val this
        omega
      have hv := congrArg Fin.val hxy
      dsimp only [g] at hv
      by_cases hx : (f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩).val < last.val <;>
        by_cases hy : (f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩).val < last.val <;>
        simp only [hx, hy, ↓reduceDIte] at hv
      · have hfeq : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
          Fin.ext hv
        have hxy' := congrArg Fin.val (h _ _ hfeq)
        exact Fin.ext hxy'
      · omega
      · omega
      · have hfeq : f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ = f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ :=
          Fin.ext (by omega)
        have hxy' := congrArg Fin.val (h _ _ hfeq)
        exact Fin.ext hxy'
    exact Nat.succ_le_succ (fin_inj_le g hg)

private theorem fin_inj_not_surj_lt {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ x y, f x = f y → x = y) (y0 : Fin n) (hmiss : ∀ x, f x ≠ y0) :
    m < n := by
  let f' : Fin (m + 1) → Fin n := fun i =>
    if hi : i.val < m then f ⟨i.val, hi⟩ else y0
  have hinj' : ∀ x y : Fin (m + 1), f' x = f' y → x = y := by
    intro x y hxy
    dsimp only [f'] at hxy
    by_cases hx : x.val < m <;> by_cases hy : y.val < m <;> simp only [hx, hy, ↓reduceDIte] at hxy
    · have hv := congrArg Fin.val (hinj _ _ hxy)
      exact Fin.ext hv
    · exact absurd hxy (hmiss _)
    · exact absurd hxy.symm (hmiss _)
    · exact Fin.ext (by omega)
  exact fin_inj_le f' hinj'

private def findPreimageAux {m : Nat} (p : Fin m → Bool) :
    (l : List (Fin m)) → (∃ x ∈ l, p x = true) → { x : Fin m // p x = true }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; exact List.not_mem_nil hm)
  | a :: rest, h =>
    if ha : p a = true then ⟨a, ha⟩
    else findPreimageAux p rest (by
      rcases h with ⟨x, hx, hpx⟩
      cases hx with
      | head => exact absurd hpx ha
      | tail _ hmem => exact ⟨x, hmem, hpx⟩)

private def findFin {m : Nat} (p : Fin m → Bool) (h : ∃ x : Fin m, p x = true) :
    { x : Fin m // p x = true } :=
  findPreimageAux p (List.finRange m) (by
    rcases h with ⟨x, hx⟩
    exact ⟨x, List.mem_finRange x, hx⟩)

private theorem fin_surj_ge {m n : Nat} (f : Fin m → Fin n)
    (hsurj : ∀ y, ∃ x, f x = y) : n ≤ m := by
  let g : Fin n → Fin m := fun y =>
    (findFin (fun x => decide (f x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).val
  have hg_inv : ∀ y, f (g y) = y := fun y =>
    of_decide_eq_true (findFin (fun x => decide (f x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).property
  have hg_inj : ∀ y1 y2, g y1 = g y2 → y1 = y2 := fun y1 y2 heq => by
    have := congrArg f heq
    rw [hg_inv, hg_inv] at this
    exact this
  exact fin_inj_le g hg_inj

/-! ## Section 2: Group Homomorphisms, Isomorphisms, Subgroups, and Quotients -/

private theorem grp_cancel_left (G : FinGrp) {a b c : Fin G.order}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_one (G : FinGrp) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

private theorem grp_inv_inv (G : FinGrp) (a : Fin G.order) : G.inv (G.inv a) = a := by
  apply grp_cancel_left G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem grp_inv_mul_rev (G : FinGrp) (a b : Fin G.order) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_cancel_left G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.one_mul, G.mul_inv]

private theorem hom_map_one {G H : FinGrp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply grp_cancel_left H (a := f.toFun G.one)
  rw [← f.map_mul, G.one_mul, H.mul_one]

private theorem hom_map_inv {G H : FinGrp} (f : GrpHom G H) (a : Fin G.order) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply grp_cancel_left H (a := f.toFun a)
  rw [← f.map_mul, G.mul_inv, hom_map_one, H.mul_inv]

private def grpHomComp {G H K : FinGrp} (g : GrpHom H K) (f : GrpHom G H) : GrpHom G K where
  toFun x := g.toFun (f.toFun x)
  map_mul a b := by rw [f.map_mul, g.map_mul]

private def grpIsoRefl (G : FinGrp) : GrpIso G G where
  toHom := { toFun := id, map_mul := fun _ _ => rfl }
  invHom := { toFun := id, map_mul := fun _ _ => rfl }
  left_inv _ := rfl
  right_inv _ := rfl

private def grpIsoSymm {G H : FinGrp} (e : GrpIso G H) : GrpIso H G where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def grpIsoTrans {G H K : FinGrp} (e1 : GrpIso G H) (e2 : GrpIso H K) : GrpIso G K where
  toHom := grpHomComp e2.toHom e1.toHom
  invHom := grpHomComp e1.invHom e2.invHom
  left_inv x := by simp [grpHomComp, e2.left_inv, e1.left_inv]
  right_inv z := by simp [grpHomComp, e1.right_inv, e2.right_inv]

private def grpIsoOfBij {G H : FinGrp} (f : GrpHom G H)
    (hinj : ∀ x y, f.toFun x = f.toFun y → x = y)
    (hsurj : ∀ y, ∃ x, f.toFun x = y) : GrpIso G H :=
  let g : Fin H.order → Fin G.order := fun y =>
    (findFin (fun x => decide (f.toFun x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).val
  have hfg : ∀ y, f.toFun (g y) = y := fun y =>
    of_decide_eq_true (findFin (fun x => decide (f.toFun x = y)) (by
      rcases hsurj y with ⟨x, hx⟩
      exact ⟨x, decide_eq_true hx⟩)).property
  have hgf : ∀ x, g (f.toFun x) = x := fun x => hinj _ _ (hfg (f.toFun x))
  { toHom := f
    invHom :=
      { toFun := g
        map_mul := fun a b => hinj _ _ (by rw [hfg, f.map_mul, hfg, hfg]) }
    left_inv := hgf
    right_inv := hfg }

private theorem grpIso_order_eq {G H : FinGrp} (e : GrpIso G H) : G.order = H.order :=
  Nat.le_antisymm
    (fin_inj_le e.toHom.toFun (fun x y h => by
      have := congrArg e.invHom.toFun h; rw [e.left_inv, e.left_inv] at this; exact this))
    (fin_inj_le e.invHom.toFun (fun x y h => by
      have := congrArg e.toHom.toFun h; rw [e.right_inv, e.right_inv] at this; exact this))

private theorem ses_order_lt {N G Q : FinGrp} (ses : ShortExactSeq N G Q)
    (hQ : 1 < Q.order) : N.order < G.order := by
  have hne : ∃ q : Fin Q.order, q ≠ Q.one := by
    by_cases h0 : (⟨0, Q.order_pos⟩ : Fin Q.order) = Q.one
    · refine ⟨⟨1, hQ⟩, fun h1 => ?_⟩
      have := h0.trans h1.symm
      have : (0 : Nat) = 1 := congrArg Fin.val this
      omega
    · exact ⟨⟨0, Q.order_pos⟩, h0⟩
  rcases hne with ⟨q, hq⟩
  rcases ses.p_surj q with ⟨g0, hg0⟩
  apply fin_inj_not_surj_lt ses.i.toFun ses.i_inj g0
  intro n hn
  have hp1 : ses.p.toFun g0 = Q.one := (ses.exact g0).mpr ⟨n, hn⟩
  rw [hg0] at hp1
  exact hq hp1

/-- List helper: find index of an element in a list where it is known to appear. -/
private def indexOfFin {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → Fin l.length
  | [], h => False.elim (List.not_mem_nil h)
  | b :: rest, h =>
    if hab : a = b then ⟨0, Nat.zero_lt_succ _⟩
    else
      let idx := indexOfFin a rest (by
        cases h with
        | head => exact absurd rfl hab
        | tail _ hm => exact hm)
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem getElem_indexOfFin {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α) (h : a ∈ l), l[(indexOfFin a l h).val]'(indexOfFin a l h).isLt = a
  | [], h => False.elim (List.not_mem_nil h)
  | b :: rest, h => by
    dsimp only [indexOfFin]
    by_cases hab : a = b
    · simp only [hab, ↓reduceDIte]; rfl
    · simp only [hab, ↓reduceDIte]
      exact getElem_indexOfFin a rest _

private theorem indexOfFin_getElem_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} (_hnd : l.Nodup) (i : Fin l.length) (hmem : l[i.val]'i.isLt ∈ l),
      indexOfFin (l[i.val]'i.isLt) l hmem = i
  | [], _, i, _ => Fin.elim0 i
  | b :: rest, hnd, ⟨0, _⟩, hmem => by
    dsimp only [indexOfFin]
    simp only [List.getElem_cons_zero, ↓reduceDIte]
  | b :: rest, hnd, ⟨k + 1, hk⟩, hmem => by
    have hnb : b ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hne : rest[k]'(Nat.lt_of_succ_lt_succ hk) ≠ b := fun heq =>
      hnb (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hk))
    dsimp only [indexOfFin]
    simp only [List.getElem_cons_succ, hne, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    exact congrArg (· + 1) (congrArg Fin.val (indexOfFin_getElem_of_nodup hnd_r ⟨k, Nat.lt_of_succ_lt_succ hk⟩ _))

private theorem indexOfFin_eq_of_eq {α : Type} [DecidableEq α] {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (h : a = b) :
    indexOfFin a l ha = indexOfFin b l hb := by
  subst h; rfl

private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup :=
  List.nodup_finRange n

/-- Elements of a normal subgroup `N ⊴ G` as a duplicate-free list. -/
private def subElems (G : FinGrp) (N : NormalSubgroup G) : List (Fin G.order) :=
  (List.finRange G.order).filter (fun x => N.mem x)

private theorem mem_subElems_iff {G : FinGrp} {N : NormalSubgroup G} (x : Fin G.order) :
    x ∈ subElems G N ↔ N.mem x = true := by
  simp [subElems, List.mem_filter, List.mem_finRange]

private theorem subElems_nodup (G : FinGrp) (N : NormalSubgroup G) : (subElems G N).Nodup :=
  (nodup_finRange G.order).filter _

private theorem subElems_pos (G : FinGrp) (N : NormalSubgroup G) : 0 < (subElems G N).length := by
  have hmem : G.one ∈ subElems G N := (mem_subElems_iff G.one).mpr N.mem_one
  exact List.length_pos_of_mem hmem

/-- Subgroup `SubFinGrp G N` carried by `Fin (subElems G N).length`. -/
private def SubFinGrp (G : FinGrp) (N : NormalSubgroup G) : FinGrp where
  order := (subElems G N).length
  order_pos := subElems_pos G N
  one := indexOfFin G.one (subElems G N) ((mem_subElems_iff G.one).mpr N.mem_one)
  mul a b :=
    let xa := (subElems G N)[a.val]'a.isLt
    let xb := (subElems G N)[b.val]'b.isLt
    have hxa : N.mem xa = true := (mem_subElems_iff xa).mp (List.getElem_mem a.isLt)
    have hxb : N.mem xb = true := (mem_subElems_iff xb).mp (List.getElem_mem b.isLt)
    indexOfFin (G.mul xa xb) (subElems G N) ((mem_subElems_iff _).mpr (N.mem_mul xa xb hxa hxb))
  inv a :=
    let xa := (subElems G N)[a.val]'a.isLt
    have hxa : N.mem xa = true := (mem_subElems_iff xa).mp (List.getElem_mem a.isLt)
    indexOfFin (G.inv xa) (subElems G N) ((mem_subElems_iff _).mpr (N.mem_inv xa hxa))
  mul_assoc a b c := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin, getElem_indexOfFin, G.mul_assoc]
  one_mul a := by
    dsimp only
    refine (indexOfFin_eq_of_eq _ (List.getElem_mem a.isLt) ?_).trans
      (indexOfFin_getElem_of_nodup (subElems_nodup G N) a (List.getElem_mem a.isLt))
    rw [getElem_indexOfFin, G.one_mul]
  mul_one a := by
    dsimp only
    refine (indexOfFin_eq_of_eq _ (List.getElem_mem a.isLt) ?_).trans
      (indexOfFin_getElem_of_nodup (subElems_nodup G N) a (List.getElem_mem a.isLt))
    rw [getElem_indexOfFin, G.mul_one]
  inv_mul a := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin, G.inv_mul]
  mul_inv a := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin, G.mul_inv]

private def subIncl (G : FinGrp) (N : NormalSubgroup G) : GrpHom (SubFinGrp G N) G where
  toFun a := (subElems G N)[a.val]'a.isLt
  map_mul a b := by
    dsimp only [SubFinGrp]
    exact getElem_indexOfFin _ (subElems G N) _

private theorem subIncl_inj (G : FinGrp) (N : NormalSubgroup G) :
    ∀ x y, (subIncl G N).toFun x = (subIncl G N).toFun y → x = y := by
  intro x y h
  dsimp only [subIncl] at h
  have hx := indexOfFin_getElem_of_nodup (subElems_nodup G N) x (List.getElem_mem x.isLt)
  have hy := indexOfFin_getElem_of_nodup (subElems_nodup G N) y (List.getElem_mem y.isLt)
  rw [← hx, ← hy]
  exact indexOfFin_eq_of_eq _ _ h

private theorem subIncl_mem (G : FinGrp) (N : NormalSubgroup G) (x : Fin (SubFinGrp G N).order) :
    N.mem ((subIncl G N).toFun x) = true := by
  dsimp only [subIncl]
  exact (mem_subElems_iff _).mp (List.getElem_mem x.isLt)

private theorem subIncl_surj_mem (G : FinGrp) (N : NormalSubgroup G) (g : Fin G.order)
    (hg : N.mem g = true) : ∃ x, (subIncl G N).toFun x = g :=
  ⟨indexOfFin g (subElems G N) ((mem_subElems_iff g).mpr hg), by
    dsimp only [subIncl]
    exact getElem_indexOfFin g (subElems G N) _⟩

/-- Kernel of a group homomorphism as a normal subgroup. -/
private def kerNormal {G Q : FinGrp} (p : GrpHom G Q) : NormalSubgroup G where
  mem g := decide (p.toFun g = Q.one)
  mem_one := decide_eq_true (hom_map_one p)
  mem_mul a b ha hb := decide_eq_true (by
    rw [p.map_mul, of_decide_eq_true ha, of_decide_eq_true hb, Q.one_mul])
  mem_inv a ha := decide_eq_true (by
    rw [hom_map_inv, of_decide_eq_true ha, grp_inv_one])
  mem_conj g a ha := decide_eq_true (by
    rw [p.map_mul, p.map_mul, of_decide_eq_true ha, Q.mul_one, hom_map_inv, Q.mul_inv])

/-- Canonical coset representative: minimum element in the coset `x N`. -/
private def canonRep (G : FinGrp) (N : NormalSubgroup G) (x : Fin G.order) : Fin G.order :=
  (findFin (fun y => N.mem (G.mul (G.inv x) y))
    ⟨x, by rw [G.inv_mul]; exact N.mem_one⟩).val

private theorem canonRep_in_coset (G : FinGrp) (N : NormalSubgroup G) (x : Fin G.order) :
    N.mem (G.mul (G.inv x) (canonRep G N x)) = true :=
  (findFin (fun y => N.mem (G.mul (G.inv x) y))
    ⟨x, by rw [G.inv_mul]; exact N.mem_one⟩).property

private theorem coset_equiv_symm (G : FinGrp) (N : NormalSubgroup G) {x y : Fin G.order}
    (h : N.mem (G.mul (G.inv x) y) = true) : N.mem (G.mul (G.inv y) x) = true := by
  have h1 := N.mem_inv _ h
  rw [grp_inv_mul_rev, grp_inv_inv] at h1
  exact h1

private theorem coset_equiv_trans (G : FinGrp) (N : NormalSubgroup G) {x y z : Fin G.order}
    (h1 : N.mem (G.mul (G.inv x) y) = true) (h2 : N.mem (G.mul (G.inv y) z) = true) :
    N.mem (G.mul (G.inv x) z) = true := by
  have h := N.mem_mul _ _ h1 h2
  rw [G.mul_assoc, ← G.mul_assoc y (G.inv y), G.mul_inv, G.one_mul] at h
  exact h

private theorem findPreimageAux_ext {m : Nat} {p q : Fin m → Bool} (hpq : ∀ x, p x = q x) :
    ∀ (l : List (Fin m)) (hp : ∃ x ∈ l, p x = true) (hq : ∃ x ∈ l, q x = true),
      (findPreimageAux p l hp).val = (findPreimageAux q l hq).val
  | [], hp, _ => False.elim (by rcases hp with ⟨_, hm, _⟩; exact List.not_mem_nil hm)
  | a :: rest, hp, hq => by
    dsimp only [findPreimageAux]
    have ha := hpq a
    by_cases hpa : p a = true
    · have hqa : q a = true := ha ▸ hpa
      simp only [hpa, hqa, ↓reduceDIte]
    · have hqa : ¬ q a = true := fun h => hpa (ha.trans h)
      simp only [hpa, hqa]
      exact findPreimageAux_ext hpq rest _ _

private theorem canonRep_eq_of_equiv (G : FinGrp) (N : NormalSubgroup G) {x y : Fin G.order}
    (h : N.mem (G.mul (G.inv x) y) = true) : canonRep G N x = canonRep G N y := by
  apply findPreimageAux_ext
  intro z
  cases hxz : N.mem (G.mul (G.inv x) z) <;> cases hyz : N.mem (G.mul (G.inv y) z)
  · rfl
  · exfalso
    have := coset_equiv_trans G N h hyz
    rw [hxz] at this; cases this
  · exfalso
    have := coset_equiv_trans G N (coset_equiv_symm G N h) hxz
    rw [hyz] at this; cases this
  · rfl

private theorem canonRep_idem (G : FinGrp) (N : NormalSubgroup G) (x : Fin G.order) :
    canonRep G N (canonRep G N x) = canonRep G N x :=
  (canonRep_eq_of_equiv G N (canonRep_in_coset G N x)).symm

private theorem canonRep_eq_iff (G : FinGrp) (N : NormalSubgroup G) (x y : Fin G.order) :
    canonRep G N x = canonRep G N y ↔ N.mem (G.mul (G.inv x) y) = true := by
  constructor
  · intro h
    have hx := canonRep_in_coset G N x
    have hy := coset_equiv_symm G N (canonRep_in_coset G N y)
    rw [← h] at hy
    exact coset_equiv_trans G N hx hy
  · exact canonRep_eq_of_equiv G N

private theorem coset_mul_compat (G : FinGrp) (N : NormalSubgroup G)
    {x1 x2 y1 y2 : Fin G.order}
    (hx : N.mem (G.mul (G.inv x1) x2) = true)
    (hy : N.mem (G.mul (G.inv y1) y2) = true) :
    N.mem (G.mul (G.inv (G.mul x1 y1)) (G.mul x2 y2)) = true := by
  have hconj := N.mem_conj (G.inv y1) _ hx
  have hprod := N.mem_mul _ _ hconj hy
  have heq : G.mul (G.mul (G.mul (G.inv y1) (G.mul (G.inv x1) x2)) (G.inv (G.inv y1)))
      (G.mul (G.inv y1) y2) =
      G.mul (G.inv (G.mul x1 y1)) (G.mul x2 y2) := by
    rw [grp_inv_inv, grp_inv_mul_rev]
    rw [G.mul_assoc (G.mul (G.inv y1) (G.mul (G.inv x1) x2)) y1 (G.mul (G.inv y1) y2)]
    rw [← G.mul_assoc y1 (G.inv y1) y2, G.mul_inv, G.one_mul]
    rw [← G.mul_assoc (G.inv y1) (G.inv x1) x2, G.mul_assoc (G.mul (G.inv y1) (G.inv x1)) x2 y2]
  rw [← heq]
  exact hprod

private theorem canonRep_mul (G : FinGrp) (N : NormalSubgroup G) (x y : Fin G.order) :
    canonRep G N (G.mul (canonRep G N x) (canonRep G N y)) = canonRep G N (G.mul x y) :=
  (canonRep_eq_of_equiv G N
    (coset_mul_compat G N (canonRep_in_coset G N x) (canonRep_in_coset G N y))).symm

private def quotReps (G : FinGrp) (N : NormalSubgroup G) : List (Fin G.order) :=
  (List.finRange G.order).filter (fun x => decide (canonRep G N x = x))

private theorem mem_quotReps_iff {G : FinGrp} {N : NormalSubgroup G} (x : Fin G.order) :
    x ∈ quotReps G N ↔ canonRep G N x = x := by
  simp [quotReps, List.mem_filter, List.mem_finRange]

private theorem quotReps_nodup (G : FinGrp) (N : NormalSubgroup G) : (quotReps G N).Nodup :=
  (nodup_finRange G.order).filter _

private theorem quotReps_pos (G : FinGrp) (N : NormalSubgroup G) : 0 < (quotReps G N).length := by
  have hmem : canonRep G N G.one ∈ quotReps G N :=
    (mem_quotReps_iff _).mpr (canonRep_idem G N G.one)
  exact List.length_pos_of_mem hmem

/-- Quotient group `G / N` carried by `Fin (quotReps G N).length`. -/
private def QuotFinGrp (G : FinGrp) (N : NormalSubgroup G) : FinGrp where
  order := (quotReps G N).length
  order_pos := quotReps_pos G N
  one := indexOfFin (canonRep G N G.one) (quotReps G N)
    ((mem_quotReps_iff _).mpr (canonRep_idem G N G.one))
  mul a b :=
    let xa := (quotReps G N)[a.val]'a.isLt
    let xb := (quotReps G N)[b.val]'b.isLt
    indexOfFin (canonRep G N (G.mul xa xb)) (quotReps G N)
      ((mem_quotReps_iff _).mpr (canonRep_idem G N _))
  inv a :=
    let xa := (quotReps G N)[a.val]'a.isLt
    indexOfFin (canonRep G N (G.inv xa)) (quotReps G N)
      ((mem_quotReps_iff _).mpr (canonRep_idem G N _))
  mul_assoc a b c := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin, getElem_indexOfFin]
    have ha : canonRep G N ((quotReps G N)[a.val]'a.isLt) = (quotReps G N)[a.val]'a.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem a.isLt)
    have hc : canonRep G N ((quotReps G N)[c.val]'c.isLt) = (quotReps G N)[c.val]'c.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem c.isLt)
    have hl : canonRep G N (G.mul (canonRep G N (G.mul ((quotReps G N)[a.val]'a.isLt) ((quotReps G N)[b.val]'b.isLt)))
        ((quotReps G N)[c.val]'c.isLt)) =
        canonRep G N (G.mul (G.mul ((quotReps G N)[a.val]'a.isLt) ((quotReps G N)[b.val]'b.isLt))
        ((quotReps G N)[c.val]'c.isLt)) := by
      have h1 := canonRep_mul G N (G.mul ((quotReps G N)[a.val]'a.isLt) ((quotReps G N)[b.val]'b.isLt))
        ((quotReps G N)[c.val]'c.isLt)
      rw [hc] at h1
      exact h1
    have hr : canonRep G N (G.mul ((quotReps G N)[a.val]'a.isLt)
        (canonRep G N (G.mul ((quotReps G N)[b.val]'b.isLt) ((quotReps G N)[c.val]'c.isLt)))) =
        canonRep G N (G.mul ((quotReps G N)[a.val]'a.isLt)
        (G.mul ((quotReps G N)[b.val]'b.isLt) ((quotReps G N)[c.val]'c.isLt))) := by
      have h1 := canonRep_mul G N ((quotReps G N)[a.val]'a.isLt)
        (G.mul ((quotReps G N)[b.val]'b.isLt) ((quotReps G N)[c.val]'c.isLt))
      rw [ha] at h1
      exact h1
    rw [hl, hr, G.mul_assoc]
  one_mul a := by
    dsimp only
    have h2 := indexOfFin_getElem_of_nodup (quotReps_nodup G N) a (List.getElem_mem a.isLt)
    refine (indexOfFin_eq_of_eq _ (List.getElem_mem a.isLt) ?_).trans h2
    rw [getElem_indexOfFin]
    have ha : canonRep G N ((quotReps G N)[a.val]'a.isLt) = (quotReps G N)[a.val]'a.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem a.isLt)
    have h1 := canonRep_mul G N G.one ((quotReps G N)[a.val]'a.isLt)
    rw [ha, G.one_mul, ha] at h1
    exact h1
  mul_one a := by
    dsimp only
    have h2 := indexOfFin_getElem_of_nodup (quotReps_nodup G N) a (List.getElem_mem a.isLt)
    refine (indexOfFin_eq_of_eq _ (List.getElem_mem a.isLt) ?_).trans h2
    rw [getElem_indexOfFin]
    have ha : canonRep G N ((quotReps G N)[a.val]'a.isLt) = (quotReps G N)[a.val]'a.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem a.isLt)
    have h1 := canonRep_mul G N ((quotReps G N)[a.val]'a.isLt) G.one
    rw [ha, G.mul_one, ha] at h1
    exact h1
  inv_mul a := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin]
    have ha : canonRep G N ((quotReps G N)[a.val]'a.isLt) = (quotReps G N)[a.val]'a.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem a.isLt)
    have h1 := canonRep_mul G N (G.inv ((quotReps G N)[a.val]'a.isLt)) ((quotReps G N)[a.val]'a.isLt)
    rw [ha, G.inv_mul] at h1
    exact h1
  mul_inv a := by
    dsimp only
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin]
    have ha : canonRep G N ((quotReps G N)[a.val]'a.isLt) = (quotReps G N)[a.val]'a.isLt :=
      (mem_quotReps_iff _).mp (List.getElem_mem a.isLt)
    have h1 := canonRep_mul G N ((quotReps G N)[a.val]'a.isLt) (G.inv ((quotReps G N)[a.val]'a.isLt))
    rw [ha, G.mul_inv] at h1
    exact h1

private def quotProj (G : FinGrp) (N : NormalSubgroup G) : GrpHom G (QuotFinGrp G N) where
  toFun x := indexOfFin (canonRep G N x) (quotReps G N)
    ((mem_quotReps_iff _).mpr (canonRep_idem G N x))
  map_mul a b := by
    dsimp only [QuotFinGrp]
    apply indexOfFin_eq_of_eq
    rw [getElem_indexOfFin, getElem_indexOfFin, canonRep_mul]

private theorem quotProj_surj (G : FinGrp) (N : NormalSubgroup G) :
    ∀ q, ∃ g, (quotProj G N).toFun g = q := by
  intro q
  refine ⟨(quotReps G N)[q.val]'q.isLt, ?_⟩
  dsimp only [quotProj]
  have hq : canonRep G N ((quotReps G N)[q.val]'q.isLt) = (quotReps G N)[q.val]'q.isLt :=
    (mem_quotReps_iff _).mp (List.getElem_mem q.isLt)
  exact (indexOfFin_eq_of_eq _ (List.getElem_mem q.isLt) hq).trans
    (indexOfFin_getElem_of_nodup (quotReps_nodup G N) q (List.getElem_mem q.isLt))

private theorem quotProj_eq_one_iff (G : FinGrp) (N : NormalSubgroup G) (g : Fin G.order) :
    (quotProj G N).toFun g = (QuotFinGrp G N).one ↔ N.mem g = true := by
  constructor
  · intro h
    have hL : (quotReps G N)[((quotProj G N).toFun g).val]'((quotProj G N).toFun g).isLt =
        canonRep G N g := getElem_indexOfFin _ (quotReps G N) _
    have hR : (quotReps G N)[((QuotFinGrp G N).one).val]'((QuotFinGrp G N).one).isLt =
        canonRep G N G.one := getElem_indexOfFin _ (quotReps G N) _
    have hget : canonRep G N g = canonRep G N G.one :=
      hL.symm.trans ((congrArg (fun idx : Fin (QuotFinGrp G N).order =>
        (quotReps G N)[idx.val]'idx.isLt) h).trans hR)
    have heq := (canonRep_eq_iff G N G.one g).mp hget.symm
    rw [grp_inv_one, G.one_mul] at heq
    exact heq
  · intro hg
    have hcr : canonRep G N g = canonRep G N G.one :=
      ((canonRep_eq_iff G N G.one g).mpr (by rw [grp_inv_one, G.one_mul]; exact hg)).symm
    dsimp only [quotProj, QuotFinGrp]
    exact indexOfFin_eq_of_eq _ _ hcr

private def subQuotSES (G : FinGrp) (N : NormalSubgroup G) :
    ShortExactSeq (SubFinGrp G N) G (QuotFinGrp G N) where
  i := subIncl G N
  p := quotProj G N
  i_inj := subIncl_inj G N
  p_surj := quotProj_surj G N
  exact g := by
    rw [quotProj_eq_one_iff]
    constructor
    · exact subIncl_surj_mem G N g
    · rintro ⟨x, rfl⟩; exact subIncl_mem G N x

/-! ## Section 3: Constructive Maximal Normal Subgroups & Composition Series Existence -/

private def allBoolFns : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let prev := allBoolFns n
    prev.map (fun f i => if hi : i.val < n then f ⟨i.val, hi⟩ else false) ++
    prev.map (fun f i => if hi : i.val < n then f ⟨i.val, hi⟩ else true)

private theorem mem_allBoolFns : ∀ {n : Nat} (f : Fin n → Bool), f ∈ allBoolFns n
  | 0, f => by
    have heq : f = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [heq]; exact List.mem_cons_self ..
  | n + 1, f => by
    let f' : Fin n → Bool := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hf' : f' ∈ allBoolFns n := mem_allBoolFns f'
    dsimp only [allBoolFns]
    rw [List.mem_append]
    cases hlast : f ⟨n, Nat.lt_succ_self n⟩
    · left
      rw [List.mem_map]
      refine ⟨f', hf', funext (fun i => ?_)⟩
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte, f']
      · simp only [hi, ↓reduceDIte]
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by show i.val = n; have := i.isLt; omega)
        rw [heq, hlast]
    · right
      rw [List.mem_map]
      refine ⟨f', hf', funext (fun i => ?_)⟩
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte, f']
      · simp only [hi, ↓reduceDIte]
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by show i.val = n; have := i.isLt; omega)
        rw [heq, hlast]

private def isNormalBool (G : FinGrp) (f : Fin G.order → Bool) : Bool :=
  f G.one &&
  (List.finRange G.order).all (fun a =>
    (List.finRange G.order).all (fun b => !f a || !f b || f (G.mul a b))) &&
  (List.finRange G.order).all (fun a => !f a || f (G.inv a)) &&
  (List.finRange G.order).all (fun g =>
    (List.finRange G.order).all (fun a => !f a || f (G.mul (G.mul g a) (G.inv g))))

private def isProperBool (G : FinGrp) (f : Fin G.order → Bool) : Bool :=
  (List.finRange G.order).any (fun x => !f x)

private theorem isNormalBool_true_iff (G : FinGrp) (f : Fin G.order → Bool) :
    isNormalBool G f = true ↔
      (f G.one = true ∧
       (∀ a b, f a = true → f b = true → f (G.mul a b) = true) ∧
       (∀ a, f a = true → f (G.inv a) = true) ∧
       (∀ g a, f a = true → f (G.mul (G.mul g a) (G.inv g)) = true)) := by
  simp only [isNormalBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨h1, hmul⟩, hinv⟩, hconj⟩
    refine ⟨h1, fun a b ha hb => ?_, fun a ha => ?_, fun g a ha => ?_⟩
    · rcases hmul a b with (h | h) | h
      · rw [ha] at h; cases h
      · rw [hb] at h; cases h
      · exact h
    · rcases hinv a with h | h
      · rw [ha] at h; cases h
      · exact h
    · rcases hconj g a with h | h
      · rw [ha] at h; cases h
      · exact h
  · rintro ⟨h1, hmul, hinv, hconj⟩
    refine ⟨⟨⟨h1, fun a b => ?_⟩, fun a => ?_⟩, fun g a => ?_⟩
    · cases ha : f a
      · exact Or.inl (Or.inl rfl)
      · cases hb : f b
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (hmul a b ha hb)
    · cases ha : f a
      · exact Or.inl rfl
      · exact Or.inr (hinv a ha)
    · cases ha : f a
      · exact Or.inl rfl
      · exact Or.inr (hconj g a ha)

private theorem isProperBool_true_iff (G : FinGrp) (f : Fin G.order → Bool) :
    isProperBool G f = true ↔ ∃ x, f x = false := by
  simp [isProperBool, List.any_eq_true, List.mem_finRange]

private def boolCard {n : Nat} (f : Fin n → Bool) : Nat :=
  ((List.finRange n).filter (fun x => f x)).length

private def maxByCard {n : Nat} : List (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | [], best => best
  | f :: rest, best =>
    if boolCard best < boolCard f then maxByCard rest f else maxByCard rest best

private theorem maxByCard_mem {n : Nat} :
    ∀ (l : List (Fin n → Bool)) (best : Fin n → Bool),
      maxByCard l best = best ∨ maxByCard l best ∈ l
  | [], _ => Or.inl rfl
  | f :: rest, best => by
    dsimp only [maxByCard]
    by_cases h : boolCard best < boolCard f
    · simp only [h, ↓reduceIte]
      rcases maxByCard_mem rest f with heq | hmem
      · rw [heq]; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem f hmem)
    · simp only [h, ↓reduceIte]
      rcases maxByCard_mem rest best with heq | hmem
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem f hmem)

private theorem maxByCard_ge {n : Nat} :
    ∀ (l : List (Fin n → Bool)) (best : Fin n → Bool),
      boolCard best ≤ boolCard (maxByCard l best) ∧
      ∀ f ∈ l, boolCard f ≤ boolCard (maxByCard l best)
  | [], best => ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | f :: rest, best => by
    dsimp only [maxByCard]
    by_cases h : boolCard best < boolCard f
    · simp only [h, ↓reduceIte]
      have ⟨h1, h2⟩ := maxByCard_ge rest f
      refine ⟨Nat.le_trans (Nat.le_of_lt h) h1, fun g hg => ?_⟩
      cases hg with
      | head => exact h1
      | tail _ hm => exact h2 g hm
    · simp only [h, ↓reduceIte]
      have ⟨h1, h2⟩ := maxByCard_ge rest best
      refine ⟨h1, fun g hg => ?_⟩
      cases hg with
      | head => exact Nat.le_trans (Nat.le_of_not_lt h) h1
      | tail _ hm => exact h2 g hm

private theorem boolCard_lt_of_strict_sub {n : Nat} {f g : Fin n → Bool}
    (hsub : ∀ x, f x = true → g x = true) (x0 : Fin n) (hf0 : f x0 = false) (hg0 : g x0 = true) :
    boolCard f < boolCard g := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (l.filter f).length ≤ (l.filter g).length ∧
      (x0 ∈ l → (l.filter f).length < (l.filter g).length) := by
    intro l hnd
    induction l with
    | nil => exact ⟨Nat.le_refl 0, fun h => False.elim (List.not_mem_nil h)⟩
    | cons a rest ih =>
      have ⟨h1, h2⟩ := ih (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons]
      cases hfa : f a <;> cases hga : g a
      · exact ⟨h1, fun hm => by
          cases hm with
          | head => rw [hg0] at hga; cases hga
          | tail _ hr => exact h2 hr⟩
      · exact ⟨Nat.le_succ_of_le h1, fun _ => Nat.lt_succ_of_le h1⟩
      · exfalso
        have := hsub a hfa
        rw [hga] at this; cases this
      · exact ⟨Nat.succ_le_succ h1, fun hm => by
          cases hm with
          | head => rw [hf0] at hfa; cases hfa
          | tail _ hr => exact Nat.succ_lt_succ (h2 hr)⟩
  exact (haux (List.finRange n) (nodup_finRange n)).2 (List.mem_finRange x0)

private def pullbackNormal {G Q : FinGrp} (p : GrpHom G Q) (K : NormalSubgroup Q) :
    NormalSubgroup G where
  mem g := K.mem (p.toFun g)
  mem_one := by rw [hom_map_one]; exact K.mem_one
  mem_mul a b ha hb := by rw [p.map_mul]; exact K.mem_mul _ _ ha hb
  mem_inv a ha := by rw [hom_map_inv]; exact K.mem_inv _ ha
  mem_conj g a ha := by rw [p.map_mul, p.map_mul, hom_map_inv]; exact K.mem_conj _ _ ha

/-- Constructive existence of a maximal proper normal subgroup for any `G` with `1 < G.order`. -/
private def maximalNormal (G : FinGrp) (hG : 1 < G.order) :
    { M : NormalSubgroup G // IsSimple (QuotFinGrp G M) } := by
  let trivFn : Fin G.order → Bool := fun x => decide (x = G.one)
  have htriv_norm : isNormalBool G trivFn = true := (isNormalBool_true_iff G trivFn).mpr
    ⟨decide_eq_true rfl,
     fun a b ha hb => decide_eq_true (by rw [of_decide_eq_true ha, of_decide_eq_true hb, G.one_mul]),
     fun a ha => decide_eq_true (by rw [of_decide_eq_true ha, grp_inv_one]),
     fun g a ha => decide_eq_true (by rw [of_decide_eq_true ha, G.mul_one, G.mul_inv])⟩
  have htriv_prop : isProperBool G trivFn = true := (isProperBool_true_iff G trivFn).mpr (by
    by_cases h0 : (⟨0, G.order_pos⟩ : Fin G.order) = G.one
    · refine ⟨⟨1, hG⟩, decide_eq_false (fun h1 => ?_)⟩
      have : (0 : Nat) = 1 := congrArg Fin.val (h0.trans h1.symm)
      omega
    · exact ⟨⟨0, G.order_pos⟩, decide_eq_false h0⟩)
  let cands := (allBoolFns G.order).filter (fun f => isNormalBool G f && isProperBool G f)
  let best := maxByCard cands trivFn
  have hbest_ok : isNormalBool G best = true ∧ isProperBool G best = true := by
    rcases maxByCard_mem cands trivFn with heq | hmem
    · change isNormalBool G (maxByCard cands trivFn) = true ∧
          isProperBool G (maxByCard cands trivFn) = true
      rw [heq]; exact ⟨htriv_norm, htriv_prop⟩
    · have hf := (List.mem_filter.mp hmem).2
      exact Bool.and_eq_true_iff.mp hf
  have hnorm_props := (isNormalBool_true_iff G best).mp hbest_ok.1
  let M : NormalSubgroup G :=
    { mem := best
      mem_one := hnorm_props.1
      mem_mul := hnorm_props.2.1
      mem_inv := hnorm_props.2.2.1
      mem_conj := hnorm_props.2.2.2 }
  refine ⟨M, ?_, ?_⟩
  · rcases (isProperBool_true_iff G best).mp hbest_ok.2 with ⟨x0, hx0⟩
    have hq_ne : (quotProj G M).toFun x0 ≠ (QuotFinGrp G M).one := fun heq => by
      have := (quotProj_eq_one_iff G M x0).mp heq
      change best x0 = true at this
      rw [hx0] at this; cases this
    match Nat.lt_or_ge 1 (QuotFinGrp G M).order with
    | Or.inl hgt => exact hgt
    | Or.inr hle =>
      exfalso
      have h1 : (QuotFinGrp G M).order = 1 := by have := (QuotFinGrp G M).order_pos; omega
      have ha := ((quotProj G M).toFun x0).isLt
      have hb := ((QuotFinGrp G M).one).isLt
      exact hq_ne (Fin.ext (by omega))
  · intro K
    let pb := pullbackNormal (quotProj G M) K
    cases hfull : (List.finRange G.order).all (fun g => pb.mem g)
    · left
      intro q hKq
      rcases quotProj_surj G M q with ⟨g, rfl⟩
      have hpb_norm : isNormalBool G pb.mem = true := (isNormalBool_true_iff G pb.mem).mpr
        ⟨pb.mem_one, pb.mem_mul, pb.mem_inv, pb.mem_conj⟩
      have hpb_prop : isProperBool G pb.mem = true := (isProperBool_true_iff G pb.mem).mpr (by
        cases hex : (List.finRange G.order).any (fun x => !pb.mem x)
        · exfalso
          have hall : (List.finRange G.order).all (fun x => pb.mem x) = true := by
            rw [List.all_eq_true]
            intro x hx
            cases hpx : pb.mem x
            · have htr : (List.finRange G.order).any (fun y => !pb.mem y) = true :=
                List.any_eq_true.mpr ⟨x, hx, by simp [hpx]⟩
              rw [htr] at hex; cases hex
            · rfl
          rw [hall] at hfull; cases hfull
        · rcases List.any_eq_true.mp hex with ⟨x, _, hx⟩
          exact ⟨x, by simpa using hx⟩)
      have hpb_in : pb.mem ∈ cands := List.mem_filter.mpr
        ⟨mem_allBoolFns pb.mem, Bool.and_eq_true_iff.mpr ⟨hpb_norm, hpb_prop⟩⟩
      have hle : boolCard pb.mem ≤ boolCard best := (maxByCard_ge cands trivFn).2 pb.mem hpb_in
      have hsub : ∀ x, best x = true → pb.mem x = true := fun x hx => by
        dsimp only [pb, pullbackNormal]
        rw [(quotProj_eq_one_iff G M x).mpr hx]
        exact K.mem_one
      cases hbg : best g
      · exfalso
        have hlt := boolCard_lt_of_strict_sub hsub g hbg hKq
        omega
      · exact (quotProj_eq_one_iff G M g).mpr hbg
    · right
      intro q
      rcases quotProj_surj G M q with ⟨g, rfl⟩
      exact List.all_eq_true.mp hfull g (List.mem_finRange g)

private def compSeriesAux : ∀ (bound : Nat) (G : FinGrp), G.order ≤ bound → CompSeries G
  | 0, G, h => False.elim (by have := G.order_pos; omega)
  | bound + 1, G, h =>
    if h1 : G.order = 1 then
      CompSeries.trivial h1
    else
      have hgt : 1 < G.order := by have := G.order_pos; omega
      let ⟨M, hQ⟩ := maximalNormal G hgt
      let ses := subQuotSES G M
      have hlt : (SubFinGrp G M).order < G.order := ses_order_lt ses hQ.1
      CompSeries.step ses hQ (compSeriesAux bound (SubFinGrp G M) (by omega))

private def compSeriesOf (G : FinGrp) : CompSeries G :=
  compSeriesAux G.order G (Nat.le_refl G.order)

/-! ## Section 4: Jordan–Hölder Theorem (`IsoPerm`) -/

private def sesTransportMid {N G1 G2 Q : FinGrp} (e : GrpIso G1 G2)
    (ses : ShortExactSeq N G1 Q) : ShortExactSeq N G2 Q where
  i := grpHomComp e.toHom ses.i
  p := grpHomComp ses.p e.invHom
  i_inj x y h := ses.i_inj x y (by
    have := congrArg e.invHom.toFun h
    dsimp only [grpHomComp] at this
    rw [e.left_inv, e.left_inv] at this; exact this)
  p_surj q := by
    rcases ses.p_surj q with ⟨g, rfl⟩
    exact ⟨e.toHom.toFun g, by dsimp only [grpHomComp]; rw [e.left_inv]⟩
  exact g := by
    dsimp only [grpHomComp]
    rw [ses.exact]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn, e.right_inv]⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [← hn, e.left_inv]⟩

private def compSeriesTransport {G1 G2 : FinGrp} (e : GrpIso G1 G2) :
    (s : CompSeries G1) → { s' : CompSeries G2 // s'.factors = s.factors }
  | .trivial h => ⟨.trivial ((grpIso_order_eq e).symm.trans h), rfl⟩
  | .step ses hQ rest => ⟨.step (sesTransportMid e ses) hQ rest, rfl⟩

private def sesKerIso {N G Q : FinGrp} (ses : ShortExactSeq N G Q) :
    GrpIso N (SubFinGrp G (kerNormal ses.p)) := by
  let f : GrpHom N (SubFinGrp G (kerNormal ses.p)) :=
    { toFun := fun n =>
        indexOfFin (ses.i.toFun n) (subElems G (kerNormal ses.p))
          ((mem_subElems_iff _).mpr (decide_eq_true ((ses.exact _).mpr ⟨n, rfl⟩)))
      map_mul := fun a b => by
        dsimp only [SubFinGrp]
        apply indexOfFin_eq_of_eq
        rw [getElem_indexOfFin, getElem_indexOfFin, ses.i.map_mul] }
  apply grpIsoOfBij f
  · intro x y h
    have hget := congrArg (fun idx : Fin (subElems G (kerNormal ses.p)).length =>
      (subElems G (kerNormal ses.p))[idx.val]'idx.isLt) h
    dsimp only [f] at hget
    rw [getElem_indexOfFin, getElem_indexOfFin] at hget
    exact ses.i_inj x y hget
  · intro y
    have hy : (kerNormal ses.p).mem ((subElems G (kerNormal ses.p))[y.val]'y.isLt) = true :=
      (mem_subElems_iff _).mp (List.getElem_mem y.isLt)
    rcases (ses.exact _).mp (of_decide_eq_true hy) with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    dsimp only [f]
    have h2 := indexOfFin_getElem_of_nodup (subElems_nodup G (kerNormal ses.p)) y (List.getElem_mem y.isLt)
    rw [← h2]
    congr 1

private def normalInter (G : FinGrp) (K1 K2 : NormalSubgroup G) : NormalSubgroup G where
  mem g := K1.mem g && K2.mem g
  mem_one := by rw [K1.mem_one, K2.mem_one]; rfl
  mem_mul a b ha hb := by
    have ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp ha
    have ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.mp hb
    rw [K1.mem_mul a b ha1 hb1, K2.mem_mul a b ha2 hb2]; rfl
  mem_inv a ha := by
    have ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp ha
    rw [K1.mem_inv a ha1, K2.mem_inv a ha2]; rfl
  mem_conj g a ha := by
    have ⟨ha1, ha2⟩ := Bool.and_eq_true_iff.mp ha
    rw [K1.mem_conj g a ha1, K2.mem_conj g a ha2]; rfl

private def normalProd (G : FinGrp) (K1 K2 : NormalSubgroup G) : NormalSubgroup G where
  mem g := (List.finRange G.order).any (fun x => K1.mem x && K2.mem (G.mul (G.inv x) g))
  mem_one := by
    rw [List.any_eq_true]
    exact ⟨G.one, List.mem_finRange _, by
      rw [grp_inv_one, G.one_mul, K1.mem_one, K2.mem_one]; rfl⟩
  mem_mul a b ha hb := by
    rw [List.any_eq_true] at ha hb ⊢
    rcases ha with ⟨x1, _, h1⟩
    rcases hb with ⟨x2, _, h2⟩
    have ⟨hx1, hy1⟩ := Bool.and_eq_true_iff.mp h1
    have ⟨hx2, hy2⟩ := Bool.and_eq_true_iff.mp h2
    let y1 := G.mul (G.inv x1) a
    let y2 := G.mul (G.inv x2) b
    have hx2' := K1.mem_conj y1 x2 hx2
    refine ⟨G.mul x1 (G.mul (G.mul y1 x2) (G.inv y1)), List.mem_finRange _, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨K1.mem_mul _ _ hx1 hx2', ?_⟩
    have heq : G.mul (G.inv (G.mul x1 (G.mul (G.mul y1 x2) (G.inv y1)))) (G.mul a b) =
        G.mul y1 y2 := by
      have ha_eq : a = G.mul x1 y1 := by
        dsimp only [y1]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      have hb_eq : b = G.mul x2 y2 := by
        dsimp only [y2]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      apply grp_cancel_left G (a := G.mul x1 (G.mul (G.mul y1 x2) (G.inv y1)))
      rw [← G.mul_assoc, G.mul_inv, G.one_mul, ha_eq, hb_eq]
      rw [G.mul_assoc x1 (G.mul (G.mul y1 x2) (G.inv y1)) (G.mul y1 y2)]
      rw [G.mul_assoc (G.mul y1 x2) (G.inv y1) (G.mul y1 y2)]
      rw [← G.mul_assoc (G.inv y1) y1 y2, G.inv_mul, G.one_mul]
      rw [G.mul_assoc x1 y1 (G.mul x2 y2), G.mul_assoc y1 x2 y2]
    rw [heq]
    exact K2.mem_mul y1 y2 hy1 hy2
  mem_inv a ha := by
    rw [List.any_eq_true] at ha ⊢
    rcases ha with ⟨x, _, h⟩
    have ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    let y := G.mul (G.inv x) a
    refine ⟨G.mul (G.mul (G.inv y) (G.inv x)) (G.inv (G.inv y)), List.mem_finRange _, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨K1.mem_conj (G.inv y) (G.inv x) (K1.mem_inv x hx), ?_⟩
    have heq : G.mul (G.inv (G.mul (G.mul (G.inv y) (G.inv x)) (G.inv (G.inv y)))) (G.inv a) =
        G.inv y := by
      have ha_eq : a = G.mul x y := by
        dsimp only [y]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      apply grp_cancel_left G (a := G.mul (G.mul (G.inv y) (G.inv x)) (G.inv (G.inv y)))
      rw [← G.mul_assoc, G.mul_inv, G.one_mul, ha_eq, grp_inv_mul_rev, grp_inv_inv]
      rw [G.mul_assoc (G.mul (G.inv y) (G.inv x)) y (G.inv y), G.mul_inv, G.mul_one]
    rw [heq]
    exact K2.mem_inv y hy
  mem_conj g a ha := by
    rw [List.any_eq_true] at ha ⊢
    rcases ha with ⟨x, _, h⟩
    have ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    let y := G.mul (G.inv x) a
    refine ⟨G.mul (G.mul g x) (G.inv g), List.mem_finRange _, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨K1.mem_conj g x hx, ?_⟩
    have heq : G.mul (G.inv (G.mul (G.mul g x) (G.inv g))) (G.mul (G.mul g a) (G.inv g)) =
        G.mul (G.mul g y) (G.inv g) := by
      have ha_eq : a = G.mul x y := by
        dsimp only [y]; rw [← G.mul_assoc, G.mul_inv, G.one_mul]
      apply grp_cancel_left G (a := G.mul (G.mul g x) (G.inv g))
      rw [← G.mul_assoc, G.mul_inv, G.one_mul, ha_eq]
      rw [G.mul_assoc (G.mul g x) (G.inv g) (G.mul (G.mul g y) (G.inv g))]
      rw [← G.mul_assoc (G.inv g) (G.mul g y) (G.inv g), ← G.mul_assoc (G.inv g) g y,
        G.inv_mul, G.one_mul, ← G.mul_assoc (G.mul g x) y (G.inv g), G.mul_assoc g x y]
    rw [heq]
    exact K2.mem_conj g y hy

private def imageNormal {G Q : FinGrp} (p : GrpHom G Q) (hp : ∀ q, ∃ g, p.toFun g = q)
    (M : NormalSubgroup G) : NormalSubgroup Q where
  mem q := (List.finRange G.order).any (fun g => M.mem g && decide (p.toFun g = q))
  mem_one := by
    rw [List.any_eq_true]
    exact ⟨G.one, List.mem_finRange _, by rw [M.mem_one, decide_eq_true (hom_map_one p)]; rfl⟩
  mem_mul a b ha hb := by
    rw [List.any_eq_true] at ha hb ⊢
    rcases ha with ⟨g1, _, h1⟩
    rcases hb with ⟨g2, _, h2⟩
    have ⟨hm1, hp1⟩ := Bool.and_eq_true_iff.mp h1
    have ⟨hm2, hp2⟩ := Bool.and_eq_true_iff.mp h2
    refine ⟨G.mul g1 g2, List.mem_finRange _, ?_⟩
    rw [M.mem_mul g1 g2 hm1 hm2,
      decide_eq_true (by rw [p.map_mul, of_decide_eq_true hp1, of_decide_eq_true hp2])]; rfl
  mem_inv a ha := by
    rw [List.any_eq_true] at ha ⊢
    rcases ha with ⟨g, _, h⟩
    have ⟨hm, hpg⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨G.inv g, List.mem_finRange _, ?_⟩
    rw [M.mem_inv g hm,
      decide_eq_true (by rw [hom_map_inv, of_decide_eq_true hpg])]; rfl
  mem_conj q a ha := by
    rw [List.any_eq_true] at ha ⊢
    rcases ha with ⟨g, _, h⟩
    rcases hp q with ⟨g0, rfl⟩
    have ⟨hm, hpg⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨G.mul (G.mul g0 g) (G.inv g0), List.mem_finRange _, ?_⟩
    rw [M.mem_conj g0 g hm,
      decide_eq_true (by rw [p.map_mul, p.map_mul, hom_map_inv, of_decide_eq_true hpg])]; rfl

private theorem ker_maximal_of_simple {G Q : FinGrp} (p : GrpHom G Q)
    (hp : ∀ q, ∃ g, p.toFun g = q) (hQ : IsSimple Q)
    (M : NormalSubgroup G) (hsub : ∀ g, (kerNormal p).mem g = true → M.mem g = true) :
    (∀ g, M.mem g = true → (kerNormal p).mem g = true) ∨ (∀ g, M.mem g = true) := by
  let img := imageNormal p hp M
  rcases hQ.2 img with htriv | hfull
  · left
    intro g hg
    have hmem : img.mem (p.toFun g) = true := by
      dsimp only [img, imageNormal]
      rw [List.any_eq_true]
      exact ⟨g, List.mem_finRange _, by rw [hg, decide_eq_true rfl]; rfl⟩
    exact decide_eq_true (htriv (p.toFun g) hmem)
  · right
    intro g
    have hmem := hfull (p.toFun g)
    dsimp only [img, imageNormal] at hmem
    rw [List.any_eq_true] at hmem
    rcases hmem with ⟨g1, _, h1⟩
    have ⟨hm1, hpg1⟩ := Bool.and_eq_true_iff.mp h1
    have hker : (kerNormal p).mem (G.mul (G.inv g1) g) = true := decide_eq_true (by
      rw [p.map_mul, hom_map_inv, of_decide_eq_true hpg1, Q.inv_mul])
    have hm2 := hsub _ hker
    have hprod := M.mem_mul g1 (G.mul (G.inv g1) g) hm1 hm2
    rw [← G.mul_assoc, G.mul_inv, G.one_mul] at hprod
    exact hprod

private def secondIsoSES {N1 N2 G Q1 Q2 : FinGrp}
    (ses1 : ShortExactSeq N1 G Q1) (ses2 : ShortExactSeq N2 G Q2)
    (hQ1 : IsSimple Q1)
    (hnot : ∃ g, (kerNormal ses2.p).mem g = true ∧ (kerNormal ses1.p).mem g = false) :
    ShortExactSeq (SubFinGrp G (normalInter G (kerNormal ses1.p) (kerNormal ses2.p))) N2 Q1 := by
  let K1 := kerNormal ses1.p
  let K2 := kerNormal ses2.p
  let I := normalInter G K1 K2
  have hprod_full : ∀ g, (normalProd G K1 K2).mem g = true := by
    have hsub : ∀ g, K1.mem g = true → (normalProd G K1 K2).mem g = true := fun g hg => by
      dsimp only [normalProd]; rw [List.any_eq_true]
      exact ⟨g, List.mem_finRange _, by rw [hg, G.inv_mul, K2.mem_one]; rfl⟩
    rcases ker_maximal_of_simple ses1.p ses1.p_surj hQ1 (normalProd G K1 K2) hsub with hle | hfull
    · exfalso
      rcases hnot with ⟨g0, hg0_2, hg0_1⟩
      have hg0_prod : (normalProd G K1 K2).mem g0 = true := by
        dsimp only [normalProd]; rw [List.any_eq_true]
        exact ⟨G.one, List.mem_finRange _, by rw [K1.mem_one, grp_inv_one, G.one_mul, hg0_2]; rfl⟩
      have := hle g0 hg0_prod
      rw [hg0_1] at this; cases this
    · exact hfull
  let e2 := sesKerIso ses2
  let inclI : GrpHom (SubFinGrp G I) (SubFinGrp G K2) :=
    { toFun := fun x =>
        indexOfFin ((subIncl G I).toFun x) (subElems G K2)
          ((mem_subElems_iff _).mpr (Bool.and_eq_true_iff.mp (subIncl_mem G I x)).2)
      map_mul := fun a b => by
        apply indexOfFin_eq_of_eq
        rw [(subIncl G I).map_mul]
        dsimp only [SubFinGrp]
        rw [getElem_indexOfFin, getElem_indexOfFin] }
  let iI : GrpHom (SubFinGrp G I) N2 := grpHomComp e2.invHom inclI
  let p1_on_N2 : GrpHom N2 Q1 := grpHomComp ses1.p ses2.i
  have hiI_eq : ∀ x, ses2.i.toFun (iI.toFun x) = (subIncl G I).toFun x := by
    intro x
    have h1 : e2.toHom.toFun (iI.toFun x) = inclI.toFun x := e2.right_inv (inclI.toFun x)
    have hL : (subIncl G K2).toFun (e2.toHom.toFun (iI.toFun x)) = ses2.i.toFun (iI.toFun x) :=
      getElem_indexOfFin _ (subElems G K2) _
    have hR : (subIncl G K2).toFun (inclI.toFun x) = (subIncl G I).toFun x :=
      getElem_indexOfFin _ (subElems G K2) _
    exact hL.symm.trans ((congrArg (subIncl G K2).toFun h1).trans hR)
  refine { i := iI, p := p1_on_N2, i_inj := ?_, p_surj := ?_, exact := ?_ }
  · intro x y h
    apply subIncl_inj G I
    rw [← hiI_eq x, ← hiI_eq y, h]
  · intro q
    rcases ses1.p_surj q with ⟨g, rfl⟩
    have hg := hprod_full g
    dsimp only [normalProd] at hg
    rw [List.any_eq_true] at hg
    rcases hg with ⟨x1, _, h1⟩
    have ⟨hx1, hx2⟩ := Bool.and_eq_true_iff.mp h1
    rcases (ses2.exact _).mp (of_decide_eq_true hx2) with ⟨n2, hn2⟩
    refine ⟨n2, ?_⟩
    dsimp only [p1_on_N2, grpHomComp]
    rw [hn2, ses1.p.map_mul, hom_map_inv, of_decide_eq_true hx1, grp_inv_one, Q1.one_mul]
  · intro n2
    dsimp only [p1_on_N2, grpHomComp]
    constructor
    · intro hp1
      have hmemI : I.mem (ses2.i.toFun n2) = true := Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true hp1, decide_eq_true ((ses2.exact _).mpr ⟨n2, rfl⟩)⟩
      rcases subIncl_surj_mem G I (ses2.i.toFun n2) hmemI with ⟨x, hx⟩
      refine ⟨x, ses2.i_inj _ _ ?_⟩
      rw [hiI_eq, hx]
    · rintro ⟨x, rfl⟩
      rw [hiI_eq]
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (subIncl_mem G I x)).1

private def firstIsoOfSameKer {N1 N2 G Q1 Q2 : FinGrp}
    (ses1 : ShortExactSeq N1 G Q1) (ses2 : ShortExactSeq N2 G Q2)
    (hsame : ∀ g, (kerNormal ses1.p).mem g = (kerNormal ses2.p).mem g) : GrpIso Q1 Q2 := by
  let fFun : Fin Q1.order → Fin Q2.order := fun q1 =>
    ses2.p.toFun (findFin (fun g => decide (ses1.p.toFun g = q1)) (by
      rcases ses1.p_surj q1 with ⟨g, hg⟩; exact ⟨g, decide_eq_true hg⟩)).val
  have hwd : ∀ g1 g2, ses1.p.toFun g1 = ses1.p.toFun g2 → ses2.p.toFun g1 = ses2.p.toFun g2 := by
    intro g1 g2 h
    have hk1 : (kerNormal ses1.p).mem (G.mul (G.inv g1) g2) = true := decide_eq_true (by
      rw [ses1.p.map_mul, hom_map_inv, h, Q1.inv_mul])
    have hk2 : (kerNormal ses2.p).mem (G.mul (G.inv g1) g2) = true := by rw [← hsame]; exact hk1
    have h2 : ses2.p.toFun (G.mul (G.inv g1) g2) = Q2.one := of_decide_eq_true hk2
    rw [ses2.p.map_mul, hom_map_inv] at h2
    apply grp_cancel_left Q2 (a := Q2.inv (ses2.p.toFun g1))
    rw [Q2.inv_mul, h2]
  have hf_eq : ∀ g, fFun (ses1.p.toFun g) = ses2.p.toFun g := fun g =>
    hwd _ g (of_decide_eq_true (findFin (fun x => decide (ses1.p.toFun x = ses1.p.toFun g)) _).property)
  let f : GrpHom Q1 Q2 :=
    { toFun := fFun
      map_mul := fun a b => by
        rcases ses1.p_surj a with ⟨g1, rfl⟩
        rcases ses1.p_surj b with ⟨g2, rfl⟩
        rw [← ses1.p.map_mul, hf_eq, hf_eq, hf_eq, ses2.p.map_mul] }
  apply grpIsoOfBij f
  · intro a b hab
    rcases ses1.p_surj a with ⟨g1, rfl⟩
    rcases ses1.p_surj b with ⟨g2, rfl⟩
    dsimp only [f] at hab
    rw [hf_eq, hf_eq] at hab
    have hk2 : (kerNormal ses2.p).mem (G.mul (G.inv g1) g2) = true := decide_eq_true (by
      rw [ses2.p.map_mul, hom_map_inv, hab, Q2.inv_mul])
    have hk1 : (kerNormal ses1.p).mem (G.mul (G.inv g1) g2) = true := by rw [hsame]; exact hk2
    have h1 : ses1.p.toFun (G.mul (G.inv g1) g2) = Q1.one := of_decide_eq_true hk1
    rw [ses1.p.map_mul, hom_map_inv] at h1
    apply grp_cancel_left Q1 (a := Q1.inv (ses1.p.toFun g1))
    rw [Q1.inv_mul, h1]
  · intro q2
    rcases ses2.p_surj q2 with ⟨g, rfl⟩
    exact ⟨ses1.p.toFun g, hf_eq g⟩

private def subIsoOfSameKer {N1 N2 G Q1 Q2 : FinGrp}
    (ses1 : ShortExactSeq N1 G Q1) (ses2 : ShortExactSeq N2 G Q2)
    (hsame : ∀ g, (kerNormal ses1.p).mem g = (kerNormal ses2.p).mem g) : GrpIso N1 N2 := by
  have heq : kerNormal ses1.p = kerNormal ses2.p := by
    cases h1 : kerNormal ses1.p
    cases h2 : kerNormal ses2.p
    have hfn : (kerNormal ses1.p).mem = (kerNormal ses2.p).mem := funext hsame
    rw [h1, h2] at hfn
    dsimp only at hfn
    subst hfn
    rfl
  let e1 := sesKerIso ses1
  let e2 := sesKerIso ses2
  have hmid : GrpIso (SubFinGrp G (kerNormal ses1.p)) (SubFinGrp G (kerNormal ses2.p)) := by
    rw [heq]; exact grpIsoRefl _
  exact grpIsoTrans e1 (grpIsoTrans hmid (grpIsoSymm e2))

/-- Jordan–Hölder theorem by strong induction on `G.order`. -/
private theorem jordan_holder_aux : ∀ (bound : Nat) (G : FinGrp), G.order ≤ bound →
    ∀ (s1 s2 : CompSeries G), IsoPerm s1.factors s2.factors
  | 0, G, h, _, _ => False.elim (by have := G.order_pos; omega)
  | bound + 1, G, hbound, s1, s2 => by
    cases s1 with
    | trivial h1 =>
      cases s2 with
      | trivial _ => exact IsoPerm.nil
      | step ses2 hQ2 _ =>
        rename_i N2 Q2 _
        have hlt := ses_order_lt ses2 hQ2.1
        have hpos := N2.order_pos
        omega
    | step ses1 hQ1 rest1 =>
      cases s2 with
      | trivial h2 =>
        rename_i N1 Q1
        have hlt := ses_order_lt ses1 hQ1.1
        have hpos := N1.order_pos
        omega
      | step ses2 hQ2 rest2 =>
        rename_i N1 Q1 N2 Q2
        have hlt1 : N1.order < G.order := ses_order_lt ses1 hQ1.1
        have hlt2 : N2.order < G.order := ses_order_lt ses2 hQ2.1
        by_cases hsame : (List.finRange G.order).all
            (fun g => (kerNormal ses1.p).mem g == (kerNormal ses2.p).mem g) = true
        · have hall : ∀ g, (kerNormal ses1.p).mem g = (kerNormal ses2.p).mem g := fun g =>
            beq_iff_eq.mp (List.all_eq_true.mp hsame g (List.mem_finRange g))
          let eQ : GrpIso Q1 Q2 := firstIsoOfSameKer ses1 ses2 hall
          let eN : GrpIso N2 N1 := grpIsoSymm (subIsoOfSameKer ses1 ses2 hall)
          let ⟨rest2', hfac2'⟩ := compSeriesTransport eN rest2
          have hih := jordan_holder_aux bound N1 (by omega) rest1 rest2'
          rw [hfac2'] at hih
          exact IsoPerm.cons ⟨eQ⟩ hih
        · have hdiff : ∃ g, (kerNormal ses1.p).mem g ≠ (kerNormal ses2.p).mem g := by
            have hany : (List.finRange G.order).any
                (fun g => !((kerNormal ses1.p).mem g == (kerNormal ses2.p).mem g)) = true := by
              cases ha : (List.finRange G.order).any
                  (fun g => !((kerNormal ses1.p).mem g == (kerNormal ses2.p).mem g))
              · exfalso; apply hsame
                rw [List.all_eq_true]
                intro g hg
                cases hb : ((kerNormal ses1.p).mem g == (kerNormal ses2.p).mem g)
                · have htr : (List.finRange G.order).any
                      (fun x => !((kerNormal ses1.p).mem x == (kerNormal ses2.p).mem x)) = true :=
                    List.any_eq_true.mpr ⟨g, hg, by simp [hb]⟩
                  rw [htr] at ha; cases ha
                · rfl
              · rfl
            rcases List.any_eq_true.mp hany with ⟨g, _, hg⟩
            exact ⟨g, fun heq => by rw [heq, beq_self_eq_true] at hg; cases hg⟩
          have hnot21 : ∃ g, (kerNormal ses2.p).mem g = true ∧ (kerNormal ses1.p).mem g = false := by
            cases hex : (List.finRange G.order).any
                (fun g => (kerNormal ses2.p).mem g && !(kerNormal ses1.p).mem g)
            · exfalso
              have hle : ∀ g, (kerNormal ses2.p).mem g = true → (kerNormal ses1.p).mem g = true := by
                intro g hg2
                cases hg1 : (kerNormal ses1.p).mem g
                · have htr : (List.finRange G.order).any
                      (fun x => (kerNormal ses2.p).mem x && !(kerNormal ses1.p).mem x) = true :=
                    List.any_eq_true.mpr ⟨g, List.mem_finRange g, by simp [hg2, hg1]⟩
                  rw [htr] at hex; cases hex
                · rfl
              rcases hdiff with ⟨g0, hg0⟩
              have hg01 : (kerNormal ses1.p).mem g0 = true := by
                cases h1 : (kerNormal ses1.p).mem g0
                · cases h2 : (kerNormal ses2.p).mem g0
                  · exact absurd (h1.trans h2.symm) hg0
                  · have := hle g0 h2; rw [h1] at this; cases this
                · rfl
              have hg02 : (kerNormal ses2.p).mem g0 = false := by
                cases h2 : (kerNormal ses2.p).mem g0
                · rfl
                · exact absurd (hg01.trans h2.symm) hg0
              rcases ker_maximal_of_simple ses2.p ses2.p_surj hQ2 (kerNormal ses1.p) hle with hrev | hfull
              · have := hrev g0 hg01
                rw [hg02] at this; cases this
              · have h1gt := hQ1.1
                rcases (by
                  by_cases hz : (⟨0, Q1.order_pos⟩ : Fin Q1.order) = Q1.one
                  · exact ⟨⟨1, h1gt⟩, fun h => by
                      have : (0 : Nat) = 1 := congrArg Fin.val (hz.trans h.symm); omega⟩
                  · exact ⟨⟨0, Q1.order_pos⟩, hz⟩ : ∃ q : Fin Q1.order, q ≠ Q1.one) with ⟨q, hq⟩
                rcases ses1.p_surj q with ⟨gq, hgq⟩
                have := of_decide_eq_true (hfull gq)
                rw [hgq] at this; exact hq this
            · rcases List.any_eq_true.mp hex with ⟨g, _, hg⟩
              have ⟨h2, h1⟩ := Bool.and_eq_true_iff.mp hg
              exact ⟨g, h2, by simpa using h1⟩
          have hnot12 : ∃ g, (kerNormal ses1.p).mem g = true ∧ (kerNormal ses2.p).mem g = false := by
            cases hex : (List.finRange G.order).any
                (fun g => (kerNormal ses1.p).mem g && !(kerNormal ses2.p).mem g)
            · exfalso
              have hle : ∀ g, (kerNormal ses1.p).mem g = true → (kerNormal ses2.p).mem g = true := by
                intro g hg1
                cases hg2 : (kerNormal ses2.p).mem g
                · have htr : (List.finRange G.order).any
                      (fun x => (kerNormal ses1.p).mem x && !(kerNormal ses2.p).mem x) = true :=
                    List.any_eq_true.mpr ⟨g, List.mem_finRange g, by simp [hg1, hg2]⟩
                  rw [htr] at hex; cases hex
                · rfl
              rcases ker_maximal_of_simple ses1.p ses1.p_surj hQ1 (kerNormal ses2.p) hle with hrev | hfull
              · rcases hnot21 with ⟨g0, hg02, hg01⟩
                have := hrev g0 hg02
                rw [hg01] at this; cases this
              · have h2gt := hQ2.1
                rcases (by
                  by_cases hz : (⟨0, Q2.order_pos⟩ : Fin Q2.order) = Q2.one
                  · exact ⟨⟨1, h2gt⟩, fun h => by
                      have : (0 : Nat) = 1 := congrArg Fin.val (hz.trans h.symm); omega⟩
                  · exact ⟨⟨0, Q2.order_pos⟩, hz⟩ : ∃ q : Fin Q2.order, q ≠ Q2.one) with ⟨q, hq⟩
                rcases ses2.p_surj q with ⟨gq, hgq⟩
                have := of_decide_eq_true (hfull gq)
                rw [hgq] at this; exact hq this
            · rcases List.any_eq_true.mp hex with ⟨g, _, hg⟩
              have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hg
              exact ⟨g, h1, by simpa using h2⟩
          let ses_I_N2 : ShortExactSeq (SubFinGrp G (normalInter G (kerNormal ses1.p) (kerNormal ses2.p))) N2 Q1 :=
            secondIsoSES ses1 ses2 hQ1 hnot21
          let ses_I_N1_raw : ShortExactSeq (SubFinGrp G (normalInter G (kerNormal ses2.p) (kerNormal ses1.p))) N1 Q2 :=
            secondIsoSES ses2 ses1 hQ2 hnot12
          have hinter_comm : normalInter G (kerNormal ses2.p) (kerNormal ses1.p) =
              normalInter G (kerNormal ses1.p) (kerNormal ses2.p) := by
            have hfn : (normalInter G (kerNormal ses2.p) (kerNormal ses1.p)).mem =
                (normalInter G (kerNormal ses1.p) (kerNormal ses2.p)).mem := funext (fun g => Bool.and_comm _ _)
            cases ha : normalInter G (kerNormal ses2.p) (kerNormal ses1.p)
            cases hb : normalInter G (kerNormal ses1.p) (kerNormal ses2.p)
            rw [ha, hb] at hfn; dsimp only at hfn; subst hfn; rfl
          let I := SubFinGrp G (normalInter G (kerNormal ses1.p) (kerNormal ses2.p))
          let ses_I_N1 : ShortExactSeq I N1 Q2 := by
            dsimp only [I]
            rw [← hinter_comm]
            exact ses_I_N1_raw
          let rI : CompSeries I := compSeriesOf I
          let sN1' : CompSeries N1 := CompSeries.step ses_I_N1 hQ2 rI
          let sN2' : CompSeries N2 := CompSeries.step ses_I_N2 hQ1 rI
          have hih1 : IsoPerm rest1.factors (⟨Q2, hQ2⟩ :: rI.factors) :=
            jordan_holder_aux bound N1 (by omega) rest1 sN1'
          have hih2 : IsoPerm (⟨Q1, hQ1⟩ :: rI.factors) rest2.factors :=
            jordan_holder_aux bound N2 (by omega) sN2' rest2
          have hstep1 : IsoPerm (⟨Q1, hQ1⟩ :: rest1.factors) (⟨Q1, hQ1⟩ :: ⟨Q2, hQ2⟩ :: rI.factors) :=
            IsoPerm.cons ⟨grpIsoRefl Q1⟩ hih1
          have hswap : IsoPerm (⟨Q1, hQ1⟩ :: ⟨Q2, hQ2⟩ :: rI.factors)
              (⟨Q2, hQ2⟩ :: ⟨Q1, hQ1⟩ :: rI.factors) :=
            IsoPerm.swap ⟨Q1, hQ1⟩ ⟨Q2, hQ2⟩ rI.factors
          have hstep2 : IsoPerm (⟨Q2, hQ2⟩ :: ⟨Q1, hQ1⟩ :: rI.factors) (⟨Q2, hQ2⟩ :: rest2.factors) :=
            IsoPerm.cons ⟨grpIsoRefl Q2⟩ hih2
          exact IsoPerm.trans hstep1 (IsoPerm.trans hswap hstep2)

private theorem jordan_holder (G : FinGrp) (s1 s2 : CompSeries G) :
    IsoPerm s1.factors s2.factors :=
  jordan_holder_aux G.order G (Nat.le_refl G.order) s1 s2

/-! ## Section 5: Short Exact Sequence Additivity of Composition Factors & `K₀(FinGrp) ≅ FreeSimpleK0` -/

private def compSeriesSES : ∀ {N G Q : FinGrp} (_ses : ShortExactSeq N G Q)
    (sN : CompSeries N) (sQ : CompSeries Q),
    { sG : CompSeries G // sG.factors = sQ.factors ++ sN.factors }
  | N, G, Q, ses, sN, .trivial hQ1 => by
    have hi_surj : ∀ g, ∃ n, ses.i.toFun n = g := fun g =>
      (ses.exact g).mp (Fin.ext (by
        have h1 := (ses.p.toFun g).isLt; have h2 := Q.one.isLt; omega))
    let e : GrpIso N G := grpIsoOfBij ses.i ses.i_inj hi_surj
    let ⟨sG, hfac⟩ := compSeriesTransport e sN
    exact ⟨sG, hfac⟩
  | N, G, Q, ses, sN, .step sesQ hQ' restQ => by
    rename_i NQ Q'
    let p' : GrpHom G Q' := grpHomComp sesQ.p ses.p
    have hp'_surj : ∀ q', ∃ g, p'.toFun g = q' := fun q' => by
      rcases sesQ.p_surj q' with ⟨q, rfl⟩
      rcases ses.p_surj q with ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    let K := kerNormal p'
    let GK := SubFinGrp G K
    have hK_ses : ShortExactSeq GK G Q' :=
      { i := subIncl G K
        p := p'
        i_inj := subIncl_inj G K
        p_surj := hp'_surj
        exact := fun g => by
          constructor
          · intro hp; exact subIncl_surj_mem G K g (decide_eq_true hp)
          · rintro ⟨x, rfl⟩; exact of_decide_eq_true (subIncl_mem G K x) }
    -- Construct ShortExactSeq N GK NQ
    let iN_GK : GrpHom N GK :=
      { toFun := fun n =>
          indexOfFin (ses.i.toFun n) (subElems G K) ((mem_subElems_iff _).mpr (decide_eq_true (by
            dsimp only [p', grpHomComp]
            rw [(ses.exact _).mpr ⟨n, rfl⟩, hom_map_one])))
        map_mul := fun a b => by
          dsimp only [GK, SubFinGrp]
          apply indexOfFin_eq_of_eq
          rw [getElem_indexOfFin, getElem_indexOfFin, ses.i.map_mul] }
    let eNQ : GrpIso NQ (SubFinGrp Q (kerNormal sesQ.p)) := sesKerIso sesQ
    let pGK_sub : GrpHom GK (SubFinGrp Q (kerNormal sesQ.p)) :=
      { toFun := fun x =>
          indexOfFin (ses.p.toFun ((subIncl G K).toFun x)) (subElems Q (kerNormal sesQ.p))
            ((mem_subElems_iff _).mpr (subIncl_mem G K x))
        map_mul := fun a b => by
          apply indexOfFin_eq_of_eq
          rw [(subIncl G K).map_mul, ses.p.map_mul]
          dsimp only [SubFinGrp]
          rw [getElem_indexOfFin, getElem_indexOfFin] }
    let pGK_NQ : GrpHom GK NQ := grpHomComp eNQ.invHom pGK_sub
    have hpGK_eq : ∀ x, sesQ.i.toFun (pGK_NQ.toFun x) = ses.p.toFun ((subIncl G K).toFun x) := by
      intro x
      have h1 : eNQ.toHom.toFun (pGK_NQ.toFun x) = pGK_sub.toFun x := eNQ.right_inv (pGK_sub.toFun x)
      have hL : (subIncl Q (kerNormal sesQ.p)).toFun (eNQ.toHom.toFun (pGK_NQ.toFun x)) =
          sesQ.i.toFun (pGK_NQ.toFun x) :=
        getElem_indexOfFin _ (subElems Q (kerNormal sesQ.p)) _
      have hR : (subIncl Q (kerNormal sesQ.p)).toFun (pGK_sub.toFun x) =
          ses.p.toFun ((subIncl G K).toFun x) :=
        getElem_indexOfFin _ (subElems Q (kerNormal sesQ.p)) _
      exact hL.symm.trans ((congrArg (subIncl Q (kerNormal sesQ.p)).toFun h1).trans hR)
    have hiN_eq : ∀ n, (subIncl G K).toFun (iN_GK.toFun n) = ses.i.toFun n := fun n =>
      getElem_indexOfFin _ (subElems G K) _
    let ses_N_GK_NQ : ShortExactSeq N GK NQ :=
      { i := iN_GK
        p := pGK_NQ
        i_inj := fun x y h => by
          have hget : (subIncl G K).toFun (iN_GK.toFun x) = (subIncl G K).toFun (iN_GK.toFun y) :=
            congrArg (subIncl G K).toFun h
          rw [hiN_eq, hiN_eq] at hget
          exact ses.i_inj x y hget
        p_surj := fun nq => by
          rcases ses.p_surj (sesQ.i.toFun nq) with ⟨g, hg⟩
          have hgK : K.mem g = true := decide_eq_true (by
            dsimp only [p', grpHomComp]; rw [hg]; exact (sesQ.exact _).mpr ⟨nq, rfl⟩)
          rcases subIncl_surj_mem G K g hgK with ⟨x, hx⟩
          refine ⟨x, sesQ.i_inj _ _ ?_⟩
          rw [hpGK_eq, hx, hg]
        exact := fun x => by
          constructor
          · intro hp
            have hp0 : ses.p.toFun ((subIncl G K).toFun x) = Q.one := by
              rw [← hpGK_eq, hp, hom_map_one]
            rcases (ses.exact _).mp hp0 with ⟨n, hn⟩
            refine ⟨n, subIncl_inj G K _ _ ?_⟩
            rw [hiN_eq, hn]
          · rintro ⟨n, rfl⟩
            apply sesQ.i_inj
            rw [hpGK_eq, hiN_eq, hom_map_one]
            exact (ses.exact _).mpr ⟨n, rfl⟩ }
    let ⟨sGK, hfacGK⟩ := compSeriesSES ses_N_GK_NQ sN restQ
    exact ⟨CompSeries.step hK_ses hQ' sGK, by
      dsimp only [CompSeries.factors]
      rw [hfacGK]; rfl⟩

/-! ### Abelian Group Operations on `K0FinGrp` and `FreeSimpleK0` -/

private theorem k0Add_assoc (x y z : K0FinGrp) : k0Add (k0Add x y) z = k0Add x (k0Add y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  exact Quot.sound (.add_assoc a b c)

private theorem k0Add_comm (x y : K0FinGrp) : k0Add x y = k0Add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (.add_comm a b)

private theorem k0Zero_add (x : K0FinGrp) : k0Add k0Zero x = x := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.zero_add a)

private theorem k0Add_left_neg (x : K0FinGrp) : k0Add (k0Neg x) x = k0Zero := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.add_left_neg a)

private def freeSimpleZero : FreeSimpleK0 := Quot.mk FreeSimpleRel .zero

private def freeSimpleNeg (x : FreeSimpleK0) : FreeSimpleK0 :=
  Quot.lift (fun x' => Quot.mk FreeSimpleRel (.neg x'))
    (fun _ _ h => Quot.sound (.congr_neg h)) x

private theorem fsAdd_assoc (x y z : FreeSimpleK0) :
    freeSimpleAdd (freeSimpleAdd x y) z = freeSimpleAdd x (freeSimpleAdd y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  exact Quot.sound (.add_assoc a b c)

private theorem fsAdd_comm (x y : FreeSimpleK0) : freeSimpleAdd x y = freeSimpleAdd y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (.add_comm a b)

private theorem fsZero_add (x : FreeSimpleK0) : freeSimpleAdd freeSimpleZero x = x := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.zero_add a)

private theorem fsAdd_zero (x : FreeSimpleK0) : freeSimpleAdd x freeSimpleZero = x :=
  (fsAdd_comm x freeSimpleZero).trans (fsZero_add x)

private theorem fsAdd_left_neg (x : FreeSimpleK0) :
    freeSimpleAdd (freeSimpleNeg x) x = freeSimpleZero := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (.add_left_neg a)

private def sumFree : List SimpleFinGrp → FreeSimpleK0
  | [] => freeSimpleZero
  | S :: rest => freeSimpleAdd (freeSimpleClass S) (sumFree rest)

private theorem sumFree_append (l1 l2 : List SimpleFinGrp) :
    sumFree (l1 ++ l2) = freeSimpleAdd (sumFree l1) (sumFree l2) := by
  induction l1 with
  | nil => exact (fsZero_add _).symm
  | cons S rest ih =>
    dsimp only [List.cons_append, sumFree]
    rw [ih, fsAdd_assoc]

private theorem sumFree_of_isoPerm {l1 l2 : List SimpleFinGrp} (h : IsoPerm l1 l2) :
    sumFree l1 = sumFree l2 := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    dsimp only [sumFree]
    have hs : freeSimpleClass _ = freeSimpleClass _ := Quot.sound (.iso he)
    rw [hs, ih]
  | swap S1 S2 l =>
    dsimp only [sumFree]
    rw [← fsAdd_assoc, fsAdd_comm (freeSimpleClass S1) (freeSimpleClass S2), fsAdd_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def phiExpr : ZExpr FinGrp → FreeSimpleK0
  | .zero => freeSimpleZero
  | .of G => sumFree (compSeriesOf G).factors
  | .add a b => freeSimpleAdd (phiExpr a) (phiExpr b)
  | .neg a => freeSimpleNeg (phiExpr a)

private def phi : K0FinGrp → FreeSimpleK0 :=
  Quot.lift phiExpr (by
    intro a b h
    induction h with
    | add_assoc _ _ _ => exact fsAdd_assoc _ _ _
    | add_comm _ _ => exact fsAdd_comm _ _
    | zero_add _ => exact fsZero_add _
    | add_left_neg _ => exact fsAdd_left_neg _
    | congr_left _ _ ih => exact congrArg (fun t => freeSimpleAdd t _) ih
    | congr_right _ _ ih => exact congrArg (freeSimpleAdd _) ih
    | congr_neg _ ih => exact congrArg freeSimpleNeg ih
    | iso he =>
      rcases he with ⟨e⟩
      let ⟨sH, hfac⟩ := compSeriesTransport e (compSeriesOf _)
      dsimp only [phiExpr]
      rw [← hfac]
      exact sumFree_of_isoPerm (jordan_holder _ sH (compSeriesOf _))
    | ses hses =>
      rcases hses with ⟨ses⟩
      let ⟨sG, hfac⟩ := compSeriesSES ses (compSeriesOf _) (compSeriesOf _)
      dsimp only [phiExpr]
      have hperm := jordan_holder _ (compSeriesOf _) sG
      rw [sumFree_of_isoPerm hperm, hfac, sumFree_append, fsAdd_comm])

private def psiExpr : ZExpr SimpleFinGrp → K0FinGrp
  | .zero => k0Zero
  | .of S => k0Class S.1
  | .add a b => k0Add (psiExpr a) (psiExpr b)
  | .neg a => k0Neg (psiExpr a)

private def psi : FreeSimpleK0 → K0FinGrp :=
  Quot.lift psiExpr (by
    intro a b h
    induction h with
    | add_assoc _ _ _ => exact k0Add_assoc _ _ _
    | add_comm _ _ => exact k0Add_comm _ _
    | zero_add _ => exact k0Zero_add _
    | add_left_neg _ => exact k0Add_left_neg _
    | congr_left _ _ ih => exact congrArg (fun t => k0Add t _) ih
    | congr_right _ _ ih => exact congrArg (k0Add _) ih
    | congr_neg _ ih => exact congrArg k0Neg ih
    | iso he => exact Quot.sound (.iso he))

private theorem phi_add (x y : K0FinGrp) : phi (k0Add x y) = freeSimpleAdd (phi x) (phi y) := by
  induction x using Quot.ind with | _ _ =>
  induction y using Quot.ind with | _ _ => rfl

private theorem psi_add (x y : FreeSimpleK0) : psi (freeSimpleAdd x y) = k0Add (psi x) (psi y) := by
  induction x using Quot.ind with | _ _ =>
  induction y using Quot.ind with | _ _ => rfl

private theorem psi_neg (x : FreeSimpleK0) : psi (freeSimpleNeg x) = k0Neg (psi x) := by
  induction x using Quot.ind with | _ _ => rfl

private theorem phi_neg (x : K0FinGrp) : phi (k0Neg x) = freeSimpleNeg (phi x) := by
  induction x using Quot.ind with | _ _ => rfl

private theorem k0Class_trivial {G : FinGrp} (h : G.order = 1) : k0Class G = k0Zero := by
  have hses : ShortExactSeq G G G :=
    { i := { toFun := id, map_mul := fun _ _ => rfl }
      p := { toFun := id, map_mul := fun _ _ => rfl }
      i_inj := fun _ _ h => h
      p_surj := fun q => ⟨q, rfl⟩
      exact := fun g => ⟨fun _ => ⟨g, rfl⟩, fun _ => Fin.ext (by
        have h1 := g.isLt; have h2 := G.one.isLt; omega)⟩ }
  have hrel : k0Class G = k0Add (k0Class G) (k0Class G) := Quot.sound (.ses ⟨hses⟩)
  have h1 := congrArg (k0Add (k0Neg (k0Class G))) hrel
  rw [k0Add_left_neg, ← k0Add_assoc, k0Add_left_neg, k0Zero_add] at h1
  exact h1.symm

private theorem psi_sumFree_compSeries : ∀ {G : FinGrp} (s : CompSeries G),
    psi (sumFree s.factors) = k0Class G
  | _, .trivial h => (k0Class_trivial h).symm
  | _, .step ses _ rest => by
    dsimp only [CompSeries.factors, sumFree]
    rw [psi_add, psi_sumFree_compSeries rest]
    have hrel : k0Class _ = k0Add (k0Class _) (k0Class _) := Quot.sound (.ses ⟨ses⟩)
    rw [hrel, k0Add_comm]
    rfl

private theorem psi_phi (x : K0FinGrp) : psi (phi x) = x := by
  induction x using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | of G => exact psi_sumFree_compSeries (compSeriesOf G)
  | add e1 e2 ih1 ih2 =>
    change psi (phi (k0Add (Quot.mk _ e1) (Quot.mk _ e2))) = k0Add (Quot.mk _ e1) (Quot.mk _ e2)
    rw [phi_add, psi_add, ih1, ih2]
  | neg e1 ih1 =>
    change psi (phi (k0Neg (Quot.mk _ e1))) = k0Neg (Quot.mk _ e1)
    rw [phi_neg, psi_neg, ih1]

private theorem phi_simple (S : SimpleFinGrp) : phi (k0Class S.1) = freeSimpleClass S := by
  let trivG := cyclicGrp 1 (by decide)
  let ses : ShortExactSeq trivG S.1 S.1 :=
    { i := trivInc S.1
      p := { toFun := id, map_mul := fun _ _ => rfl }
      i_inj := fun x y _ => Fin.ext (by
        have hx : x.val < 1 := x.isLt
        have hy : y.val < 1 := y.isLt
        omega)
      p_surj := fun q => ⟨q, rfl⟩
      exact := fun g => ⟨fun hg => ⟨⟨0, by decide⟩, hg.symm⟩, fun ⟨_, hn⟩ => hn.symm⟩ }
  let sS : CompSeries S.1 := CompSeries.step ses S.2 (CompSeries.trivial rfl)
  change sumFree (compSeriesOf S.1).factors = freeSimpleClass S
  rw [sumFree_of_isoPerm (jordan_holder S.1 (compSeriesOf S.1) sS)]
  exact fsAdd_zero (freeSimpleClass S)

private theorem phi_psi (y : FreeSimpleK0) : phi (psi y) = y := by
  induction y using Quot.ind with | _ e =>
  induction e with
  | zero => rfl
  | of S => exact phi_simple S
  | add e1 e2 ih1 ih2 =>
    change phi (psi (freeSimpleAdd (Quot.mk _ e1) (Quot.mk _ e2))) =
      freeSimpleAdd (Quot.mk _ e1) (Quot.mk _ e2)
    rw [psi_add, phi_add, ih1, ih2]
  | neg e1 ih1 =>
    change phi (psi (freeSimpleNeg (Quot.mk _ e1))) = freeSimpleNeg (Quot.mk _ e1)
    rw [psi_neg, phi_neg, ih1]

/-! ## Section 6: Concrete Extension Forgetting (`ℤ/6ℤ`, `D₆`) & Linear Independence -/

private theorem cyclic2_simple : IsSimple (cyclicGrp 2 (by decide)) := by
  refine ⟨by decide, fun N => ?_⟩
  cases h1 : N.mem ⟨1, by decide⟩
  · left
    intro x hx
    match x with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rw [h1] at hx; cases hx
  · right
    intro x
    match x with
    | ⟨0, _⟩ => exact N.mem_one
    | ⟨1, _⟩ => exact h1

private theorem cyclic3_simple : IsSimple (cyclicGrp 3 (by decide)) := by
  refine ⟨by decide, fun N => ?_⟩
  cases h1 : N.mem ⟨1, by decide⟩
  · cases h2 : N.mem ⟨2, by decide⟩
    · left
      intro x hx
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rw [h1] at hx; cases hx
      | ⟨2, _⟩ => rw [h2] at hx; cases hx
    · exfalso
      have hmul := N.mem_mul ⟨2, by decide⟩ ⟨2, by decide⟩ h2 h2
      change N.mem ⟨1, by decide⟩ = true at hmul
      rw [h1] at hmul; cases hmul
  · right
    have h2 : N.mem ⟨2, by decide⟩ = true := N.mem_mul ⟨1, by decide⟩ ⟨1, by decide⟩ h1 h1
    intro x
    match x with
    | ⟨0, _⟩ => exact N.mem_one
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2

private def ses_Z3_Z6_Z2 :
    ShortExactSeq (cyclicGrp 3 (by decide)) (cyclicGrp 6 (by decide)) (cyclicGrp 2 (by decide)) where
  i :=
    { toFun := fun x => ⟨2 * x.val, by have hx : x.val < 3 := x.isLt; show 2 * x.val < 6; omega⟩
      map_mul := fun a b => Fin.ext (by
        show 2 * ((a.val + b.val) % 3) = (2 * a.val + 2 * b.val) % 6
        omega) }
  p :=
    { toFun := fun g => ⟨g.val % 2, Nat.mod_lt _ (by decide)⟩
      map_mul := fun a b => Fin.ext (by
        show ((a.val + b.val) % 6) % 2 = (a.val % 2 + b.val % 2) % 2
        omega) }
  i_inj x y h := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
  p_surj q := ⟨⟨q.val, by have hq : q.val < 2 := q.isLt; show q.val < 6; omega⟩,
    Fin.ext (by have hq : q.val < 2 := q.isLt; dsimp only; omega)⟩
  exact g := by
    constructor
    · intro hg
      have hg6 : g.val < 6 := g.isLt
      have hv : g.val % 2 = 0 := congrArg Fin.val hg
      exact ⟨⟨g.val / 2, by show g.val / 2 < 3; omega⟩, Fin.ext (by dsimp only; omega)⟩
    · rintro ⟨n, rfl⟩
      exact Fin.ext (by show (2 * n.val) % 2 = 0; omega)

private def ses_Z3_D6_Z2 :
    ShortExactSeq (cyclicGrp 3 (by decide)) (dihedralGrp 3 (by decide)) (cyclicGrp 2 (by decide)) where
  i :=
    { toFun := fun x => ⟨x.val, by have hx : x.val < 3 := x.isLt; show x.val < 6; omega⟩
      map_mul := fun a b => Fin.ext (by
        have ha : a.val < 3 := a.isLt
        have hb : b.val < 3 := b.isLt
        dsimp only [cyclicGrp, dihedralGrp]
        simp only [ha, hb, ↓reduceDIte]) }
  p :=
    { toFun := fun g => ⟨if g.val < 3 then 0 else 1, by split <;> decide⟩
      map_mul := fun a b => Fin.ext (by
        dsimp only [cyclicGrp, dihedralGrp]
        by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;> simp only [ha, hb, ↓reduceDIte]
        · have h1 : (a.val + b.val) % 3 < 3 := Nat.mod_lt _ (by decide)
          simp [h1]
        · have h1 : ¬ (3 + (a.val + (b.val - 3)) % 3 < 3) := by omega
          simp [h1]
        · have h1 : ¬ (3 + ((a.val - 3) + (3 - b.val)) % 3 < 3) := by omega
          simp [h1]
        · have h1 : ((a.val - 3) + (3 - (b.val - 3))) % 3 < 3 := Nat.mod_lt _ (by decide)
          simp [h1]) }
  i_inj x y h := Fin.ext (by have hv := congrArg Fin.val h; exact hv)
  p_surj q := by
    match q with
    | ⟨0, _⟩ => exact ⟨⟨0, by decide⟩, rfl⟩
    | ⟨1, _⟩ => exact ⟨⟨3, by decide⟩, rfl⟩
  exact g := by
    constructor
    · intro hg
      have hv := congrArg Fin.val hg
      dsimp only [cyclicGrp] at hv
      by_cases hlt : g.val < 3
      · exact ⟨⟨g.val, hlt⟩, rfl⟩
      · simp [hlt] at hv
    · rintro ⟨n, rfl⟩
      have hn : n.val < 3 := n.isLt
      exact Fin.ext (by dsimp only [cyclicGrp]; simp [hn])

private def evalOrderExpr (p : Nat) : ZExpr SimpleFinGrp → Int
  | .zero => 0
  | .of S => if S.1.order = p then 1 else 0
  | .add a b => evalOrderExpr p a + evalOrderExpr p b
  | .neg a => -(evalOrderExpr p a)

private def evalOrder (p : Nat) : FreeSimpleK0 → Int :=
  Quot.lift (evalOrderExpr p) (by
    intro a b h
    induction h with
    | add_assoc _ _ _ => dsimp only [evalOrderExpr]; omega
    | add_comm _ _ => dsimp only [evalOrderExpr]; omega
    | zero_add _ => dsimp only [evalOrderExpr]; omega
    | add_left_neg _ => dsimp only [evalOrderExpr]; omega
    | congr_left _ _ ih => dsimp only [evalOrderExpr]; omega
    | congr_right _ _ ih => dsimp only [evalOrderExpr]; omega
    | congr_neg _ ih => dsimp only [evalOrderExpr]; omega
    | iso he =>
      rcases he with ⟨e⟩
      dsimp only [evalOrderExpr]
      rw [grpIso_order_eq e])

private theorem evalOrder_add (p : Nat) (x y : FreeSimpleK0) :
    evalOrder p (freeSimpleAdd x y) = evalOrder p x + evalOrder p y := by
  induction x using Quot.ind with | _ _ =>
  induction y using Quot.ind with | _ _ => rfl

private theorem evalOrder_neg (p : Nat) (x : FreeSimpleK0) :
    evalOrder p (freeSimpleNeg x) = -(evalOrder p x) := by
  induction x using Quot.ind with | _ _ => rfl

private theorem evalOrder_phi_k0NSmul (p : Nat) (k : Nat) (x : K0FinGrp) :
    evalOrder p (phi (k0NSmul k x)) = (k : Int) * evalOrder p (phi x) := by
  induction k with
  | zero =>
    change 0 = (0 : Int) * _
    omega
  | succ k ih =>
    dsimp only [k0NSmul]
    rw [phi_add, evalOrder_add, ih]
    have hstep : ((k + 1 : Nat) : Int) * evalOrder p (phi x) =
        evalOrder p (phi x) + (k : Int) * evalOrder p (phi x) := by
      have hcast : ((k + 1 : Nat) : Int) = (1 : Int) + (k : Int) := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
    exact hstep.symm

private theorem evalOrder_phi_k0ZSmul (p : Nat) (a : Int) (x : K0FinGrp) :
    evalOrder p (phi (k0ZSmul a x)) = a * evalOrder p (phi x) := by
  cases a with
  | ofNat k => exact evalOrder_phi_k0NSmul p k x
  | negSucc k =>
    dsimp only [k0ZSmul]
    rw [phi_neg, evalOrder_neg, evalOrder_phi_k0NSmul]
    have hcast : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [hcast, Int.neg_mul]

private theorem part2_concrete :
    k0Class (cyclicGrp 6 (by decide)) =
      k0Add (k0Class (cyclicGrp 2 (by decide))) (k0Class (cyclicGrp 3 (by decide))) ∧
    k0Class (dihedralGrp 3 (by decide)) =
      k0Add (k0Class (cyclicGrp 2 (by decide))) (k0Class (cyclicGrp 3 (by decide))) ∧
    ∀ a b : Int,
      k0Add (k0ZSmul a (k0Class (cyclicGrp 2 (by decide))))
            (k0ZSmul b (k0Class (cyclicGrp 3 (by decide)))) = k0Zero →
      a = 0 ∧ b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : k0Class (cyclicGrp 6 (by decide)) =
        k0Add (k0Class (cyclicGrp 3 (by decide))) (k0Class (cyclicGrp 2 (by decide))) :=
      Quot.sound (.ses ⟨ses_Z3_Z6_Z2⟩)
    exact h1.trans (k0Add_comm _ _)
  · have h1 : k0Class (dihedralGrp 3 (by decide)) =
        k0Add (k0Class (cyclicGrp 3 (by decide))) (k0Class (cyclicGrp 2 (by decide))) :=
      Quot.sound (.ses ⟨ses_Z3_D6_Z2⟩)
    exact h1.trans (k0Add_comm _ _)
  · intro a b hab
    have h2 := congrArg (fun z => evalOrder 2 (phi z)) hab
    have h3 := congrArg (fun z => evalOrder 3 (phi z)) hab
    rw [phi_add, evalOrder_add, evalOrder_phi_k0ZSmul, evalOrder_phi_k0ZSmul] at h2 h3
    have hphi2 : phi (k0Class (cyclicGrp 2 (by decide))) =
        freeSimpleClass ⟨cyclicGrp 2 (by decide), cyclic2_simple⟩ :=
      phi_simple ⟨cyclicGrp 2 (by decide), cyclic2_simple⟩
    have hphi3 : phi (k0Class (cyclicGrp 3 (by decide))) =
        freeSimpleClass ⟨cyclicGrp 3 (by decide), cyclic3_simple⟩ :=
      phi_simple ⟨cyclicGrp 3 (by decide), cyclic3_simple⟩
    rw [hphi2, hphi3] at h2 h3
    change a * 1 + b * 0 = 0 at h2
    change a * 0 + b * 1 = 0 at h3
    omega

/-! ## Section 7: Obstruction to Waldhausen Pushouts in `FinGrp` & Non-Normality in `D₆` -/

private def dihedralReflHom (n : Nat) (hn : 0 < n) (k : Nat) (hk : k < n) :
    GrpHom (cyclicGrp 2 (by decide)) (dihedralGrp n hn) where
  toFun x := match x.val with
    | 0 => ⟨0, by show 0 < 2 * n; omega⟩
    | _ => ⟨n + k, by show n + k < 2 * n; omega⟩
  map_mul a b := by
    apply Fin.ext
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      dsimp only [cyclicGrp, dihedralGrp]
      simp only [hn, ↓reduceDIte, Nat.zero_add, Nat.zero_mod]
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp only [cyclicGrp, dihedralGrp]
      have hnot : ¬ (n + k < n) := by omega
      simp only [hn, hnot, ↓reduceDIte, Nat.zero_add, Nat.add_sub_cancel_left,
        Nat.mod_eq_of_lt hk]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp only [cyclicGrp, dihedralGrp]
      have hnot : ¬ (n + k < n) := by omega
      simp only [hn, hnot, ↓reduceDIte, Nat.sub_zero, Nat.add_sub_cancel_left]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      dsimp only [cyclicGrp, dihedralGrp]
      have hnot : ¬ (n + k < n) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have heq : k + (n - k) = n := by omega
      rw [heq, Nat.mod_self]

private theorem dihedral_mul_rot_step (n : Nat) (hn : 0 < n) (k : Nat) (hk : k + 1 < n) :
    (dihedralGrp n hn).mul ⟨k, by show k < 2 * n; omega⟩ ⟨1, by show 1 < 2 * n; omega⟩ =
      ⟨k + 1, by show k + 1 < 2 * n; omega⟩ := by
  apply Fin.ext
  dsimp only [dihedralGrp]
  have h1 : k < n := by omega
  have h2 : 1 < n := by omega
  simp only [h1, h2, ↓reduceDIte]
  exact Nat.mod_eq_of_lt hk

private theorem dihedral_mul_rot_refl (n : Nat) (hn : 0 < n) (k : Nat) (hk : k < n) :
    (dihedralGrp n hn).mul ⟨k, by show k < 2 * n; omega⟩ ⟨n, by show n < 2 * n; omega⟩ =
      ⟨n + k, by show n + k < 2 * n; omega⟩ := by
  apply Fin.ext
  dsimp only [dihedralGrp]
  have hnot : ¬ (n < n) := Nat.lt_irrefl n
  simp only [hk, hnot, ↓reduceDIte, Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt hk]

private theorem dihedral_refl1_mul_refl0 (n : Nat) (hn : 1 < n) :
    (dihedralGrp n (by omega)).mul ⟨n + 1, by show n + 1 < 2 * n; omega⟩
      ⟨n, by show n < 2 * n; omega⟩ = ⟨1, by show 1 < 2 * n; omega⟩ := by
  apply Fin.ext
  dsimp only [dihedralGrp]
  have hnot1 : ¬ (n + 1 < n) := by omega
  have hnot0 : ¬ (n < n) := Nat.lt_irrefl n
  simp only [hnot1, hnot0, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.sub_self, Nat.sub_zero]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hn]

private theorem no_pushout_Z2_Z2 :
    ¬ ∃ (P : FinGrp)
        (j1 : GrpHom (cyclicGrp 2 (by decide)) P)
        (j2 : GrpHom (cyclicGrp 2 (by decide)) P),
      IsFinGrpPushout (trivInc (cyclicGrp 2 (by decide))) (trivInc (cyclicGrp 2 (by decide)))
        P j1 j2 := by
  rintro ⟨P, j1, j2, _, hPush⟩
  let n : Nat := P.order + 1
  have hn1 : 1 < n := by have := P.order_pos; omega
  have hn0 : 0 < n := by omega
  let D := dihedralGrp n hn0
  let u1 := dihedralReflHom n hn0 0 hn0
  let u2 := dihedralReflHom n hn0 1 hn1
  have hcomm : ∀ x, u1.toFun ((trivInc _).toFun x) = u2.toFun ((trivInc _).toFun x) := fun _ => rfl
  rcases hPush D u1 u2 hcomm with ⟨w, hw1, hw2, _⟩
  let g1 : Fin P.order := j1.toFun ⟨1, by decide⟩
  let g2 : Fin P.order := j2.toFun ⟨1, by decide⟩
  have hwg1 : w.toFun g1 = ⟨n, by show n < 2 * n; omega⟩ := by
    have := hw1 ⟨1, by decide⟩
    dsimp only [u1, dihedralReflHom] at this
    simpa [g1] using this
  have hwg2 : w.toFun g2 = ⟨n + 1, by show n + 1 < 2 * n; omega⟩ := by
    have := hw2 ⟨1, by decide⟩
    dsimp only [u2, dihedralReflHom] at this
    simpa [g2] using this
  have hw_rot1 : w.toFun (P.mul g2 g1) = ⟨1, by show 1 < 2 * n; omega⟩ := by
    rw [w.map_mul, hwg2, hwg1]
    exact dihedral_refl1_mul_refl0 n hn1
  have hrot_in : ∀ (k : Nat) (hk : k < n), ∃ p : Fin P.order, w.toFun p = ⟨k, by show k < 2 * n; omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨P.one, hom_map_one w⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨pk, hpk⟩
      refine ⟨P.mul pk (P.mul g2 g1), ?_⟩
      rw [w.map_mul, hpk, hw_rot1]
      exact dihedral_mul_rot_step n hn0 k hk
  have hw_surj : ∀ d : Fin D.order, ∃ p : Fin P.order, w.toFun p = d := by
    intro d
    by_cases hd : d.val < n
    · rcases hrot_in d.val hd with ⟨p, hp⟩
      exact ⟨p, hp.trans (Fin.ext rfl)⟩
    · have hk : d.val - n < n := by have := d.isLt; dsimp only [D, dihedralGrp] at this; omega
      rcases hrot_in (d.val - n) hk with ⟨p, hp⟩
      refine ⟨P.mul p g1, ?_⟩
      rw [w.map_mul, hp, hwg1, dihedral_mul_rot_refl n hn0 (d.val - n) hk]
      exact Fin.ext (by show n + (d.val - n) = d.val; omega)
  have hge : D.order ≤ P.order := fin_surj_ge w.toFun hw_surj
  dsimp only [D, dihedralGrp, n] at hge
  omega

private theorem d6_refl_not_normal :
    ¬ ∃ N : NormalSubgroup (dihedralGrp 3 (by decide)),
      ∀ x : Fin (dihedralGrp 3 (by decide)).order,
        N.mem x = true ↔ x.val = 0 ∨ x.val = 3 := by
  rintro ⟨N, hN⟩
  have h3 : N.mem ⟨3, by decide⟩ = true := (hN ⟨3, by decide⟩).mpr (Or.inr rfl)
  have hconj := N.mem_conj ⟨1, by decide⟩ ⟨3, by decide⟩ h3
  have hval : (dihedralGrp 3 (by decide)).mul
      ((dihedralGrp 3 (by decide)).mul ⟨1, by decide⟩ ⟨3, by decide⟩)
      ((dihedralGrp 3 (by decide)).inv ⟨1, by decide⟩) = ⟨5, by decide⟩ := by decide
  rw [hval] at hconj
  rcases (hN ⟨5, by decide⟩).mp hconj with h0 | h3'
  · dsimp only at h0; omega
  · dsimp only at h3'; omega

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_263304.main :=
  ⟨fun G => ⟨compSeriesOf G⟩,
   jordan_holder,
   ⟨phi, psi, phi_add, psi_add, psi_phi, phi_psi, phi_simple⟩,
   part2_concrete,
   no_pushout_Z2_Z2,
   d6_refl_not_normal⟩
