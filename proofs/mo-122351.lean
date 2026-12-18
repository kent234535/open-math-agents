import OMAStatements.S_mo_122351

open OMA.S_mo_122351

/-! ### Section 1: First-principles group and abelian group arithmetic -/

private theorem grp_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  have h : G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) = G.mul (G.inv (G.inv a)) G.one := by
    rw [G.mul_left_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h
  exact h.symm

private theorem grp_inv_mul (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) =
      G.mul G.one (G.inv (G.mul a b)) := by
    rw [← G.mul_assoc, h]
  rw [G.mul_right_inv, G.mul_one, G.one_mul] at h2
  exact h2.symm

private theorem grp_mul_inv_cancel_left (G : GroupData) (a b : G.carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

private theorem grp_conj_mul (G : GroupData) (g a b : G.carrier) :
    G.mul (G.mul (G.mul g a) (G.inv g)) (G.mul (G.mul g b) (G.inv g)) =
      G.mul (G.mul g (G.mul a b)) (G.inv g) := by
  rw [G.mul_assoc (G.mul g a) (G.inv g), ← G.mul_assoc (G.inv g) (G.mul g b),
    ← G.mul_assoc (G.inv g) g b, G.mul_left_inv, G.one_mul, ← G.mul_assoc, G.mul_assoc g a b]

private theorem grp_conj_inv (G : GroupData) (g a : G.carrier) :
    G.inv (G.mul (G.mul g a) (G.inv g)) = G.mul (G.mul g (G.inv a)) (G.inv g) := by
  rw [grp_inv_mul, grp_inv_mul, grp_inv_inv, G.mul_assoc]

private theorem ab_neg_zero (A : AbGroupData) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem ab_add_right_neg (A : AbGroupData) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_add (A : AbGroupData) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 : A.add (A.add (A.neg a) (A.neg b)) (A.add (A.add a b) (A.neg (A.add a b))) =
      A.add A.zero (A.neg (A.add a b)) := by
    rw [← A.add_assoc, h]
  rw [ab_add_right_neg, A.add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_add_sub_add (A : AbGroupData) (a b c d : A.carrier) :
    A.add (A.add a b) (A.neg (A.add c d)) = A.add (A.add a (A.neg c)) (A.add b (A.neg d)) := by
  rw [ab_neg_add, A.add_assoc, ← A.add_assoc b (A.neg c) (A.neg d),
    A.add_comm b (A.neg c), A.add_assoc (A.neg c) b (A.neg d), ← A.add_assoc]

/-! ### Section 2: Subgroup intersections, conjugates, and finite index -/

private theorem nat_pair_lt {a b q₁ q₂ : Nat} (ha : a < q₁) (hb : b < q₂) :
    a * q₂ + b < q₁ * q₂ := by
  have h1 : a + 1 ≤ q₁ := ha
  have h2 : (a + 1) * q₂ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem nat_pair_inj {a₁ a₂ b₁ b₂ q₂ : Nat} (hb₁ : b₁ < q₂) (hb₂ : b₂ < q₂)
    (heq : a₁ * q₂ + b₁ = a₂ * q₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    cases Nat.lt_trichotomy a₁ a₂ with
    | inl hlt =>
        have hstep : (a₁ + 1) * q₂ ≤ a₂ * q₂ := Nat.mul_le_mul_right q₂ hlt
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
    | inr hge =>
        cases hge with
        | inl heq' => exact heq'
        | inr hgt =>
            have hstep : (a₂ + 1) * q₂ ≤ a₁ * q₂ := Nat.mul_le_mul_right q₂ hgt
            rw [Nat.add_mul, Nat.one_mul] at hstep
            omega
  subst ha
  exact ⟨rfl, by omega⟩

private def subInter {G : GroupData} (H₁ H₂ : Subgroup G) : Subgroup G where
  mem := fun x => H₁.mem x ∧ H₂.mem x
  one_mem := ⟨H₁.one_mem, H₂.one_mem⟩
  mul_mem := fun ha hb => ⟨H₁.mul_mem ha.1 hb.1, H₂.mul_mem ha.2 hb.2⟩
  inv_mem := fun ha => ⟨H₁.inv_mem ha.1, H₂.inv_mem ha.2⟩

private theorem subInter_normal {G : GroupData} {H₁ H₂ : Subgroup G}
    (h₁ : IsNormalIn G H₁) (h₂ : IsNormalIn G H₂) : IsNormalIn G (subInter H₁ H₂) := by
  intro g h hh
  exact ⟨h₁ g h hh.1, h₂ g h hh.2⟩

private theorem subInter_finite_index {G : GroupData} {I H₁ H₂ : Subgroup G}
    (hf₁ : HasFiniteIndexIn I H₁) (hf₂ : HasFiniteIndexIn I H₂) :
    HasFiniteIndexIn I (subInter H₁ H₂) := by
  rcases hf₁ with ⟨hsub₁, q₁, cls₁, hcls₁⟩
  rcases hf₂ with ⟨_, q₂, cls₂, hcls₂⟩
  refine ⟨fun x hx => hsub₁ x hx.1, q₁ * q₂,
    fun x => ⟨(cls₁ x).val * q₂ + (cls₂ x).val, nat_pair_lt (cls₁ x).isLt (cls₂ x).isLt⟩, ?_⟩
  intro x y hx hy
  constructor
  · intro hxy
    have h1 : cls₁ x = cls₁ y := (hcls₁ x y hx hy).mp hxy.1
    have h2 : cls₂ x = cls₂ y := (hcls₂ x y hx hy).mp hxy.2
    exact Fin.ext (by simp only [h1, h2])
  · intro heq
    have hval : (cls₁ x).val * q₂ + (cls₂ x).val = (cls₁ y).val * q₂ + (cls₂ y).val :=
      congrArg Fin.val heq
    have ⟨h1, h2⟩ := nat_pair_inj (cls₂ x).isLt (cls₂ y).isLt hval
    exact ⟨(hcls₁ x y hx hy).mpr (Fin.ext h1), (hcls₂ x y hx hy).mpr (Fin.ext h2)⟩

private theorem subSelf_finite_index {G : GroupData} (I : Subgroup G) :
    HasFiniteIndexIn I I := by
  refine ⟨fun _ hx => hx, 1, fun _ => ⟨0, by decide⟩, ?_⟩
  intro x y hx hy
  constructor
  · intro _; rfl
  · intro _; exact I.mul_mem (I.inv_mem hx) hy

private def subConj {G : GroupData} (c : G.carrier) (H : Subgroup G) : Subgroup G where
  mem := fun x => H.mem (G.mul (G.mul c x) (G.inv c))
  one_mem := by
    rw [G.mul_one, G.mul_right_inv]
    exact H.one_mem
  mul_mem := by
    intro a b ha hb
    rw [← grp_conj_mul]
    exact H.mul_mem ha hb
  inv_mem := by
    intro a ha
    rw [← grp_conj_inv]
    exact H.inv_mem ha

private theorem subConj_finite_index {G : GroupData} {I H : Subgroup G}
    (hINorm : IsNormalIn G I) (hHI : HasFiniteIndexIn I H) (c : G.carrier) :
    HasFiniteIndexIn I (subConj c H) := by
  rcases hHI with ⟨hsub, q, cls, hcls⟩
  refine ⟨?_, q, fun x => cls (G.mul (G.mul c x) (G.inv c)), ?_⟩
  · intro x hx
    have hI : I.mem (G.mul (G.mul c x) (G.inv c)) := hsub _ hx
    have hback := hINorm (G.inv c) _ hI
    rw [grp_inv_inv, ← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul,
      G.mul_assoc, G.mul_left_inv, G.mul_one] at hback
    exact hback
  · intro x y hx hy
    have hcx : I.mem (G.mul (G.mul c x) (G.inv c)) := hINorm c x hx
    have hcy : I.mem (G.mul (G.mul c y) (G.inv c)) := hINorm c y hy
    have hmul : G.mul (G.inv (G.mul (G.mul c x) (G.inv c))) (G.mul (G.mul c y) (G.inv c)) =
        G.mul (G.mul c (G.mul (G.inv x) y)) (G.inv c) := by
      rw [grp_conj_inv, grp_conj_mul]
    have hiff := hcls (G.mul (G.mul c x) (G.inv c)) (G.mul (G.mul c y) (G.inv c)) hcx hcy
    rw [hmul] at hiff
    exact hiff

private def listConjInter {G : GroupData} (H : Subgroup G) : List G.carrier → Subgroup G
  | [] => H
  | c :: cs => subInter (subConj c H) (listConjInter H cs)

private theorem listConjInter_mem {G : GroupData} (H : Subgroup G) (cs : List G.carrier)
    (x : G.carrier) :
    (listConjInter H cs).mem x ↔
      H.mem x ∧ ∀ c ∈ cs, H.mem (G.mul (G.mul c x) (G.inv c)) := by
  induction cs with
  | nil =>
      constructor
      · intro hx; exact ⟨hx, fun _ hc => nomatch hc⟩
      · intro hx; exact hx.1
  | cons c cs ih =>
      constructor
      · intro hx
        have htail := (ih).mp hx.2
        refine ⟨htail.1, ?_⟩
        intro c' hc'
        cases hc' with
        | head => exact hx.1
        | tail _ hmem => exact htail.2 c' hmem
      · intro hx
        refine ⟨hx.2 c (List.Mem.head cs), (ih).mpr ⟨hx.1, ?_⟩⟩
        intro c' hmem
        exact hx.2 c' (List.Mem.tail c hmem)

private theorem listConjInter_finite_index {G : GroupData} {I H : Subgroup G}
    (hINorm : IsNormalIn G I) (hHI : HasFiniteIndexIn I H) (cs : List G.carrier) :
    HasFiniteIndexIn I (listConjInter H cs) := by
  induction cs with
  | nil => exact hHI
  | cons c cs ih =>
      exact subInter_finite_index (subConj_finite_index hINorm hHI c) ih

private theorem normal_core_upgrade {G : GroupData} {I H : Subgroup G}
    (hINorm : IsNormalIn G I) (hHI : HasFiniteIndexIn I H) (cs : List G.carrier)
    (hCover : ∀ g h, (∀ c ∈ cs, H.mem (G.mul (G.mul c h) (G.inv c))) →
      H.mem (G.mul (G.mul g h) (G.inv g))) :
    ∃ K : Subgroup G, SubLe K H ∧ IsNormalIn G K ∧ HasFiniteIndexIn I K := by
  refine ⟨listConjInter H cs, ?_, ?_, listConjInter_finite_index hINorm hHI cs⟩
  · intro x hx
    exact ((listConjInter_mem H cs x).mp hx).1
  · intro g h hh
    have hAll := ((listConjInter_mem H cs h).mp hh).2
    refine (listConjInter_mem H cs _).mpr ⟨hCover g h hAll, ?_⟩
    intro c _
    have heq : G.mul (G.mul c (G.mul (G.mul g h) (G.inv g))) (G.inv c) =
        G.mul (G.mul (G.mul c g) h) (G.inv (G.mul c g)) := by
      rw [grp_inv_mul, G.mul_assoc c g h, ← G.mul_assoc c (G.mul g h) (G.inv g),
        G.mul_assoc (G.mul c (G.mul g h)) (G.inv g) (G.inv c)]
    rw [heq]
    exact hCover (G.mul c g) h hAll

/-! ### Section 3: Transport lemmas for `inertiaAct` and `socleMem` -/

private theorem cast_zero {α : Type} {A : α → AbGroupData} {s₁ s₂ : α} (p : s₁ = s₂) :
    Eq.rec (motive := fun s' _ => (A s').carrier) (A s₁).zero p = (A s₂).zero := by
  cases p; rfl

private theorem cast_add {α : Type} {A : α → AbGroupData} {s₁ s₂ : α} (p : s₁ = s₂)
    (u v : (A s₁).carrier) :
    Eq.rec (motive := fun s' _ => (A s').carrier) ((A s₁).add u v) p =
      (A s₂).add
        (Eq.rec (motive := fun s' _ => (A s').carrier) u p)
        (Eq.rec (motive := fun s' _ => (A s').carrier) v p) := by
  cases p; rfl

private theorem cast_neg {α : Type} {A : α → AbGroupData} {s₁ s₂ : α} (p : s₁ = s₂)
    (u : (A s₁).carrier) :
    Eq.rec (motive := fun s' _ => (A s').carrier) ((A s₁).neg u) p =
      (A s₂).neg (Eq.rec (motive := fun s' _ => (A s').carrier) u p) := by
  cases p; rfl

private theorem cast_trans {α : Type} {A : α → AbGroupData} {s₁ s₂ s₃ : α}
    (p : s₁ = s₂) (q : s₂ = s₃) (u : (A s₁).carrier) :
    Eq.rec (motive := fun s' _ => (A s').carrier)
      (Eq.rec (motive := fun s' _ => (A s').carrier) u p) q =
      Eq.rec (motive := fun s' _ => (A s').carrier) u (p.trans q) := by
  cases p; cases q; rfl

private theorem cast_act {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (g : G.carrier) {s₁ s₂ : C.pt} (p : s₁ = s₂) (u : (C.stalk s₁).carrier) :
    C.act g s₂ (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u p) =
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier) (C.act g s₁ u) (congrArg (C.actPt g) p) := by
  cases p; rfl

private theorem cast_act_eq {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {g₁ g₂ : G.carrier} (hg : g₁ = g₂) (s : C.pt) (u : (C.stalk s).carrier)
    (p : C.actPt g₁ s = C.actPt g₂ s) :
    Eq.rec (motive := fun s' _ => (C.stalk s').carrier) (C.act g₁ s u) p = C.act g₂ s u := by
  cases hg; rfl

private theorem inertiaAct_zero {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) :
    inertiaAct C h hh s (C.stalk s).zero = (C.stalk s).zero := by
  unfold inertiaAct
  rw [C.act_zero, cast_zero]

private theorem inertiaAct_add {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) (u v : (C.stalk s).carrier) :
    inertiaAct C h hh s ((C.stalk s).add u v) =
      (C.stalk s).add (inertiaAct C h hh s u) (inertiaAct C h hh s v) := by
  unfold inertiaAct
  rw [C.act_add, cast_add]

private theorem inertiaAct_neg {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h : G.carrier) (hh : I.mem h) (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C h hh s ((C.stalk s).neg u) =
      (C.stalk s).neg (inertiaAct C h hh s u) := by
  unfold inertiaAct
  rw [C.act_neg, cast_neg]

private theorem inertiaAct_mul {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (h₁ h₂ : G.carrier) (hh₁ : I.mem h₁) (hh₂ : I.mem h₂)
    (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C (G.mul h₁ h₂) (I.mul_mem hh₁ hh₂) s u =
      inertiaAct C h₁ hh₁ s (inertiaAct C h₂ hh₂ s u) := by
  unfold inertiaAct
  rw [C.act_mul, cast_trans, cast_act, cast_trans]

private theorem inertiaAct_congr {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {h₁ h₂ : G.carrier} (heq : h₁ = h₂) (hh₁ : I.mem h₁) (hh₂ : I.mem h₂)
    (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaAct C h₁ hh₁ s u = inertiaAct C h₂ hh₂ s u := by
  cases heq; rfl

private theorem inertiaAct_conj_act {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (g h : G.carrier) (hh : I.mem h)
    (hh' : I.mem (G.mul (G.mul g h) (G.inv g)))
    (s : C.pt) (u : (C.stalk s).carrier) :
    C.act g s (inertiaAct C h hh s u) =
      inertiaAct C (G.mul (G.mul g h) (G.inv g)) hh' (C.actPt g s) (C.act g s u) := by
  unfold inertiaAct
  have hmul_eq : G.mul (G.mul (G.mul g h) (G.inv g)) g = G.mul g h := by
    rw [G.mul_assoc (G.mul g h) (G.inv g) g, G.mul_left_inv, G.mul_one]
  have hstep1 :
      C.act (G.mul (G.mul (G.mul g h) (G.inv g)) g) s u =
        Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
          (C.act (G.mul (G.mul g h) (G.inv g)) (C.actPt g s) (C.act g s u))
          (C.actPt_mul (G.mul (G.mul g h) (G.inv g)) g s).symm :=
    C.act_mul (G.mul (G.mul g h) (G.inv g)) g s u
  have hstep2 :
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act (G.mul (G.mul (G.mul g h) (G.inv g)) g) s u)
        (congrArg (fun x => C.actPt x s) hmul_eq) =
        C.act (G.mul g h) s u :=
    cast_act_eq C hmul_eq s u (congrArg (fun x => C.actPt x s) hmul_eq)
  have hstep3 :
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act (G.mul (G.mul g h) (G.inv g)) (C.actPt g s) (C.act g s u))
        ((C.actPt_mul (G.mul (G.mul g h) (G.inv g)) g s).symm.trans
          (congrArg (fun x => C.actPt x s) hmul_eq)) =
        C.act (G.mul g h) s u := by
    rw [← cast_trans (C.actPt_mul (G.mul (G.mul g h) (G.inv g)) g s).symm (congrArg (fun x => C.actPt x s) hmul_eq), ← hstep1, hstep2]
  have hstep4 :
      Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
        (C.act (G.mul g h) s u)
        ((C.actPt_mul g h s).trans (congrArg (C.actPt g) (C.actPt_inertia h hh s))) =
        Eq.rec (motive := fun s' _ => (C.stalk s').carrier)
          (C.act g (C.actPt h s) (C.act h s u))
          (congrArg (C.actPt g) (C.actPt_inertia h hh s)) := by
    rw [C.act_mul, cast_trans]
  rw [cast_act, ← hstep4, ← hstep3, cast_trans]

private theorem socleMem_zero {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) (n : Nat) :
    socleMem C H hHI s n (C.stalk s).zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      intro h hh
      rw [inertiaAct_zero, ab_neg_zero, (C.stalk s).add_zero]
      exact ih

private theorem socleMem_add {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) (n : Nat)
    {u v : (C.stalk s).carrier} :
    socleMem C H hHI s n u → socleMem C H hHI s n v →
      socleMem C H hHI s n ((C.stalk s).add u v) := by
  induction n generalizing u v with
  | zero =>
      intro hu hv
      change u = (C.stalk s).zero at hu
      change v = (C.stalk s).zero at hv
      change (C.stalk s).add u v = (C.stalk s).zero
      rw [hu, hv, (C.stalk s).zero_add]
  | succ n ih =>
      intro hu hv h hh
      rw [inertiaAct_add, ab_add_sub_add]
      exact ih (hu h hh) (hv h hh)

private theorem socleMem_neg {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) (n : Nat)
    {u : (C.stalk s).carrier} :
    socleMem C H hHI s n u → socleMem C H hHI s n ((C.stalk s).neg u) := by
  induction n generalizing u with
  | zero =>
      intro hu
      change u = (C.stalk s).zero at hu
      change (C.stalk s).neg u = (C.stalk s).zero
      rw [hu, ab_neg_zero]
  | succ n ih =>
      intro hu h hh
      rw [inertiaAct_neg, ← ab_neg_add]
      exact ih (hu h hh)

private theorem socleMem_mono {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) (n : Nat)
    {u : (C.stalk s).carrier} :
    socleMem C H hHI s n u → socleMem C H hHI s (n + 1) u := by
  induction n generalizing u with
  | zero =>
      intro hu h hh
      change u = (C.stalk s).zero at hu
      rw [hu, inertiaAct_zero, ab_neg_zero, (C.stalk s).add_zero]
      rfl
  | succ n ih =>
      intro hu h hh
      exact ih (hu h hh)

private theorem socleMem_le {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (s : C.pt) {n m : Nat} (hnm : n ≤ m)
    {u : (C.stalk s).carrier} (hu : socleMem C H hHI s n u) :
    socleMem C H hHI s m u := by
  induction hnm with
  | refl => exact hu
  | step _ ih => exact socleMem_mono C H hHI s _ ih

private theorem socleMem_anti_sub {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    {H₁ H₂ : Subgroup G} (hH₁I : SubLe H₁ I) (hH₂I : SubLe H₂ I) (hle : SubLe H₁ H₂)
    (s : C.pt) (n : Nat) {u : (C.stalk s).carrier} :
    socleMem C H₂ hH₂I s n u → socleMem C H₁ hH₁I s n u := by
  induction n generalizing u with
  | zero => intro hu; exact hu
  | succ n ih =>
      intro hu h hh
      exact ih (hu h (hle h hh))

private theorem socleMem_trans {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (e : C.edge) (n : Nat)
    {u : (C.stalk (C.src e)).carrier} :
    socleMem C H hHI (C.src e) n u → socleMem C H hHI (C.tgt e) n (C.trans e u) := by
  induction n generalizing u with
  | zero =>
      intro hu
      change u = (C.stalk (C.src e)).zero at hu
      change C.trans e u = (C.stalk (C.tgt e)).zero
      rw [hu, C.trans_zero]
  | succ n ih =>
      intro hu h hh
      have hcomm :
          C.trans e ((C.stalk (C.src e)).add (inertiaAct C h (hHI h hh) (C.src e) u)
            ((C.stalk (C.src e)).neg u)) =
            (C.stalk (C.tgt e)).add (inertiaAct C h (hHI h hh) (C.tgt e) (C.trans e u))
              ((C.stalk (C.tgt e)).neg (C.trans e u)) := by
        rw [C.trans_add, C.trans_neg]
        unfold inertiaAct
        rw [C.trans_inertia e h (hHI h hh) u]
      rw [← hcomm]
      exact ih (hu h hh)

private theorem socleMem_act {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (hHNorm : IsNormalIn G H)
    (g : G.carrier) (s : C.pt) (n : Nat) {u : (C.stalk s).carrier} :
    socleMem C H hHI s n u → socleMem C H hHI (C.actPt g s) n (C.act g s u) := by
  induction n generalizing u with
  | zero =>
      intro hu
      change u = (C.stalk s).zero at hu
      change C.act g s u = (C.stalk (C.actPt g s)).zero
      rw [hu, C.act_zero]
  | succ n ih =>
      intro hu h' hh'
      let h := G.mul (G.mul (G.inv g) h') g
      have hh : H.mem h := by
        have h1 := hHNorm (G.inv g) h' hh'
        rw [grp_inv_inv] at h1
        exact h1
      have hconj : G.mul (G.mul g h) (G.inv g) = h' := by
        show G.mul (G.mul g (G.mul (G.mul (G.inv g) h') g)) (G.inv g) = h'
        rw [← G.mul_assoc g (G.mul (G.inv g) h') g,
          ← G.mul_assoc g (G.inv g) h', G.mul_right_inv, G.one_mul,
          G.mul_assoc, G.mul_right_inv, G.mul_one]
      have hconjI : I.mem (G.mul (G.mul g h) (G.inv g)) := by
        rw [hconj]; exact hHI h' hh'
      have hact := inertiaAct_conj_act C g h (hHI h hh) hconjI s u
      have hcongr := inertiaAct_congr C hconj hconjI (hHI h' hh') (C.actPt g s) (C.act g s u)
      have hcomb :
          (C.stalk (C.actPt g s)).add
              (inertiaAct C h' (hHI h' hh') (C.actPt g s) (C.act g s u))
              ((C.stalk (C.actPt g s)).neg (C.act g s u)) =
            C.act g s ((C.stalk s).add (inertiaAct C h (hHI h hh) s u) ((C.stalk s).neg u)) := by
        rw [C.act_add, C.act_neg, hact, hcongr]
      rw [hcomb]
      exact ih (hu h hh)

private theorem socleMem_cast {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) {s₁ s₂ : C.pt} (p : s₁ = s₂) (n : Nat)
    {u : (C.stalk s₁).carrier} (hu : socleMem C H hHI s₁ n u) :
    socleMem C H hHI s₂ n (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u p) := by
  cases p; exact hu

private theorem socleMem_inertiaAct {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (hHNorm : IsNormalIn G H)
    (x : G.carrier) (hx : I.mem x) (s : C.pt) (n : Nat) {u : (C.stalk s).carrier}
    (hu : socleMem C H hHI s n u) :
    socleMem C H hHI s n (inertiaAct C x hx s u) :=
  socleMem_cast C H hHI (C.actPt_inertia x hx s) n (socleMem_act C H hHI hHNorm x s n hu)

private def socleSubsheaf {G : GroupData} {I : Subgroup G} (C : ConstructibleSheaf G I)
    (H : Subgroup G) (hHI : SubLe H I) (hHNorm : IsNormalIn G H) (n : Nat) : Subsheaf C where
  mem := fun s u => socleMem C H hHI s n u
  zero_mem := fun s => socleMem_zero C H hHI s n
  add_mem := fun s {_ _} hu hv => socleMem_add C H hHI s n hu hv
  neg_mem := fun s {_} hu => socleMem_neg C H hHI s n hu
  act_mem := fun g s {_} hu => socleMem_act C H hHI hHNorm g s n hu
  trans_mem := fun e {_} hu => socleMem_trans C H hHI e n hu

/-! ### Section 4: Assembling the global monodromy filtration (Part 1) -/

private theorem collect_strata {G : GroupData} {I : Subgroup G}
    (hINorm : IsNormalIn G I) (C : ConstructibleSheaf G I)
    (hSQ : StratumwiseQuasiUnipotent C) :
    ∀ (k : Nat), k ≤ C.numStrata →
      ∃ (H : Subgroup G) (hHI : SubLe H I) (d : Nat),
        IsNormalIn G H ∧ HasFiniteIndexIn I H ∧
        ∀ (r : Fin C.numStrata), r.val < k →
          ∀ (s : C.pt), C.stratum s = r → ∀ (u : (C.stalk s).carrier), socleMem C H hHI s d u := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨I, fun _ hx => hx, 0, hINorm, subSelf_finite_index I, ?_⟩
      intro r hr
      exact absurd hr (Nat.not_lt_zero _)
  | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨H₁, hH₁I, d₁, hN₁, hF₁, hCov₁⟩
      rcases hSQ ⟨k, hk⟩ with ⟨H₂, hH₂I, d₂, hN₂, hF₂, hCov₂⟩
      let H := subInter H₁ H₂
      have hHI : SubLe H I := fun x hx => hH₁I x hx.1
      refine ⟨H, hHI, max d₁ d₂, subInter_normal hN₁ hN₂, subInter_finite_index hF₁ hF₂, ?_⟩
      intro r hr s hs u
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
      | inl hlt =>
          have hu₁ := hCov₁ r hlt s hs u
          have hu₁' := socleMem_anti_sub C hHI hH₁I (fun _ hx => hx.1) s d₁ hu₁
          exact socleMem_le C H hHI s (Nat.le_max_left d₁ d₂) hu₁'
      | inr heq =>
          have hr_eq : r = ⟨k, hk⟩ := Fin.ext heq
          have hu₂ := hCov₂ s (hs.trans hr_eq) u
          have hu₂' := socleMem_anti_sub C hHI hH₂I (fun _ hx => hx.2) s d₂ hu₂
          exact socleMem_le C H hHI s (Nat.le_max_right d₁ d₂) hu₂'

private def mkSocleFiltration {G : GroupData} {I : Subgroup G}
    (C : ConstructibleSheaf G I) (H : Subgroup G) (hHI : SubLe H I)
    (hHNorm : IsNormalIn G H) (d : Nat)
    (hTop : ∀ (s : C.pt) (u : (C.stalk s).carrier), socleMem C H hHI s d u)
    (q : Nat) (cls : G.carrier → Fin q)
    (hcls : ∀ x y, I.mem x → I.mem y → (H.mem (G.mul (G.inv x) y) ↔ cls x = cls y)) :
    FiniteQuotientFiltration C where
  len := d
  step := fun i => socleSubsheaf C H hHI hHNorm i.val
  bot := fun _ _ => Iff.rfl
  top := hTop
  mono := fun i s _ hu => socleMem_mono C H hHI s i.val hu
  quotSize := q
  quotMap := cls
  inertia_factors := by
    intro i s u hu x y hx hy hq
    have hh : H.mem (G.mul (G.inv x) y) := (hcls x y hx hy).mpr hq
    have hstep : socleMem C H hHI s i.val
        ((C.stalk s).add (inertiaAct C (G.mul (G.inv x) y) (hHI _ hh) s u) ((C.stalk s).neg u)) :=
      hu (G.mul (G.inv x) y) hh
    have hact := socleMem_inertiaAct C H hHI hHNorm x hx s i.val hstep
    rw [inertiaAct_add, inertiaAct_neg, ← inertiaAct_mul] at hact
    have hmul : G.mul x (G.mul (G.inv x) y) = y := grp_mul_inv_cancel_left G x y
    have hcongr := inertiaAct_congr C hmul (I.mul_mem hx (hHI _ hh)) hy s u
    rw [hcongr] at hact
    exact hact

private theorem sheaf_monodromy_filtration {G : GroupData} {I : Subgroup G}
    (hINorm : IsNormalIn G I) (C : ConstructibleSheaf G I)
    (hSQ : StratumwiseQuasiUnipotent C) :
    Nonempty (FiniteQuotientFiltration C) := by
  rcases collect_strata hINorm C hSQ C.numStrata (Nat.le_refl _) with
    ⟨H, hHI, d, hHNorm, ⟨_, q, cls, hcls⟩, hCov⟩
  have hTop : ∀ (s : C.pt) (u : (C.stalk s).carrier), socleMem C H hHI s d u :=
    fun s u => hCov (C.stratum s) (C.stratum s).isLt s rfl u
  exact ⟨mkSocleFiltration C H hHI hHNorm d hTop q cls hcls⟩

/-! ### Section 5: Non-vacuous 2-stratum witness (Part 3) -/

private def witnessSub : Subgroup zTimesZ2 where
  mem := fun g => g.2 = false
  one_mem := rfl
  mul_mem := by
    intro a b ha hb
    change xor a.2 b.2 = false
    rw [ha, hb]; rfl
  inv_mem := fun ha => ha

private theorem witnessSub_normal : IsNormalIn zTimesZ2 witnessSub := by
  intro g h hh
  change xor (xor g.2 h.2) g.2 = false
  rw [hh]
  cases g.2 <;> rfl

private theorem witnessSub_finite_index :
    HasFiniteIndexIn (fullSubgroup zTimesZ2) witnessSub := by
  refine ⟨fun _ _ => trivial, 2,
    fun g => if g.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩, ?_⟩
  intro x y _ _
  change (xor x.2 y.2 = false) ↔
    ((if x.2 then (⟨1, by decide⟩ : Fin 2) else ⟨0, by decide⟩) =
      (if y.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩))
  cases x.2 <;> cases y.2 <;> decide

private theorem witness_socle_false (u : (witnessSheaf.stalk false).carrier) :
    socleMem witnessSheaf witnessSub (fun _ _ => trivial) false 2 u := by
  cases u with | mk u1 u2 =>
  intro h₁ hh₁ h₂ hh₂
  cases h₁ with | mk a1 b1 =>
  cases h₂ with | mk a2 b2 =>
  change b1 = false at hh₁
  change b2 = false at hh₂
  subst hh₁; subst hh₂
  show (((u1 + a1 * u2) + -u1) + a2 * (u2 + -u2) + -((u1 + a1 * u2) + -u1),
    (u2 + -u2) + -(u2 + -u2)) = (0, 0)
  exact Prod.ext (by omega) (by omega)

private theorem witness_socle_true (u : (witnessSheaf.stalk true).carrier) :
    socleMem witnessSheaf witnessSub (fun _ _ => trivial) true 1 u := by
  intro h hh
  cases h with | mk a b =>
  change b = false at hh
  subst hh
  exact Int.add_right_neg u

private theorem witness_stratumwise_qu : StratumwiseQuasiUnipotent witnessSheaf := by
  intro r
  rcases r with ⟨rv, hr⟩
  cases rv with
  | zero =>
      refine ⟨witnessSub, fun _ _ => trivial, 2, witnessSub_normal, witnessSub_finite_index, ?_⟩
      intro s hs u
      cases s with
      | false => exact witness_socle_false u
      | true =>
          have hcontra : (1 : Nat) = 0 := congrArg Fin.val hs
          exact absurd hcontra (by decide)
  | succ rv' =>
      cases rv' with
      | zero =>
          refine ⟨witnessSub, fun _ _ => trivial, 1, witnessSub_normal, witnessSub_finite_index, ?_⟩
          intro s hs u
          cases s with
          | false =>
              have hcontra : (0 : Nat) = 1 := congrArg Fin.val hs
              exact absurd hcontra (by decide)
          | true => exact witness_socle_true u
      | succ rv'' =>
          change rv'' + 2 < 2 at hr
          omega

private theorem fin_pigeonhole :
    ∀ (q : Nat) (f : Fin (q + 1) → Fin q),
      ∃ (i j : Fin (q + 1)), i ≠ j ∧ f i = f j := by
  intro q
  induction q with
  | zero =>
      intro f
      exact absurd (f ⟨0, by decide⟩).isLt (Nat.not_lt_zero _)
  | succ q ih =>
      intro f
      let last : Fin (q + 2) := ⟨q + 1, Nat.lt_succ_self (q + 1)⟩
      -- Either some earlier index hits `f last`, or all earlier indices avoid `f last`.
      let hit : Nat → Prop := fun k => ∃ (i : Fin (q + 1)), i.val < k ∧ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      have hdec : ∀ k, k ≤ q + 1 →
          hit k ∨ (∀ (i : Fin (q + 1)), i.val < k → f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last) := by
        intro k
        induction k with
        | zero =>
            intro _
            exact Or.inr (fun i hi => absurd hi (Nat.not_lt_zero _))
        | succ k ihk =>
            intro hk
            cases ihk (Nat.le_of_succ_le hk) with
            | inl hhit =>
                rcases hhit with ⟨i, hi, hfeq⟩
                exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hfeq⟩
            | inr hno =>
                if heq : f ⟨k, Nat.lt_succ_of_lt hk⟩ = f last then
                  exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, heq⟩
                else
                  refine Or.inr (fun i hi => ?_)
                  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
                  | inl hlt => exact hno i hlt
                  | inr hkeq =>
                      have : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (q + 2)) = ⟨k, Nat.lt_succ_of_lt hk⟩ :=
                        Fin.ext hkeq
                      rw [this]
                      exact heq
      cases hdec (q + 1) (Nat.le_refl _) with
      | inl hhit =>
          rcases hhit with ⟨i, _, hfeq⟩
          refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hfeq⟩
          intro heq
          have hv : i.val = q + 1 := congrArg Fin.val heq
          omega
      | inr hno =>
          -- Map `i : Fin (q + 1)` into `Fin q` by skipping `(f last).val`.
          let g : Fin (q + 1) → Fin q := fun i =>
            let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            have hne : y ≠ f last := hno i i.isLt
            if hlt : y.val < (f last).val then
              ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
            else
              have hgt : (f last).val < y.val := by
                have hne' : y.val ≠ (f last).val := fun h => hne (Fin.ext h)
                omega
              ⟨y.val - 1, by omega⟩
          rcases ih g with ⟨i, j, hij, hgeq⟩
          refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
          · intro heq
            have hv : i.val = j.val := congrArg (Fin.val : Fin (q + 2) → Nat) heq
            exact hij (Fin.ext hv)
          · have hval : (g i).val = (g j).val := congrArg Fin.val hgeq
            have hni : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
              fun h => hno i i.isLt (Fin.ext h)
            have hnj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
              fun h => hno j j.isLt (Fin.ext h)
            simp only [g] at hval
            split at hval <;> split at hval <;> simp only at hval
            · exact Fin.ext hval
            · omega
            · omega
            · exact Fin.ext (by omega)

private theorem witness_not_finite_quotient :
    ¬ ∃ (q : Nat) (f : zTimesZ2.carrier → Fin q),
      ∀ x y, f x = f y →
        ∀ u : (witnessSheaf.stalk false).carrier,
          witnessSheaf.act x false u = witnessSheaf.act y false u := by
  intro ⟨q, f, hf⟩
  let g : Fin (q + 1) → Fin q := fun i => f (Int.ofNat i.val, false)
  rcases fin_pigeonhole q g with ⟨i, j, hij, hgeq⟩
  have hact := hf (Int.ofNat i.val, false) (Int.ofNat j.val, false) hgeq (0, 1)
  have h1 : (0 + Int.ofNat i.val * 1 : Int) = 0 + Int.ofNat j.val * 1 :=
    congrArg Prod.fst hact
  rw [Int.zero_add, Int.zero_add, Int.mul_one, Int.mul_one] at h1
  have hv : i.val = j.val := Int.ofNat.inj h1
  exact hij (Fin.ext hv)

private theorem witness_strict_filtration :
    ∃ (F : FiniteQuotientFiltration witnessSheaf) (hlen : F.len = 2),
      (∃ u, (F.step ⟨1, by omega⟩).mem false u ∧ u ≠ (witnessSheaf.stalk false).zero) ∧
      (∃ u, ¬ (F.step ⟨1, by omega⟩).mem false u) := by
  have hTop : ∀ (s : witnessSheaf.pt) (u : (witnessSheaf.stalk s).carrier),
      socleMem witnessSheaf witnessSub (fun _ _ => trivial) s 2 u := by
    intro s u
    cases s with
    | false => exact witness_socle_false u
    | true =>
        exact socleMem_mono witnessSheaf witnessSub (fun _ _ => trivial) true 1
          (witness_socle_true u)
  rcases witnessSub_finite_index with ⟨_, q, cls, hcls⟩
  let F := mkSocleFiltration witnessSheaf witnessSub (fun _ _ => trivial)
    witnessSub_normal 2 hTop q cls hcls
  refine ⟨F, rfl, ?_, ?_⟩
  · refine ⟨(1, 0), ?_, ?_⟩
    · intro h hh
      cases h with | mk a b =>
      change b = false at hh
      subst hh
      show ((1 + a * 0) + -1, 0 + -0) = (0, 0)
      exact Prod.ext (by omega) (by omega)
    · intro heq
      have h1 : (1 : Int) = 0 := congrArg Prod.fst heq
      omega
  · refine ⟨(0, 1), ?_⟩
    intro hmem
    have h1 := hmem (1, false) rfl
    have hfst : ((0 + 1 * 1) + -0 : Int) = 0 := congrArg Prod.fst h1
    omega

/-! ### Section 6: Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_122351.main := by
  exact ⟨fun _ _ hINorm C hSQ => sheaf_monodromy_filtration hINorm C hSQ,
    fun _ _ _ hINorm hHI cs hCov => normal_core_upgrade hINorm hHI cs hCov,
    ⟨witness_stratumwise_qu, witness_not_finite_quotient, witness_strict_filtration⟩⟩
