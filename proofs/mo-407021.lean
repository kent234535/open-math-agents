import OMAStatements.S_mo_407021

namespace OMA.P_mo_407021

open OMA.S_mo_407021

/-! ## Section 1: Well-Order Rigidity -/

private theorem orderEmbed_not_lt {D : Type 0} (W : WellOrder D)
    (f : OrderEmbed W W) (x : D) : ¬ W.lt (f.toFun x) x := by
  refine W.wf.induction (C := fun y => ¬ W.lt (f.toFun y) y) x (fun y ih => ?_)
  intro hlt
  exact ih (f.toFun y) hlt (f.strictMono hlt)

private theorem no_self_proper_embed {D : Type 0} (W : WellOrder D) :
    ¬ ProperInitEmbed W W := by
  rintro ⟨b, ⟨e⟩⟩
  let f : OrderEmbed W W :=
    { toFun := fun x => (e.toFun x).val
      strictMono := fun h => e.strictMono h }
  exact orderEmbed_not_lt W f b (e.toFun b).property

private theorem orderIso_inv_strictMono {D₁ D₂ : Type 0}
    {W₁ : WellOrder D₁} {W₂ : WellOrder D₂}
    (f : OrderIso W₁ W₂) {x y : D₂} (h : W₂.lt x y) :
    W₁.lt (f.invFun x) (f.invFun y) := by
  rcases W₁.trichotomy (f.invFun x) (f.invFun y) with hlt | heq | hgt
  · exact hlt
  · exfalso
    have hxy : x = y := by
      rw [← f.right_inv x, ← f.right_inv y, heq]
    subst hxy
    exact W₂.irrefl x h
  · exfalso
    have hyx : W₂.lt y x := by
      have h1 := f.strictMono hgt
      rw [f.right_inv y, f.right_inv x] at h1
      exact h1
    exact W₂.irrefl x (W₂.trans h hyx)

private theorem orderIso_unique {D₁ D₂ : Type 0}
    {W₁ : WellOrder D₁} {W₂ : WellOrder D₂}
    (f g : OrderIso W₁ W₂) (x : D₁) : f.toFun x = g.toFun x := by
  let fg : OrderEmbed W₁ W₁ :=
    { toFun := fun z => g.invFun (f.toFun z)
      strictMono := fun h => orderIso_inv_strictMono g (f.strictMono h) }
  let gf : OrderEmbed W₁ W₁ :=
    { toFun := fun z => f.invFun (g.toFun z)
      strictMono := fun h => orderIso_inv_strictMono f (g.strictMono h) }
  have h1 : ¬ W₁.lt (g.invFun (f.toFun x)) x := orderEmbed_not_lt W₁ fg x
  have h2 : ¬ W₁.lt (f.invFun (g.toFun x)) x := orderEmbed_not_lt W₁ gf x
  rcases W₁.trichotomy (g.invFun (f.toFun x)) x with hlt | heq | hgt
  · exact False.elim (h1 hlt)
  · rw [← g.right_inv (f.toFun x), heq]
  · exfalso
    have h3 : W₂.lt (g.toFun x) (f.toFun x) := by
      have hm := g.strictMono hgt
      rw [g.right_inv (f.toFun x)] at hm
      exact hm
    have h4 : W₁.lt (f.invFun (g.toFun x)) x := by
      have hm := orderIso_inv_strictMono f h3
      rw [f.left_inv x] at hm
      exact hm
    exact h2 h4

/-! ## Section 2: Gandy vs. Non-Gandy Admissible Recursion Systems -/

private def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private theorem lexLt_wf : WellFounded lexLt := by
  constructor
  intro p
  rcases p with ⟨a, b⟩
  revert b
  refine Nat.lt_wfRel.wf.induction (C := fun a => ∀ b, Acc lexLt (a, b)) a (fun a iha => ?_)
  intro b
  refine Nat.lt_wfRel.wf.induction (C := fun b => Acc lexLt (a, b)) b (fun b ihb => ?_)
  constructor
  rintro ⟨a', b'⟩ (h1 | ⟨h1, h2⟩)
  · exact iha a' h1 b'
  · subst h1
    exact ihb b' h2

private def lexWO : WellOrder (Nat × Nat) where
  lt := lexLt
  irrefl := fun ⟨a, b⟩ h => by
    rcases h with h1 | ⟨_, h2⟩ <;> omega
  trans := fun h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨h1a.trans h2a, Nat.lt_trans h1b h2b⟩
  trichotomy := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
    if h1 : a₁ < a₂ then exact Or.inl (Or.inl h1)
    else if h2 : a₂ < a₁ then exact Or.inr (Or.inr (Or.inl h2))
    else
      have ha : a₁ = a₂ := by omega
      subst ha
      if h3 : b₁ < b₂ then exact Or.inl (Or.inr ⟨rfl, h3⟩)
      else if h4 : b₂ < b₁ then exact Or.inr (Or.inr (Or.inr ⟨rfl, h4⟩))
      else
        have hb : b₁ = b₂ := by omega
        subst hb
        exact Or.inr (Or.inl rfl)
  wf := lexLt_wf

private def succNatLt (W : WellOrder Nat) (x y : Nat) : Prop :=
  match x, y with
  | _, 0 => x ≠ 0
  | 0, _ + 1 => False
  | m + 1, n + 1 => W.lt m n

private theorem succNatLt_wf (W : WellOrder Nat) : WellFounded (succNatLt W) := by
  have hsucc : ∀ n : Nat, Acc (succNatLt W) (n + 1) := by
    intro n
    refine W.wf.induction (C := fun m => Acc (succNatLt W) (m + 1)) n (fun m ih => ?_)
    constructor
    intro x hx
    cases x with
    | zero => exact False.elim hx
    | succ k => exact ih k hx
  constructor
  intro x
  cases x with
  | succ n => exact hsucc n
  | zero =>
    constructor
    intro y hy
    cases y with
    | zero => exact False.elim (hy rfl)
    | succ n => exact hsucc n

private def succNatWO (W : WellOrder Nat) : WellOrder Nat where
  lt := succNatLt W
  irrefl := fun x => by
    cases x with
    | zero => intro h; exact h rfl
    | succ n => exact W.irrefl n
  trans := fun {x y z} h1 h2 => by
    cases x with
    | zero =>
      cases y with
      | zero => exact False.elim (h1 rfl)
      | succ _ => exact False.elim h1
    | succ m =>
      cases z with
      | zero => exact Nat.succ_ne_zero m
      | succ k =>
        cases y with
        | zero => exact False.elim h2
        | succ n => exact W.trans h1 h2
  trichotomy := fun x y => by
    cases x with
    | zero =>
      cases y with
      | zero => exact Or.inr (Or.inl rfl)
      | succ n => exact Or.inr (Or.inr (Nat.succ_ne_zero n))
    | succ m =>
      cases y with
      | zero => exact Or.inl (Nat.succ_ne_zero m)
      | succ n =>
        rcases W.trichotomy m n with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (congrArg Nat.succ h))
        · exact Or.inr (Or.inr h)
  wf := succNatLt_wf W

private theorem properInitEmbed_succNatWO (W : WellOrder Nat) :
    ProperInitEmbed W (succNatWO W) :=
  ⟨0, ⟨{ toFun := fun n => ⟨n + 1, Nat.succ_ne_zero n⟩
         strictMono := fun h => h }⟩⟩

private def divModKey (m : Nat) (k : Nat) : Nat × Nat :=
  (k % (m + 1), k / (m + 1))

private def divModWO (m : Nat) : WellOrder Nat where
  lt := fun x y => lexLt (divModKey m x) (divModKey m y)
  irrefl := fun x => lexWO.irrefl (divModKey m x)
  trans := fun h1 h2 => lexWO.trans h1 h2
  trichotomy := fun x y =>
    match lexWO.trichotomy (divModKey m x) (divModKey m y) with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
    | Or.inr (Or.inl h) =>
      Or.inr (Or.inl (by
        have h1 : x % (m + 1) = y % (m + 1) := congrArg Prod.fst h
        have h2 : x / (m + 1) = y / (m + 1) := congrArg Prod.snd h
        have hx := Nat.div_add_mod x (m + 1)
        have hy := Nat.div_add_mod y (m + 1)
        rw [← hx, ← hy, h1, h2]))
  wf := InvImage.wf (divModKey m) lexLt_wf

private def gandyModel : AdmRecSystem where
  baseDom := Nat
  base := natWO
  nextDom := Nat × Nat
  nextAdm := lexWO
  base_lt_next :=
    ⟨(1, 0), ⟨{ toFun := fun n => ⟨(0, n), Or.inl (Nat.zero_lt_succ 0)⟩
                strictMono := fun h => Or.inr ⟨rfl, h⟩ }⟩⟩
  RecWO := fun W => ∃ k : Nat, Nonempty (OrderEmbed W (initSeg lexWO (k + 1, 0)))
  rec_base :=
    ⟨0, ⟨{ toFun := fun n => ⟨(0, n), Or.inl (Nat.zero_lt_succ 0)⟩
           strictMono := fun h => Or.inr ⟨rfl, h⟩ }⟩⟩
  rec_lt_next := fun _ ⟨k, h⟩ => ⟨(k + 1, 0), h⟩
  rec_closed_succ := fun W ⟨k, ⟨e⟩⟩ =>
    ⟨succNatWO W,
      ⟨k + 1, ⟨{
        toFun := fun x =>
          match x with
          | 0 => ⟨(k + 1, 0), Or.inl (Nat.lt_succ_self (k + 1))⟩
          | n + 1 => ⟨(e.toFun n).val, lexWO.trans (e.toFun n).property (Or.inl (Nat.lt_succ_self (k + 1)))⟩
        strictMono := fun {x y} h => by
          cases x with
          | zero =>
            cases y with
            | zero => exact False.elim (h rfl)
            | succ _ => exact False.elim h
          | succ m =>
            cases y with
            | zero => exact (e.toFun m).property
            | succ n => exact e.strictMono h }⟩⟩,
      properInitEmbed_succNatWO W⟩

private theorem gandyModel_isGandy : IsGandy gandyModel := by
  rintro ⟨m, n⟩
  refine ⟨divModWO m, ?_, ?_⟩
  · refine ⟨m, ⟨{
      toFun := fun k => ⟨divModKey m k, Or.inl (Nat.mod_lt k (Nat.zero_lt_succ m))⟩
      strictMono := fun h => h }⟩⟩
  · refine ⟨{
      toFun := fun p => p.val.2 * (m + 1) + p.val.1
      strictMono := fun {p q} hpq => by
        have hp1 : p.val.1 < m + 1 := by
          rcases p.property with h | ⟨h, _⟩ <;> omega
        have hq1 : q.val.1 < m + 1 := by
          rcases q.property with h | ⟨h, _⟩ <;> omega
        have hpm : (p.val.2 * (m + 1) + p.val.1) % (m + 1) = p.val.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
        have hpd : (p.val.2 * (m + 1) + p.val.1) / (m + 1) = p.val.2 := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ m), Nat.div_eq_of_lt hp1, Nat.add_zero]
        have hqm : (q.val.2 * (m + 1) + q.val.1) % (m + 1) = q.val.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq1]
        have hqd : (q.val.2 * (m + 1) + q.val.1) / (m + 1) = q.val.2 := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_succ m), Nat.div_eq_of_lt hq1, Nat.add_zero]
        change lexLt (divModKey m (p.val.2 * (m + 1) + p.val.1))
          (divModKey m (q.val.2 * (m + 1) + q.val.1))
        dsimp only [divModKey]
        rw [hpm, hpd, hqm, hqd]
        exact hpq }⟩

private def nonGandyModel : AdmRecSystem where
  baseDom := Nat
  base := natWO
  nextDom := Nat × Nat
  nextAdm := lexWO
  base_lt_next :=
    ⟨(1, 0), ⟨{ toFun := fun n => ⟨(0, n), Or.inl (Nat.zero_lt_succ 0)⟩
                strictMono := fun h => Or.inr ⟨rfl, h⟩ }⟩⟩
  RecWO := fun W => ∃ k : Nat, Nonempty (OrderEmbed W (initSeg lexWO (1, k)))
  rec_base :=
    ⟨0, ⟨{ toFun := fun n => ⟨(0, n), Or.inl (Nat.zero_lt_succ 0)⟩
           strictMono := fun h => Or.inr ⟨rfl, h⟩ }⟩⟩
  rec_lt_next := fun _ ⟨k, h⟩ => ⟨(1, k), h⟩
  rec_closed_succ := fun W ⟨k, ⟨e⟩⟩ =>
    ⟨succNatWO W,
      ⟨k + 1, ⟨{
        toFun := fun x =>
          match x with
          | 0 => ⟨(1, k), Or.inr ⟨rfl, Nat.lt_succ_self k⟩⟩
          | n + 1 => ⟨(e.toFun n).val, lexWO.trans (e.toFun n).property (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)⟩
        strictMono := fun {x y} h => by
          cases x with
          | zero =>
            cases y with
            | zero => exact False.elim (h rfl)
            | succ _ => exact False.elim h
          | succ m =>
            cases y with
            | zero => exact (e.toFun m).property
            | succ n => exact e.strictMono h }⟩⟩,
      properInitEmbed_succNatWO W⟩

private theorem nonGandyModel_notGandy :
    ¬ IsGandy nonGandyModel ∧
    ∃ b : nonGandyModel.nextDom, ∀ W, nonGandyModel.RecWO W →
      Nonempty (OrderEmbed W (initSeg nonGandyModel.nextAdm b)) := by
  constructor
  · intro hg
    rcases hg (2, 0) with ⟨W, ⟨k, ⟨e2⟩⟩, ⟨e1⟩⟩
    have hlt : lexLt (1, k) (2, 0) := Or.inl (by omega)
    have hself : ProperInitEmbed (initSeg lexWO (2, 0)) (initSeg lexWO (2, 0)) :=
      ⟨⟨(1, k), hlt⟩, ⟨{
        toFun := fun x =>
          let y := e2.toFun (e1.toFun x)
          ⟨⟨y.val, lexWO.trans y.property hlt⟩, y.property⟩
        strictMono := fun h => e2.strictMono (e1.strictMono h) }⟩⟩
    exact no_self_proper_embed (initSeg lexWO (2, 0)) hself
  · refine ⟨(2, 0), fun W ⟨k, ⟨e⟩⟩ => ?_⟩
    have hlt : lexLt (1, k) (2, 0) := Or.inl (by omega)
    exact ⟨{
      toFun := fun x => ⟨(e.toFun x).val, lexWO.trans (e.toFun x).property hlt⟩
      strictMono := fun h => e.strictMono h }⟩

/-! ## Section 3: Iterated α-Jumps and Spector Uniqueness -/

private theorem iterJump_fin_degEq {α : Type 0} (S : AlphaCompSystem α)
    (X Y : α → Bool) (n : Nat) (h : S.degEq X Y) :
    S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n)) := by
  induction n with
  | zero => exact h
  | succ k ih => exact ⟨S.jump_mono ih.1, S.jump_mono ih.2⟩

private theorem degLt_of_degLt_le {α : Type 0} (S : AlphaCompSystem α)
    {X Y Z : α → Bool} (h1 : S.degLt X Y) (h2 : S.le Y Z) : S.degLt X Z :=
  ⟨S.le_trans h1.1 h2, fun hzx => h1.2 (S.le_trans h2 hzx)⟩

private theorem iterJump_notLt_degLt {α : Type 0} (S : AlphaCompSystem α)
    (X : α → Bool) :
    ∀ (b a : OrdNot), IsValidNot b → NotLt a b →
      S.degLt (iterJump S X a) (iterJump S X b)
  | .zero, _, _, h => nomatch h
  | .succ b, a, hval, h => by
    cases h with
    | succ_self =>
      exact ⟨S.le_jump _, S.jump_strict _⟩
    | succ_trans h' =>
      exact degLt_of_degLt_le S (iterJump_notLt_degLt S X b a hval h') (S.le_jump _)
  | .lim f, a, hval, h => by
    cases h with
    | lim_mem _ i =>
      have hstep := iterJump_notLt_degLt S X (f (i + 1)) (f i) (hval.1 (i + 1)) (hval.2 i)
      exact degLt_of_degLt_le S hstep (S.join_ub (fun j => iterJump S X (f j)) (i + 1))
    | lim_trans i h' =>
      have hsub := iterJump_notLt_degLt S X (f i) a (hval.1 i) h'
      exact degLt_of_degLt_le S hsub (S.join_ub (fun j => iterJump S X (f j)) i)

private theorem iterJump_effLe {α : Type 0} (S : AlphaCompSystem α)
    (X : α → Bool) {a b : OrdNot} (h : EffLe S a b) :
    S.le (iterJump S X a) (iterJump S X b) := by
  induction h with
  | zero => exact S.le_refl X
  | succ _ ih => exact S.jump_mono ih
  | lim r hr huni =>
    exact S.le_trans (S.join_uni_mono (huni X))
      (S.join_reindex (fun i => iterJump S X _) hr)

private theorem iterJump_effEquiv {α : Type 0} (S : AlphaCompSystem α)
    (X : α → Bool) {a b : OrdNot} (h : EffEquiv S a b) :
    S.degEq (iterJump S X a) (iterJump S X b) :=
  ⟨iterJump_effLe S X h.1, iterJump_effLe S X h.2⟩

/-! ## Section 4: Concrete AlphaCompSystem and Non-Uniform Separation -/

private def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private def pair (a b : Nat) : Nat :=
  tri (a + b) + b

private def unpairLoop (rem d : Nat) : Nat × Nat :=
  if h : rem < d + 1 then (d - rem, rem)
  else unpairLoop (rem - (d + 1)) (d + 1)
termination_by rem

private def unpair (k : Nat) : Nat × Nat :=
  unpairLoop k 0

private theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | succ k ih =>
    if hak : a ≤ k then
      have := ih hak
      dsimp only [tri]; omega
    else
      have ha : a = k + 1 := by omega
      subst ha; exact Nat.le_refl _

private theorem unpairLoop_tri (d m b : Nat) (hb : b ≤ d + m) :
    unpairLoop (tri (d + m) - tri d + b) d = (d + m - b, b) := by
  induction m generalizing d with
  | zero =>
    have h1 : tri (d + 0) - tri d + b = b := by simp
    rw [h1]
    unfold unpairLoop
    have hlt : b < d + 1 := by omega
    rw [dif_pos hlt]
    exact Prod.ext (by omega) rfl
  | succ k ih =>
    have hge : ¬ (tri (d + (k + 1)) - tri d + b < d + 1) := by
      have htri : tri (d + (k + 1)) ≥ tri d + (d + 1) := by
        have hstep : ∀ t : Nat, tri (d + (t + 1)) ≥ tri d + (d + 1) := by
          intro t
          induction t with
          | zero => simp [tri]
          | succ s ihs =>
            have : d + (s + 1 + 1) = (d + (s + 1)) + 1 := by omega
            rw [this, tri]
            omega
        exact hstep k
      omega
    unfold unpairLoop
    rw [dif_neg hge]
    have hrew : tri (d + (k + 1)) - tri d + b - (d + 1) =
        tri ((d + 1) + k) - tri (d + 1) + b := by
      have h1 : d + (k + 1) = (d + 1) + k := by omega
      have h2 : tri (d + 1) = tri d + (d + 1) := rfl
      have hmono : tri (d + 1) ≤ tri ((d + 1) + k) := tri_mono (by omega)
      rw [h1, h2]
      omega
    rw [hrew]
    have hres := ih (d + 1) (by omega)
    rw [hres]
    exact Prod.ext (by omega) rfl

private theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  have h := unpairLoop_tri 0 (a + b) b (by omega)
  have h0 : tri (0 + (a + b)) - tri 0 + b = tri (a + b) + b := by
    simp [tri]
  rw [h0] at h
  rw [h]
  exact Prod.ext (by omega) rfl

private theorem unpairLoop_le (rem d : Nat) :
    (unpairLoop rem d).1 ≤ rem + d ∧ (unpairLoop rem d).2 ≤ rem := by
  unfold unpairLoop
  split
  · constructor <;> omega
  · have ih := unpairLoop_le (rem - (d + 1)) (d + 1)
    constructor <;> omega
termination_by rem

private theorem unpair_le (k : Nat) : (unpair k).1 ≤ k ∧ (unpair k).2 ≤ k := by
  unfold unpair
  have h := unpairLoop_le k 0
  exact ⟨by omega, h.2⟩

/-- Countable class of primitive index re-encodings. -/
private inductive PrimFn : Type 0 where
  | id : PrimFn
  | const : Nat → PrimFn
  | succ : PrimFn
  | comp : PrimFn → PrimFn → PrimFn

private def evalPrim : PrimFn → Nat → Nat
  | .id, i => i
  | .const c, _ => c
  | .succ, i => i + 1
  | .comp f g, i => evalPrim f (evalPrim g i)

private def encodePrim : PrimFn → Nat
  | .id => 0
  | .const c => pair 0 c + 1
  | .succ => pair 1 0 + 1
  | .comp f g => pair 2 (pair (encodePrim f) (encodePrim g)) + 1

private def decodePrim : Nat → PrimFn
  | 0 => .id
  | m + 1 =>
    match (unpair m).1 with
    | 0 => .const (unpair m).2
    | 1 => .succ
    | _ =>
      have _h1 : (unpair (unpair m).2).1 < m + 1 := by
        have hp := unpair_le m
        have hq := unpair_le (unpair m).2
        omega
      have _h2 : (unpair (unpair m).2).2 < m + 1 := by
        have hp := unpair_le m
        have hq := unpair_le (unpair m).2
        omega
      .comp (decodePrim (unpair (unpair m).2).1) (decodePrim (unpair (unpair m).2).2)
termination_by n => n

private theorem decodePrim_encodePrim (f : PrimFn) : decodePrim (encodePrim f) = f := by
  induction f with
  | id => unfold encodePrim decodePrim; rfl
  | const c =>
    unfold encodePrim decodePrim
    simp only [unpair_pair]
  | succ =>
    unfold encodePrim decodePrim
    simp only [unpair_pair]
  | comp f g ihf ihg =>
    unfold encodePrim
    conv => lhs; unfold decodePrim
    simp only [unpair_pair]
    rw [ihf, ihg]

/-- Countable class of oracle-calling total programs. -/
private inductive Prog : Type 0 where
  | idOracle : Prog
  | neg : Prog → Prog
  | comp : Prog → Prog → Prog
  | diag : Prog → Prog
  | atCode : Nat → Prog → Prog
  | liftJump : Prog → Prog
  | slice : Nat → Prog
  | mapJoin : Prog → Prog
  | reindex : PrimFn → Prog
  | projZero : Prog

private def encodeProg : Prog → Nat
  | .idOracle => 0
  | .neg p => pair 0 (encodeProg p) + 1
  | .comp p q => pair 1 (pair (encodeProg p) (encodeProg q)) + 1
  | .diag p => pair 2 (encodeProg p) + 1
  | .atCode c p => pair 3 (pair c (encodeProg p)) + 1
  | .liftJump p => pair 4 (encodeProg p) + 1
  | .slice i => pair 5 i + 1
  | .mapJoin p => pair 6 (encodeProg p) + 1
  | .reindex f => pair 7 (encodePrim f) + 1
  | .projZero => pair 8 0 + 1

private def decodeProg : Nat → Prog
  | 0 => .idOracle
  | m + 1 =>
    have _hp2 : (unpair m).2 < m + 1 := by
      have hp := unpair_le m; omega
    match (unpair m).1 with
    | 0 => .neg (decodeProg (unpair m).2)
    | 1 =>
      have _hq1 : (unpair (unpair m).2).1 < m + 1 := by
        have hq := unpair_le (unpair m).2; omega
      have _hq2 : (unpair (unpair m).2).2 < m + 1 := by
        have hq := unpair_le (unpair m).2; omega
      .comp (decodeProg (unpair (unpair m).2).1) (decodeProg (unpair (unpair m).2).2)
    | 2 => .diag (decodeProg (unpair m).2)
    | 3 =>
      have _hq2 : (unpair (unpair m).2).2 < m + 1 := by
        have hq := unpair_le (unpair m).2; omega
      .atCode (unpair (unpair m).2).1 (decodeProg (unpair (unpair m).2).2)
    | 4 => .liftJump (decodeProg (unpair m).2)
    | 5 => .slice (unpair m).2
    | 6 => .mapJoin (decodeProg (unpair m).2)
    | 7 => .reindex (decodePrim (unpair m).2)
    | _ => .projZero
termination_by n => n

private theorem decodeProg_encodeProg (p : Prog) : decodeProg (encodeProg p) = p := by
  induction p with
  | idOracle => unfold encodeProg decodeProg; rfl
  | neg p ih =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ih]
  | comp p q ihp ihq =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ihp, ihq]
  | diag p ih =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ih]
  | atCode c p ih =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ih]
  | liftJump p ih =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ih]
  | slice i =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]
  | mapJoin p ih =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [ih]
  | reindex f =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]; rw [decodePrim_encodePrim]
  | projZero =>
    unfold encodeProg; conv => lhs; unfold decodeProg
    simp only [unpair_pair]

private def evalProg : Prog → (Nat → Bool) → Nat → Bool
  | .idOracle, X, n => X n
  | .neg p, X, n => !(evalProg p X n)
  | .comp p q, X, n => evalProg p (evalProg q X) n
  | .diag p, X, n => evalProg p X (pair n n)
  | .atCode c p, X, n => evalProg p X (pair c n)
  | .liftJump p, Z, k =>
      let u := unpair k
      Z (pair (encodeProg (.comp (decodeProg u.1) p)) u.2)
  | .slice i, Z, n => Z (pair i n)
  | .mapJoin p, Z, k =>
      let u := unpair k
      evalProg p (fun n => Z (pair u.1 n)) u.2
  | .reindex f, Z, k =>
      let u := unpair k
      Z (pair (evalPrim f u.1) u.2)
  | .projZero, Z, i => Z (pair i 0)

private def progJump (X : Nat → Bool) (k : Nat) : Bool :=
  !(evalProg (decodeProg (unpair k).1) X (unpair k).2)

private def progJoin (F : Nat → Nat → Bool) (k : Nat) : Bool :=
  F (unpair k).1 (unpair k).2

private def concreteCompSystem : AlphaCompSystem Nat where
  le := fun X Y => ∃ p : Prog, ∀ n, evalProg p Y n = X n
  le_refl := fun _ => ⟨.idOracle, fun _ => rfl⟩
  le_trans := fun ⟨p, hp⟩ ⟨q, hq⟩ =>
    ⟨.comp p q, fun n => by
      change evalProg p (evalProg q _) n = _
      have hqe : evalProg q _ = _ := funext hq
      rw [hqe, hp]⟩
  UniLe := fun F G => ∃ p : Prog, ∀ i n, evalProg p (G i) n = F i n
  uniLe_refl := fun _ => ⟨.idOracle, fun _ _ => rfl⟩
  uniLe_trans := fun ⟨p, hp⟩ ⟨q, hq⟩ =>
    ⟨.comp p q, fun i n => by
      change evalProg p (evalProg q _) n = _
      have hqe : evalProg q _ = _ := funext (hq i)
      rw [hqe, hp]⟩
  uniLe_const := fun ⟨p, hp⟩ => ⟨p, fun _ n => hp n⟩
  CompFn := fun r => ∃ f : PrimFn, ∀ i, evalPrim f i = r i
  compFn_id := ⟨.id, fun _ => rfl⟩
  compFn_comp := fun ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨.comp f g, fun i => by
      change evalPrim f (evalPrim g i) = _
      rw [hg, hf]⟩
  jump := progJump
  le_jump := fun X =>
    ⟨.atCode (encodeProg (.neg .idOracle)) .idOracle, fun n => by
      change progJump X (pair (encodeProg (.neg .idOracle)) n) = X n
      unfold progJump
      rw [unpair_pair, decodeProg_encodeProg]
      change (!(!(X n))) = X n
      cases X n <;> rfl⟩
  jump_strict := fun X ⟨p, hp⟩ => by
    let e := encodeProg (.diag p)
    have h1 : evalProg (.diag p) X e = progJump X (pair e e) := hp (pair e e)
    have h2 : progJump X (pair e e) = !(evalProg (.diag p) X e) := by
      unfold progJump
      rw [unpair_pair, decodeProg_encodeProg]
    rw [h2] at h1
    cases hval : evalProg (.diag p) X e <;> rw [hval] at h1 <;> exact Bool.noConfusion h1
  jump_mono := fun {X Y} ⟨p, hp⟩ =>
    ⟨.liftJump p, fun k => by
      change progJump Y (pair (encodeProg (.comp (decodeProg (unpair k).1) p)) (unpair k).2) =
        progJump X k
      unfold progJump
      rw [unpair_pair, decodeProg_encodeProg]
      change (!(evalProg (decodeProg (unpair k).1) (evalProg p Y) (unpair k).2)) =
        (!(evalProg (decodeProg (unpair k).1) X (unpair k).2))
      have hpe : evalProg p Y = X := funext hp
      rw [hpe]⟩
  uniLe_jump := fun {F G} ⟨p, hp⟩ =>
    ⟨.liftJump p, fun i k => by
      change progJump (G i) (pair (encodeProg (.comp (decodeProg (unpair k).1) p)) (unpair k).2) =
        progJump (F i) k
      unfold progJump
      rw [unpair_pair, decodeProg_encodeProg]
      change (!(evalProg (decodeProg (unpair k).1) (evalProg p (G i)) (unpair k).2)) =
        (!(evalProg (decodeProg (unpair k).1) (F i) (unpair k).2))
      have hpe : evalProg p (G i) = F i := funext (hp i)
      rw [hpe]⟩
  join := progJoin
  join_ub := fun F i =>
    ⟨.slice i, fun n => by
      change progJoin F (pair i n) = F i n
      unfold progJoin
      rw [unpair_pair]⟩
  join_uni_mono := fun {F G} ⟨p, hp⟩ =>
    ⟨.mapJoin p, fun k => by
      change evalProg p (fun n => progJoin G (pair (unpair k).1 n)) (unpair k).2 =
        progJoin F k
      have hslice : (fun n => progJoin G (pair (unpair k).1 n)) = G (unpair k).1 := by
        funext n; unfold progJoin; rw [unpair_pair]
      rw [hslice, hp]
      rfl⟩
  join_reindex := fun F {r} ⟨f, hf⟩ =>
    ⟨.reindex f, fun k => by
      change progJoin F (pair (evalPrim f (unpair k).1) (unpair k).2) =
        progJoin (fun i => F (r i)) k
      unfold progJoin
      rw [unpair_pair, hf]⟩

private theorem progJump_zero (X : Nat → Bool) : progJump X 0 = !(X 0) := by
  unfold progJump
  have h0 : unpair 0 = (0, 0) := unpair_pair 0 0
  rw [h0]
  dsimp only
  unfold decodeProg
  rfl

private theorem iterJump_fin_zero (n : Nat) :
    iterJump concreteCompSystem (fun _ => false) (finNot n) 0 = (n % 2 == 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change progJump (iterJump concreteCompSystem (fun _ => false) (finNot k)) 0 =
      ((k + 1) % 2 == 1)
    rw [progJump_zero, ih]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have h1' : (k + 1) % 2 = 1 := by omega
      rw [h0, h1']; rfl
    · have h0' : (k + 1) % 2 = 0 := by omega
      rw [h1, h0']; rfl

private theorem notLt_finNot {m n : Nat} (h : m < n) : NotLt (finNot m) (finNot n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    if heq : m = k then
      subst heq
      exact NotLt.succ_self (finNot m)
    else
      exact NotLt.succ_trans (ih (by omega))

private theorem isValidNot_finNot (n : Nat) : IsValidNot (finNot n) := by
  induction n with
  | zero => trivial
  | succ k ih => exact ih

private theorem represents_finNot (n : Nat) :
    Represents (finNot n) (initSeg natWO n) := by
  induction n with
  | zero =>
    intro x
    exact Nat.not_lt_zero x.val x.property
  | succ k ih =>
    refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
    · intro x hne
      have hx : x.val ≠ k := fun heq => hne (Subtype.ext heq)
      have hlt : x.val < k + 1 := x.property
      change x.val < k
      omega
    · have hrepr : ∀ (m : Nat) (D : Type 0) (W₁ : WellOrder D)
          {D₂ : Type 0} (W₂ : WellOrder D₂),
          OrderIso W₁ W₂ → Represents (finNot m) W₁ → Represents (finNot m) W₂ := by
        intro m
        induction m with
        | zero =>
          intro D W₁ D₂ W₂ iso h1 d2
          exact h1 (iso.invFun d2)
        | succ r ihr =>
          intro D W₁ D₂ W₂ iso ⟨top1, htop1, hsub1⟩
          refine ⟨iso.toFun top1, ?_, ?_⟩
          · intro x hx
            have hne : iso.invFun x ≠ top1 := fun heq => by
              apply hx
              rw [← iso.right_inv x, heq]
            have hm := iso.strictMono (htop1 (iso.invFun x) hne)
            rw [iso.right_inv x] at hm
            exact hm
          · let subIso : OrderIso (initSeg W₁ top1) (initSeg W₂ (iso.toFun top1)) :=
              { toFun := fun z => ⟨iso.toFun z.val, iso.strictMono z.property⟩
                invFun := fun z => ⟨iso.invFun z.val, by
                  have hlt := orderIso_inv_strictMono iso z.property
                  rw [iso.left_inv top1] at hlt
                  exact hlt⟩
                left_inv := fun z => Subtype.ext (iso.left_inv z.val)
                right_inv := fun z => Subtype.ext (iso.right_inv z.val)
                strictMono := fun h => iso.strictMono h }
            exact ihr _ _ _ subIso hsub1
      let isoSeg : OrderIso (initSeg natWO k)
          (initSeg (initSeg natWO (k + 1)) ⟨k, Nat.lt_succ_self k⟩) :=
        { toFun := fun z => ⟨⟨z.val, Nat.lt_trans z.property (Nat.lt_succ_self k)⟩, z.property⟩
          invFun := fun z => ⟨z.val.val, z.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          strictMono := fun h => h }
      exact hrepr k _ (initSeg natWO k) _ isoSeg ih

private theorem nonUniform_separation :
    ∃ (S : AlphaCompSystem Nat) (X : Nat → Bool) (a b : OrdNot),
      IsValidNot a ∧ IsValidNot b ∧
      Represents a natWO ∧ Represents b natWO ∧
      ¬ S.degEq (iterJump S X a) (iterJump S X b) := by
  let S := concreteCompSystem
  let X : Nat → Bool := fun _ => false
  let a : OrdNot := .lim finNot
  let W : Nat → Bool := S.jump (iterJump S X a)
  let g : Nat → OrdNot := fun i => if W i then finNot (2 * i + 1) else finNot (2 * i + 2)
  let b : OrdNot := .lim g
  refine ⟨S, X, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨isValidNot_finNot, fun i => NotLt.succ_self (finNot i)⟩
  · refine ⟨fun i => ?_, fun i => ?_⟩
    · dsimp only [g]; split <;> exact isValidNot_finNot _
    · dsimp only [g]
      cases W i <;> cases W (i + 1) <;> exact notLt_finNot (by omega)
  · refine ⟨fun i => ⟨i, represents_finNot i⟩,
      fun x => ⟨x + 1, x + 1, Nat.lt_succ_self x, represents_finNot (x + 1)⟩⟩
  · refine ⟨fun i => ?_, fun x => ?_⟩
    · dsimp only [g]
      cases hW : W i with
      | true => exact ⟨2 * i + 1, represents_finNot (2 * i + 1)⟩
      | false => exact ⟨2 * i + 2, represents_finNot (2 * i + 2)⟩
    · dsimp only [g]
      cases hW : W x with
      | true => exact ⟨x, 2 * x + 1, show x < 2 * x + 1 by omega, by simp [hW, represents_finNot]⟩
      | false => exact ⟨x, 2 * x + 2, show x < 2 * x + 2 by omega, by simp [hW, represents_finNot]⟩
  · intro heq
    have hW_le_b : S.le W (iterJump S X b) := by
      refine ⟨.projZero, fun i => ?_⟩
      change progJoin (fun j => iterJump S X (g j)) (pair i 0) = W i
      unfold progJoin
      rw [unpair_pair]
      dsimp only [g]
      cases hWi : W i with
      | true =>
        simp only [↓reduceIte]
        rw [iterJump_fin_zero]
        have hm : (2 * i + 1) % 2 = 1 := by omega
        rw [hm]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [iterJump_fin_zero]
        have hm : (2 * i + 2) % 2 = 0 := by omega
        rw [hm]; rfl
    exact S.jump_strict (iterJump S X a) (S.le_trans hW_le_b heq.2)

/-! ## Section 5: Main Theorem Proof -/

private theorem main_proof :
    (∀ {D : Type 0} (W : WellOrder D), ¬ ProperInitEmbed W W) ∧
    (∀ {D₁ D₂ : Type 0} {W₁ : WellOrder D₁} {W₂ : WellOrder D₂}
      (f g : OrderIso W₁ W₂) (x : D₁), f.toFun x = g.toFun x) ∧
    (∃ S₁ : AdmRecSystem, IsGandy S₁) ∧
    (∃ S₂ : AdmRecSystem, ¬ IsGandy S₂ ∧
      ∃ b : S₂.nextDom, ∀ W, S₂.RecWO W → Nonempty (OrderEmbed W (initSeg S₂.nextAdm b))) ∧
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X Y : α → Bool) (n : Nat),
      S.degEq X Y → S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n))) ∧
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) (a b : OrdNot),
      IsValidNot b → NotLt a b → S.degLt (iterJump S X a) (iterJump S X b)) ∧
    (∀ {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) (a b : OrdNot),
      EffEquiv S a b → S.degEq (iterJump S X a) (iterJump S X b)) ∧
    (∃ (S : AlphaCompSystem Nat) (X : Nat → Bool) (a b : OrdNot),
      IsValidNot a ∧ IsValidNot b ∧
      Represents a natWO ∧ Represents b natWO ∧
      ¬ S.degEq (iterJump S X a) (iterJump S X b)) :=
  ⟨fun W => no_self_proper_embed W,
   fun f g x => orderIso_unique f g x,
   ⟨gandyModel, gandyModel_isGandy⟩,
   ⟨nonGandyModel, nonGandyModel_notGandy⟩,
   fun S X Y n h => iterJump_fin_degEq S X Y n h,
   fun S X a b hval hlt => iterJump_notLt_degLt S X b a hval hlt,
   fun S X _ _ h => iterJump_effEquiv S X h,
   nonUniform_separation⟩

end OMA.P_mo_407021

theorem OMA.solution : type_of% @OMA.S_mo_407021.main :=
  OMA.P_mo_407021.main_proof
