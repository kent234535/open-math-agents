import OMAStatements.S_mo_403448
import Mathlib.Init

/-!
# Proof of MathOverflow 403448: In search of lost graded rings

Complete first-principles proof of `OMA.S_mo_403448.main`:
- Section 1: Elementary `reidx`, `NDisc`, `ZDisc`, `FreeBraided2Grp`, and `FreePicard` axioms.
- Section 2: `BraidCat` (`𝔹`) monoidal groupoid and braiding axioms (disjoint-support commutativity,
  `singlePassWord` sliding lemmas, naturality, and both hexagons).
- Section 3: `FinBijCat` (`𝔽`) symmetric monoidal groupoid axioms and constructive decomposition
  `permToWord : Perm n → BraidWord n` with `permSign` homomorphism property.
- Section 4: All seven braided/monoidal functors and commutativity of both squares in the 3×2 diagram.
- Section 5: Universal properties of `τ_{≤1} Ω²S²` and `τ_{≤1} 𝕊`.
- Section 6: `τ_{≤1} Ω²S²`-graded braided-commutative ring specialization (`q = 1, -1`),
  double-braiding obstruction, collapse over `ℤ`, and non-collapsed `ℤ/5ℤ` witness (`q = 2`).
-/

namespace OMA.P_mo_403448

open OMA.S_mo_403448

/-! ## Section 1: `reidx` Helpers and `NDisc`, `ZDisc`, `FreeBraided2Grp`, `FreePicard` -/

private theorem reidx_refl {ι : Type} (F : ι → Type) {a : ι} (x : F a) :
    reidx F (rfl : a = a) x = x := rfl

private theorem reidx_trans {ι : Type} (F : ι → Type) {a b c : ι}
    (h₁ : a = b) (h₂ : b = c) (x : F a) :
    reidx F h₂ (reidx F h₁ x) = reidx F (h₁.trans h₂) x := by
  cases h₁; cases h₂; rfl

private theorem reidx_const {ι A : Type} {a b : ι} (h : a = b) (x : A) :
    reidx (fun _ => A) h x = x := by
  cases h; rfl

private theorem ndisc_valid :
    IsValidMonoidalGroupoid NDisc ∧ IsBraided NDisc ∧ IsSymmetric NDisc := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩ <;>
  (intros; rfl)

private theorem zdisc_valid :
    IsValidMonoidalGroupoid ZDisc ∧ IsBraided ZDisc ∧ IsSymmetric ZDisc ∧ Is2Group ZDisc := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun _ _ => rfl, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro (x : Int); exact ⟨-x, Int.add_right_neg x⟩

private theorem freeBraided2Grp_valid :
    IsValidMonoidalGroupoid FreeBraided2Grp ∧ IsBraided FreeBraided2Grp ∧
    Is2Group FreeBraided2Grp ∧ ¬ IsSymmetric FreeBraided2Grp := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro _ (f : Int); exact Int.zero_add f
  · intro _ (f : Int); exact Int.add_zero f
  · intro _ (f : Int) (g : Int) (h : Int); exact Int.add_assoc f g h
  · intro _ (f : Int); exact Int.add_left_neg f
  · intro _ (f : Int); exact Int.add_right_neg f
  · intro _ _; rfl
  · intro _ _ (f₁ : Int) (g₁ : Int) (f₂ : Int) (g₂ : Int)
    change (f₁ + g₁) + (f₂ + g₂) = (f₁ + f₂) + (g₁ + g₂); omega
  · intro _ _ _ (f : Int) (g : Int) (h : Int); erw [reidx_const]; exact Int.add_assoc f g h
  · intro _ (f : Int); erw [reidx_const]; exact Int.zero_add f
  · intro _ (f : Int); erw [reidx_const]; exact Int.add_zero f
  · intro (x : Int) (y : Int) (f : Int) (g : Int); erw [reidx_const]
    change (g + f) + x * y = x * y + (f + g); omega
  · intro (x : Int) (y : Int) (z : Int)
    erw [reidx_const, reidx_const]
    change x * (y + z) = (0 + x * z) + (x * y + 0)
    rw [Int.mul_add]; omega
  · intro (x : Int) (y : Int) (z : Int)
    erw [reidx_const, reidx_const]
    change (x + y) * z = (x * z + 0) + (0 + y * z)
    rw [Int.add_mul]; omega
  · intro (x : Int); exact ⟨-x, Int.add_right_neg x⟩
  · intro hsym
    have h1 := hsym (1 : Int) (1 : Int)
    erw [reidx_const] at h1
    change (1 : Int) * 1 + 1 * 1 = 0 at h1
    omega

private theorem freePicard_valid :
    IsValidMonoidalGroupoid FreePicard ∧ IsBraided FreePicard ∧
    IsSymmetric FreePicard ∧ Is2Group FreePicard ∧
    FreePicard.braid (1 : Int) (1 : Int) ≠ FreePicard.id (FreePicard.addOb (1 : Int) (1 : Int)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro _ (f : Bool); cases f <;> rfl
  · intro _ (f : Bool); cases f <;> rfl
  · intro _ (f : Bool) (g : Bool) (h : Bool); cases f <;> cases g <;> cases h <;> rfl
  · intro _ (f : Bool); cases f <;> rfl
  · intro _ (f : Bool); cases f <;> rfl
  · intro _ _; rfl
  · intro _ _ (f₁ : Bool) (g₁ : Bool) (f₂ : Bool) (g₂ : Bool)
    cases f₁ <;> cases g₁ <;> cases f₂ <;> cases g₂ <;> rfl
  · intro _ _ _ (f : Bool) (g : Bool) (h : Bool); erw [reidx_const]; cases f <;> cases g <;> cases h <;> rfl
  · intro _ (f : Bool); erw [reidx_const]; cases f <;> rfl
  · intro _ (f : Bool); erw [reidx_const]; cases f <;> rfl
  · intro (x : Int) (y : Int) (f : Bool) (g : Bool); erw [reidx_const]
    change xor (xor g f) (decide ((x * y) % 2 ≠ 0)) = xor (decide ((x * y) % 2 ≠ 0)) (xor f g)
    cases f <;> cases g <;> cases decide ((x * y) % 2 ≠ 0) <;> rfl
  · intro (x : Int) (y : Int) (z : Int)
    erw [reidx_const, reidx_const]
    change decide ((x * (y + z)) % 2 ≠ 0) =
      xor (xor false (decide ((x * z) % 2 ≠ 0))) (xor (decide ((x * y) % 2 ≠ 0)) false)
    have h1 := freePicardObj.braid_add_right x y z
    change decide ((x * (y + z)) % 2 ≠ 0) =
      xor (decide ((x * y) % 2 ≠ 0)) (decide ((x * z) % 2 ≠ 0)) at h1
    rw [h1]
    cases decide ((x * y) % 2 ≠ 0) <;> cases decide ((x * z) % 2 ≠ 0) <;> rfl
  · intro (x : Int) (y : Int) (z : Int)
    erw [reidx_const, reidx_const]
    change decide (((x + y) * z) % 2 ≠ 0) =
      xor (xor (decide ((x * z) % 2 ≠ 0)) false) (xor false (decide ((y * z) % 2 ≠ 0)))
    have h1 := freePicardObj.braid_add_left x y z
    change decide (((x + y) * z) % 2 ≠ 0) =
      xor (decide ((x * z) % 2 ≠ 0)) (decide ((y * z) % 2 ≠ 0)) at h1
    rw [h1]
    cases decide ((x * z) % 2 ≠ 0) <;> cases decide ((y * z) % 2 ≠ 0) <;> rfl
  · intro (x : Int) (y : Int)
    erw [reidx_const]
    change xor (decide ((y * x) % 2 ≠ 0)) (decide ((x * y) % 2 ≠ 0)) = false
    rw [Int.mul_comm y x]
    cases decide ((x * y) % 2 ≠ 0) <;> rfl
  · intro (x : Int); exact ⟨-x, Int.add_right_neg x⟩
  · intro h; dsimp [FreePicard] at h; exact Bool.noConfusion h

/-! ## Section 2: `BraidCat` (`𝔹`) Monoidal Groupoid and Braiding Axioms -/

private theorem braidWord_inv_left {n : Nat} (w : BraidWord n) :
    BraidRel n (braidWordInv w ++ w) [] := by
  induction w with
  | nil => exact BraidRel.refl []
  | cons p rest ih =>
    rcases p with ⟨i, s⟩
    dsimp [braidWordInv]
    rw [List.append_assoc]
    have hstep : BraidRel n (braidWordInv rest ++ ([(i, !s), (i, s)] ++ rest))
        (braidWordInv rest ++ ([] ++ rest)) := by
      have hc : BraidRel n [(i, !s), (i, s)] [] := by
        cases s
        · exact BraidRel.inv_right i
        · exact BraidRel.inv_left i
      exact BraidRel.cong_append (BraidRel.refl _)
        (BraidRel.cong_append hc (BraidRel.refl rest))
    exact BraidRel.trans hstep ih

private theorem braidWord_inv_right {n : Nat} (w : BraidWord n) :
    BraidRel n (w ++ braidWordInv w) [] := by
  induction w with
  | nil => exact BraidRel.refl []
  | cons p rest ih =>
    rcases p with ⟨i, s⟩
    dsimp [braidWordInv]
    have hstep : BraidRel n ([(i, s)] ++ (rest ++ braidWordInv rest) ++ [(i, !s)])
        ([(i, s)] ++ [] ++ [(i, !s)]) :=
      BraidRel.cong_append
        (BraidRel.cong_append (BraidRel.refl [(i, s)]) ih)
        (BraidRel.refl [(i, !s)])
    have hc : BraidRel n [(i, s), (i, !s)] [] := by
      cases s
      · exact BraidRel.inv_left i
      · exact BraidRel.inv_right i
    have hassoc : ((i, s) :: (rest ++ (braidWordInv rest ++ [(i, !s)]))) =
        [(i, s)] ++ (rest ++ braidWordInv rest) ++ [(i, !s)] := by
      simp [List.append_assoc]
    change BraidRel n ((i, s) :: (rest ++ (braidWordInv rest ++ [(i, !s)]))) []
    rw [hassoc]
    exact BraidRel.trans hstep hc

private theorem braidRel_far_comm_signed {n : Nat} (i j : Fin (n - 1))
    (h : i.val + 1 < j.val) (s₁ s₂ : Bool) :
    BraidRel n [(i, s₁), (j, s₂)] [(j, s₂), (i, s₁)] := by
  have htf : BraidRel n [(i, true), (j, false)] [(j, false), (i, true)] := by
    have s1 : BraidRel n [(i, true), (j, false)]
        ([(j, false), (j, true)] ++ [(i, true), (j, false)]) := by
      have := BraidRel.cong_append (BraidRel.symm (BraidRel.inv_left j)) (BraidRel.refl [(i, true), (j, false)])
      simpa using this
    have s2 : BraidRel n ([(j, false)] ++ ([(j, true), (i, true)] ++ [(j, false)]))
        ([(j, false)] ++ ([(i, true), (j, true)] ++ [(j, false)])) :=
      BraidRel.cong_append (BraidRel.refl _)
        (BraidRel.cong_append (BraidRel.symm (BraidRel.far_comm i j h)) (BraidRel.refl _))
    have s3 : BraidRel n ([(j, false), (i, true)] ++ [(j, true), (j, false)])
        ([(j, false), (i, true)] ++ []) :=
      BraidRel.cong_append (BraidRel.refl _) (BraidRel.inv_right j)
    exact BraidRel.trans s1 (BraidRel.trans s2 (by simpa using s3))
  have hft : BraidRel n [(i, false), (j, true)] [(j, true), (i, false)] := by
    have s1 : BraidRel n [(i, false), (j, true)]
        ([(i, false), (j, true)] ++ [(i, true), (i, false)]) := by
      have := BraidRel.cong_append (BraidRel.refl [(i, false), (j, true)]) (BraidRel.symm (BraidRel.inv_right i))
      simpa using this
    have s2 : BraidRel n ([(i, false)] ++ ([(j, true), (i, true)] ++ [(i, false)]))
        ([(i, false)] ++ ([(i, true), (j, true)] ++ [(i, false)])) :=
      BraidRel.cong_append (BraidRel.refl _)
        (BraidRel.cong_append (BraidRel.symm (BraidRel.far_comm i j h)) (BraidRel.refl _))
    have s3 : BraidRel n ([(i, false), (i, true)] ++ [(j, true), (i, false)])
        ([] ++ [(j, true), (i, false)]) :=
      BraidRel.cong_append (BraidRel.inv_left i) (BraidRel.refl _)
    exact BraidRel.trans s1 (BraidRel.trans s2 (by simpa using s3))
  have hff : BraidRel n [(i, false), (j, false)] [(j, false), (i, false)] := by
    have s1 : BraidRel n [(i, false), (j, false)]
        ([(j, false), (j, true)] ++ [(i, false), (j, false)]) := by
      have := BraidRel.cong_append (BraidRel.symm (BraidRel.inv_left j)) (BraidRel.refl [(i, false), (j, false)])
      simpa using this
    have s2 : BraidRel n ([(j, false)] ++ ([(j, true), (i, false)] ++ [(j, false)]))
        ([(j, false)] ++ ([(i, false), (j, true)] ++ [(j, false)])) :=
      BraidRel.cong_append (BraidRel.refl _)
        (BraidRel.cong_append (BraidRel.symm hft) (BraidRel.refl _))
    have s3 : BraidRel n ([(j, false), (i, false)] ++ [(j, true), (j, false)])
        ([(j, false), (i, false)] ++ []) :=
      BraidRel.cong_append (BraidRel.refl _) (BraidRel.inv_right j)
    exact BraidRel.trans s1 (BraidRel.trans s2 (by simpa using s3))
  cases s₁ <;> cases s₂
  · exact hff
  · exact hft
  · exact htf
  · exact BraidRel.far_comm i j h

private theorem braidRel_far_comm_words {n : Nat} {u v : BraidWord n}
    (hdisj : ∀ p ∈ u, ∀ q ∈ v, p.1.val + 1 < q.1.val) :
    BraidRel n (u ++ v) (v ++ u) := by
  induction u with
  | nil => simp; exact BraidRel.refl v
  | cons p u ih =>
    have hpu : ∀ q ∈ v, p.1.val + 1 < q.1.val := fun q hq => hdisj p (by simp) q hq
    have huv : BraidRel n (u ++ v) (v ++ u) :=
      ih (fun x hx q hq => hdisj x (by simp [hx]) q hq)
    have hstep1 : BraidRel n ([p] ++ (u ++ v)) ([p] ++ (v ++ u)) :=
      BraidRel.cong_append (BraidRel.refl [p]) huv
    have hslide : ∀ w : BraidWord n, (∀ q ∈ w, p.1.val + 1 < q.1.val) →
        BraidRel n ([p] ++ w) (w ++ [p]) := by
      intro w hw
      induction w with
      | nil => simp; exact BraidRel.refl [p]
      | cons q ws ihw =>
        have hpq : p.1.val + 1 < q.1.val := hw q (by simp)
        have h1 : BraidRel n ([p, q] ++ ws) ([q, p] ++ ws) :=
          BraidRel.cong_append (braidRel_far_comm_signed p.1 q.1 hpq p.2 q.2) (BraidRel.refl ws)
        have h2 : BraidRel n ([q] ++ ([p] ++ ws)) ([q] ++ (ws ++ [p])) :=
          BraidRel.cong_append (BraidRel.refl [q]) (ihw (fun r hr => hw r (by simp [hr])))
        exact BraidRel.trans h1 h2
    have hstep2 : BraidRel n (([p] ++ v) ++ u) ((v ++ [p]) ++ u) :=
      BraidRel.cong_append (hslide v hpu) (BraidRel.refl u)
    have hrew1 : (p :: u) ++ v = [p] ++ (u ++ v) := rfl
    have hrew2 : [p] ++ (v ++ u) = ([p] ++ v) ++ u := by simp
    have hrew3 : (v ++ [p]) ++ u = v ++ (p :: u) := by simp
    rw [hrew1, ← hrew3]
    exact BraidRel.trans hstep1 (by rw [hrew2]; exact hstep2)

private theorem reidx_braid {m n : Nat} (h : m = n) (w : BraidWord m) :
    reidx Braid h (Quot.mk (BraidRel m) w) =
      Quot.mk (BraidRel n) (w.map (fun p => (⟨p.1.val, by omega⟩, p.2))) := by
  cases h
  have hid : w.map (fun p : Fin (m - 1) × Bool => ((⟨p.1.val, by omega⟩ : Fin (m - 1)), p.2)) = w := by
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rcases p with ⟨⟨v, hv⟩, s⟩
      simp [ih]
  rw [hid]; rfl

private theorem braidWord_map_shift {m n : Nat} (off : Nat) (hoff : off + m ≤ n)
    {w₁ w₂ : BraidWord m} (h : BraidRel m w₁ w₂) :
    BraidRel n
      (w₁.map (fun p => (⟨off + p.1.val, by omega⟩, p.2)))
      (w₂.map (fun p => (⟨off + p.1.val, by omega⟩, p.2))) := by
  induction h with
  | refl _ => exact BraidRel.refl _
  | symm _ ih => exact BraidRel.symm ih
  | trans _ _ ih₁ ih₂ => exact BraidRel.trans ih₁ ih₂
  | cong_append _ _ ih₁ ih₂ =>
    rw [List.map_append, List.map_append]
    exact BraidRel.cong_append ih₁ ih₂
  | inv_right i => exact BraidRel.inv_right ⟨off + i.val, by omega⟩
  | inv_left i => exact BraidRel.inv_left ⟨off + i.val, by omega⟩
  | far_comm i j hij =>
    exact BraidRel.far_comm ⟨off + i.val, by omega⟩ ⟨off + j.val, by omega⟩ (by dsimp only; omega)
  | artin i j hij =>
    exact BraidRel.artin ⟨off + i.val, by omega⟩ ⟨off + j.val, by omega⟩ (by dsimp only; omega)

private theorem braidCat_isValidMonoidalGroupoid : IsValidMonoidalGroupoid BraidCat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x; refine Quot.inductionOn x (fun w => rfl)
  · intro n x; refine Quot.inductionOn x (fun w => by
      dsimp [BraidCat, braidComp]; rw [List.append_nil])
  · intro n x y z
    refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => Quot.inductionOn z (fun w => by
      dsimp [BraidCat, braidComp]; rw [List.append_assoc])))
  · intro n x; refine Quot.inductionOn x (fun w => Quot.sound (braidWord_inv_left w))
  · intro n x; refine Quot.inductionOn x (fun w => Quot.sound (braidWord_inv_right w))
  · intro a b; rfl
  · intro a b f₁ g₁ f₂ g₂
    dsimp only [BraidCat] at a b f₁ g₁ f₂ g₂ ⊢
    refine Quot.inductionOn f₁ (fun u₁ => Quot.inductionOn g₁ (fun v₁ =>
      Quot.inductionOn f₂ (fun u₂ => Quot.inductionOn g₂ (fun v₂ => ?_))))
    apply Quot.sound
    dsimp [BraidCat, braidComp, braidTensor, braidWordTensor]
    rw [List.map_append, List.map_append]
    have hdisj : ∀ p ∈ v₁.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)),
        ∀ q ∈ u₂.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)),
        p.1.val + 1 < q.1.val := by
      intro p hp q hq
      rw [List.mem_map] at hp hq
      rcases hp with ⟨⟨i, _⟩, _, rfl⟩
      rcases hq with ⟨⟨j, _⟩, _, rfl⟩
      dsimp only; omega
    have hcomm := braidRel_far_comm_words hdisj
    have hmid := BraidRel.cong_append (BraidRel.refl (u₁.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))))
      (BraidRel.cong_append hcomm (BraidRel.refl (v₂.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)))))
    rw [List.append_assoc, List.append_assoc] at hmid
    rw [List.append_assoc, List.append_assoc]
    exact hmid
  · intro a b c f g h
    dsimp only [BraidCat] at a b c f g h ⊢
    refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => Quot.inductionOn h (fun w => ?_)))
    dsimp [BraidCat, braidTensor, braidWordTensor]
    refine Eq.trans (reidx_braid (m := (a + b) + c) (n := a + (b + c)) (Nat.add_assoc a b c) _) ?_
    congr 1
    simp only [List.map_append, List.map_map, List.append_assoc]
    congr 1
    congr 1
    congr 1; funext p; apply Prod.ext
    · apply Fin.ext; dsimp only [Function.comp_apply]; omega
    · rfl
  · intro (a : Nat) f
    refine Quot.inductionOn f (fun w => ?_)
    dsimp [BraidCat, braidTensor, braidWordTensor]
    erw [reidx_braid]
    congr 1
    simp only [List.map_nil, List.nil_append, List.map_map]
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rcases p with ⟨⟨v, hv⟩, s⟩
      simp only [List.map_cons, Function.comp_apply]
      rw [ih]
      congr 1; apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · rfl
  · intro (a : Nat) f
    refine Quot.inductionOn f (fun w => ?_)
    dsimp [BraidCat, braidTensor, braidWordTensor]
    erw [reidx_braid]
    congr 1
    simp only [List.map_nil, List.append_nil, List.map_map]
    induction w with
    | nil => rfl
    | cons p ws ih =>
      rcases p with ⟨⟨v, hv⟩, s⟩
      simp only [List.map_cons, Function.comp_apply, ih]

private theorem singlePassWord_mem {n k b : Nat} (h : k + b < n)
    {p : Fin (n - 1) × Bool} (hp : p ∈ singlePassWord k b h) :
    k ≤ p.1.val ∧ p.1.val < k + b := by
  induction b with
  | zero => simp [singlePassWord] at hp
  | succ b ih =>
    simp only [singlePassWord, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · dsimp only; omega
    · have := ih (by omega) hp'; omega

private theorem singlePassWord_split {n k b c : Nat} (h : k + (b + c) < n) :
    singlePassWord k (b + c) h =
      singlePassWord (k + b) c (by omega) ++ singlePassWord k b (by omega) := by
  induction c with
  | zero => simp [singlePassWord]
  | succ c ih =>
    simp only [singlePassWord, List.cons_append]
    congr 1
    · apply Prod.ext
      · apply Fin.ext; change k + (b + c) = k + b + c; omega
      · rfl
    · exact ih (by omega)

private theorem singlePassWord_map_shift {m n : Nat} (off k b : Nat) (hoff : off + m ≤ n) (h : k + b < m) :
    (singlePassWord (n := m) k b h).map (fun p => (⟨off + p.1.val, by omega⟩, p.2)) =
      singlePassWord (n := n) (off + k) b (by omega) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [singlePassWord, List.map_cons]
    congr 1
    · apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · rfl
    · exact ih (by omega)

private theorem singlePassWord_slide_inner {n k b : Nat} (h : k + b < n)
    (j : Nat) (hj1 : k ≤ j) (hj2 : j + 1 < k + b) :
    BraidRel n
      ([(⟨j, by omega⟩, true)] ++ singlePassWord k b h)
      (singlePassWord k b h ++ [(⟨j + 1, by omega⟩, true)]) := by
  induction b with
  | zero => omega
  | succ b ih =>
    dsimp [singlePassWord]
    rcases Decidable.em (j + 1 = k + b) with heq | hne
    · cases b with
      | zero => omega
      | succ b' =>
        dsimp [singlePassWord]
        have hidx1 : (⟨j, by omega⟩ : Fin (n - 1)) = ⟨k + b', by omega⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨j + 1, by omega⟩ : Fin (n - 1)) = ⟨k + (b' + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h1 : BraidRel n
            ([(⟨k + b', by omega⟩, true), (⟨k + (b' + 1), by omega⟩, true), (⟨k + b', by omega⟩, true)] ++
              singlePassWord (n := n) k b' (by omega))
            ([(⟨k + (b' + 1), by omega⟩, true), (⟨k + b', by omega⟩, true), (⟨k + (b' + 1), by omega⟩, true)] ++
              singlePassWord k b' (by omega)) :=
          BraidRel.cong_append
            (BraidRel.artin ⟨k + b', by omega⟩ ⟨k + (b' + 1), by omega⟩ (by dsimp only; omega))
            (BraidRel.refl _)
        have hdisj : ∀ p ∈ singlePassWord (n := n) k b' (by omega),
            ∀ q ∈ ([(⟨k + (b' + 1), by omega⟩, true)] : BraidWord n), p.1.val + 1 < q.1.val := by
          intro p hp q hq
          have hpm := singlePassWord_mem (by omega) hp
          simp only [List.mem_singleton] at hq
          subst hq; dsimp only; omega
        have hcomm := BraidRel.symm (braidRel_far_comm_words hdisj)
        have h2 : BraidRel n
            ([(⟨k + (b' + 1), by omega⟩, true), (⟨k + b', by omega⟩, true)] ++
              ([(⟨k + (b' + 1), by omega⟩, true)] ++ singlePassWord k b' (by omega)))
            ([(⟨k + (b' + 1), by omega⟩, true), (⟨k + b', by omega⟩, true)] ++
              (singlePassWord k b' (by omega) ++ [(⟨k + (b' + 1), by omega⟩, true)])) :=
          BraidRel.cong_append (BraidRel.refl _) hcomm
        rw [hidx1, hidx2]
        exact BraidRel.trans h1 h2
    · have hlt : j + 1 < k + b := by omega
      have h1 : BraidRel n
          ([(⟨j, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++ singlePassWord k b (by omega))
          ([(⟨k + b, by omega⟩, true), (⟨j, by omega⟩, true)] ++ singlePassWord k b (by omega)) :=
        BraidRel.cong_append
          (BraidRel.far_comm ⟨j, by omega⟩ ⟨k + b, by omega⟩ (by dsimp only; omega))
          (BraidRel.refl _)
      have h2 : BraidRel n
          ([(⟨k + b, by omega⟩, true)] ++ ([(⟨j, by omega⟩, true)] ++ singlePassWord k b (by omega)))
          ([(⟨k + b, by omega⟩, true)] ++ (singlePassWord k b (by omega) ++ [(⟨j + 1, by omega⟩, true)])) :=
        BraidRel.cong_append (BraidRel.refl _) (ih (by omega) hlt)
      exact BraidRel.trans h1 h2

private theorem singlePassWord_slide_pair {n k b : Nat} (h : k + 1 + b < n) :
    BraidRel n
      ([(⟨k + b, by omega⟩, true)] ++ (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b h))
      ((singlePassWord k b (by omega) ++ singlePassWord (k + 1) b h) ++ [(⟨k, by omega⟩, true)]) := by
  induction b with
  | zero => simp [singlePassWord]; exact BraidRel.refl _
  | succ b ih =>
    dsimp [singlePassWord]
    have hdisj : ∀ p ∈ singlePassWord (n := n) k b (by omega),
        ∀ q ∈ ([(⟨k + 1 + b, by omega⟩, true)] : BraidWord n), p.1.val + 1 < q.1.val := by
      intro p hp q hq
      have hpm := singlePassWord_mem (by omega) hp
      simp only [List.mem_singleton] at hq
      subst hq; dsimp only; omega
    have hcomm1 := BraidRel.symm (braidRel_far_comm_words hdisj)
    have hcomm2 := braidRel_far_comm_words hdisj
    have hidx : (⟨k + (b + 1), by omega⟩ : Fin (n - 1)) = ⟨k + 1 + b, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
    have s1 : BraidRel n
        ([(⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ [(⟨k + 1 + b, by omega⟩, true)]) ++
          singlePassWord (k + 1) b (by omega))
        ([(⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++
          ([(⟨k + 1 + b, by omega⟩, true)] ++ singlePassWord k b (by omega)) ++
          singlePassWord (k + 1) b (by omega)) :=
      BraidRel.cong_append
        (BraidRel.cong_append (BraidRel.refl _) hcomm2)
        (BraidRel.refl _)
    have s2 : BraidRel n
        ([(⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega)))
        ([(⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega))) :=
      BraidRel.cong_append
        (BraidRel.symm (BraidRel.artin ⟨k + b, by omega⟩ ⟨k + 1 + b, by omega⟩ (by dsimp only; omega)))
        (BraidRel.refl _)
    have s3 : BraidRel n
        ([(⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true)] ++
          ([(⟨k + b, by omega⟩, true)] ++ (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega))))
        ([(⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true)] ++
          ((singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega)) ++ [(⟨k, by omega⟩, true)])) :=
      BraidRel.cong_append (BraidRel.refl _) (ih (by omega))
    have s4 : BraidRel n
        ([(⟨k + b, by omega⟩, true)] ++
          ([(⟨k + 1 + b, by omega⟩, true)] ++ singlePassWord k b (by omega)) ++
          (singlePassWord (k + 1) b (by omega) ++ [(⟨k, by omega⟩, true)]))
        ([(⟨k + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ [(⟨k + 1 + b, by omega⟩, true)]) ++
          (singlePassWord (k + 1) b (by omega) ++ [(⟨k, by omega⟩, true)])) :=
      BraidRel.cong_append
        (BraidRel.cong_append (BraidRel.refl _) hcomm1)
        (BraidRel.refl _)
    have s1' : BraidRel n
        ([(⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++
          singlePassWord k b (by omega) ++
          ([(⟨k + 1 + b, by omega⟩, true)] ++ singlePassWord (k + 1) b (by omega)))
        ([(⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega))) := by
      simpa [List.append_assoc] using s1
    have s3' : BraidRel n
        ([(⟨k + b, by omega⟩, true), (⟨k + 1 + b, by omega⟩, true), (⟨k + b, by omega⟩, true)] ++
          (singlePassWord k b (by omega) ++ singlePassWord (k + 1) b (by omega)))
        ([(⟨k + b, by omega⟩, true)] ++ ([(⟨k + 1 + b, by omega⟩, true)] ++ singlePassWord k b (by omega)) ++
          (singlePassWord (k + 1) b (by omega) ++ [(⟨k, by omega⟩, true)])) := by
      simpa [List.append_assoc] using s3
    simpa [List.append_assoc] using BraidRel.trans s1' (BraidRel.trans s2 (BraidRel.trans s3' s4))

private theorem blockBraidWord_slide_right {a b : Nat} (j : Fin (b - 1)) :
    BraidRel (a + b)
      ([(⟨j.val, by omega⟩, true)] ++ blockBraidWord a b)
      (blockBraidWord a b ++ [(⟨a + j.val, by omega⟩, true)]) := by
  induction a with
  | zero =>
    simp only [blockBraidWord, List.append_nil, List.nil_append]
    have : (⟨0 + j.val, by omega⟩ : Fin (0 + b - 1)) = ⟨j.val, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [this]; exact BraidRel.refl _
  | succ a ih =>
    dsimp [blockBraidWord]
    have h1 := BraidRel.cong_append
      (singlePassWord_slide_inner (n := (a + 1) + b) (k := 0) (b := b) (by omega) j.val (by omega) (by omega))
      (BraidRel.refl ((blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2))))
    have hshift := braidWord_map_shift (m := a + b) (n := (a + 1) + b) 1 (by omega) ih
    have hnorm : ∀ w : BraidWord (a + b),
        w.map (fun p => ((⟨1 + p.1.val, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
        w.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) := by
      intro w; induction w with
      | nil => rfl
      | cons p ws ihw =>
        simp only [List.map_cons, ihw]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
    simp only [List.map_append, hnorm] at hshift
    have h2 : BraidRel ((a + 1) + b)
        (singlePassWord 0 b (by omega) ++
          ([(⟨j.val + 1, by omega⟩, true)] ++ (blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2))))
        (singlePassWord 0 b (by omega) ++
          ((blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2)) ++
            [(⟨a + 1 + j.val, by omega⟩, true)])) := by
      have hm1 : ([(⟨j.val, by omega⟩, true)] : BraidWord (a + b)).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
          [(⟨j.val + 1, by omega⟩, true)] := rfl
      have hm2 : ([(⟨a + j.val, by omega⟩, true)] : BraidWord (a + b)).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
          [(⟨a + 1 + j.val, by omega⟩, true)] := by
        simp only [List.map_cons, List.map_nil]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
      rw [hm1, hm2] at hshift
      exact BraidRel.cong_append (BraidRel.refl _) hshift
    have h1' : BraidRel ((a + 1) + b)
        ([(⟨j.val, by omega⟩, true)] ++ (singlePassWord 0 b (by omega) ++
          (blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2))))
        (singlePassWord 0 b (by omega) ++
          ([(⟨j.val + 1, by omega⟩, true)] ++ (blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2)))) := by
      simpa [List.append_assoc] using h1
    simpa [List.append_assoc] using BraidRel.trans h1' h2

private theorem blockBraidWord_slide_left {a b : Nat} (i : Fin (a - 1)) :
    BraidRel (a + b)
      ([(⟨b + i.val, by omega⟩, true)] ++ blockBraidWord a b)
      (blockBraidWord a b ++ [(⟨i.val, by omega⟩, true)]) := by
  induction a with
  | zero => exact absurd i.isLt (by omega)
  | succ a ih =>
    rcases Decidable.em (i.val = 0) with hi0 | hine
    · cases a with
      | zero => exact absurd i.isLt (by omega)
      | succ a' =>
        have hidx0 : (⟨i.val, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hidxb : (⟨b + i.val, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)) = ⟨0 + b, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx0, hidxb]
        dsimp [blockBraidWord]
        rw [List.map_append]
        have hsp : (singlePassWord (n := a' + 1 + b) 0 b (by omega)).map
            (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)) =
            singlePassWord (n := (a' + 1 + 1) + b) 1 b (by omega) := by
          have hs := singlePassWord_map_shift (m := a' + 1 + b) (n := (a' + 1 + 1) + b) 1 0 b (by omega) (by omega)
          have hnorm : ∀ w : BraidWord (a' + 1 + b),
              w.map (fun p => ((⟨1 + p.1.val, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)) =
              w.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)) := by
            intro w; induction w with
            | nil => rfl
            | cons p ws ihw =>
              simp only [List.map_cons, ihw]
              congr 1; apply Prod.ext
              · apply Fin.ext; dsimp only; omega
              · rfl
          rw [hnorm] at hs; exact hs
        rw [hsp]
        have hpair := singlePassWord_slide_pair (n := (a' + 1 + 1) + b) (k := 0) (b := b) (by omega)
        have hdisj : ∀ p ∈ ([(⟨0, by omega⟩, true)] : BraidWord ((a' + 1 + 1) + b)),
            ∀ q ∈ ((blockBraidWord a' b).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin (a' + 1 + b - 1)), p.2))).map
              (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)),
            p.1.val + 1 < q.1.val := by
          intro p hp q hq
          simp only [List.mem_singleton] at hp; subst hp
          rw [List.mem_map] at hq
          rcases hq with ⟨r, hr, rfl⟩
          rw [List.mem_map] at hr
          rcases hr with ⟨s, _, rfl⟩
          dsimp only; omega
        have hcomm := braidRel_far_comm_words hdisj
        have h1 := BraidRel.cong_append hpair
          (BraidRel.refl (((blockBraidWord a' b).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin (a' + 1 + b - 1)), p.2))).map
            (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2))))
        have h2 := BraidRel.cong_append (BraidRel.refl (singlePassWord 0 b (by omega) ++ singlePassWord 1 b (by omega))) hcomm
        have h1' : BraidRel (a' + 1 + 1 + b)
            (([(⟨b + 0, by omega⟩, true)] ++ singlePassWord 0 b (by omega) ++ singlePassWord 1 b (by omega)) ++
              ((blockBraidWord a' b).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin (a' + 1 + b - 1)), p.2))).map
                (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)))
            ((singlePassWord 0 b (by omega) ++ singlePassWord 1 b (by omega)) ++
              ([(⟨0, by omega⟩, true)] ++
                ((blockBraidWord a' b).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin (a' + 1 + b - 1)), p.2))).map
                  (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a' + 1 + 1) + b - 1)), p.2)))) := by
          simpa [List.append_assoc] using h1
        simpa [List.append_assoc] using BraidRel.trans h1' h2
    · have hi' : i.val - 1 < a - 1 := by omega
      dsimp [blockBraidWord]
      have hdisj : ∀ p ∈ singlePassWord (n := (a + 1) + b) 0 b (by omega),
          ∀ q ∈ ([(⟨b + i.val, by omega⟩, true)] : BraidWord ((a + 1) + b)),
          p.1.val + 1 < q.1.val := by
        intro p hp q hq
        have hpm := singlePassWord_mem (by omega) hp
        simp only [List.mem_singleton] at hq
        subst hq; dsimp only; omega
      have hcomm := BraidRel.symm (braidRel_far_comm_words hdisj)
      have h1 := BraidRel.cong_append hcomm (BraidRel.refl ((blockBraidWord a b).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2))))
      have hih := ih ⟨i.val - 1, hi'⟩
      have hshift := braidWord_map_shift (m := a + b) (n := (a + 1) + b) 1 (by omega) hih
      have hnorm : ∀ w : BraidWord (a + b),
          w.map (fun p => ((⟨1 + p.1.val, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
          w.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) := by
        intro w; induction w with
        | nil => rfl
        | cons p ws ihw =>
          simp only [List.map_cons, ihw]
          congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · rfl
      simp only [List.map_append, hnorm] at hshift
      have hm1 : ([(⟨b + (i.val - 1), by omega⟩, true)] : BraidWord (a + b)).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
          [(⟨b + i.val, by omega⟩, true)] := by
        simp only [List.map_cons, List.map_nil]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
      have hm2 : ([(⟨i.val - 1, by omega⟩, true)] : BraidWord (a + b)).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) =
          [(⟨i.val, by omega⟩, true)] := by
        simp only [List.map_cons, List.map_nil]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
      rw [hm1, hm2] at hshift
      have h2 := BraidRel.cong_append (BraidRel.refl (singlePassWord 0 b (by omega))) hshift
      rw [List.append_assoc, List.append_assoc] at h1
      simpa [List.append_assoc] using BraidRel.trans h1 h2

private theorem braidRel_slide_inv {n : Nat} {u v w : BraidWord n}
    (h : BraidRel n (u ++ w) (w ++ v)) :
    BraidRel n (braidWordInv u ++ w) (w ++ braidWordInv v) := by
  have h1 : BraidRel n (braidWordInv u ++ w) (braidWordInv u ++ (w ++ (v ++ braidWordInv v))) := by
    have := BraidRel.cong_append (BraidRel.refl (braidWordInv u))
      (BraidRel.cong_append (BraidRel.refl w) (BraidRel.symm (braidWord_inv_right v)))
    simpa [List.append_assoc] using this
  have h2 : BraidRel n (braidWordInv u ++ ((w ++ v) ++ braidWordInv v))
      (braidWordInv u ++ ((u ++ w) ++ braidWordInv v)) :=
    BraidRel.cong_append (BraidRel.refl _) (BraidRel.cong_append (BraidRel.symm h) (BraidRel.refl _))
  have h3 : BraidRel n ((braidWordInv u ++ u) ++ (w ++ braidWordInv v))
      ([] ++ (w ++ braidWordInv v)) :=
    BraidRel.cong_append (braidWord_inv_left u) (BraidRel.refl _)
  exact BraidRel.trans h1 (by simpa [List.append_assoc] using BraidRel.trans h2 (by simpa [List.append_assoc] using h3))

private theorem blockBraidWord_hex1 (a b c : Nat) :
    BraidRel (a + (b + c))
      (blockBraidWord a (b + c))
      ((blockBraidWord a c).map (fun p => (⟨b + p.1.val, by omega⟩, p.2)) ++
       (blockBraidWord a b).map (fun p => (⟨p.1.val, by omega⟩, p.2))) := by
  induction a with
  | zero => exact BraidRel.refl []
  | succ a ih =>
    dsimp [blockBraidWord]
    rw [singlePassWord_split (by omega), List.map_append, List.map_append]
    have hih_shift := braidWord_map_shift (m := a + (b + c)) (n := (a + 1) + (b + c)) 1 (by omega) ih
    have hnorm : ∀ w : BraidWord (a + (b + c)),
        w.map (fun p => ((⟨1 + p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
        w.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) := by
      intro w; induction w with
      | nil => rfl
      | cons p ws ihw =>
        simp only [List.map_cons, ihw]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · rfl
    rw [hnorm, hnorm, List.map_append] at hih_shift
    have h1 := BraidRel.cong_append
      (BraidRel.refl (singlePassWord (0 + b) c (by omega) ++ singlePassWord 0 b (by omega))) hih_shift
    have hdisj : ∀ p ∈ singlePassWord (n := (a + 1) + (b + c)) 0 b (by omega),
        ∀ q ∈ ((blockBraidWord a c).map (fun p => ((⟨b + p.1.val, by omega⟩ : Fin (a + (b + c) - 1)), p.2))).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)),
        p.1.val + 1 < q.1.val := by
      intro p hp q hq
      have hpm := singlePassWord_mem (by omega) hp
      rw [List.mem_map] at hq
      rcases hq with ⟨r, hr, rfl⟩
      rw [List.mem_map] at hr
      rcases hr with ⟨s, _, rfl⟩
      dsimp only; omega
    have hcomm := braidRel_far_comm_words hdisj
    have h2 := BraidRel.cong_append (BraidRel.refl (singlePassWord (0 + b) c (by omega)))
      (BraidRel.cong_append hcomm
        (BraidRel.refl (((blockBraidWord a b).map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + (b + c) - 1)), p.2))).map
          (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)))))
    have hsp1_aux : ∀ (c' : Nat) (hc1 : 0 + c' < (a + 1) + c) (hc2 : (0 + b) + c' < (a + 1) + (b + c)),
        (singlePassWord (n := (a + 1) + c) 0 c' hc1).map
          (fun p => ((⟨b + p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
        singlePassWord (n := (a + 1) + (b + c)) (0 + b) c' hc2 := by
      intro c'; induction c' with
      | zero => intro _ _; rfl
      | succ c' ihc =>
        intro hc1 hc2; simp only [singlePassWord, List.map_cons]
        congr 1
        · apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · rfl
        · exact ihc (by omega) (by omega)
    have hsp1 := hsp1_aux c (by omega) (by omega)
    have hsp2 : (singlePassWord (n := (a + 1) + b) 0 b (by omega)).map
        (fun p => ((⟨p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
        singlePassWord (n := (a + 1) + (b + c)) 0 b (by omega) := by
      have hs := singlePassWord_map_shift (m := (a + 1) + b) (n := (a + 1) + (b + c)) 0 0 b (by omega) (by omega)
      have hnorm0 : ∀ w : BraidWord ((a + 1) + b),
          w.map (fun p => ((⟨0 + p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
          w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) := by
        intro w; induction w with
        | nil => rfl
        | cons p ws ihw =>
          simp only [List.map_cons, ihw]
          congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · rfl
      rw [hnorm0] at hs; exact hs
    have hmap_ac : ((blockBraidWord a c).map (fun p : Fin (a + c - 1) × Bool => ((⟨b + p.1.val, by omega⟩ : Fin (a + (b + c) - 1)), p.2))).map
        (fun p : Fin (a + (b + c) - 1) × Bool => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
        ((blockBraidWord a c).map (fun p : Fin (a + c - 1) × Bool => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + c - 1)), p.2))).map
        (fun p : Fin ((a + 1) + c - 1) × Bool => ((⟨b + p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) := by
      rw [List.map_map, List.map_map]
      rfl
    have hmap_ab : ((blockBraidWord a b).map (fun p : Fin (a + b - 1) × Bool => ((⟨p.1.val, by omega⟩ : Fin (a + (b + c) - 1)), p.2))).map
        (fun p : Fin (a + (b + c) - 1) × Bool => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) =
        ((blockBraidWord a b).map (fun p : Fin (a + b - 1) × Bool => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2))).map
        (fun p : Fin ((a + 1) + b - 1) × Bool => ((⟨p.1.val, by omega⟩ : Fin ((a + 1) + (b + c) - 1)), p.2)) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [hsp1, hsp2, ← hmap_ac, ← hmap_ab]
    simpa [List.append_assoc] using BraidRel.trans h1 (by simpa [List.append_assoc] using h2)

private theorem blockBraidWord_hex2 (a b c : Nat) :
    blockBraidWord (a + b) c =
      (blockBraidWord a c).map (fun p => (⟨p.1.val, by omega⟩, p.2)) ++
      (blockBraidWord b c).map (fun p => (⟨a + p.1.val, by omega⟩, p.2)) := by
  induction a with
  | zero =>
    have h0 : ∀ (m : Nat) (hm : m = b),
        blockBraidWord m c =
          (blockBraidWord 0 c).map (fun p => ((⟨p.1.val, by omega⟩ : Fin (m + c - 1)), p.2)) ++
          (blockBraidWord b c).map (fun p => ((⟨0 + p.1.val, by omega⟩ : Fin (m + c - 1)), p.2)) := by
      intro m hm; subst hm
      simp only [blockBraidWord, List.map_nil, List.nil_append]
      have hid : ∀ w : BraidWord (m + c),
          w = w.map (fun p : Fin (m + c - 1) × Bool => ((⟨0 + p.1.val, by omega⟩ : Fin (m + c - 1)), p.2)) := by
        intro w; induction w with
        | nil => rfl
        | cons p ws ihw =>
          rcases p with ⟨⟨v, hv⟩, s⟩
          simp only [List.map_cons]
          have hhead : ((⟨v, hv⟩ : Fin (m + c - 1)), s) = ((⟨0 + v, by omega⟩ : Fin (m + c - 1)), s) :=
            Prod.ext (Fin.ext (by dsimp only; omega)) rfl
          rw [← hhead, ← ihw]
      exact hid (blockBraidWord m c)
    exact h0 (0 + b) (Nat.zero_add b)
  | succ a ih =>
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    have hrew : blockBraidWord ((a + 1) + b) c =
        singlePassWord (n := (a + 1) + b + c) 0 c (by omega) ++
        (blockBraidWord (a + b) c).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2)) := by
      have hgen : ∀ (k : Nat) (hk : k = (a + b) + 1),
          blockBraidWord k c =
            (singlePassWord (n := (a + b + 1) + c) 0 c (by omega) ++
             (blockBraidWord (a + b) c).map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + b + 1) + c - 1)), p.2))).map
              (fun p => ((⟨p.1.val, by omega⟩ : Fin (k + c - 1)), p.2)) := by
        intro k hk; subst hk
        dsimp [blockBraidWord]
        have hid : ∀ w : BraidWord (a + b + 1 + c),
            w = w.map (fun p : Fin (a + b + 1 + c - 1) × Bool => ((⟨p.1.val, by omega⟩ : Fin (a + b + 1 + c - 1)), p.2)) := by
          intro w; induction w with
          | nil => rfl
          | cons p ws ihw =>
            rcases p with ⟨⟨v, hv⟩, s⟩
            simp only [List.map_cons]; exact congrArg _ ihw
        exact hid _
      rw [hgen ((a + 1) + b) hadd, List.map_append, List.map_map]
      congr 1
      · have hs := singlePassWord_map_shift (m := a + b + 1 + c) (n := (a + 1) + b + c) 0 0 c (by omega) (by omega)
        have hnorm0 : ∀ w : BraidWord (a + b + 1 + c),
            w.map (fun p => ((⟨0 + p.1.val, by omega⟩ : Fin ((a + 1) + b + c - 1)), p.2)) =
            w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin ((a + 1) + b + c - 1)), p.2)) := by
          intro w; induction w with
          | nil => rfl
          | cons p ws ihw =>
            simp only [List.map_cons, ihw]
            congr 1; apply Prod.ext
            · apply Fin.ext; dsimp only; omega
            · rfl
        rw [hnorm0] at hs; exact hs
    rw [hrew, ih, List.map_append]
    dsimp [blockBraidWord]
    rw [List.map_append, List.append_assoc]
    congr 1
    · have hs := singlePassWord_map_shift (m := (a + 1) + c) (n := (a + 1) + b + c) 0 0 c (by omega) (by omega)
      have hnorm0 : ∀ w : BraidWord ((a + 1) + c),
          w.map (fun p => ((⟨0 + p.1.val, by omega⟩ : Fin ((a + 1) + b + c - 1)), p.2)) =
          w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin ((a + 1) + b + c - 1)), p.2)) := by
        intro w; induction w with
        | nil => rfl
        | cons p ws ihw =>
          simp only [List.map_cons, ihw]
          congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · rfl
      rw [hnorm0] at hs; exact hs.symm
    · congr 1
      · rw [List.map_map, List.map_map]; rfl
      · rw [List.map_map]
        congr 1; funext p; apply Prod.ext
        · apply Fin.ext; dsimp only [Function.comp_apply]; omega
        · rfl

private theorem braidCat_isBraided : IsBraided BraidCat := by
  refine ⟨?_, ?_, ?_⟩
  · intro (a : Nat) (b : Nat) f g
    refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => ?_))
    dsimp [BraidCat, braidComp, braidTensor, braidWordTensor]
    erw [reidx_braid]
    apply Quot.sound
    rw [List.map_append, List.map_map, List.map_map]
    have hslide_u : ∀ w : BraidWord a,
        BraidRel (a + b)
          (w.map (fun p => ((⟨b + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)) ++ blockBraidWord a b)
          (blockBraidWord a b ++ w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))) := by
      intro w; induction w with
      | nil => simp; exact BraidRel.refl _
      | cons p ws ih =>
        rcases p with ⟨i, s⟩
        simp only [List.map_cons]
        have hgen : BraidRel (a + b)
            ([(⟨b + i.val, by omega⟩, s)] ++ blockBraidWord a b)
            (blockBraidWord a b ++ [(⟨i.val, by omega⟩, s)]) := by
          cases s
          · exact braidRel_slide_inv (blockBraidWord_slide_left i)
          · exact blockBraidWord_slide_left i
        have s1 := BraidRel.cong_append (BraidRel.refl [(⟨b + i.val, by omega⟩, s)]) ih
        have s2 := BraidRel.cong_append hgen (BraidRel.refl (ws.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))))
        simpa [List.append_assoc] using BraidRel.trans s1 (by simpa [List.append_assoc] using s2)
    have hslide_v : ∀ w : BraidWord b,
        BraidRel (a + b)
          (w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)) ++ blockBraidWord a b)
          (blockBraidWord a b ++ w.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))) := by
      intro w; induction w with
      | nil => simp; exact BraidRel.refl _
      | cons p ws ih =>
        rcases p with ⟨j, s⟩
        simp only [List.map_cons]
        have hgen : BraidRel (a + b)
            ([(⟨j.val, by omega⟩, s)] ++ blockBraidWord a b)
            (blockBraidWord a b ++ [(⟨a + j.val, by omega⟩, s)]) := by
          cases s
          · exact braidRel_slide_inv (blockBraidWord_slide_right j)
          · exact blockBraidWord_slide_right j
        have s1 := BraidRel.cong_append (BraidRel.refl [(⟨j.val, by omega⟩, s)]) ih
        have s2 := BraidRel.cong_append hgen (BraidRel.refl (ws.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))))
        simpa [List.append_assoc] using BraidRel.trans s1 (by simpa [List.append_assoc] using s2)
    have hdisj : ∀ p ∈ u.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)),
        ∀ q ∈ v.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2)),
        p.1.val + 1 < q.1.val := by
      intro p hp q hq
      rw [List.mem_map] at hp hq
      rcases hp with ⟨⟨i, _⟩, _, rfl⟩
      rcases hq with ⟨⟨j, _⟩, _, rfl⟩
      dsimp only; omega
    have hstep1 := BraidRel.cong_append
      (BraidRel.refl (v.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))))
      (hslide_u u)
    have hstep2 := BraidRel.cong_append
      (hslide_v v)
      (BraidRel.refl (u.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))))
    have hstep3 := BraidRel.cong_append (BraidRel.refl (blockBraidWord a b))
      (BraidRel.symm (braidRel_far_comm_words hdisj))
    rw [List.append_assoc, List.append_assoc] at hstep2
    have hres := BraidRel.trans hstep1 (by simpa [List.append_assoc] using BraidRel.trans hstep2 hstep3)
    rw [List.append_assoc]
    exact hres
  · intro (a : Nat) (b : Nat) (c : Nat)
    dsimp [BraidCat, braidComp, braidTensor, braidWordTensor]
    erw [reidx_braid, reidx_braid]
    apply Quot.sound
    simp only [List.map_nil, List.nil_append, List.append_nil, List.map_map]
    exact blockBraidWord_hex1 a b c
  · intro (a : Nat) (b : Nat) (c : Nat)
    dsimp [BraidCat, braidComp, braidTensor, braidWordTensor]
    erw [reidx_braid, reidx_braid]
    apply Quot.sound
    simp only [List.map_nil, List.nil_append, List.append_nil, List.map_map]
    rw [blockBraidWord_hex2 a b c]
    exact BraidRel.refl _

/-! ## Section 3: `FinBijCat` (`𝔽`), Constructive `permToWord`, and `permSign` -/

private theorem permExt {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) : σ = τ := by
  have hfun : σ.toFun = τ.toFun := funext h
  have hinv : σ.invFun = τ.invFun := funext (fun i => by
    have := congrArg σ.invFun (τ.right_inv i)
    rw [← hfun, σ.left_inv] at this
    exact this.symm)
  cases σ; cases τ; cases hfun; cases hinv; rfl

private theorem reidx_perm {m n : Nat} (h : m = n) (σ : Perm m) (i : Fin n) :
    ((reidx Perm h σ).toFun i).val = (σ.toFun ⟨i.val, by omega⟩).val := by
  cases h; rfl

private theorem finBijCat_valid :
    IsValidMonoidalGroupoid FinBijCat ∧ IsBraided FinBijCat ∧ IsSymmetric FinBijCat := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n σ; apply permExt; intro i; rfl
  · intro n σ; apply permExt; intro i; rfl
  · intro n σ τ ρ; apply permExt; intro i; rfl
  · intro n σ; apply permExt; intro i; exact σ.left_inv i
  · intro n σ; apply permExt; intro i; exact σ.right_inv i
  · intro a b; dsimp only [FinBijCat] at a b ⊢; apply permExt; intro i; dsimp [Perm.tensor, Perm.id]
    rcases Decidable.em (i.val < a) with h | h
    · simp only [dif_pos h]
    · simp only [dif_neg h]; apply Fin.ext; dsimp only; omega
  · intro a b f₁ g₁ f₂ g₂; dsimp only [FinBijCat] at a b f₁ g₁ f₂ g₂ ⊢; apply permExt; intro i; dsimp [Perm.tensor, Perm.comp]
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : (g₁.toFun ⟨i.val, h⟩).val < a := (g₁.toFun ⟨i.val, h⟩).isLt
      simp only [dif_pos h, dif_pos h1]
    · have h1 : ¬ (a + (g₂.toFun ⟨i.val - a, by omega⟩).val < a) := by omega
      simp only [dif_neg h, dif_neg h1]
      apply Fin.ext; dsimp only
      have hfin : (⟨a + (g₂.toFun ⟨i.val - a, by omega⟩).val - a, by omega⟩ : Fin b) =
          g₂.toFun ⟨i.val - a, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
  · intro a b c f g h; dsimp only [FinBijCat] at a b c f g h ⊢; apply permExt; intro i; apply Fin.ext
    have hi : i.val < a + (b + c) := i.isLt
    erw [reidx_perm]
    dsimp [Perm.tensor]
    rcases Decidable.em (i.val < a) with h1 | h1
    · have h1' : i.val < a + b := by omega
      simp only [dif_pos h1, dif_pos h1']
    · rcases Decidable.em (i.val < a + b) with h2 | h2
      · have h3 : i.val - a < b := by omega
        simp only [dif_neg h1, dif_pos h2, dif_pos h3]
      · have h3 : ¬ (i.val - a < b) := by omega
        simp only [dif_neg h1, dif_neg h2, dif_neg h3]
        have hfin : (⟨i.val - a - b, by omega⟩ : Fin c) = ⟨i.val - (a + b), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]; omega
  · intro a f; dsimp only [FinBijCat] at a f ⊢; apply permExt; intro i; apply Fin.ext
    erw [reidx_perm]
    dsimp only [Perm.tensor]
    have h0 : ¬ ((⟨i.val, by omega⟩ : Fin (0 + a)).val < 0) := by dsimp only; omega
    simp only [dif_neg h0]
    have hfin : (⟨i.val - 0, by omega⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
    rw [hfin]; omega
  · intro a f; dsimp only [FinBijCat] at a f ⊢; apply permExt; intro i; apply Fin.ext
    erw [reidx_perm]
    dsimp [Perm.tensor]
    have h0 : i.val < a := i.isLt
    simp only [dif_pos h0]
  · intro a b f g; dsimp only [FinBijCat] at a b f g ⊢; apply permExt; intro i; apply Fin.ext
    have hi : i.val < a + b := i.isLt
    dsimp [Perm.comp, Perm.blockSwap, Perm.tensor]
    erw [reidx_perm]
    dsimp [Perm.tensor]
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : ¬ (i.val + b < b) := by omega
      have h2 : (f.toFun ⟨i.val, h⟩).val < a := (f.toFun ⟨i.val, h⟩).isLt
      simp only [dif_pos h, dif_neg h1, dif_pos h2]
      have hfin : (⟨i.val + b - b, by omega⟩ : Fin a) = ⟨i.val, h⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]; omega
    · have h1 : i.val - a < b := by omega
      have h2 : ¬ (a + (g.toFun ⟨i.val - a, by omega⟩).val < a) := by omega
      simp only [dif_neg h, dif_pos h1, dif_neg h2]
      omega
  · intro a b c; dsimp only [FinBijCat] at a b c ⊢; apply permExt; intro i; apply Fin.ext
    have hi : i.val < a + (b + c) := i.isLt
    dsimp [Perm.comp]
    erw [reidx_perm]
    have hinner : ((reidx Perm (Nat.add_assoc a b c) (Perm.tensor (Perm.blockSwap a b) (Perm.id c))).toFun i).val =
        ((Perm.tensor (Perm.blockSwap a b) (Perm.id c)).toFun ⟨i.val, by omega⟩).val :=
      reidx_perm (Nat.add_assoc a b c) (Perm.tensor (Perm.blockSwap a b) (Perm.id c)) i
    have hfin_in : (⟨((reidx Perm (Nat.add_assoc a b c) (Perm.tensor (Perm.blockSwap a b) (Perm.id c))).toFun i).val,
        by omega⟩ : Fin (b + (a + c))) =
        ⟨((Perm.tensor (Perm.blockSwap a b) (Perm.id c)).toFun ⟨i.val, by omega⟩).val, by omega⟩ :=
      Fin.ext hinner
    rw [hfin_in]
    dsimp [Perm.tensor, Perm.blockSwap, Perm.id]
    rcases Decidable.em (i.val < a) with h1 | h1
    · have h1' : i.val < a + b := by omega
      have h2 : ¬ (i.val + b < b) := by omega
      have h3 : i.val + b - b < a := by omega
      simp only [dif_pos h1, dif_pos h1', dif_neg h2, dif_pos h3]; omega
    · rcases Decidable.em (i.val < a + b) with h2 | h2
      · have h3 : i.val - a < b := by omega
        simp only [dif_neg h1, dif_pos h2, dif_pos h3]
      · have h3 : ¬ (a + b + (i.val - (a + b)) < b) := by omega
        have h4 : ¬ (a + b + (i.val - (a + b)) - b < a) := by omega
        simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]; omega
  · intro a b c; dsimp only [FinBijCat] at a b c ⊢; apply permExt; intro i; apply Fin.ext
    have hi : i.val < a + b + c := i.isLt
    dsimp [Perm.comp]
    erw [reidx_perm]
    have hinner : ((reidx Perm (Nat.add_assoc a b c).symm (Perm.tensor (Perm.id a) (Perm.blockSwap b c))).toFun i).val =
        ((Perm.tensor (Perm.id a) (Perm.blockSwap b c)).toFun ⟨i.val, by omega⟩).val :=
      reidx_perm (Nat.add_assoc a b c).symm (Perm.tensor (Perm.id a) (Perm.blockSwap b c)) i
    have hfin_in : (⟨((reidx Perm (Nat.add_assoc a b c).symm (Perm.tensor (Perm.id a) (Perm.blockSwap b c))).toFun i).val,
        by omega⟩ : Fin (a + c + b)) =
        ⟨((Perm.tensor (Perm.id a) (Perm.blockSwap b c)).toFun ⟨i.val, by omega⟩).val, by omega⟩ :=
      Fin.ext hinner
    rw [hfin_in]
    dsimp [Perm.tensor, Perm.blockSwap, Perm.id]
    rcases Decidable.em (i.val < a) with h1 | h1
    · have h1' : i.val < a + b := by omega
      have h2 : i.val < a + c := by omega
      simp only [dif_pos h1, dif_pos h1', dif_pos h2]
    · rcases Decidable.em (i.val < a + b) with h2 | h2
      · have h3 : i.val - a < b := by omega
        have h4 : ¬ (a + (i.val - a + c) < a + c) := by omega
        simp only [dif_neg h1, dif_pos h2, dif_pos h3, dif_neg h4]; omega
      · have h3 : ¬ (i.val - a < b) := by omega
        have h4 : a + (i.val - a - b) < a + c := by omega
        have h5 : ¬ (a + (i.val - a - b) < a) := by omega
        simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4, dif_neg h5]; omega
  · intro a b; dsimp only [FinBijCat] at a b ⊢; apply permExt; intro i; apply Fin.ext
    have hi : i.val < a + b := i.isLt
    dsimp [Perm.comp, Perm.blockSwap, Perm.id]
    erw [reidx_perm]
    dsimp [Perm.blockSwap]
    rcases Decidable.em (i.val < a) with h | h
    · have h1 : ¬ (i.val + b < b) := by omega
      simp only [dif_pos h, dif_neg h1]; omega
    · have h1 : i.val - a < b := by omega
      simp only [dif_neg h, dif_pos h1]; omega

/-- Bubble-move word moving position `k` down to `m` (`m ≤ k < n`): `[σ_m, ..., σ_{k-1}]`. -/
private def moveDownWord {n : Nat} (m : Nat) : (k : Nat) → k < n → BraidWord n
  | 0, _ => []
  | k + 1, hk =>
    if m ≤ k then moveDownWord m k (by omega) ++ [(⟨k, by omega⟩, true)] else []

private theorem moveDownWord_perm_eq {n : Nat} (m k : Nat) (hmk : m ≤ k) (hk : k < n) :
    (braidWordToPerm (moveDownWord m k hk)).toFun ⟨k, hk⟩ = ⟨m, by omega⟩ := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ k ih =>
    dsimp [moveDownWord]
    rcases Decidable.em (m ≤ k) with hle | hgt
    · rw [if_pos hle]
      have happ : ∀ u v : BraidWord n,
          braidWordToPerm (u ++ v) = Perm.comp (braidWordToPerm u) (braidWordToPerm v) := by
        intro u v; induction u with
        | nil => apply permExt; intro x; rfl
        | cons p u ihu => rcases p with ⟨i, s⟩; dsimp [braidWordToPerm]; rw [ihu]; apply permExt; intro x; rfl
      rw [happ]
      dsimp [Perm.comp, braidWordToPerm, Perm.id, adjTransp]
      have hne : ¬ (k + 1 = k) := by omega
      simp only [if_neg hne, ↓reduceIte]
      exact ih hle (by omega)
    · have hm : m = k + 1 := by omega
      subst hm; simp only [if_neg hgt]; rfl

private theorem moveDownWord_perm_lt {n : Nat} (m k : Nat) (hk : k < n) (x : Fin n) (hx : x.val < m) :
    (braidWordToPerm (moveDownWord m k hk)).toFun x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [moveDownWord]
    rcases Decidable.em (m ≤ k) with hle | hgt
    · rw [if_pos hle]
      have happ : ∀ u v : BraidWord n,
          braidWordToPerm (u ++ v) = Perm.comp (braidWordToPerm u) (braidWordToPerm v) := by
        intro u v; induction u with
        | nil => apply permExt; intro y; rfl
        | cons p u ihu => rcases p with ⟨i, s⟩; dsimp [braidWordToPerm]; rw [ihu]; apply permExt; intro y; rfl
      rw [happ]
      dsimp [Perm.comp, braidWordToPerm, Perm.id, adjTransp]
      have h1 : ¬ (x.val = k) := by omega
      have h2 : ¬ (x.val = k + 1) := by omega
      simp only [if_neg h1, if_neg h2]
      exact ih (by omega)
    · simp only [if_neg hgt]; rfl

/-- Constructive decomposition of any permutation `σ : Perm n` into a product of adjacent
transpositions, fixing positions `< m` by induction on `n - m`. -/
private def permToWordAux {n : Nat} : (rem : Nat) → (m : Nat) → rem + m = n → Perm n → BraidWord n
  | 0, _, _, _ => []
  | rem + 1, m, hrm, σ =>
    let k := (σ.toFun ⟨m, by omega⟩).val
    let w := moveDownWord (n := n) m k (σ.toFun ⟨m, by omega⟩).isLt
    let σ' := Perm.comp (braidWordToPerm w) σ
    braidWordInv w ++ permToWordAux rem (m + 1) (by omega) σ'

private theorem braidWordToPerm_append {n : Nat} (u v : BraidWord n) :
    braidWordToPerm (u ++ v) = Perm.comp (braidWordToPerm u) (braidWordToPerm v) := by
  induction u with
  | nil => apply permExt; intro x; rfl
  | cons p u ih =>
    rcases p with ⟨i, s⟩
    dsimp [braidWordToPerm]; rw [ih]; apply permExt; intro x; rfl

private theorem braidWordToPerm_inv {n : Nat} (w : BraidWord n) :
    braidWordToPerm (braidWordInv w) = Perm.inv (braidWordToPerm w) := by
  induction w with
  | nil => apply permExt; intro x; rfl
  | cons p rest ih =>
    rcases p with ⟨i, s⟩
    dsimp [braidWordInv, braidWordToPerm]
    rw [braidWordToPerm_append, ih]
    apply permExt; intro x
    dsimp [Perm.comp, Perm.inv, braidWordToPerm, Perm.id]
    rfl

private theorem permToWordAux_spec {n : Nat} (rem m : Nat) (hrm : rem + m = n) (σ : Perm n)
    (hfix : ∀ x : Fin n, x.val < m → σ.toFun x = x) :
    braidWordToPerm (permToWordAux rem m hrm σ) = σ := by
  induction rem generalizing m σ with
  | zero =>
    apply permExt; intro x
    exact (hfix x (by omega)).symm
  | succ rem ih =>
    dsimp [permToWordAux]
    let k := (σ.toFun ⟨m, by omega⟩).val
    let w := moveDownWord (n := n) m k (σ.toFun ⟨m, by omega⟩).isLt
    let σ' := Perm.comp (braidWordToPerm w) σ
    have hmk : m ≤ k := by
      rcases Decidable.em (k < m) with hlt | hge
      · have h1 := hfix ⟨k, by omega⟩ hlt
        have h2 : σ.toFun ⟨k, by omega⟩ = σ.toFun ⟨m, by omega⟩ := by
          rw [h1]
        have h3 := congrArg σ.invFun h2
        rw [σ.left_inv, σ.left_inv] at h3
        have h4 : k = m := congrArg Fin.val h3
        omega
      · omega
    have hfix' : ∀ x : Fin n, x.val < m + 1 → σ'.toFun x = x := by
      intro x hx
      rcases Decidable.em (x.val < m) with hlt | hge
      · dsimp [σ', Perm.comp]
        rw [hfix x hlt]
        exact moveDownWord_perm_lt m k (σ.toFun ⟨m, by omega⟩).isLt x hlt
      · have hxm : x = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hxm]
        dsimp [σ', Perm.comp]
        exact moveDownWord_perm_eq m k hmk (σ.toFun ⟨m, by omega⟩).isLt
    rw [braidWordToPerm_append, braidWordToPerm_inv, ih (m + 1) (by omega) σ' hfix']
    apply permExt; intro x
    dsimp [σ', Perm.comp, Perm.inv]
    exact (braidWordToPerm w).left_inv (σ.toFun x)

private def permToWord {n : Nat} (σ : Perm n) : BraidWord n :=
  permToWordAux n 0 (by omega) σ

private theorem braidWordToPerm_permToWord {n : Nat} (σ : Perm n) :
    braidWordToPerm (permToWord σ) = σ :=
  permToWordAux_spec n 0 (by omega) σ (fun x hx => absurd hx (by omega))

private theorem invParityRow_id {n : Nat} (i : Fin n) (k : Nat) :
    invParityRow (Perm.id n) i k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [invParityRow]
    rcases Decidable.em (k < n) with hk | hk
    · simp only [dif_pos hk]; rw [ih]
      have hnot : ¬ (i.val < k ∧ k < i.val) := by omega
      erw [if_neg hnot]
    · simp only [dif_neg hk]; rw [ih]

private theorem permSign_id (n : Nat) : permSign (Perm.id n) = false := by
  unfold permSign
  have haux : ∀ k : Nat, invParityAux (Perm.id n) k = false := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [invParityAux]
      rcases Decidable.em (k < n) with hk | hk
      · rw [dif_pos hk, ih, invParityRow_id]; rfl
      · simp only [dif_neg hk]; rw [ih]
  exact haux n

private theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem invParityRow_adjTransp {n : Nat} (i : Fin (n - 1)) (σ : Perm n) (p : Fin n) (k : Nat) :
    invParityRow (Perm.comp (adjTransp i) σ) p k =
      let a := σ.invFun ⟨i.val, by omega⟩
      let b := σ.invFun ⟨i.val + 1, by omega⟩
      if (p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨
         (p.val = b.val ∧ p.val < a.val ∧ a.val < k) then
        !(invParityRow σ p k)
      else
        invParityRow σ p k := by
  induction k with
  | zero => simp [invParityRow]
  | succ k ih =>
    dsimp only [invParityRow]
    rcases Decidable.em (k < n) with hk | hk
    · simp only [dif_pos hk]; rw [ih]
      let a := σ.invFun ⟨i.val, by omega⟩
      let b := σ.invFun ⟨i.val + 1, by omega⟩
      have ha_eq : ∀ x : Fin n, (σ.toFun x).val = i.val ↔ x.val = a.val := by
        intro x; constructor
        · intro h
          have h1 : σ.toFun x = ⟨i.val, by omega⟩ := Fin.ext h
          have h2 := congrArg σ.invFun h1
          rw [σ.left_inv] at h2
          exact congrArg Fin.val h2
        · intro h
          have h1 : x = a := Fin.ext h
          rw [h1]; exact congrArg Fin.val (σ.right_inv ⟨i.val, by omega⟩)
      have hb_eq : ∀ x : Fin n, (σ.toFun x).val = i.val + 1 ↔ x.val = b.val := by
        intro x; constructor
        · intro h
          have h1 : σ.toFun x = ⟨i.val + 1, by omega⟩ := Fin.ext h
          have h2 := congrArg σ.invFun h1
          rw [σ.left_inv] at h2
          exact congrArg Fin.val h2
        · intro h
          have h1 : x = b := Fin.ext h
          rw [h1]; exact congrArg Fin.val (σ.right_inv ⟨i.val + 1, by omega⟩)
      have hstep :
          (p.val < k ∧ ((Perm.comp (adjTransp i) σ).toFun ⟨k, hk⟩).val < ((Perm.comp (adjTransp i) σ).toFun p).val) ↔
          if (p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k) then
            ¬ (p.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun p).val)
          else
            (p.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun p).val) := by
        dsimp [Perm.comp, adjTransp]
        have ha1 := ha_eq ⟨k, hk⟩; have hb1 := hb_eq ⟨k, hk⟩
        have ha2 := ha_eq p; have hb2 := hb_eq p
        rcases Decidable.em (p.val < k) with hpk | hpk
        · have hne_kp : (σ.toFun ⟨k, hk⟩).val ≠ (σ.toFun p).val := by
            intro heq
            have h1 : σ.toFun ⟨k, hk⟩ = σ.toFun p := Fin.ext heq
            have h2 := congrArg σ.invFun h1
            rw [σ.left_inv, σ.left_inv] at h2
            have h3 : k = p.val := congrArg Fin.val h2
            omega
          rcases Decidable.em ((σ.toFun ⟨k, hk⟩).val = i.val) with hk1 | hk1
          · have hka : k = a.val := ha1.mp hk1
            rcases Decidable.em ((σ.toFun p).val = i.val + 1) with hp2 | hp2
            · have hpb : p.val = b.val := hb2.mp hp2
              have hp1 : ¬ ((σ.toFun p).val = i.val) := by omega
              have hcond : (p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k) :=
                Or.inr ⟨hpb, hka, hpk⟩
              rw [if_pos hcond, if_pos hk1, if_neg hp1, if_pos hp2]
              dsimp only; constructor <;> intro <;> omega
            · have hpb : p.val ≠ b.val := fun h => hp2 (hb2.mpr h)
              have hp1 : ¬ ((σ.toFun p).val = i.val) := by omega
              have hpa : p.val ≠ a.val := fun h => hp1 (ha2.mpr h)
              have hcond : ¬ ((p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k)) := by omega
              rw [if_neg hcond, if_pos hk1, if_neg hp1, if_neg hp2]
              dsimp only; constructor <;> intro <;> omega
          · rcases Decidable.em ((σ.toFun ⟨k, hk⟩).val = i.val + 1) with hk2 | hk2
            · have hkb : k = b.val := hb1.mp hk2
              rcases Decidable.em ((σ.toFun p).val = i.val) with hp1 | hp1
              · have hpa : p.val = a.val := ha2.mp hp1
                have hcond : (p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k) :=
                  Or.inl ⟨hpa, hkb, hpk⟩
                rw [if_pos hcond, if_neg hk1, if_pos hk2, if_pos hp1]
                dsimp only; constructor <;> intro <;> omega
              · have hpa : p.val ≠ a.val := fun h => hp1 (ha2.mpr h)
                have hp2 : ¬ ((σ.toFun p).val = i.val + 1) := by omega
                have hpb : p.val ≠ b.val := fun h => hp2 (hb2.mpr h)
                have hcond : ¬ ((p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k)) := by omega
                rw [if_neg hcond, if_neg hk1, if_pos hk2, if_neg hp1, if_neg hp2]
                dsimp only; constructor <;> intro <;> omega
            · have hka : k ≠ a.val := fun h => hk1 (ha1.mpr h)
              have hkb : k ≠ b.val := fun h => hk2 (hb1.mpr h)
              have hcond : ¬ ((p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k)) := by omega
              rw [if_neg hcond, if_neg hk1, if_neg hk2]
              rcases Decidable.em ((σ.toFun p).val = i.val) with hp1 | hp1
              · rw [if_pos hp1]; dsimp only; constructor <;> intro <;> omega
              · rcases Decidable.em ((σ.toFun p).val = i.val + 1) with hp2 | hp2
                · rw [if_neg hp1, if_pos hp2]; dsimp only; constructor <;> intro <;> omega
                · rw [if_neg hp1, if_neg hp2]
        · have hcond : ¬ ((p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k)) := by omega
          rw [if_neg hcond]; constructor <;> intro h <;> exact absurd h.1 hpk
      rcases Decidable.em ((p.val = a.val ∧ k = b.val ∧ p.val < k) ∨ (p.val = b.val ∧ k = a.val ∧ p.val < k)) with hhit | hmiss
      · rw [if_pos hhit] at hstep
        have hprev : ¬ ((p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k)) := by
          omega
        have hnext : (p.val = a.val ∧ p.val < b.val ∧ b.val < k + 1) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k + 1) := by
          omega
        rw [if_neg hprev, if_pos hnext]
        rcases Decidable.em (p.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun p).val) with hinv | hinv
        · rw [if_neg (fun h => (hstep.mp h) hinv), if_pos hinv, Bool.not_not]
        · rw [if_pos (hstep.mpr hinv), if_neg hinv]
      · rw [if_neg hmiss] at hstep
        have heq_cond :
            ((p.val = a.val ∧ p.val < b.val ∧ b.val < k + 1) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k + 1)) ↔
            ((p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k)) := by
          constructor <;> intro h <;> omega
        rcases Decidable.em ((p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k)) with hprev | hprev
        · rw [if_pos hprev, if_pos (heq_cond.mpr hprev)]
          rcases Decidable.em (p.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun p).val) with hinv | hinv
          · rw [if_pos (hstep.mpr hinv), if_pos hinv]
          · rw [if_neg (fun h => hinv (hstep.mp h)), if_neg hinv]
        · rw [if_neg hprev, if_neg (fun h => hprev (heq_cond.mp h))]
          rcases Decidable.em (p.val < k ∧ (σ.toFun ⟨k, hk⟩).val < (σ.toFun p).val) with hinv | hinv
          · rw [if_pos (hstep.mpr hinv), if_pos hinv]
          · rw [if_neg (fun h => hinv (hstep.mp h)), if_neg hinv]
    · simp only [dif_neg hk]; rw [ih]
      let a := σ.invFun ⟨i.val, by omega⟩
      let b := σ.invFun ⟨i.val + 1, by omega⟩
      have ha : a.val < k := by have := a.isLt; omega
      have hb : b.val < k := by have := b.isLt; omega
      have ha' : a.val < k + 1 := by omega
      have hb' : b.val < k + 1 := by omega
      rcases Decidable.em ((p.val = a.val ∧ p.val < b.val) ∨ (p.val = b.val ∧ p.val < a.val)) with h | h
      · have h1 : (p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k) := by omega
        have h2 : (p.val = a.val ∧ p.val < b.val ∧ b.val < k + 1) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k + 1) := by omega
        rw [if_pos h1, if_pos h2]
      · have h1 : ¬ ((p.val = a.val ∧ p.val < b.val ∧ b.val < k) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k)) := by omega
        have h2 : ¬ ((p.val = a.val ∧ p.val < b.val ∧ b.val < k + 1) ∨ (p.val = b.val ∧ p.val < a.val ∧ a.val < k + 1)) := by omega
        rw [if_neg h1, if_neg h2]

private theorem permSign_adjTransp {n : Nat} (i : Fin (n - 1)) (σ : Perm n) :
    permSign (Perm.comp (adjTransp i) σ) = !(permSign σ) := by
  unfold permSign
  let a := σ.invFun ⟨i.val, by omega⟩
  let b := σ.invFun ⟨i.val + 1, by omega⟩
  have hab : a.val ≠ b.val := by
    intro heq
    have h1 : a = b := Fin.ext heq
    have h2 := congrArg σ.toFun h1
    rw [σ.right_inv, σ.right_inv] at h2
    have h3 := congrArg Fin.val h2
    dsimp only at h3; omega
  have haux : ∀ k : Nat, k ≤ n →
      invParityAux (Perm.comp (adjTransp i) σ) k =
        if (a.val < k ∧ a.val < b.val) ∨ (b.val < k ∧ b.val < a.val) then
          !(invParityAux σ k)
        else
          invParityAux σ k := by
    intro k hk
    induction k with
    | zero => simp [invParityAux]
    | succ k ih =>
      dsimp [invParityAux]
      have hkn : k < n := by omega
      simp only [dif_pos hkn]; rw [invParityRow_adjTransp, ih (by omega)]
      have haLt : a.val < n := a.isLt
      have hbLt : b.val < n := b.isLt
      rcases Decidable.em ((k = a.val ∧ k < b.val) ∨ (k = b.val ∧ k < a.val)) with hhit | hmiss
      · have hrow : (k = a.val ∧ k < b.val ∧ b.val < n) ∨ (k = b.val ∧ k < a.val ∧ a.val < n) := by omega
        have hprev : ¬ ((a.val < k ∧ a.val < b.val) ∨ (b.val < k ∧ b.val < a.val)) := by omega
        have hnext : (a.val < k + 1 ∧ a.val < b.val) ∨ (b.val < k + 1 ∧ b.val < a.val) := by omega
        rw [if_pos hrow, if_neg hprev, if_pos hnext, xor_not_left]
      · have hrow : ¬ ((k = a.val ∧ k < b.val ∧ b.val < n) ∨ (k = b.val ∧ k < a.val ∧ a.val < n)) := by omega
        rw [if_neg hrow]
        rcases Decidable.em ((a.val < k ∧ a.val < b.val) ∨ (b.val < k ∧ b.val < a.val)) with hprev | hprev
        · have hnext : (a.val < k + 1 ∧ a.val < b.val) ∨ (b.val < k + 1 ∧ b.val < a.val) := by omega
          rw [if_pos hprev, if_pos hnext, xor_not_right]
        · have hnext : ¬ ((a.val < k + 1 ∧ a.val < b.val) ∨ (b.val < k + 1 ∧ b.val < a.val)) := by omega
          rw [if_neg hprev, if_neg hnext]
  rw [haux n (Nat.le_refl n)]
  have hcond : (a.val < n ∧ a.val < b.val) ∨ (b.val < n ∧ b.val < a.val) := by
    have := a.isLt; have := b.isLt; omega
  rw [if_pos hcond]

private theorem permSign_braidWordToPerm {n : Nat} (w : BraidWord n) :
    permSign (braidWordToPerm w) = decide (braidWordWrithe w % 2 ≠ 0) := by
  induction w with
  | nil =>
    dsimp [braidWordToPerm, braidWordWrithe]
    exact permSign_id n
  | cons p rest ih =>
    rcases p with ⟨i, s⟩
    dsimp [braidWordToPerm, braidWordWrithe]
    rw [permSign_adjTransp, ih]
    cases s
    · dsimp [braidWordWrithe]
      change (!(decide (braidWordWrithe rest % 2 ≠ 0))) = decide ((-1 + braidWordWrithe rest) % 2 ≠ 0)
      cases h : decide (braidWordWrithe rest % 2 ≠ 0)
      · simp only [decide_eq_false_iff_not] at h
        exact (decide_eq_true (by omega)).symm
      · simp only [decide_eq_true_iff] at h
        exact (decide_eq_false (by omega)).symm
    · dsimp [braidWordWrithe]
      change (!(decide (braidWordWrithe rest % 2 ≠ 0))) = decide ((1 + braidWordWrithe rest) % 2 ≠ 0)
      cases h : decide (braidWordWrithe rest % 2 ≠ 0)
      · simp only [decide_eq_false_iff_not] at h
        exact (decide_eq_true (by omega)).symm
      · simp only [decide_eq_true_iff] at h
        exact (decide_eq_false (by omega)).symm

/-! ## Section 4: The Seven Functors and Commutativity of Both Squares -/

private theorem braidWordWrithe_append {n : Nat} (u v : BraidWord n) :
    braidWordWrithe (u ++ v) = braidWordWrithe u + braidWordWrithe v := by
  induction u with
  | nil => simp [braidWordWrithe]
  | cons p u ih =>
    rcases p with ⟨i, s⟩
    cases s <;> simp [braidWordWrithe, ih, Int.add_assoc]

private theorem braidWordWrithe_map {m n : Nat} (f : Fin (m - 1) → Fin (n - 1)) (w : BraidWord m) :
    braidWordWrithe (w.map (fun p => (f p.1, p.2))) = braidWordWrithe w := by
  induction w with
  | nil => rfl
  | cons p ws ih =>
    rcases p with ⟨i, s⟩
    cases s <;> simp [braidWordWrithe, ih]

private theorem braidWordWrithe_singlePass {n k b : Nat} (h : k + b < n) :
    braidWordWrithe (singlePassWord k b h) = (b : Int) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp [singlePassWord, braidWordWrithe]
    rw [ih (by omega)]; omega

private theorem braidWordWrithe_blockBraid (a b : Nat) :
    braidWordWrithe (blockBraidWord a b) = (a : Int) * (b : Int) := by
  induction a with
  | zero => dsimp [blockBraidWord, braidWordWrithe]; omega
  | succ a ih =>
    dsimp [blockBraidWord]
    rw [braidWordWrithe_append, braidWordWrithe_singlePass,
        braidWordWrithe_map (fun i => ⟨i.val + 1, by omega⟩), ih]
    rw [Int.add_mul, Int.one_mul]; omega

private theorem braidWordToPerm_tensor {a b : Nat} (u : BraidWord a) (v : BraidWord b) :
    braidWordToPerm (braidWordTensor u v) = Perm.tensor (braidWordToPerm u) (braidWordToPerm v) := by
  have hleft : ∀ w : BraidWord a,
      braidWordToPerm (w.map (fun p => ((⟨p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))) =
        Perm.tensor (braidWordToPerm w) (Perm.id b) := by
    intro w; induction w with
    | nil =>
      apply permExt; intro i; simp only [List.map_nil]
      dsimp [braidWordToPerm, Perm.tensor, Perm.id]
      rcases Decidable.em (i.val < a) with h | h
      · simp only [dif_pos h]
      · simp only [dif_neg h]; apply Fin.ext; dsimp only; omega
    | cons p ws ih =>
      rcases p with ⟨k, s⟩
      simp only [List.map_cons]
      dsimp [braidWordToPerm]; rw [ih]
      apply permExt; intro i; dsimp [Perm.comp, Perm.tensor, Perm.id, adjTransp]
      rcases Decidable.em (i.val < a) with h | h
      · have h1 : ((braidWordToPerm ws).toFun ⟨i.val, h⟩).val < a := ((braidWordToPerm ws).toFun ⟨i.val, h⟩).isLt
        simp only [dif_pos h]
        rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val, h⟩).val = k.val) with h2 | h2
        · simp only [if_pos h2]
        · rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val, h⟩).val = k.val + 1) with h3 | h3
          · simp only [if_neg h2, if_pos h3]
          · simp only [if_neg h2, if_neg h3]
      · simp only [dif_neg h]
        have h2 : ¬ (a + (i.val - a) = k.val) := by omega
        have h3 : ¬ (a + (i.val - a) = k.val + 1) := by omega
        simp only [if_neg h2, if_neg h3]
  have hright : ∀ w : BraidWord b,
      braidWordToPerm (w.map (fun p => ((⟨a + p.1.val, by omega⟩ : Fin (a + b - 1)), p.2))) =
        Perm.tensor (Perm.id a) (braidWordToPerm w) := by
    intro w; induction w with
    | nil =>
      apply permExt; intro i; simp only [List.map_nil]
      dsimp [braidWordToPerm, Perm.tensor, Perm.id]
      rcases Decidable.em (i.val < a) with h | h
      · simp only [dif_pos h]
      · simp only [dif_neg h]; apply Fin.ext; dsimp only; omega
    | cons p ws ih =>
      rcases p with ⟨k, s⟩
      simp only [List.map_cons]
      dsimp [braidWordToPerm]; rw [ih]
      apply permExt; intro i; dsimp [Perm.comp, Perm.tensor, Perm.id, adjTransp]
      rcases Decidable.em (i.val < a) with h | h
      · simp only [dif_pos h]
        have h2 : ¬ (i.val = a + k.val) := by omega
        have h3 : ¬ (i.val = a + k.val + 1) := by omega
        simp only [if_neg h2, if_neg h3]
      · simp only [dif_neg h]
        rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = k.val) with h2 | h2
        · have h2' : a + ((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = a + k.val := by omega
          simp only [if_pos h2, if_pos h2']
          apply Fin.ext; dsimp only; omega
        · have h2' : ¬ (a + ((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = a + k.val) := by omega
          rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = k.val + 1) with h3 | h3
          · have h3' : a + ((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = a + k.val + 1 := by omega
            simp only [if_neg h2, if_neg h2', if_pos h3, if_pos h3']
          · have h3' : ¬ (a + ((braidWordToPerm ws).toFun ⟨i.val - a, by omega⟩).val = a + k.val + 1) := by omega
            simp only [if_neg h2, if_neg h2', if_neg h3, if_neg h3']
  dsimp [braidWordTensor]
  rw [braidWordToPerm_append, hleft, hright]
  apply permExt; intro i; dsimp [Perm.comp, Perm.tensor, Perm.id]
  rcases Decidable.em (i.val < a) with h | h
  · simp only [dif_pos h]
  · have h1 : ¬ (a + ((braidWordToPerm v).toFun ⟨i.val - a, by omega⟩).val < a) := by omega
    simp only [dif_neg h, dif_neg h1]
    apply Fin.ext; dsimp only; omega

private theorem braidWordToPerm_singlePass {n : Nat} (b : Nat) (h : 0 + b < n) (i : Fin n) :
    ((braidWordToPerm (singlePassWord 0 b h)).toFun i).val =
      if i.val = 0 then b
      else if i.val ≤ b then i.val - 1
      else i.val := by
  induction b with
  | zero =>
    dsimp [singlePassWord, braidWordToPerm, Perm.id]
    rcases Decidable.em (i.val = 0) with h0 | h0
    · simp only [if_pos h0]; exact h0
    · have h1 : ¬ (i.val ≤ 0) := by omega
      simp only [if_neg h0, if_neg h1]
  | succ b ih =>
    dsimp [singlePassWord, braidWordToPerm, Perm.comp, adjTransp]
    have hih := ih (by omega)
    rcases Decidable.em (i.val = 0) with h0 | h0
    · rw [if_pos h0] at hih
      have h1 : ((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b := by omega
      simp only [if_pos h0, if_pos h1]; omega
    · rcases Decidable.em (i.val ≤ b) with hle | hgt
      · rw [if_neg h0, if_pos hle] at hih
        have h1 : ¬ (((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b) := by omega
        have h2 : ¬ (((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b + 1) := by omega
        have hle' : i.val ≤ b + 1 := by omega
        simp only [if_neg h0, if_pos hle', if_neg h1, if_neg h2]; exact hih
      · rcases Decidable.em (i.val = b + 1) with heq | hne
        · rw [if_neg h0, if_neg hgt] at hih
          have h1 : ¬ (((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b) := by omega
          have h2 : ((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b + 1 := by omega
          have hle' : i.val ≤ b + 1 := by omega
          simp only [if_neg h0, if_pos hle', if_neg h1, if_pos h2]; omega
        · rw [if_neg h0, if_neg hgt] at hih
          have h1 : ¬ (((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b) := by omega
          have h2 : ¬ (((braidWordToPerm (singlePassWord 0 b (by omega))).toFun i).val = 0 + b + 1) := by omega
          have hle' : ¬ (i.val ≤ b + 1) := by omega
          simp only [if_neg h0, if_neg hle', if_neg h1, if_neg h2]; exact hih

private theorem braidWordToPerm_blockBraid (a b : Nat) :
    braidWordToPerm (blockBraidWord a b) = Perm.blockSwap a b := by
  induction a with
  | zero =>
    apply permExt; intro i; apply Fin.ext
    dsimp [blockBraidWord, braidWordToPerm, Perm.id, Perm.blockSwap]
  | succ a ih =>
    dsimp [blockBraidWord]
    rw [braidWordToPerm_append]
    have hshift : ∀ (w : BraidWord (a + b)) (i : Fin ((a + 1) + b)),
        ((braidWordToPerm (w.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)))).toFun i).val =
          if h : i.val = 0 then 0
          else 1 + ((braidWordToPerm w).toFun ⟨i.val - 1, by omega⟩).val := by
      intro w; induction w with
      | nil =>
        intro i; simp only [List.map_nil]; dsimp [braidWordToPerm, Perm.id]
        rcases Decidable.em (i.val = 0) with h0 | h0
        · rw [if_pos h0]; exact h0
        · rw [if_neg h0]; omega
      | cons p ws ihw =>
        intro i; rcases p with ⟨k, s⟩
        simp only [List.map_cons]
        dsimp [braidWordToPerm, Perm.comp, adjTransp]
        have hrec := ihw i
        rcases Decidable.em (i.val = 0) with h0 | h0
        · rw [dif_pos h0] at hrec ⊢
          have h1 : ¬ (((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1) := by omega
          have h2 : ¬ (((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1 + 1) := by omega
          simp only [if_neg h1, if_neg h2]; exact hrec
        · rw [dif_neg h0] at hrec ⊢
          rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val - 1, by omega⟩).val = k.val) with c1 | c1
          · have c1' : ((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1 := by omega
            simp only [if_pos c1, if_pos c1']; omega
          · have c1' : ¬ (((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1) := by omega
            rcases Decidable.em (((braidWordToPerm ws).toFun ⟨i.val - 1, by omega⟩).val = k.val + 1) with c2 | c2
            · have c2' : ((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1 + 1 := by omega
              simp only [if_neg c1, if_neg c1', if_pos c2, if_pos c2']; omega
            · have c2' : ¬ (((braidWordToPerm (List.map (fun p => ((⟨p.1.val + 1, by omega⟩ : Fin ((a + 1) + b - 1)), p.2)) ws)).toFun i).val = k.val + 1 + 1) := by omega
              simp only [if_neg c1, if_neg c1', if_neg c2, if_neg c2']; exact hrec
    apply permExt; intro i; apply Fin.ext
    dsimp [Perm.comp, Perm.blockSwap]
    have hsp := braidWordToPerm_singlePass (n := (a + 1) + b) b (by omega)
      ((braidWordToPerm ((blockBraidWord a b).map (fun p => (⟨p.1.val + 1, by omega⟩, p.2)))).toFun i)
    rw [hsp, hshift (blockBraidWord a b) i, ih]
    dsimp [Perm.blockSwap]
    rcases Decidable.em (i.val = 0) with h0 | h0
    · have h2 : i.val < a + 1 := by omega
      simp only [dif_pos h0, dif_pos h2, if_true]; omega
    · simp only [dif_neg h0]
      rcases Decidable.em (i.val < a + 1) with h2 | h2
      · have h3 : i.val - 1 < a := by omega
        simp only [dif_pos h2, dif_pos h3]
        have h4 : ¬ (1 + (i.val - 1 + b) = 0) := by omega
        have h5 : ¬ (1 + (i.val - 1 + b) ≤ b) := by omega
        simp only [if_neg h4, if_neg h5]; omega
      · have h3 : ¬ (i.val - 1 < a) := by omega
        simp only [dif_neg h2, dif_neg h3]
        have h4 : ¬ (1 + (i.val - 1 - a) = 0) := by omega
        have h5 : 1 + (i.val - 1 - a) ≤ b := by omega
        simp only [if_neg h4, if_pos h5]; omega

private theorem seven_functors_and_squares :
    IsMonoidalFunctor F_N_to_Z ∧ IsMonoidalFunctor F_N_to_B ∧ IsMonoidalFunctor F_Z_to_B2G ∧
    IsMonoidalFunctor F_B_to_B2G ∧ PreservesBraiding F_B_to_B2G ∧
    IsMonoidalFunctor F_B_to_F ∧ PreservesBraiding F_B_to_F ∧
    IsMonoidalFunctor F_B2G_to_Pic ∧ PreservesBraiding F_B2G_to_Pic ∧
    IsMonoidalFunctor F_F_to_Pic ∧ PreservesBraiding F_F_to_Pic ∧
    MonoidalFunctor.Eqv (MonoidalFunctor.comp F_Z_to_B2G F_N_to_Z)
      (MonoidalFunctor.comp F_B_to_B2G F_N_to_B) ∧
    MonoidalFunctor.Eqv (MonoidalFunctor.comp F_B2G_to_Pic F_B_to_B2G)
      (MonoidalFunctor.comp F_F_to_Pic F_B_to_F) := by
  have hFB2G_mono : IsMonoidalFunctor F_B_to_B2G := by
    refine ⟨?_, ?_, ?_⟩
    · intro n; rfl
    · intro n f g
      refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => braidWordWrithe_append u v))
    · intro a b f g
      dsimp only [F_B_to_B2G, BraidCat, FreeBraided2Grp] at a b f g ⊢
      refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => ?_))
      dsimp [braidTensor, braidWordTensor, braidWrithe]
      erw [reidx_const]
      rw [braidWordWrithe_append,
          braidWordWrithe_map (f := fun i : Fin (a - 1) => (⟨i.val, by omega⟩ : Fin (a + b - 1))),
          braidWordWrithe_map (f := fun i : Fin (b - 1) => (⟨a + i.val, by omega⟩ : Fin (a + b - 1)))]
  have hFB2G_braid : PreservesBraiding F_B_to_B2G := by
    intro a b; dsimp only [F_B_to_B2G, BraidCat, FreeBraided2Grp, braidWrithe] at a b ⊢; erw [reidx_const]
    exact braidWordWrithe_blockBraid a b
  have hFBF_mono : IsMonoidalFunctor F_B_to_F := by
    refine ⟨?_, ?_, ?_⟩
    · intro n; rfl
    · intro n f g
      refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => braidWordToPerm_append u v))
    · intro a b f g
      refine Quot.inductionOn f (fun u => Quot.inductionOn g (fun v => braidWordToPerm_tensor u v))
  have hFBF_braid : PreservesBraiding F_B_to_F := by
    intro a b; exact braidWordToPerm_blockBraid a b
  have hB2GPic_mono : IsMonoidalFunctor F_B2G_to_Pic := by
    have hmod_add : ∀ x y : Int,
        decide ((x + y) % 2 ≠ 0) = xor (decide (x % 2 ≠ 0)) (decide (y % 2 ≠ 0)) := by
      intro x y
      cases h1 : decide (x % 2 ≠ 0) <;> cases h2 : decide (y % 2 ≠ 0)
      · simp only [decide_eq_false_iff_not] at h1 h2; exact decide_eq_false (by omega)
      · simp only [decide_eq_false_iff_not, decide_eq_true_iff] at h1 h2; exact decide_eq_true (by omega)
      · simp only [decide_eq_true_iff, decide_eq_false_iff_not] at h1 h2; exact decide_eq_true (by omega)
      · simp only [decide_eq_true_iff] at h1 h2; exact decide_eq_false (by omega)
    refine ⟨fun _ => rfl, fun _ f g => hmod_add f g, fun _ _ f g => hmod_add f g⟩
  have hB2GPic_braid : PreservesBraiding F_B2G_to_Pic := fun _ _ => rfl
  have hFFPic_mono : IsMonoidalFunctor F_F_to_Pic := by
    refine ⟨fun n => permSign_id n, ?_, ?_⟩
    · intro (n : Nat) σ τ
      dsimp [F_F_to_Pic, FinBijCat, FreePicard]
      rw [← braidWordToPerm_permToWord σ, ← braidWordToPerm_permToWord τ, ← braidWordToPerm_append,
          permSign_braidWordToPerm, permSign_braidWordToPerm, permSign_braidWordToPerm,
          braidWordWrithe_append]
      exact hB2GPic_mono.2.1 (0 : Int) (braidWordWrithe (permToWord σ)) (braidWordWrithe (permToWord τ))
    · intro a b σ τ
      dsimp only [F_F_to_Pic, FinBijCat, FreePicard] at a b σ τ ⊢
      erw [reidx_const]
      rw [← braidWordToPerm_permToWord σ, ← braidWordToPerm_permToWord τ, ← braidWordToPerm_tensor,
          permSign_braidWordToPerm, permSign_braidWordToPerm, permSign_braidWordToPerm]
      have hw : braidWordWrithe (braidWordTensor (permToWord σ) (permToWord τ)) =
          braidWordWrithe (permToWord σ) + braidWordWrithe (permToWord τ) := by
        dsimp [braidWordTensor]
        rw [braidWordWrithe_append,
            braidWordWrithe_map (f := fun i : Fin (a - 1) => (⟨i.val, by omega⟩ : Fin (a + b - 1))),
            braidWordWrithe_map (f := fun i : Fin (b - 1) => (⟨a + i.val, by omega⟩ : Fin (a + b - 1)))]
      simp only [hw]
      exact hB2GPic_mono.2.1 (0 : Int) (braidWordWrithe (permToWord σ)) (braidWordWrithe (permToWord τ))
  have hFFPic_braid : PreservesBraiding F_F_to_Pic := by
    intro a b; dsimp only [F_F_to_Pic, FinBijCat, FreePicard] at a b ⊢; erw [reidx_const]
    rw [← braidWordToPerm_blockBraid, permSign_braidWordToPerm, braidWordWrithe_blockBraid]
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
          ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
          ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
          hFB2G_mono, hFB2G_braid, hFBF_mono, hFBF_braid,
          hB2GPic_mono, hB2GPic_braid, hFFPic_mono, hFFPic_braid, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun _ _ => rfl⟩
  · refine ⟨fun _ => rfl, fun n b => ?_⟩
    refine Quot.inductionOn b (fun w => ?_)
    dsimp [MonoidalFunctor.comp, F_B2G_to_Pic, F_B_to_B2G, F_F_to_Pic, F_B_to_F, braidWrithe, braidToPerm]
    exact (permSign_braidWordToPerm w).symm

/-! ## Section 5: Universal Properties of `τ_{≤1} Ω²S²` and `τ_{≤1} 𝕊` -/

private theorem abGrp_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem abGrp_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem abGrp_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [abGrp_add_zero] at h; exact h

private theorem abGrp_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x, A.add_assoc,
        A.add_left_neg, abGrp_add_zero, A.add_left_neg]
  have h2 := congrArg (fun t => A.add t (A.neg (A.add x y))) h1
  rw [A.add_assoc, abGrp_add_right_neg, abGrp_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem abGrp_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h := congrArg (fun t => A.add t x) (A.add_left_neg (A.neg x))
  rw [A.add_assoc, A.add_left_neg, abGrp_add_zero, A.zero_add] at h
  exact h

private def nsmulAb (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add x (nsmulAb A n x)

private def zsmulAb (A : AbGrp) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => nsmulAb A n x
  | Int.negSucc n, x => A.neg (nsmulAb A (n + 1) x)

private theorem nsmulAb_add (A : AbGrp) (m n : Nat) (x : A.Carrier) :
    nsmulAb A (m + n) x = A.add (nsmulAb A m x) (nsmulAb A n x) := by
  induction m with
  | zero => simp [nsmulAb, A.zero_add]
  | succ m ih =>
    have hrew : m + 1 + n = (m + n) + 1 := by omega
    rw [hrew]; dsimp [nsmulAb]; rw [ih, A.add_assoc]

private theorem zsmulAb_neg (A : AbGrp) (m : Int) (x : A.Carrier) :
    zsmulAb A (-m) x = A.neg (zsmulAb A m x) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => exact (abGrp_neg_zero A).symm
    | succ n => rfl
  | negSucc n =>
    exact (abGrp_neg_neg A _).symm

private theorem zsmulAb_add (A : AbGrp) (m n : Int) (x : A.Carrier) :
    zsmulAb A (m + n) x = A.add (zsmulAb A m x) (zsmulAb A n x) := by
  have hsub : ∀ (a b : Nat), zsmulAb A ((a : Int) - (b : Int)) x =
      A.add (nsmulAb A a x) (A.neg (nsmulAb A b x)) := by
    intro a b
    rcases Decidable.em (b ≤ a) with hle | hgt
    · have hd : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [hd]; dsimp [zsmulAb]
      have ha : a = (a - b) + b := by omega
      have h1 : A.add (nsmulAb A ((a - b) + b) x) (A.neg (nsmulAb A b x)) = nsmulAb A (a - b) x := by
        rw [nsmulAb_add, A.add_assoc, abGrp_add_right_neg, abGrp_add_zero]
      rw [← ha] at h1
      exact h1.symm
    · have hd : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
      rw [hd]; dsimp [zsmulAb]
      have hb : b = a + (b - a - 1 + 1) := by omega
      have h1 : A.add (nsmulAb A a x) (A.neg (nsmulAb A (a + (b - a - 1 + 1)) x)) = A.neg (nsmulAb A (b - a - 1 + 1) x) := by
        rw [nsmulAb_add, abGrp_neg_add, ← A.add_assoc, abGrp_add_right_neg, A.zero_add]
      rw [← hb] at h1
      exact h1.symm
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact nsmulAb_add A a b x
    | negSucc b =>
      have heq : (Int.ofNat a) + (Int.negSucc b) = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [heq]; exact hsub a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b =>
      have heq : (Int.negSucc a) + (Int.ofNat b) = (b : Int) - ((a + 1 : Nat) : Int) := by
        change Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [heq, hsub b (a + 1), A.add_comm]; rfl
    | negSucc b =>
      have heq : (Int.negSucc a) + (Int.negSucc b) = Int.negSucc (a + b + 1) := by omega
      rw [heq]; dsimp [zsmulAb]
      have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hnat, nsmulAb_add, abGrp_neg_add]

private theorem zsmulAb_mul (A : AbGrp) (m n : Int) (x : A.Carrier) :
    zsmulAb A (m * n) x = zsmulAb A m (zsmulAb A n x) := by
  have hnat : ∀ (a : Nat) (y : A.Carrier), zsmulAb A ((a : Int) * n) y = nsmulAb A a (zsmulAb A n y) := by
    intro a y; induction a with
    | zero => simp [nsmulAb, zsmulAb]
    | succ a ih =>
      have heq : ((a + 1 : Nat) : Int) * n = n + (a : Int) * n := by
        have : ((a + 1 : Nat) : Int) = 1 + (a : Int) := by omega
        rw [this, Int.add_mul, Int.one_mul]
      rw [heq, zsmulAb_add, ih]; rfl
  cases m with
  | ofNat a => exact hnat a x
  | negSucc a =>
    have heq : Int.negSucc a * n = -(((a + 1 : Nat) : Int) * n) := by
      have : Int.negSucc a = -((a + 1 : Nat) : Int) := by omega
      rw [this, Int.neg_mul]
    rw [heq, zsmulAb_neg, hnat (a + 1) x]; rfl

private theorem int_hom_unique (A : AbGrp) (f : Int → A.Carrier)
    (hf : ∀ a b, f (a + b) = A.add (f a) (f b)) (m : Int) :
    f m = zsmulAb A m (f 1) := by
  have hf0 : f 0 = A.zero := by
    have h := hf 0 0; rw [Int.zero_add] at h
    have h2 := congrArg (fun t => A.add (A.neg (f 0)) t) h
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
    exact h2.symm
  have hfnat : ∀ n : Nat, f (Int.ofNat n) = nsmulAb A n (f 1) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih =>
      have heq : Int.ofNat (n + 1) = 1 + Int.ofNat n := by
        change ((n + 1 : Nat) : Int) = 1 + (n : Int); omega
      rw [heq, hf, ih]; rfl
  cases m with
  | ofNat n => exact hfnat n
  | negSucc n =>
    have hsum := hf (Int.negSucc n) (Int.ofNat (n + 1))
    have hz : Int.negSucc n + Int.ofNat (n + 1) = 0 := by
      change Int.negSucc n + ((n + 1 : Nat) : Int) = 0; omega
    rw [hz, hf0, hfnat (n + 1)] at hsum
    have h2 := congrArg (fun t => A.add t (A.neg (nsmulAb A (n + 1) (f 1)))) hsum
    rw [A.zero_add, A.add_assoc, abGrp_add_right_neg, abGrp_add_zero] at h2
    exact h2.symm

private theorem braid_zsmul_left (G : Braided2Grp) (m : Int) (x y : G.pi0.Carrier) :
    G.braid (zsmulAb G.pi0 m x) y = zsmulAb G.pi1 m (G.braid x y) := by
  have hhom : ∀ a b : Int,
      G.braid (zsmulAb G.pi0 (a + b) x) y =
        G.pi1.add (G.braid (zsmulAb G.pi0 a x) y) (G.braid (zsmulAb G.pi0 b x) y) := by
    intro a b; rw [zsmulAb_add, G.braid_add_left]
  have h1 := int_hom_unique G.pi1 (fun a => G.braid (zsmulAb G.pi0 a x) y) hhom m
  have hz1 : zsmulAb G.pi0 1 x = x := abGrp_add_zero G.pi0 x
  rw [hz1] at h1; exact h1

private theorem braid_zsmul_right (G : Braided2Grp) (x : G.pi0.Carrier) (n : Int) (y : G.pi0.Carrier) :
    G.braid x (zsmulAb G.pi0 n y) = zsmulAb G.pi1 n (G.braid x y) := by
  have hhom : ∀ a b : Int,
      G.braid x (zsmulAb G.pi0 (a + b) y) =
        G.pi1.add (G.braid x (zsmulAb G.pi0 a y)) (G.braid x (zsmulAb G.pi0 b y)) := by
    intro a b; rw [zsmulAb_add, G.braid_add_right]
  have h1 := int_hom_unique G.pi1 (fun a => G.braid x (zsmulAb G.pi0 a y)) hhom n
  have hz1 : zsmulAb G.pi0 1 y = y := abGrp_add_zero G.pi0 y
  rw [hz1] at h1; exact h1

private theorem univ_freeBraided2Grp (G : Braided2Grp) :
    ∃ inv : G.pi0.Carrier → Braided2GrpHom freeBraided2GrpObj G,
      (∀ x, (inv x).f0 (1 : Int) = x) ∧
      (∀ φ : Braided2GrpHom freeBraided2GrpObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ) := by
  refine ⟨fun x =>
    { f0 := fun (m : Int) => zsmulAb G.pi0 m x
      f1 := fun (k : Int) => zsmulAb G.pi1 k (G.braid x x)
      f0_add := fun a b => zsmulAb_add G.pi0 a b x
      f1_add := fun a b => zsmulAb_add G.pi1 a b (G.braid x x)
      map_braid := fun (a b : Int) => by
        change zsmulAb G.pi1 (a * b) (G.braid x x) = G.braid (zsmulAb G.pi0 a x) (zsmulAb G.pi0 b x)
        rw [braid_zsmul_left, braid_zsmul_right, zsmulAb_mul] }, ?_, ?_⟩
  · intro x; exact abGrp_add_zero G.pi0 x
  · intro φ
    constructor
    · intro a; exact (int_hom_unique G.pi0 φ.f0 φ.f0_add a).symm
    · intro (k : Int)
      dsimp only
      have h1 : φ.f1 (1 : Int) = G.braid (φ.f0 (1 : Int)) (φ.f0 (1 : Int)) := φ.map_braid (1 : Int) (1 : Int)
      rw [← h1]
      exact (int_hom_unique G.pi1 φ.f1 φ.f1_add k).symm

private theorem zsmulAb_order2 (A : AbGrp) (x : A.Carrier) (hx : A.add x x = A.zero) (k : Int) :
    zsmulAb A k x = if k % 2 = 0 then A.zero else x := by
  have hneg : A.neg x = x := by
    have h1 := congrArg (fun t => A.add (A.neg x) t) hx
    rw [← A.add_assoc, A.add_left_neg, A.zero_add, abGrp_add_zero] at h1
    exact h1.symm
  have hnat : ∀ n : Nat, nsmulAb A n x = if n % 2 = 0 then A.zero else x := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [nsmulAb]; rw [ih]
      rcases Decidable.em (n % 2 = 0) with h0 | h1
      · have h0' : ¬ ((n + 1) % 2 = 0) := by omega
        rw [if_pos h0, if_neg h0', abGrp_add_zero]
      · have h1' : (n + 1) % 2 = 0 := by omega
        rw [if_neg h1, if_pos h1', hx]
  cases k with
  | ofNat n =>
    dsimp [zsmulAb]; rw [hnat n]
    rcases Decidable.em (n % 2 = 0) with h0 | h1
    · have h0' : (n : Int) % 2 = 0 := by omega
      rw [if_pos h0, if_pos h0']
    · have h1' : ¬ ((n : Int) % 2 = 0) := by omega
      rw [if_neg h1, if_neg h1']
  | negSucc n =>
    dsimp [zsmulAb]; rw [hnat (n + 1)]
    rcases Decidable.em ((n + 1) % 2 = 0) with h0 | h1
    · have h0' : Int.negSucc n % 2 = 0 := by omega
      rw [if_pos h0, if_pos h0', abGrp_neg_zero]
    · have h1' : ¬ (Int.negSucc n % 2 = 0) := by omega
      rw [if_neg h1, if_neg h1', hneg]

private theorem univ_freePicard (G : Braided2Grp) (hsym : IsSymmetric2Grp G) :
    ∃ inv : G.pi0.Carrier → Braided2GrpHom freePicardObj G,
      (∀ x, (inv x).f0 (1 : Int) = x) ∧
      (∀ φ : Braided2GrpHom freePicardObj G, Braided2GrpHom.Eqv (inv (φ.f0 (1 : Int))) φ) := by
  refine ⟨fun x =>
    { f0 := fun m => zsmulAb G.pi0 m x
      f1 := fun (b : Bool) => if b then G.braid x x else G.pi1.zero
      f0_add := fun a b => zsmulAb_add G.pi0 a b x
      f1_add := fun a b => by
        cases a <;> cases b
        · exact (G.pi1.zero_add G.pi1.zero).symm
        · exact (G.pi1.zero_add (G.braid x x)).symm
        · exact (abGrp_add_zero G.pi1 (G.braid x x)).symm
        · exact (hsym x x).symm
      map_braid := fun (a b : Int) => by
        change (if decide ((a * b) % 2 ≠ 0) then G.braid x x else G.pi1.zero) =
          G.braid (zsmulAb G.pi0 a x) (zsmulAb G.pi0 b x)
        rw [braid_zsmul_left, braid_zsmul_right, ← zsmulAb_mul, zsmulAb_order2 G.pi1 _ (hsym x x)]
        rcases Decidable.em ((a * b) % 2 = 0) with h0 | h1
        · rw [if_pos h0, decide_eq_false (by omega)]; rfl
        · rw [if_neg h1, decide_eq_true h1]; rfl }, ?_, ?_⟩
  · intro x; exact abGrp_add_zero G.pi0 x
  · intro φ
    constructor
    · intro a; exact (int_hom_unique G.pi0 φ.f0 φ.f0_add a).symm
    · intro b
      cases b
      · have h0 := φ.f1_add false false
        change φ.f1 false = G.pi1.add (φ.f1 false) (φ.f1 false) at h0
        have h2 := congrArg (fun t => G.pi1.add (G.pi1.neg (φ.f1 false)) t) h0
        rw [G.pi1.add_left_neg, ← G.pi1.add_assoc, G.pi1.add_left_neg, G.pi1.zero_add] at h2
        exact h2
      · exact (φ.map_braid (1 : Int) (1 : Int)).symm

/-! ## Section 6: Graded Commutative Algebras, Obstruction, Collapse over `ℤ`, and `ℤ/5ℤ` Witness -/

private theorem ring_add_zero (k : CommRing) (x : k.Carrier) : k.add x k.zero = x := by
  rw [k.add_comm, k.zero_add]

private theorem ring_zero_mul (k : CommRing) (x : k.Carrier) : k.mul k.zero x = k.zero := by
  have h1 : k.add (k.mul k.zero x) (k.mul k.zero x) = k.mul k.zero x := by
    rw [k.mul_comm k.zero x, ← k.left_distrib, k.zero_add, k.mul_comm]
  have h2 := congrArg (k.add (k.neg (k.mul k.zero x))) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

private theorem ring_neg_mul (k : CommRing) (x y : k.Carrier) :
    k.mul (k.neg x) y = k.neg (k.mul x y) := by
  have h1 : k.add (k.mul (k.neg x) y) (k.mul x y) = k.zero := by
    rw [k.mul_comm (k.neg x) y, k.mul_comm x y, ← k.left_distrib, k.add_left_neg,
        k.mul_comm, ring_zero_mul]
  have h2 := congrArg (fun t => k.add t (k.neg (k.mul x y))) h1
  rw [k.add_assoc, k.add_comm (k.mul x y), k.add_left_neg, ring_add_zero, k.zero_add] at h2
  exact h2

private theorem ring_neg_neg (k : CommRing) (x : k.Carrier) : k.neg (k.neg x) = x := by
  have h := congrArg (fun t => k.add t x) (k.add_left_neg (k.neg x))
  rw [k.add_assoc, k.add_left_neg, ring_add_zero, k.zero_add] at h
  exact h

private theorem kmod_add_zero {k : CommRing} (M : KMod k) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem kmod_zero_smul {k : CommRing} (M : KMod k) (x : M.Carrier) :
    M.smul k.zero x = M.zero := by
  have h1 : M.add (M.smul k.zero x) (M.smul k.zero x) = M.smul k.zero x := by
    rw [← M.add_smul, k.zero_add]
  have h2 := congrArg (M.add (M.neg (M.smul k.zero x))) h1
  rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2

private theorem kmod_neg_one_smul {k : CommRing} (M : KMod k) (x : M.Carrier) :
    M.smul (k.neg k.one) x = M.neg x := by
  have h1 : M.add (M.smul (k.neg k.one) x) x = M.zero := by
    have h2 : M.add (M.smul (k.neg k.one) x) (M.smul k.one x) = M.zero := by
      rw [← M.add_smul, k.add_left_neg, kmod_zero_smul]
    rw [M.one_smul] at h2; exact h2
  have h2 := congrArg (fun t => M.add t (M.neg x)) h1
  rw [M.add_assoc, M.add_comm x (M.neg x), M.add_left_neg, kmod_add_zero, M.zero_add] at h2
  exact h2

private theorem npow_add (k : CommRing) (x : k.Carrier) (a b : Nat) :
    npow k x (a + b) = k.mul (npow k x a) (npow k x b) := by
  induction a with
  | zero => simp [npow, k.one_mul]
  | succ a ih =>
    have hrew : a + 1 + b = (a + b) + 1 := by omega
    rw [hrew]; dsimp [npow]; rw [ih, k.mul_assoc]

private theorem npow_unit_cancel (k : CommRing) (u : UnitElem k) (n : Nat) :
    k.mul (npow k u.val n) (npow k u.inv n) = k.one := by
  induction n with
  | zero => exact k.one_mul k.one
  | succ n ih =>
    dsimp [npow]
    rw [k.mul_assoc, ← k.mul_assoc (npow k u.val n) u.inv, k.mul_comm (npow k u.val n) u.inv,
        k.mul_assoc u.inv, ih, k.mul_comm u.inv k.one, k.one_mul, u.mul_inv]

private theorem zpow_add (k : CommRing) (u : UnitElem k) (m n : Int) :
    zpow k u (m + n) = k.mul (zpow k u m) (zpow k u n) := by
  have hsub : ∀ a b : Nat,
      zpow k u ((a : Int) - (b : Int)) = k.mul (npow k u.val a) (npow k u.inv b) := by
    intro a b
    rcases Decidable.em (b ≤ a) with hle | hgt
    · have hd : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [hd]; dsimp [zpow]
      have ha : a = (a - b) + b := by omega
      have h1 : k.mul (npow k u.val ((a - b) + b)) (npow k u.inv b) = npow k u.val (a - b) := by
        rw [npow_add, k.mul_assoc, npow_unit_cancel, k.mul_comm _ k.one, k.one_mul]
      rw [← ha] at h1
      exact h1.symm
    · have hd : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
      rw [hd]; dsimp [zpow]
      have hb : b = a + (b - a - 1 + 1) := by omega
      have h1 : k.mul (npow k u.val a) (npow k u.inv (a + (b - a - 1 + 1))) = npow k u.inv (b - a - 1 + 1) := by
        rw [npow_add, ← k.mul_assoc, npow_unit_cancel, k.one_mul]
      rw [← hb] at h1
      exact h1.symm
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b => exact npow_add k u.val a b
    | negSucc b =>
      have heq : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [heq]; exact hsub a (b + 1)
  | negSucc a =>
    cases n with
    | ofNat b =>
      have heq : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
        change Int.negSucc a + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [heq, hsub b (a + 1), k.mul_comm]; rfl
    | negSucc b =>
      have heq : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by omega
      rw [heq]; dsimp [zpow]
      have hnat : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hnat, npow_add]

private theorem zpow_unitOne (k : CommRing) (d : Int) : zpow k (unitOne k) d = k.one := by
  have hnat : ∀ n : Nat, npow k k.one n = k.one := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => dsimp [npow]; rw [ih, k.one_mul]
  cases d with
  | ofNat n => exact hnat n
  | negSucc n => exact hnat (n + 1)

private theorem zpow_unitNegOne (k : CommRing) (d : Int) :
    zpow k (unitNegOne k) d = if d % 2 = 0 then k.one else k.neg k.one := by
  have hnat : ∀ n : Nat, npow k (k.neg k.one) n = if n % 2 = 0 then k.one else k.neg k.one := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp [npow]; rw [ih]
      rcases Decidable.em (n % 2 = 0) with h0 | h1
      · have h0' : ¬ ((n + 1) % 2 = 0) := by omega
        rw [if_pos h0, if_neg h0', k.mul_comm, k.one_mul]
      · have h1' : (n + 1) % 2 = 0 := by omega
        rw [if_neg h1, if_pos h1', ring_neg_mul, k.one_mul, ring_neg_neg]
  cases d with
  | ofNat n =>
    dsimp [zpow, unitNegOne]; rw [hnat n]
    rcases Decidable.em (n % 2 = 0) with h0 | h1
    · rw [if_pos h0, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  | negSucc n =>
    dsimp [zpow, unitNegOne]; rw [hnat (n + 1)]
    rcases Decidable.em ((n + 1) % 2 = 0) with h0 | h1
    · rw [if_pos h0, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

private theorem graded_specialization (k : CommRing) (A : ZGradedAlg k) :
    (IsBraided2GrpComm (unitOne k) A ↔ IsOrdinaryGradedComm A) ∧
    (IsBraided2GrpComm (unitNegOne k) A ↔ IsSuperGradedComm A) := by
  constructor
  · constructor
    · intro h m n a b
      have h1 := h a b
      rw [zpow_unitOne, (A.deg (n + m)).one_smul] at h1
      exact h1
    · intro h m n a b
      rw [zpow_unitOne, (A.deg (n + m)).one_smul]
      exact h a b
  · constructor
    · intro h m n a b
      have h1 := h a b
      rw [zpow_unitNegOne] at h1
      rcases Decidable.em ((m * n) % 2 = 0) with h0 | h0
      · rw [if_pos h0, (A.deg (n + m)).one_smul] at h1
        rw [if_pos h0]; exact h1
      · rw [if_neg h0, kmod_neg_one_smul] at h1
        rw [if_neg h0]; exact h1
    · intro h m n a b
      have h1 := h a b
      rw [zpow_unitNegOne]
      rcases Decidable.em ((m * n) % 2 = 0) with h0 | h0
      · rw [if_pos h0] at h1
        rw [if_pos h0, (A.deg (n + m)).one_smul]; exact h1
      · rw [if_neg h0] at h1
        rw [if_neg h0, kmod_neg_one_smul]; exact h1

private theorem double_braiding_obstruction (k : CommRing) (q : UnitElem k) (A : ZGradedAlg k)
    (hcomm : IsBraided2GrpComm q A) (m n : Int) (a : (A.deg m).Carrier) (b : (A.deg n).Carrier) :
    (A.deg (m + n)).smul (k.add (zpow k q (2 * (m * n))) (k.neg k.one)) (A.mul a b) =
      (A.deg (m + n)).zero := by
  have h1 := hcomm a b
  have h2 := hcomm b a
  have hreidx_smul : ∀ {u v : Int} (h : u = v) (r : k.Carrier) (x : (A.deg u).Carrier),
      reidx (fun d => (A.deg d).Carrier) h ((A.deg u).smul r x) =
        (A.deg v).smul r (reidx (fun d => (A.deg d).Carrier) h x) := fun h _ _ => by
    cases h; rfl
  have h3 := congrArg (reidx (fun d => (A.deg d).Carrier) (Int.add_comm n m)) h1
  rw [reidx_trans, reidx_refl, hreidx_smul, h2, ← (A.deg (m + n)).mul_smul, ← zpow_add] at h3
  have hexp : m * n + n * m = 2 * (m * n) := by rw [Int.mul_comm n m]; omega
  rw [hexp] at h3
  rw [(A.deg (m + n)).add_smul, ← h3, kmod_neg_one_smul, (A.deg (m + n)).add_comm,
      (A.deg (m + n)).add_left_neg]

private theorem int_unit_pm1 (q : UnitElem intCommRing) :
    q.val = intCommRing.one ∨ q.val = intCommRing.neg intCommRing.one := by
  let v : Int := q.val
  let inv : Int := q.inv
  have h : v * inv = 1 := q.mul_inv
  have hnat : v.natAbs * inv.natAbs = 1 := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at this
    exact this
  have h1 : v.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hnat
  show v = 1 ∨ v = -1
  omega

private theorem collapse_over_int (q : UnitElem intCommRing) (A : ZGradedAlg intCommRing)
    (hcomm : IsBraided2GrpComm q A) :
    IsOrdinaryGradedComm A ∨ IsSuperGradedComm A := by
  have hunitExt : ∀ {u₁ u₂ : UnitElem intCommRing}, u₁.val = u₂.val → u₁.inv = u₂.inv → u₁ = u₂ := by
    intro ⟨v1, i1, _⟩ ⟨v2, i2, _⟩ he1 he2; subst he1; subst he2; rfl
  let v : Int := q.val
  let inv : Int := q.inv
  have hm : v * inv = 1 := q.mul_inv
  rcases int_unit_pm1 q with h1 | hm1
  · left
    have hv : v = 1 := h1
    have hinv : inv = 1 := by rw [hv, Int.one_mul] at hm; exact hm
    have hq : q = unitOne intCommRing := hunitExt hv hinv
    rw [hq] at hcomm
    intro m n a b; exact (graded_specialization intCommRing A).1.mp hcomm a b
  · right
    have hv : v = -1 := hm1
    have hinv : inv = -1 := by rw [hv] at hm; omega
    have hq : q = unitNegOne intCommRing := hunitExt hv hinv
    rw [hq] at hcomm
    intro m n a b; exact (graded_specialization intCommRing A).2.mp hcomm a b

private theorem zmod5_witness :
    IsBraided2GrpComm zmod5Unit2 lostGradedRingZMod5 ∧
    ¬ IsOrdinaryGradedComm lostGradedRingZMod5 ∧
    ¬ IsSuperGradedComm lostGradedRingZMod5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n a b
    have hreidx_of : ∀ {u v : Int} (h : u = v) (x : zmod5CommRing.Carrier),
        reidx (fun d => (optZMod5Mod (inDeg0123 d)).Carrier) h
          (optZMod5OfFin5 (b := inDeg0123 u) x) = optZMod5OfFin5 (b := inDeg0123 v) x :=
      fun h _ => by cases h; rfl
    have hof_smul : ∀ {c : Bool} (r x : zmod5CommRing.Carrier),
        (optZMod5Mod c).smul r (optZMod5OfFin5 (b := c) x) =
          optZMod5OfFin5 (b := c) (zmod5CommRing.mul r x) := fun {c} _ _ => by
      cases c <;> rfl
    dsimp [lostGradedRingZMod5]
    rw [hreidx_of, hof_smul]
    cases hnm : inDeg0123 (n + m)
    · rfl
    · have hto_false : ∀ {d : Int} (hd : inDeg0123 d = false) (x : (optZMod5Mod (inDeg0123 d)).Carrier),
          optZMod5ToFin5 x = zmod5CommRing.zero := by
        intro d hd x
        have : ∀ (c : Bool) (hc : c = false) (y : (optZMod5Mod c).Carrier),
            optZMod5ToFin5 y = zmod5CommRing.zero := fun c hc _ => by cases hc; rfl
        exact this (inDeg0123 d) hd x
      have hmz_l : ∀ x : zmod5CommRing.Carrier,
          zmod5CommRing.mul zmod5CommRing.zero x = zmod5CommRing.zero := fun x => by
        cases x; apply Fin.ext; dsimp [zmod5CommRing]; omega
      have hmz_r : ∀ x : zmod5CommRing.Carrier,
          zmod5CommRing.mul x zmod5CommRing.zero = zmod5CommRing.zero := fun x => by
        rw [zmod5CommRing.mul_comm, hmz_l]
      rcases Decidable.em (inDeg0123 m = true) with hm | hm
      · rcases Decidable.em (inDeg0123 n = true) with hn | hn
        · have hdeg_mem : ∀ d : Int, inDeg0123 d = true → d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
            intro d hd; unfold inDeg0123 at hd
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hd; omega
          have hmM := hdeg_mem m hm
          have hnM := hdeg_mem n hn
          rw [zmod5CommRing.mul_comm (optZMod5ToFin5 b) (optZMod5ToFin5 a),
              ← zmod5CommRing.mul_assoc (zpow zmod5CommRing zmod5Unit2 (m * n))]
          have hcoeff : zmod5MulCoeff m n =
              zmod5CommRing.mul (zpow zmod5CommRing zmod5Unit2 (m * n)) (zmod5MulCoeff n m) := by
            rcases hmM with rfl | rfl | rfl | rfl <;>
            rcases hnM with rfl | rfl | rfl | rfl <;>
            (apply Fin.ext; decide)
          rw [hcoeff]
        · have hnf : inDeg0123 n = false := by cases hb : inDeg0123 n <;> simp_all
          rw [hto_false hnf b, hmz_r, hmz_l, hmz_r, hmz_r, hmz_r]
      · have hmf : inDeg0123 m = false := by cases hb : inDeg0123 m <;> simp_all
        rw [hto_false hmf a, hmz_l, hmz_r, hmz_r, hmz_r, hmz_r]
  · intro hord
    have h1 := hord (m := 2) (n := 1) zmod5CommRing.one zmod5CommRing.one
    have hval := congrArg Fin.val h1
    exact absurd hval (by decide)
  · intro hsup
    have h1 := hsup (m := 2) (n := 1) zmod5CommRing.one zmod5CommRing.one
    have hval := congrArg Fin.val h1
    exact absurd hval (by decide)

end OMA.P_mo_403448

theorem OMA.solution : type_of% @OMA.S_mo_403448.main :=
  ⟨OMA.P_mo_403448.ndisc_valid,
   OMA.P_mo_403448.zdisc_valid,
   ⟨OMA.P_mo_403448.braidCat_isValidMonoidalGroupoid, OMA.P_mo_403448.braidCat_isBraided⟩,
   OMA.P_mo_403448.freeBraided2Grp_valid,
   OMA.P_mo_403448.finBijCat_valid,
   OMA.P_mo_403448.freePicard_valid,
   OMA.P_mo_403448.seven_functors_and_squares,
   OMA.P_mo_403448.univ_freeBraided2Grp,
   OMA.P_mo_403448.univ_freePicard,
   OMA.P_mo_403448.graded_specialization,
   OMA.P_mo_403448.double_braiding_obstruction,
   OMA.P_mo_403448.collapse_over_int,
   OMA.P_mo_403448.zmod5_witness⟩
