import OMAStatements.S_mo_470684
import Mathlib.Init

/-!
# First-Principles Proof for mo-470684:
# Mattuck's Theorem for abelian varieties for a non-locally compact field

Zero-`Classical.choice` proof of `OMA.S_mo_470684.main`.
-/

open OMA.S_mo_470684

namespace OMA.P_mo_470684

/-! ## Section 1: Abelian Group & Ultrametric Scale Helpers -/

private theorem ab_add_zero (G : AbGroup) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_neg_add (G : AbGroup) (a : G.Carrier) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_neg_neg (G : AbGroup) (a : G.Carrier) : G.neg (G.neg a) = a := by
  have h := congrArg (fun t => G.add (G.neg (G.neg a)) t) (ab_neg_add G a)
  rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h
  exact h.symm

private theorem ab_neg_add_distrib (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    rw [G.add_assoc a b, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a),
        G.add_assoc (G.neg a) b, G.add_neg, ab_add_zero, G.add_neg]
  have h2 := congrArg (fun t => G.add (G.neg (G.add a b)) t) h
  rw [← G.add_assoc, ab_neg_add, G.zero_add, ab_add_zero] at h2
  exact h2.symm

private theorem ab_eq_of_add_neg_zero (G : AbGroup) {a b : G.Carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h2 := congrArg (fun t => G.add t b) h
  rw [G.add_assoc, ab_neg_add, ab_add_zero, G.zero_add] at h2
  exact h2

private theorem ab_sub_swap (G : AbGroup) (a b : G.Carrier) :
    G.neg (G.add a (G.neg b)) = G.add b (G.neg a) := by
  rw [ab_neg_add_distrib, ab_neg_neg, G.add_comm]

private theorem ab_sub_add_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, ab_neg_add, ab_add_zero]

private theorem ab_sub_trans (G : AbGroup) (a b c : G.Carrier) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  rw [G.add_assoc a, ← G.add_assoc (G.neg b) b, ab_neg_add, G.zero_add]

private theorem ab_diff_decomp (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add b (G.neg d))
      (G.add (G.add a (G.neg b)) (G.neg (G.add c (G.neg d)))) =
    G.add a (G.neg c) := by
  rw [← G.add_assoc (G.add b (G.neg d)) (G.add a (G.neg b)),
      G.add_comm (G.add b (G.neg d)) (G.add a (G.neg b)),
      ab_sub_trans G a b d,
      ab_sub_swap G c d,
      ab_sub_trans G a d c]

private theorem ab_diff_recover (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a (G.neg c))
      (G.neg (G.add (G.add a (G.neg b)) (G.neg (G.add c (G.neg d))))) =
    G.add b (G.neg d) := by
  have h := ab_diff_decomp G a b c d
  have h2 := congrArg (fun t => G.add t
      (G.neg (G.add (G.add a (G.neg b)) (G.neg (G.add c (G.neg d)))))) h.symm
  rw [G.add_assoc (G.add b (G.neg d)), G.add_neg, ab_add_zero] at h2
  exact h2

private theorem ab_picard_id (G : AbGroup) (y fxnext fxn xnext xn : G.Carrier)
    (hdiff : G.add xnext (G.neg xn) = G.add y (G.neg fxn)) :
    G.neg (G.add (G.add fxnext (G.neg xnext)) (G.neg (G.add fxn (G.neg xn)))) =
    G.add y (G.neg fxnext) := by
  have h1 : G.add (G.add fxnext (G.neg xnext)) (G.neg (G.add fxn (G.neg xn))) =
      G.add (G.add fxnext (G.neg fxn)) (G.neg (G.add xnext (G.neg xn))) := by
    rw [ab_neg_add_distrib, ab_neg_neg, ab_neg_add_distrib, ab_neg_neg,
        G.add_assoc fxnext,
        ← G.add_assoc (G.neg xnext) (G.neg fxn),
        G.add_comm (G.neg xnext) (G.neg fxn),
        G.add_assoc (G.neg fxn),
        ← G.add_assoc fxnext]
  rw [h1, hdiff, ab_sub_swap,
      G.add_comm (G.add y (G.neg fxn)),
      ← G.add_comm (G.add y (G.neg fxn))]
  rw [ab_sub_swap G fxnext fxn]
  exact ab_sub_trans G y fxn fxnext

private theorem iterStep_le {Rad : Type} (S : UltraScale Rad) (n : Nat) (r : Rad) :
    S.le (iterStep S n r) r := by
  induction n with
  | zero => exact S.le_refl r
  | succ _ ih => exact S.le_trans (S.step_le _) ih

/-! ## Section 2: Ultrametric Contraction Inverse Function Theorem (Part 1) -/

private theorem perturb_isometry_forward {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (r : Rad) (x y : Ball M R)
    (hxy : M.inBall r (M.grp.add x.1 (M.grp.neg y.1))) :
    M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) := by
  have hu : M.inBall r
      (M.grp.add
        (M.grp.add (f x).1 (M.grp.neg x.1))
        (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1)))) :=
    M.inBall_mono _ (S.step_le r) (hf.2 r x y hxy)
  have hsum := M.inBall_add r _ _ hxy hu
  rw [ab_diff_decomp M.grp (f x).1 x.1 (f y).1 y.1] at hsum
  exact hsum

private theorem perturb_isometry_backward_aux {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (r : Rad) (x y : Ball M R)
    (hfx : M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1))) (k : Nat) :
    M.inBall (S.join r (iterStep S k R)) (M.grp.add x.1 (M.grp.neg y.1)) := by
  induction k with
  | zero =>
    have hxyR : M.inBall R (M.grp.add x.1 (M.grp.neg y.1)) :=
      M.inBall_add R x.1 (M.grp.neg y.1) x.2 (M.inBall_neg R y.1 y.2)
    exact M.inBall_mono _ (S.le_join_right r R) hxyR
  | succ m ih =>
    have hu1 := hf.2 (S.join r (iterStep S m R)) x y ih
    have hu2 : M.inBall (S.join r (iterStep S (m + 1) R))
        (M.grp.add
          (M.grp.add (f x).1 (M.grp.neg x.1))
          (M.grp.neg (M.grp.add (f y).1 (M.grp.neg y.1)))) :=
      M.inBall_mono _ (S.step_join_le r (iterStep S m R)) hu1
    have hfx2 : M.inBall (S.join r (iterStep S (m + 1) R))
        (M.grp.add (f x).1 (M.grp.neg (f y).1)) :=
      M.inBall_mono _ (S.le_join_left r (iterStep S (m + 1) R)) hfx
    have hrec := M.inBall_add _ _ _ hfx2 (M.inBall_neg _ _ hu2)
    rw [ab_diff_recover M.grp (f x).1 x.1 (f y).1 y.1] at hrec
    exact hrec

private theorem perturb_isometry {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (r : Rad) (x y : Ball M R) :
    M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) ↔
    M.inBall r (M.grp.add x.1 (M.grp.neg y.1)) := by
  constructor
  · intro hfx
    rcases S.shrinking R r with ⟨k, hk⟩
    have hjoin : S.le (S.join r (iterStep S k R)) r := S.join_le (S.le_refl r) hk
    exact M.inBall_mono _ hjoin (perturb_isometry_backward_aux M R f hf r x y hfx k)
  · exact perturb_isometry_forward M R f hf r x y

private theorem perturb_injective {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (x y : Ball M R) (h : f x = f y) : x = y := by
  apply Subtype.ext
  apply ab_eq_of_add_neg_zero M.grp
  apply M.separated
  intro r
  apply (perturb_isometry M R f hf r x y).mp
  rw [h, M.grp.add_neg]
  exact M.inBall_zero r

private def picardPair {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (y : Ball M R) :
    (n : Nat) → { x : Ball M R // M.inBall (iterStep S n R) (M.grp.add y.1 (M.grp.neg (f x).1)) }
  | 0 =>
    ⟨⟨M.grp.zero, M.inBall_zero R⟩, by
      change M.inBall R (M.grp.add y.1 (M.grp.neg (f ⟨M.grp.zero, M.inBall_zero R⟩).1))
      rw [hf.1, ab_neg_zero, ab_add_zero]
      exact y.2⟩
  | n + 1 =>
    let prev := picardPair M R f hf y n
    let xn := prev.1
    let hn := prev.2
    let stepVec := M.grp.add y.1 (M.grp.neg (f xn).1)
    let xnext : Ball M R :=
      ⟨M.grp.add xn.1 stepVec,
       M.inBall_add R xn.1 stepVec xn.2 (M.inBall_mono _ (iterStep_le S n R) hn)⟩
    ⟨xnext, by
      have hdiff : M.grp.add xnext.1 (M.grp.neg xn.1) = stepVec := by
        change M.grp.add (M.grp.add xn.1 stepVec) (M.grp.neg xn.1) = stepVec
        rw [M.grp.add_comm xn.1 stepVec, M.grp.add_assoc, M.grp.add_neg, ab_add_zero]
      have hstep : M.inBall (iterStep S n R) (M.grp.add xnext.1 (M.grp.neg xn.1)) := by
        rw [hdiff]
        exact hn
      have hp := M.inBall_neg _ _ (hf.2 (iterStep S n R) xnext xn hstep)
      have heq := ab_picard_id M.grp y.1 (f xnext).1 (f xn).1 xnext.1 xn.1 hdiff
      rw [heq] at hp
      exact hp⟩

private theorem perturb_surjective {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (y : Ball M R) :
    ∃ x : Ball M R, f x = y := by
  let seq : Nat → M.grp.Carrier := fun n => (picardPair M R f hf y n).1.1
  have hseq : ∀ n : Nat,
      M.inBall (iterStep S n R) (M.grp.add (seq (n + 1)) (M.grp.neg (seq n))) := by
    intro n
    have hdiff : M.grp.add (seq (n + 1)) (M.grp.neg (seq n)) =
        M.grp.add y.1 (M.grp.neg (f (picardPair M R f hf y n).1).1) := by
      change M.grp.add (M.grp.add (seq n) (M.grp.add y.1 (M.grp.neg (f (picardPair M R f hf y n).1).1)))
          (M.grp.neg (seq n)) = _
      rw [M.grp.add_comm (seq n), M.grp.add_assoc, M.grp.add_neg, ab_add_zero]
    rw [hdiff]
    exact (picardPair M R f hf y n).2
  rcases M.complete R seq hseq with ⟨lim, hlim⟩
  have hlimR : M.inBall R lim := by
    have h0 := hlim 0
    change M.inBall R (M.grp.add lim (M.grp.neg M.grp.zero)) at h0
    rw [ab_neg_zero, ab_add_zero] at h0
    exact h0
  let x : Ball M R := ⟨lim, hlimR⟩
  refine ⟨x, Subtype.ext (ab_eq_of_add_neg_zero M.grp (M.separated _ (fun ε => ?_)))⟩
  rcases S.shrinking R ε with ⟨k, hk⟩
  have h1 : M.inBall ε (M.grp.add x.1 (M.grp.neg (picardPair M R f hf y k).1.1)) :=
    M.inBall_mono _ hk (hlim k)
  have h2 : M.inBall ε (M.grp.add (f x).1 (M.grp.neg (f (picardPair M R f hf y k).1).1)) :=
    (perturb_isometry M R f hf ε x (picardPair M R f hf y k).1).mpr h1
  have h3 : M.inBall ε (M.grp.add (f (picardPair M R f hf y k).1).1 (M.grp.neg y.1)) := by
    rw [← ab_sub_swap]
    exact M.inBall_neg ε _ (M.inBall_mono _ hk (picardPair M R f hf y k).2)
  have h4 := M.inBall_add ε _ _ h2 h3
  rw [ab_sub_trans] at h4
  exact h4

private theorem perturb_homeo {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) (W : Ball M R → Prop) :
    BallOpen M R W ↔ BallOpen M R (fun x => W (f x)) := by
  constructor
  · intro hW x hx
    rcases hW (f x) hx with ⟨ε, hε⟩
    refine ⟨ε, fun y hy => hε (f y) ((perturb_isometry M R f hf ε y x).mpr hy)⟩
  · intro hWf y hy
    rcases perturb_surjective M R f hf y with ⟨x, rfl⟩
    rcases hWf x hy with ⟨ε, hε⟩
    refine ⟨ε, fun z hz => ?_⟩
    rcases perturb_surjective M R f hf z with ⟨u, rfl⟩
    exact hε u ((perturb_isometry M R f hf ε u x).mp hz)

private theorem part_ultrametric_ift (Rad : Type) (S : UltraScale Rad)
    (M : CompleteUltraGroup S) (R : Rad) (f : Ball M R → Ball M R)
    (hf : IsPerturbationOfId M R f) :
    (∀ (r : Rad) (x y : Ball M R),
      M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) ↔
      M.inBall r (M.grp.add x.1 (M.grp.neg y.1))) ∧
    (∀ x y : Ball M R, f x = f y → x = y) ∧
    (∀ y : Ball M R, ∃ x : Ball M R, f x = y) ∧
    (∀ W : Ball M R → Prop, BallOpen M R W ↔ BallOpen M R (fun x => W (f x))) :=
  ⟨perturb_isometry M R f hf,
   perturb_injective M R f hf,
   perturb_surjective M R f hf,
   perturb_homeo M R f hf⟩

/-! ## Section 3: Topological Abelian Groups & Subspace Inheritance (Part 2) -/

private theorem open_subgroup_iff (G : TopAbGroup) (H : G.grp.Carrier → Prop)
    (hH : IsSubgroup G.grp H) :
    G.IsOpen H ↔ ∃ V, G.IsOpen V ∧ V G.grp.zero ∧ ∀ x, V x → H x := by
  constructor
  · intro hopen
    exact ⟨H, hopen, hH.1, fun _ hx => hx⟩
  · rintro ⟨V, hVopen, hV0, hVH⟩
    let F : (G.grp.Carrier → Prop) → Prop :=
      fun U => ∃ g, H g ∧ U = fun x => V (G.grp.add (G.grp.neg g) x)
    have hFopen : ∀ U, F U → G.IsOpen U := by
      rintro U ⟨g, _, rfl⟩
      exact G.isOpen_translate (G.grp.neg g) V hVopen
    have heq : H = fun x => ∃ U, F U ∧ U x := by
      funext x
      apply propext
      constructor
      · intro hx
        refine ⟨fun t => V (G.grp.add (G.grp.neg x) t), ⟨x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [ab_neg_add]
        exact hV0
      · rintro ⟨U, ⟨g, hg, rfl⟩, hUx⟩
        have hv : H (G.grp.add (G.grp.neg g) x) := hVH _ hUx
        have hsum := hH.2.1 g (G.grp.add (G.grp.neg g) x) hg hv
        rw [← G.grp.add_assoc, G.grp.add_neg, G.grp.zero_add] at hsum
        exact hsum
    rw [heq]
    exact G.isOpen_sUnion F hFopen

private theorem open_subgroup_closed (G : TopAbGroup) (H : G.grp.Carrier → Prop)
    (hH : IsSubgroup G.grp H) (hopen : G.IsOpen H) : IsClosed G H := by
  let F : (G.grp.Carrier → Prop) → Prop :=
    fun U => ∃ g, ¬ H g ∧ U = fun x => H (G.grp.add (G.grp.neg g) x)
  have hFopen : ∀ U, F U → G.IsOpen U := by
    rintro U ⟨g, _, rfl⟩
    exact G.isOpen_translate (G.grp.neg g) H hopen
  have heq : (fun x => ¬ H x) = fun x => ∃ U, F U ∧ U x := by
    funext x
    apply propext
    constructor
    · intro hnx
      refine ⟨fun t => H (G.grp.add (G.grp.neg x) t), ⟨x, hnx, rfl⟩, ?_⟩
      dsimp only
      rw [ab_neg_add]
      exact hH.1
    · rintro ⟨U, ⟨g, hng, rfl⟩, hUx⟩ hx
      have hneg := hH.2.2 _ hUx
      have hsum := hH.2.1 x (G.grp.neg (G.grp.add (G.grp.neg g) x)) hx hneg
      rw [ab_neg_add_distrib, ab_neg_neg, G.grp.add_comm g (G.grp.neg x),
          ← G.grp.add_assoc, G.grp.add_neg, G.grp.zero_add] at hsum
      exact hng hsum
  change G.IsOpen (fun x => ¬ H x)
  rw [heq]
  exact G.isOpen_sUnion F hFopen

private theorem hom_map_zero {A B : AbGroup} (ι : A.Carrier → B.Carrier)
    (hadd : ∀ x y, ι (A.add x y) = B.add (ι x) (ι y)) : ι A.zero = B.zero := by
  have h1 : B.add (ι A.zero) (ι A.zero) = ι A.zero := by
    rw [← hadd, A.zero_add]
  have h2 := congrArg (fun t => B.add t (B.neg (ι A.zero))) h1
  rw [B.add_assoc, B.add_neg, ab_add_zero] at h2
  exact h2

private theorem hom_map_neg {A B : AbGroup} (ι : A.Carrier → B.Carrier)
    (hadd : ∀ x y, ι (A.add x y) = B.add (ι x) (ι y)) (a : A.Carrier) :
    ι (A.neg a) = B.neg (ι a) := by
  have h1 : B.add (ι a) (ι (A.neg a)) = B.zero := by
    rw [← hadd, A.add_neg, hom_map_zero ι hadd]
  have h2 := congrArg (fun t => B.add (B.neg (ι a)) t) h1
  rw [← B.add_assoc, ab_neg_add, B.zero_add, ab_add_zero] at h2
  exact h2

private theorem preimage_open_subgroup (A J : TopAbGroup) (ι : A.grp.Carrier → J.grp.Carrier)
    (J0 : J.grp.Carrier → Prop) (hι : IsContinuousHom A J ι)
    (hJ0 : IsSubgroup J.grp J0) (hJ0open : J.IsOpen J0) :
    IsSubgroup A.grp (fun a => J0 (ι a)) ∧
    A.IsOpen (fun a => J0 (ι a)) ∧
    IsClosed A (fun a => J0 (ι a)) := by
  have hsub : IsSubgroup A.grp (fun a => J0 (ι a)) :=
    ⟨by dsimp only; rw [hom_map_zero ι hι.1]; exact hJ0.1,
     fun x y hx hy => by dsimp only; rw [hι.1 x y]; exact hJ0.2.1 _ _ hx hy,
     fun x hx => by dsimp only; rw [hom_map_neg ι hι.1 x]; exact hJ0.2.2 _ hx⟩
  have hopen : A.IsOpen (fun a => J0 (ι a)) := hι.2 J0 hJ0open
  exact ⟨hsub, hopen, open_subgroup_closed A _ hsub hopen⟩

/-! ## Section 4: Mattuck's Open Subgroup Theorem without Local Compactness (Part 3) -/

private theorem ball_subball_open {Rad : Type} {S : UltraScale Rad}
    (M : CompleteUltraGroup S) (R r : Rad) :
    BallOpen M R (fun x : Ball M R => M.inBall r x.1) := by
  intro x hx
  refine ⟨r, fun y hy => ?_⟩
  have hsum := M.inBall_add r _ _ hy hx
  rw [ab_sub_add_cancel] at hsum
  exact hsum

private theorem part_mattuck_open (G : TopAbGroup) (Rad : Type) (S : UltraScale Rad)
    (M : CompleteUltraGroup S) (R r : Rad) (hrR : S.le r R)
    (chart : LocalUltraChart G S M R) :
    let A0 : G.grp.Carrier → Prop := fun g => ∃ hg : chart.U g, M.inBall r (chart.toBall g hg).1
    IsSubgroup G.grp A0 →
    (G.IsOpen A0 ∧ IsClosed G A0) ∧
    (∀ (ψ : Ball M r → G.grp.Carrier)
      (hψ_mem : ∀ x, A0 (ψ x))
      (_hψ_hom : ∀ x y : Ball M r,
        ψ ⟨M.grp.add x.1 y.1, M.inBall_add r x.1 y.1 x.2 y.2⟩ =
        G.grp.add (ψ x) (ψ y)),
      IsPerturbationOfId M r
        (fun x => ⟨(chart.toBall (ψ x) (hψ_mem x).1).1, (hψ_mem x).2⟩) →
      (∀ x y : Ball M r, ψ x = ψ y → x = y) ∧
      (∀ g : G.grp.Carrier, A0 g → ∃ x : Ball M r, ψ x = g) ∧
      (∀ V : G.grp.Carrier → Prop, G.IsOpen V → BallOpen M r (fun x => V (ψ x))) ∧
      (∀ W : Ball M r → Prop, BallOpen M r W →
        G.IsOpen (fun g => ∃ x : Ball M r, ψ x = g ∧ W x))) := by
  intro A0 hA0sub
  have hA0open : G.IsOpen A0 := chart.cont_toBall _ (ball_subball_open M R r)
  have hA0closed : IsClosed G A0 := open_subgroup_closed G A0 hA0sub hA0open
  refine ⟨⟨hA0open, hA0closed⟩, ?_⟩
  intro ψ hψ_mem _hψ_hom hpert
  let f : Ball M r → Ball M r :=
    fun x => ⟨(chart.toBall (ψ x) (hψ_mem x).1).1, (hψ_mem x).2⟩
  have hlift : ∀ x : Ball M r,
      chart.ofBall ⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩ = ψ x := by
    intro x
    have hball : (⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩ : Ball M R) =
        chart.toBall (ψ x) (hψ_mem x).1 := Subtype.ext rfl
    rw [hball]
    exact chart.left_inv (ψ x) (hψ_mem x).1
  have hinj_f := perturb_injective M r f hpert
  have hsurj_f := perturb_surjective M r f hpert
  have hhomeo_f := perturb_homeo M r f hpert
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hinj_f
    apply Subtype.ext
    have hgen : ∀ (g1 g2 : G.grp.Carrier) (h1 : chart.U g1) (h2 : chart.U g2),
        g1 = g2 → chart.toBall g1 h1 = chart.toBall g2 h2 := by
      rintro g _ h1 h2 rfl
      rfl
    exact congrArg (fun z : Ball M R => z.1) (hgen (ψ x) (ψ y) (hψ_mem x).1 (hψ_mem y).1 hxy)
  · intro g hg
    let y : Ball M r := ⟨(chart.toBall g hg.1).1, hg.2⟩
    rcases hsurj_f y with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [← hlift x]
    have hball : (⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩ : Ball M R) =
        chart.toBall g hg.1 := by
      apply Subtype.ext
      exact congrArg (fun z : Ball M r => z.1) hx
    rw [hball]
    exact chart.left_inv g hg.1
  · intro V hV
    have hVR : BallOpen M R (fun z => V (chart.ofBall z)) := chart.cont_ofBall V hV
    have hVr : BallOpen M r (fun y => V (chart.ofBall ⟨y.1, M.inBall_mono _ hrR y.2⟩)) := by
      intro y hy
      rcases hVR ⟨y.1, M.inBall_mono _ hrR y.2⟩ hy with ⟨ε, hε⟩
      exact ⟨ε, fun z hz => hε ⟨z.1, M.inBall_mono _ hrR z.2⟩ hz⟩
    have hWf := (hhomeo_f (fun y => V (chart.ofBall ⟨y.1, M.inBall_mono _ hrR y.2⟩))).mp hVr
    have heq : (fun x => V (ψ x)) =
        (fun x => V (chart.ofBall ⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩)) := by
      funext x
      rw [hlift x]
    rw [heq]
    exact hWf
  · intro W hW
    let W' : Ball M r → Prop := fun y => ∃ x : Ball M r, f x = y ∧ W x
    have hW'_open : BallOpen M r W' := by
      apply (hhomeo_f W').mpr
      have heq : (fun x => W' (f x)) = W := by
        funext x
        apply propext
        constructor
        · rintro ⟨x', hx', hWx'⟩
          rw [← hinj_f x' x hx']
          exact hWx'
        · intro hWx
          exact ⟨x, rfl, hWx⟩
      rw [heq]
      exact hW
    let WR : Ball M R → Prop := fun z => ∃ hz : M.inBall r z.1, W' ⟨z.1, hz⟩
    have hWR_open : BallOpen M R WR := by
      rintro z ⟨hz, hW'z⟩
      rcases hW'_open ⟨z.1, hz⟩ hW'z with ⟨ε, hε⟩
      rcases S.shrinking r ε with ⟨k1, hk1⟩
      let δ : Rad := iterStep S k1 r
      have hδr : S.le δ r := iterStep_le S k1 r
      have hδε : S.le δ ε := hk1
      refine ⟨δ, fun w hw => ?_⟩
      have hwr : M.inBall r w.1 := by
        have h1 := M.inBall_add r _ _ (M.inBall_mono _ hδr hw) hz
        rw [ab_sub_add_cancel] at h1
        exact h1
      exact ⟨hwr, hε ⟨w.1, hwr⟩ (M.inBall_mono _ hδε hw)⟩
    have hGopen : G.IsOpen (fun g => ∃ hg : chart.U g, WR (chart.toBall g hg)) :=
      chart.cont_toBall WR hWR_open
    have heq : (fun g => ∃ x : Ball M r, ψ x = g ∧ W x) =
        (fun g => ∃ hg : chart.U g, WR (chart.toBall g hg)) := by
      funext g
      apply propext
      constructor
      · rintro ⟨x, rfl, hWx⟩
        refine ⟨(hψ_mem x).1, (hψ_mem x).2, ⟨x, rfl, hWx⟩⟩
      · rintro ⟨hg, hzr, ⟨x, hfx, hWx⟩⟩
        refine ⟨x, ?_, hWx⟩
        rw [← hlift x]
        have hball : (⟨(f x).1, M.inBall_mono _ hrR (f x).2⟩ : Ball M R) =
            chart.toBall g hg := by
          apply Subtype.ext
          exact congrArg (fun z : Ball M r => z.1) hfx
        rw [hball]
        exact chart.left_inv g hg
    rw [heq]
    exact hGopen

/-! ## Section 5: Concrete Non-Locally-Compact Complete Ultrametric Witness (Part 4) -/

private def listMax : List Int → Int
  | [] => 0
  | a :: as => if a ≤ listMax as then listMax as else a

private theorem le_listMax (L : List Int) (k : Int) (hk : k ∈ L) : k ≤ listMax L := by
  induction L with
  | nil => cases hk
  | cons a as ih =>
    simp only [listMax]
    cases hk with
    | head =>
      by_cases h : k ≤ listMax as
      · rw [if_pos h]; exact h
      · rw [if_neg h]; exact Int.le_refl k
    | tail _ hmem =>
      have h1 := ih hmem
      by_cases h : a ≤ listMax as
      · rw [if_pos h]; exact h1
      · rw [if_neg h]
        omega

private theorem ps_non_compact (r : Nat) :
    (∀ k : Int, BallOpen psUltraGroup r (fun x => x.1 r = k)) ∧
    (∀ k : Int, ∃ x : Ball psUltraGroup r, x.1 r = k) ∧
    (∀ k1 k2 : Int, k1 ≠ k2 → ∀ x : Ball psUltraGroup r, ¬ (x.1 r = k1 ∧ x.1 r = k2)) ∧
    (¬ ∃ L : List Int, ∀ x : Ball psUltraGroup r, ∃ k, k ∈ L ∧ x.1 r = k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k x hx
    refine ⟨r + 1, fun y hy => ?_⟩
    have h0 : y.1 r + -(x.1 r) = 0 := hy r (Nat.lt_succ_self r)
    have h1 : (y.1 r + -(x.1 r)) + x.1 r = 0 + x.1 r := congrArg (fun t => t + x.1 r) h0
    rw [Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.zero_add] at h1
    exact h1.trans hx
  · intro k
    refine ⟨⟨fun i => if i = r then k else 0, fun j hj => ?_⟩, ?_⟩
    · dsimp only
      rw [if_neg (Nat.ne_of_lt hj)]
    · dsimp only
      rw [if_pos rfl]
  · intro k1 k2 hne x ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  · rintro ⟨L, hL⟩
    let M : Int := listMax L + 1
    let xM : Ball psUltraGroup r :=
      ⟨fun i => if i = r then M else 0, fun j hj => by
        dsimp only
        rw [if_neg (Nat.ne_of_lt hj)]⟩
    rcases hL xM with ⟨k, hkmem, hkx⟩
    have hxM : xM.1 r = M := by
      change (if r = r then M else 0) = M
      rw [if_pos rfl]
    rw [hxM] at hkx
    have hle : k ≤ listMax L := le_listMax L k hkmem
    rw [← hkx] at hle
    have hlt : listMax L < M := by omega
    exact Int.not_le_of_gt hlt hle

private theorem intSum_zero (m : Nat) : intSum (fun _ => (0 : Int)) m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change intSum (fun _ => (0 : Int)) k + 0 = 0
    rw [ih]
    rfl

private theorem intSum_congr (f g : Nat → Int) (m : Nat)
    (h : ∀ i, i ≤ m → f i = g i) : intSum f m = intSum g m := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    change intSum f k + f (k + 1) = intSum g k + g (k + 1)
    rw [ih (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k))), h (k + 1) (Nat.le_refl _)]

private theorem psQuadPerturb_is_perturb :
    IsPerturbationOfId psUltraGroup 1 psQuadPerturb := by
  constructor
  · funext n
    change (0 : Int) + intSum (fun _ => (0 : Int) * 0) n = 0
    have h0 : (fun _ : Nat => (0 : Int) * 0) = (fun _ : Nat => (0 : Int)) := rfl
    rw [h0, intSum_zero]
    rfl
  · intro r x y hxy k hk
    change k < r + 1 at hk
    have hxy_eq : ∀ j, j < r → x.1 j = y.1 j := by
      intro j hj
      have h0 : x.1 j + -(y.1 j) = 0 := hxy j hj
      have h1 : (x.1 j + -(y.1 j)) + y.1 j = 0 + y.1 j := congrArg (fun t => t + y.1 j) h0
      rw [Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.zero_add] at h1
      exact h1
    have hsimp : ∀ (a : Ball psUltraGroup 1) (n : Nat),
        (psAbGroup.add (psQuadPerturb a).1 (psAbGroup.neg a.1)) n = psMul a.1 a.1 n := by
      intro a n
      change (a.1 n + psMul a.1 a.1 n) + -(a.1 n) = psMul a.1 a.1 n
      rw [Int.add_comm (a.1 n), Int.add_assoc, Int.add_right_neg, Int.add_zero]
    change (psAbGroup.add (psQuadPerturb x).1 (psAbGroup.neg x.1)) k +
        -((psAbGroup.add (psQuadPerturb y).1 (psAbGroup.neg y.1)) k) = 0
    rw [hsimp x k, hsimp y k]
    have hmul : psMul x.1 x.1 k = psMul y.1 y.1 k := by
      apply intSum_congr
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [x.2 0 Nat.zero_lt_one, y.2 0 Nat.zero_lt_one, Int.zero_mul, Int.zero_mul]
      · by_cases hik : i = k
        · subst hik
          rw [Nat.sub_self, x.2 0 Nat.zero_lt_one, y.2 0 Nat.zero_lt_one, Int.mul_zero, Int.mul_zero]
        · have hir : i < r := by omega
          have hkir : k - i < r := by omega
          rw [hxy_eq i hir, hxy_eq (k - i) hkir]
    rw [hmul, Int.add_right_neg]

private theorem psQuadPerturb_nonlinear :
    ∃ x y : Ball psUltraGroup 1,
      (psQuadPerturb ⟨psAbGroup.add x.1 y.1, psUltraGroup.inBall_add 1 x.1 y.1 x.2 y.2⟩).1 ≠
      psAbGroup.add (psQuadPerturb x).1 (psQuadPerturb y).1 := by
  let t : Ball psUltraGroup 1 :=
    ⟨fun i => if i = 1 then 1 else 0, fun j hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst hj0
      rfl⟩
  refine ⟨t, t, fun heq => ?_⟩
  have h2 := congrFun heq 2
  have hne : ((psQuadPerturb ⟨psAbGroup.add t.1 t.1, psUltraGroup.inBall_add 1 t.1 t.1 t.2 t.2⟩).1 2) ≠
      (psAbGroup.add (psQuadPerturb t).1 (psQuadPerturb t).1 2) := by
    decide
  exact hne h2

end OMA.P_mo_470684

theorem OMA.solution : type_of% @OMA.S_mo_470684.main :=
  ⟨OMA.P_mo_470684.part_ultrametric_ift,
   ⟨OMA.P_mo_470684.open_subgroup_iff,
    OMA.P_mo_470684.open_subgroup_closed,
    OMA.P_mo_470684.preimage_open_subgroup⟩,
   OMA.P_mo_470684.part_mattuck_open,
   ⟨OMA.P_mo_470684.ps_non_compact,
    OMA.P_mo_470684.psQuadPerturb_is_perturb,
    OMA.P_mo_470684.psQuadPerturb_nonlinear⟩⟩
