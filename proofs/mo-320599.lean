import OMAStatements.S_mo_320599

open OMA.S_mo_320599

/-! ### Section 1: Basic `PresGroup` algebra and universal lifting -/

private theorem invWord_cons {G : Type} (p : G × Bool) (w : Word G) :
    invWord (p :: w) = invWord w ++ [(p.1, !p.2)] := by
  simp [invWord]

private theorem invWord_append {G : Type} (u v : Word G) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord, List.map_append, List.reverse_append]

private theorem wordRel_inv_mul {G : Type} {R : Word G → Word G → Prop} (w : Word G) :
    WordRel R (invWord w ++ w) [] := by
  induction w with
  | nil => exact WordRel.refl []
  | cons p ws ih =>
    rw [invWord_cons]
    have h1 : invWord ws ++ [(p.1, !p.2)] ++ (p :: ws) =
        invWord ws ++ ([(p.1, !p.2), p] ++ ws) := by
      simp [List.append_assoc]
    rw [h1]
    have hcancel : WordRel R [(p.1, !p.2), p] [] := by
      cases p with
      | mk g b =>
        cases b
        · exact WordRel.cancelPos g
        · exact WordRel.cancelNeg g
    have h2 : WordRel R ([(p.1, !p.2), p] ++ ws) ([] ++ ws) :=
      WordRel.congr hcancel (WordRel.refl ws)
    exact WordRel.trans (WordRel.congr (WordRel.refl (invWord ws)) h2) ih

private theorem wordRel_mul_inv {G : Type} {R : Word G → Word G → Prop} (w : Word G) :
    WordRel R (w ++ invWord w) [] := by
  induction w with
  | nil => exact WordRel.refl []
  | cons p ws ih =>
    rw [invWord_cons]
    have h1 : (p :: ws) ++ (invWord ws ++ [(p.1, !p.2)]) =
        [p] ++ (ws ++ invWord ws) ++ [(p.1, !p.2)] := by
      simp [List.append_assoc]
    rw [h1]
    have h2 : WordRel R ([p] ++ (ws ++ invWord ws) ++ [(p.1, !p.2)])
        ([p] ++ [] ++ [(p.1, !p.2)]) :=
      WordRel.congr (WordRel.congr (WordRel.refl [p]) ih) (WordRel.refl [(p.1, !p.2)])
    have h3 : [p] ++ [] ++ [(p.1, !p.2)] = [p, (p.1, !p.2)] := by simp
    rw [h3] at h2
    have hcancel : WordRel R [p, (p.1, !p.2)] [] := by
      cases p with
      | mk g b =>
        cases b
        · exact WordRel.cancelNeg g
        · exact WordRel.cancelPos g
    exact WordRel.trans h2 hcancel

private theorem pg_mul_assoc {G : Type} {R : Word G → Word G → Prop}
    (x y z : PresGroup G R) :
    PresGroup.mul (PresGroup.mul x y) z = PresGroup.mul x (PresGroup.mul y z) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      induction z using Quot.ind with
      | _ w =>
        change Quot.mk (WordRel R) ((u ++ v) ++ w) = Quot.mk (WordRel R) (u ++ (v ++ w))
        rw [List.append_assoc]

private theorem pg_one_mul {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : PresGroup.mul PresGroup.one x = x := by
  induction x using Quot.ind with
  | _ u =>
    change Quot.mk (WordRel R) ([] ++ u) = Quot.mk (WordRel R) u
    rfl

private theorem pg_mul_one {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : PresGroup.mul x PresGroup.one = x := by
  induction x using Quot.ind with
  | _ u =>
    change Quot.mk (WordRel R) (u ++ []) = Quot.mk (WordRel R) u
    rw [List.append_nil]

private theorem pg_inv_mul {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : PresGroup.mul (PresGroup.inv x) x = PresGroup.one := by
  induction x using Quot.ind with
  | _ u => exact Quot.sound (wordRel_inv_mul u)

private theorem pg_mul_inv {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : PresGroup.mul x (PresGroup.inv x) = PresGroup.one := by
  induction x using Quot.ind with
  | _ u => exact Quot.sound (wordRel_mul_inv u)

private theorem pg_inv_mul_rev {G : Type} {R : Word G → Word G → Prop}
    (x y : PresGroup G R) :
    PresGroup.inv (PresGroup.mul x y) = PresGroup.mul (PresGroup.inv y) (PresGroup.inv x) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      change Quot.mk (WordRel R) (invWord (u ++ v)) = Quot.mk (WordRel R) (invWord v ++ invWord u)
      rw [invWord_append]

private theorem pg_hom_inv {G₁ G₂ : Type} {R₁ : Word G₁ → Word G₁ → Prop}
    {R₂ : Word G₂ → Word G₂ → Prop} (f : PresHom (R₁ := R₁) (R₂ := R₂))
    (x : PresGroup G₁ R₁) :
    f.toFun (PresGroup.inv x) = PresGroup.inv (f.toFun x) := by
  have h1 : PresGroup.mul (f.toFun x) (f.toFun (PresGroup.inv x)) = PresGroup.one := by
    rw [← f.map_mul, pg_mul_inv, f.map_one]
  calc
    f.toFun (PresGroup.inv x)
        = PresGroup.mul PresGroup.one (f.toFun (PresGroup.inv x)) := (pg_one_mul _).symm
    _ = PresGroup.mul (PresGroup.mul (PresGroup.inv (f.toFun x)) (f.toFun x))
          (f.toFun (PresGroup.inv x)) := by rw [pg_inv_mul]
    _ = PresGroup.mul (PresGroup.inv (f.toFun x))
          (PresGroup.mul (f.toFun x) (f.toFun (PresGroup.inv x))) := pg_mul_assoc _ _ _
    _ = PresGroup.mul (PresGroup.inv (f.toFun x)) PresGroup.one := by rw [h1]
    _ = PresGroup.inv (f.toFun x) := pg_mul_one _

private def evalWord {G M : Type} (e : M) (op : M → M → M)
    (genPos genNeg : G → M) : Word G → M
  | [] => e
  | (g, true) :: ws => op (genPos g) (evalWord e op genPos genNeg ws)
  | (g, false) :: ws => op (genNeg g) (evalWord e op genPos genNeg ws)

private theorem evalWord_append {G M : Type} (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (genPos genNeg : G → M) (u v : Word G) :
    evalWord e op genPos genNeg (u ++ v) =
      op (evalWord e op genPos genNeg u) (evalWord e op genPos genNeg v) := by
  induction u with
  | nil => simp [evalWord, h_one_l]
  | cons p us ih =>
    cases p with
    | mk g b =>
      cases b <;> simp [evalWord, ih, h_assoc]

private theorem evalWord_inv_mul {G M : Type} (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (w : Word G) :
    op (evalWord e op genPos genNeg (invWord w)) (evalWord e op genPos genNeg w) = e := by
  induction w with
  | nil => exact h_one_l e
  | cons p ws ih =>
    rw [invWord_cons, evalWord_append e op h_assoc h_one_l]
    cases p with
    | mk g b =>
      cases b
      · simp only [Bool.not_false, evalWord, h_one_r]
        rw [h_assoc, ← h_assoc (genPos g), h_pos g, h_one_l, ih]
      · simp only [Bool.not_true, evalWord, h_one_r]
        rw [h_assoc, ← h_assoc (genNeg g), h_neg g, h_one_l, ih]

private theorem evalWord_mul_inv {G M : Type} (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (w : Word G) :
    op (evalWord e op genPos genNeg w) (evalWord e op genPos genNeg (invWord w)) = e := by
  induction w with
  | nil => exact h_one_l e
  | cons p ws ih =>
    rw [invWord_cons, evalWord_append e op h_assoc h_one_l]
    cases p with
    | mk g b =>
      cases b
      · simp only [Bool.not_false, evalWord, h_one_r]
        rw [h_assoc (genNeg g), ← h_assoc (evalWord e op genPos genNeg ws), ih, h_one_l, h_neg g]
      · simp only [Bool.not_true, evalWord, h_one_r]
        rw [h_assoc (genPos g), ← h_assoc (evalWord e op genPos genNeg ws), ih, h_one_l, h_pos g]

private theorem evalWord_sound {G M : Type} {R : Word G → Word G → Prop}
    (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (h_rel : ∀ u v, R u v → evalWord e op genPos genNeg u = evalWord e op genPos genNeg v)
    {u v : Word G} (h : WordRel R u v) :
    evalWord e op genPos genNeg u = evalWord e op genPos genNeg v := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ _ ih₁ ih₂ =>
    rw [evalWord_append e op h_assoc h_one_l, evalWord_append e op h_assoc h_one_l, ih₁, ih₂]
  | @inv u v _ ih =>
    have hmul : op (evalWord e op genPos genNeg v)
        (evalWord e op genPos genNeg (invWord v)) = e :=
      evalWord_mul_inv e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg v
    have hinv : op (evalWord e op genPos genNeg (invWord u))
        (evalWord e op genPos genNeg u) = e :=
      evalWord_inv_mul e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg u
    calc
      evalWord e op genPos genNeg (invWord u)
          = op (evalWord e op genPos genNeg (invWord u)) e := (h_one_r _).symm
      _ = op (evalWord e op genPos genNeg (invWord u))
            (op (evalWord e op genPos genNeg v) (evalWord e op genPos genNeg (invWord v))) := by
          rw [hmul]
      _ = op (evalWord e op genPos genNeg (invWord u))
            (op (evalWord e op genPos genNeg u) (evalWord e op genPos genNeg (invWord v))) := by
          rw [ih]
      _ = op (op (evalWord e op genPos genNeg (invWord u)) (evalWord e op genPos genNeg u))
            (evalWord e op genPos genNeg (invWord v)) := (h_assoc _ _ _).symm
      _ = op e (evalWord e op genPos genNeg (invWord v)) := by rw [hinv]
      _ = evalWord e op genPos genNeg (invWord v) := h_one_l _
  | cancelPos g =>
    simp [evalWord, h_one_r, h_pos g]
  | cancelNeg g =>
    simp [evalWord, h_one_r, h_neg g]
  | rel hr => exact h_rel _ _ hr

private def liftMonoid {G M : Type} {R : Word G → Word G → Prop}
    (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (h_rel : ∀ u v, R u v → evalWord e op genPos genNeg u = evalWord e op genPos genNeg v) :
    PresGroup G R → M :=
  Quot.lift (evalWord e op genPos genNeg)
    (fun _ _ h => evalWord_sound e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg h_rel h)

private theorem liftMonoid_mul {G M : Type} {R : Word G → Word G → Prop}
    (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (h_rel : ∀ u v, R u v → evalWord e op genPos genNeg u = evalWord e op genPos genNeg v)
    (x y : PresGroup G R) :
    liftMonoid e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg h_rel (PresGroup.mul x y) =
      op (liftMonoid e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg h_rel x)
         (liftMonoid e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg h_rel y) := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      exact evalWord_append e op h_assoc h_one_l genPos genNeg u v

private theorem liftMonoid_gen {G M : Type} {R : Word G → Word G → Prop}
    (e : M) (op : M → M → M)
    (h_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (h_one_l : ∀ a, op e a = a)
    (h_one_r : ∀ a, op a e = a)
    (genPos genNeg : G → M)
    (h_pos : ∀ g, op (genPos g) (genNeg g) = e)
    (h_neg : ∀ g, op (genNeg g) (genPos g) = e)
    (h_rel : ∀ u v, R u v → evalWord e op genPos genNeg u = evalWord e op genPos genNeg v)
    (g : G) :
    liftMonoid e op h_assoc h_one_l h_one_r genPos genNeg h_pos h_neg h_rel (PresGroup.gen g) =
      genPos g := by
  change op (genPos g) e = genPos g
  exact h_one_r _

private def liftPresHom {G₁ G₂ : Type} {R₁ : Word G₁ → Word G₁ → Prop}
    {R₂ : Word G₂ → Word G₂ → Prop}
    (genImg : G₁ → PresGroup G₂ R₂)
    (h_rel : ∀ u v, R₁ u v →
      evalWord PresGroup.one PresGroup.mul genImg (fun g => PresGroup.inv (genImg g)) u =
      evalWord PresGroup.one PresGroup.mul genImg (fun g => PresGroup.inv (genImg g)) v) :
    PresHom (R₁ := R₁) (R₂ := R₂) where
  toFun := liftMonoid PresGroup.one PresGroup.mul pg_mul_assoc pg_one_mul pg_mul_one
    genImg (fun g => PresGroup.inv (genImg g))
    (fun g => pg_mul_inv (genImg g)) (fun g => pg_inv_mul (genImg g)) h_rel
  map_one := rfl
  map_mul := liftMonoid_mul PresGroup.one PresGroup.mul pg_mul_assoc pg_one_mul pg_mul_one
    genImg (fun g => PresGroup.inv (genImg g))
    (fun g => pg_mul_inv (genImg g)) (fun g => pg_inv_mul (genImg g)) h_rel

private theorem liftPresHom_gen {G₁ G₂ : Type} {R₁ : Word G₁ → Word G₁ → Prop}
    {R₂ : Word G₂ → Word G₂ → Prop}
    (genImg : G₁ → PresGroup G₂ R₂)
    (h_rel : ∀ u v, R₁ u v →
      evalWord PresGroup.one PresGroup.mul genImg (fun g => PresGroup.inv (genImg g)) u =
      evalWord PresGroup.one PresGroup.mul genImg (fun g => PresGroup.inv (genImg g)) v)
    (g : G₁) :
    (liftPresHom genImg h_rel).toFun (PresGroup.gen g) = genImg g :=
  pg_mul_one (genImg g)

/-! ### Section 2: Doubling homomorphism `φ : B_n → TB_{2n}` and `ψ : TB_n → B_n` -/

private theorem tbraid_rel_eq {n : Nat} (i : Nat) (h : i + 4 < n) :
    PresGroup.mul (PresGroup.mul (PresGroup.mul
        (tbraidGen i (by omega)) (tbraidGen (i + 1) (by omega)))
        (tbraidGen (i + 2) h)) (tbraidGen i (by omega)) =
    PresGroup.mul (PresGroup.mul (PresGroup.mul
        (tbraidGen (i + 2) h) (tbraidGen i (by omega)))
        (tbraidGen (i + 1) (by omega))) (tbraidGen (i + 2) h) :=
  Quot.sound (WordRel.rel (TBraidRel.tbraid i h))

private theorem tbraid_comm_eq {n : Nat} (i j : Nat)
    (hi : i + 2 < n) (hj : j + 2 < n) (hsep : i + 3 ≤ j) :
    PresGroup.mul (tbraidGen i hi) (tbraidGen j hj) =
    PresGroup.mul (tbraidGen j hj) (tbraidGen i hi) :=
  Quot.sound (WordRel.rel (TBraidRel.comm i j hi hj hsep))

private theorem braid_rel_eq {n : Nat} (i : Nat) (h : i + 2 < n) :
    PresGroup.mul (PresGroup.mul (braidGen i (by omega)) (braidGen (i + 1) h))
      (braidGen i (by omega)) =
    PresGroup.mul (PresGroup.mul (braidGen (i + 1) h) (braidGen i (by omega)))
      (braidGen (i + 1) h) :=
  Quot.sound (WordRel.rel (BraidRel.braid i h))

private theorem braid_comm_eq {n : Nat} (i j : Nat)
    (hi : i + 1 < n) (hj : j + 1 < n) (hsep : i + 2 ≤ j) :
    PresGroup.mul (braidGen i hi) (braidGen j hj) =
    PresGroup.mul (braidGen j hj) (braidGen i hi) :=
  Quot.sound (WordRel.rel (BraidRel.comm i j hi hj hsep))

private def doublingHom (n : Nat) :
    PresHom (R₁ := BraidRel n) (R₂ := TBraidRel (2 * n)) :=
  liftPresHom
    (fun g => PresGroup.mul (tbraidGen (2 * g.1) (by omega)) (tbraidGen (2 * g.1 + 1) (by omega)))
    (by
      intro u v hr
      cases hr with
      | braid i h =>
        simp only [evalWord, pg_mul_one]
        let a := tbraidGen (2 * i) (by omega : 2 * i + 2 < 2 * n)
        let b := tbraidGen (2 * i + 1) (by omega : 2 * i + 1 + 2 < 2 * n)
        let c := tbraidGen (2 * i + 2) (by omega : 2 * i + 2 + 2 < 2 * n)
        let d := tbraidGen (2 * i + 3) (by omega : 2 * i + 3 + 2 < 2 * n)
        have h_ad : PresGroup.mul a d = PresGroup.mul d a :=
          tbraid_comm_eq (2 * i) (2 * i + 3) (by omega) (by omega) (by omega)
        have h_da : PresGroup.mul d a = PresGroup.mul a d := h_ad.symm
        have h_abca : PresGroup.mul (PresGroup.mul (PresGroup.mul a b) c) a =
            PresGroup.mul (PresGroup.mul (PresGroup.mul c a) b) c :=
          tbraid_rel_eq (2 * i) (by omega)
        have h_bcdb : PresGroup.mul (PresGroup.mul (PresGroup.mul b c) d) b =
            PresGroup.mul (PresGroup.mul (PresGroup.mul d b) c) d :=
          tbraid_rel_eq (2 * i + 1) (by omega)
        have hc_eq : tbraidGen (2 * (i + 1)) (by omega : 2 * (i + 1) + 2 < 2 * n) = c := by
          have : 2 * (i + 1) = 2 * i + 2 := by omega
          simp [c, this]
        have hd_eq : tbraidGen (2 * (i + 1) + 1) (by omega : 2 * (i + 1) + 1 + 2 < 2 * n) = d := by
          have : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
          simp [d, this]
        rw [hc_eq, hd_eq]
        change PresGroup.mul (PresGroup.mul a b) (PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b)) =
          PresGroup.mul (PresGroup.mul c d) (PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d))
        calc
          PresGroup.mul (PresGroup.mul a b) (PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b))
              = PresGroup.mul (PresGroup.mul (PresGroup.mul a b) c)
                  (PresGroup.mul (PresGroup.mul d a) b) := by
                simp only [pg_mul_assoc]
          _ = PresGroup.mul (PresGroup.mul (PresGroup.mul a b) c)
                  (PresGroup.mul (PresGroup.mul a d) b) := by rw [h_da]
          _ = PresGroup.mul (PresGroup.mul (PresGroup.mul (PresGroup.mul a b) c) a)
                  (PresGroup.mul d b) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul (PresGroup.mul (PresGroup.mul (PresGroup.mul c a) b) c)
                  (PresGroup.mul d b) := by rw [h_abca]
          _ = PresGroup.mul (PresGroup.mul c a)
                  (PresGroup.mul (PresGroup.mul (PresGroup.mul b c) d) b) := by
                simp only [pg_mul_assoc]
          _ = PresGroup.mul (PresGroup.mul c a)
                  (PresGroup.mul (PresGroup.mul (PresGroup.mul d b) c) d) := by rw [h_bcdb]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul a d)
                  (PresGroup.mul b (PresGroup.mul c d))) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul d a)
                  (PresGroup.mul b (PresGroup.mul c d))) := by rw [h_ad]
          _ = PresGroup.mul (PresGroup.mul c d)
                  (PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d)) := by
                simp only [pg_mul_assoc]
      | comm i j hi hj hsep =>
        simp only [evalWord, pg_mul_one]
        let a := tbraidGen (2 * i) (by omega : 2 * i + 2 < 2 * n)
        let b := tbraidGen (2 * i + 1) (by omega : 2 * i + 1 + 2 < 2 * n)
        let c := tbraidGen (2 * j) (by omega : 2 * j + 2 < 2 * n)
        let d := tbraidGen (2 * j + 1) (by omega : 2 * j + 1 + 2 < 2 * n)
        have h_ac : PresGroup.mul a c = PresGroup.mul c a :=
          tbraid_comm_eq (2 * i) (2 * j) (by omega) (by omega) (by omega)
        have h_ad : PresGroup.mul a d = PresGroup.mul d a :=
          tbraid_comm_eq (2 * i) (2 * j + 1) (by omega) (by omega) (by omega)
        have h_bc : PresGroup.mul b c = PresGroup.mul c b :=
          tbraid_comm_eq (2 * i + 1) (2 * j) (by omega) (by omega) (by omega)
        have h_bd : PresGroup.mul b d = PresGroup.mul d b :=
          tbraid_comm_eq (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega)
        change PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d) =
          PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b)
        calc
          PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d)
              = PresGroup.mul a (PresGroup.mul (PresGroup.mul b c) d) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul a (PresGroup.mul (PresGroup.mul c b) d) := by rw [h_bc]
          _ = PresGroup.mul (PresGroup.mul a c) (PresGroup.mul b d) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul (PresGroup.mul c a) (PresGroup.mul d b) := by rw [h_ac, h_bd]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul a d) b) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul d a) b) := by rw [h_ad]
          _ = PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b) := by simp only [pg_mul_assoc])

private def toBraidHom (n : Nat) :
    PresHom (R₁ := TBraidRel n) (R₂ := BraidRel n) :=
  liftPresHom
    (fun g => PresGroup.mul (braidGen (g.1 + 1) g.2) (braidGen g.1 (by omega)))
    (by
      intro u v hr
      cases hr with
      | tbraid i h =>
        simp only [evalWord, pg_mul_one]
        let a := braidGen i (by omega : i + 1 < n)
        let b := braidGen (i + 1) (by omega : i + 1 + 1 < n)
        let c := braidGen (i + 2) (by omega : i + 2 + 1 < n)
        let d := braidGen (i + 3) (by omega : i + 3 + 1 < n)
        have h_ac : PresGroup.mul a c = PresGroup.mul c a :=
          braid_comm_eq i (i + 2) (by omega) (by omega) (by omega)
        have h_ad : PresGroup.mul a d = PresGroup.mul d a :=
          braid_comm_eq i (i + 3) (by omega) (by omega) (by omega)
        have h_bd : PresGroup.mul b d = PresGroup.mul d b :=
          braid_comm_eq (i + 1) (i + 3) (by omega) (by omega) (by omega)
        have h_aba : PresGroup.mul (PresGroup.mul a b) a = PresGroup.mul (PresGroup.mul b a) b :=
          braid_rel_eq i (by omega)
        have h_bcb : PresGroup.mul (PresGroup.mul b c) b = PresGroup.mul (PresGroup.mul c b) c :=
          braid_rel_eq (i + 1) (by omega)
        have h_cdc : PresGroup.mul (PresGroup.mul c d) c = PresGroup.mul (PresGroup.mul d c) d :=
          braid_rel_eq (i + 2) (by omega)
        change PresGroup.mul (PresGroup.mul b a)
            (PresGroup.mul (PresGroup.mul c b)
              (PresGroup.mul (PresGroup.mul d c) (PresGroup.mul b a))) =
          PresGroup.mul (PresGroup.mul d c)
            (PresGroup.mul (PresGroup.mul b a)
              (PresGroup.mul (PresGroup.mul c b) (PresGroup.mul d c)))
        have h_lhs :
            PresGroup.mul (PresGroup.mul b a)
              (PresGroup.mul (PresGroup.mul c b)
                (PresGroup.mul (PresGroup.mul d c) (PresGroup.mul b a))) =
            PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
              (PresGroup.mul a (PresGroup.mul d (PresGroup.mul b (PresGroup.mul c a)))))) := by
          calc
            PresGroup.mul (PresGroup.mul b a)
                (PresGroup.mul (PresGroup.mul c b)
                  (PresGroup.mul (PresGroup.mul d c) (PresGroup.mul b a)))
                = PresGroup.mul b (PresGroup.mul (PresGroup.mul a c)
                    (PresGroup.mul (PresGroup.mul b d)
                      (PresGroup.mul c (PresGroup.mul b a)))) := by simp only [pg_mul_assoc]
            _ = PresGroup.mul b (PresGroup.mul (PresGroup.mul c a)
                    (PresGroup.mul (PresGroup.mul d b)
                      (PresGroup.mul c (PresGroup.mul b a)))) := by rw [h_ac, h_bd]
            _ = PresGroup.mul b (PresGroup.mul c (PresGroup.mul (PresGroup.mul a d)
                    (PresGroup.mul (PresGroup.mul (PresGroup.mul b c) b) a))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul b (PresGroup.mul c (PresGroup.mul (PresGroup.mul d a)
                    (PresGroup.mul (PresGroup.mul (PresGroup.mul c b) c) a))) := by
                  rw [h_ad, h_bcb]
            _ = PresGroup.mul b (PresGroup.mul c (PresGroup.mul d
                    (PresGroup.mul (PresGroup.mul a c) (PresGroup.mul b (PresGroup.mul c a))))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul b (PresGroup.mul c (PresGroup.mul d
                    (PresGroup.mul (PresGroup.mul c a) (PresGroup.mul b (PresGroup.mul c a))))) := by
                  rw [h_ac]
            _ = PresGroup.mul b (PresGroup.mul (PresGroup.mul (PresGroup.mul c d) c)
                    (PresGroup.mul a (PresGroup.mul b (PresGroup.mul c a)))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul b (PresGroup.mul (PresGroup.mul (PresGroup.mul d c) d)
                    (PresGroup.mul a (PresGroup.mul b (PresGroup.mul c a)))) := by
                  rw [h_cdc]
            _ = PresGroup.mul (PresGroup.mul b d) (PresGroup.mul c
                    (PresGroup.mul (PresGroup.mul d a) (PresGroup.mul b (PresGroup.mul c a)))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul (PresGroup.mul d b) (PresGroup.mul c
                    (PresGroup.mul (PresGroup.mul a d) (PresGroup.mul b (PresGroup.mul c a)))) := by
                  rw [h_bd, ← h_ad]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
                    (PresGroup.mul a (PresGroup.mul d (PresGroup.mul b (PresGroup.mul c a)))))) := by
                  simp only [pg_mul_assoc]
        have h_rhs :
            PresGroup.mul (PresGroup.mul d c)
              (PresGroup.mul (PresGroup.mul b a)
                (PresGroup.mul (PresGroup.mul c b) (PresGroup.mul d c))) =
            PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
              (PresGroup.mul a (PresGroup.mul d (PresGroup.mul b (PresGroup.mul c a)))))) := by
          calc
            PresGroup.mul (PresGroup.mul d c)
                (PresGroup.mul (PresGroup.mul b a)
                  (PresGroup.mul (PresGroup.mul c b) (PresGroup.mul d c)))
                = PresGroup.mul d (PresGroup.mul c (PresGroup.mul b
                    (PresGroup.mul (PresGroup.mul a c)
                      (PresGroup.mul b (PresGroup.mul d c))))) := by simp only [pg_mul_assoc]
            _ = PresGroup.mul d (PresGroup.mul c (PresGroup.mul b
                    (PresGroup.mul (PresGroup.mul c a)
                      (PresGroup.mul b (PresGroup.mul d c))))) := by rw [h_ac]
            _ = PresGroup.mul d (PresGroup.mul (PresGroup.mul (PresGroup.mul c b) c)
                    (PresGroup.mul a (PresGroup.mul b (PresGroup.mul d c)))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul d (PresGroup.mul (PresGroup.mul (PresGroup.mul b c) b)
                    (PresGroup.mul a (PresGroup.mul b (PresGroup.mul d c)))) := by
                  rw [← h_bcb]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
                    (PresGroup.mul (PresGroup.mul (PresGroup.mul b a) b)
                      (PresGroup.mul d c)))) := by simp only [pg_mul_assoc]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
                    (PresGroup.mul (PresGroup.mul (PresGroup.mul a b) a)
                      (PresGroup.mul d c)))) := by rw [← h_aba]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c (PresGroup.mul a
                    (PresGroup.mul b (PresGroup.mul (PresGroup.mul a d) c))))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c (PresGroup.mul a
                    (PresGroup.mul b (PresGroup.mul (PresGroup.mul d a) c))))) := by rw [h_ad]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c (PresGroup.mul a
                    (PresGroup.mul (PresGroup.mul b d) (PresGroup.mul a c))))) := by
                  simp only [pg_mul_assoc]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c (PresGroup.mul a
                    (PresGroup.mul (PresGroup.mul d b) (PresGroup.mul c a))))) := by
                  rw [h_bd, h_ac]
            _ = PresGroup.mul d (PresGroup.mul b (PresGroup.mul c
                    (PresGroup.mul a (PresGroup.mul d (PresGroup.mul b (PresGroup.mul c a)))))) := by
                  simp only [pg_mul_assoc]
        exact h_lhs.trans h_rhs.symm
      | comm i j hi hj hsep =>
        simp only [evalWord, pg_mul_one]
        let a := braidGen (i + 1) hi
        let b := braidGen i (by omega : i + 1 < n)
        let c := braidGen (j + 1) hj
        let d := braidGen j (by omega : j + 1 < n)
        have h_ac : PresGroup.mul a c = PresGroup.mul c a :=
          braid_comm_eq (i + 1) (j + 1) hi hj (by omega)
        have h_ad : PresGroup.mul a d = PresGroup.mul d a :=
          braid_comm_eq (i + 1) j hi (by omega) (by omega)
        have h_bc : PresGroup.mul b c = PresGroup.mul c b :=
          braid_comm_eq i (j + 1) (by omega) hj (by omega)
        have h_bd : PresGroup.mul b d = PresGroup.mul d b :=
          braid_comm_eq i j (by omega) (by omega) (by omega)
        change PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d) =
          PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b)
        calc
          PresGroup.mul (PresGroup.mul a b) (PresGroup.mul c d)
              = PresGroup.mul a (PresGroup.mul (PresGroup.mul b c) d) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul a (PresGroup.mul (PresGroup.mul c b) d) := by rw [h_bc]
          _ = PresGroup.mul (PresGroup.mul a c) (PresGroup.mul b d) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul (PresGroup.mul c a) (PresGroup.mul d b) := by rw [h_ac, h_bd]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul a d) b) := by simp only [pg_mul_assoc]
          _ = PresGroup.mul c (PresGroup.mul (PresGroup.mul d a) b) := by rw [h_ad]
          _ = PresGroup.mul (PresGroup.mul c d) (PresGroup.mul a b) := by simp only [pg_mul_assoc])

private theorem adjTransp_at0 {n : Nat} (i : Nat) (h : i + 1 < n) {k : Fin n} (hk : k.val = i) :
    adjTransp i h k = ⟨i + 1, h⟩ := by
  unfold adjTransp; rw [if_pos hk]

private theorem adjTransp_at1 {n : Nat} (i : Nat) (h : i + 1 < n) {k : Fin n} (hk : k.val = i + 1) :
    adjTransp i h k = ⟨i, by omega⟩ := by
  unfold adjTransp
  rw [if_neg (by omega), if_pos hk]

private theorem adjTransp_other {n : Nat} (i : Nat) (h : i + 1 < n) {k : Fin n}
    (h0 : k.val ≠ i) (h1 : k.val ≠ i + 1) :
    adjTransp i h k = k := by
  unfold adjTransp
  rw [if_neg h0, if_neg h1]

private theorem adjTransp_involution {n : Nat} (i : Nat) (h : i + 1 < n) (k : Fin n) :
    adjTransp i h (adjTransp i h k) = k := by
  if h0 : k.val = i then
    rw [adjTransp_at0 i h h0, adjTransp_at1 i h rfl]
    exact Fin.ext h0.symm
  else if h1 : k.val = i + 1 then
    rw [adjTransp_at1 i h h1, adjTransp_at0 i h rfl]
    exact Fin.ext h1.symm
  else
    rw [adjTransp_other i h h0 h1, adjTransp_other i h h0 h1]

private theorem adjTransp_braid {n : Nat} (i : Nat) (h : i + 2 < n) (k : Fin n) :
    adjTransp i (by omega) (adjTransp (i + 1) h (adjTransp i (by omega) k)) =
    adjTransp (i + 1) h (adjTransp i (by omega) (adjTransp (i + 1) h k)) := by
  if h0 : k.val = i then
    rw [adjTransp_at0 i _ (k := k) h0,
        adjTransp_at0 (i + 1) h (by dsimp),
        adjTransp_other i _ (by dsimp; omega) (by dsimp; omega),
        adjTransp_other (i + 1) h (k := k) (by omega) (by omega),
        adjTransp_at0 i _ (k := k) h0,
        adjTransp_at0 (i + 1) h (by dsimp)]
  else if h1 : k.val = i + 1 then
    rw [adjTransp_at1 i _ (k := k) h1,
        adjTransp_other (i + 1) h (by dsimp; omega) (by dsimp; omega),
        adjTransp_at0 i _ (by dsimp),
        adjTransp_at0 (i + 1) h (k := k) h1,
        adjTransp_other i _ (by dsimp; omega) (by dsimp; omega),
        adjTransp_at1 (i + 1) h (by dsimp)]
  else if h2 : k.val = i + 2 then
    rw [adjTransp_other i _ (k := k) (by omega) (by omega),
        adjTransp_at1 (i + 1) h (k := k) h2,
        adjTransp_at1 i _ (by dsimp),
        adjTransp_other (i + 1) h (by dsimp; omega) (by dsimp; omega)]
  else
    rw [adjTransp_other i _ (k := k) h0 h1,
        adjTransp_other (i + 1) h (k := k) h1 h2,
        adjTransp_other i _ (k := k) h0 h1,
        adjTransp_other (i + 1) h (k := k) h1 h2]

private theorem adjTransp_comm {n : Nat} (i j : Nat)
    (hi : i + 1 < n) (hj : j + 1 < n) (hsep : i + 2 ≤ j) (k : Fin n) :
    adjTransp i hi (adjTransp j hj k) = adjTransp j hj (adjTransp i hi k) := by
  if h0 : k.val = i then
    rw [adjTransp_other j hj (k := k) (by omega) (by omega),
        adjTransp_at0 i hi (k := k) h0,
        adjTransp_other j hj (by dsimp; omega) (by dsimp; omega)]
  else if h1 : k.val = i + 1 then
    rw [adjTransp_other j hj (k := k) (by omega) (by omega),
        adjTransp_at1 i hi (k := k) h1,
        adjTransp_other j hj (by dsimp; omega) (by dsimp; omega)]
  else if h2 : k.val = j then
    rw [adjTransp_at0 j hj (k := k) h2,
        adjTransp_other i hi (by dsimp; omega) (by dsimp; omega),
        adjTransp_other i hi (k := k) (by omega) (by omega),
        adjTransp_at0 j hj (k := k) h2]
  else if h3 : k.val = j + 1 then
    rw [adjTransp_at1 j hj (k := k) h3,
        adjTransp_other i hi (by dsimp; omega) (by dsimp; omega),
        adjTransp_other i hi (k := k) (by omega) (by omega),
        adjTransp_at1 j hj (k := k) h3]
  else
    rw [adjTransp_other j hj (k := k) h2 h3,
        adjTransp_other i hi (k := k) h0 h1,
        adjTransp_other j hj (k := k) h2 h3]

private def permRep (n : Nat) : BraidGroup n → Fin n → Fin n :=
  liftMonoid id (fun f g => fun k => f (g k))
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun g => adjTransp g.1 g.2) (fun g => adjTransp g.1 g.2)
    (fun g => funext (adjTransp_involution g.1 g.2))
    (fun g => funext (adjTransp_involution g.1 g.2))
    (by
      intro u v hr
      cases hr with
      | braid i h =>
        funext k
        exact adjTransp_braid i h k
      | comm i j hi hj hsep =>
        funext k
        exact adjTransp_comm i j hi hj hsep k)

private theorem pairBlockSwap_eq {n : Nat} (i : Nat) (h : i + 1 < n) (k : Fin (2 * n)) :
    adjTransp (2 * i + 1) (by omega)
      (adjTransp (2 * i) (by omega)
        (adjTransp (2 * i + 2) (by omega)
          (adjTransp (2 * i + 1) (by omega) k))) = pairBlockSwap i h k := by
  unfold pairBlockSwap
  if h0 : k.val = 2 * i then
    rw [if_pos h0,
        adjTransp_other (2 * i + 1) _ (k := k) (by omega) (by omega),
        adjTransp_other (2 * i + 2) _ (k := k) (by omega) (by omega),
        adjTransp_at0 (2 * i) _ h0,
        adjTransp_at0 (2 * i + 1) _ (by dsimp)]
  else if h1 : k.val = 2 * i + 1 then
    rw [if_neg h0, if_pos h1,
        adjTransp_at0 (2 * i + 1) _ h1,
        adjTransp_at0 (2 * i + 2) _ (by dsimp),
        adjTransp_other (2 * i) _ (by dsimp; omega) (by dsimp; omega),
        adjTransp_other (2 * i + 1) _ (by dsimp; omega) (by dsimp; omega)]
  else if h2 : k.val = 2 * i + 2 then
    rw [if_neg h0, if_neg h1, if_pos h2,
        adjTransp_at1 (2 * i + 1) _ h2,
        adjTransp_other (2 * i + 2) _ (by dsimp; omega) (by dsimp; omega),
        adjTransp_at1 (2 * i) _ (by dsimp),
        adjTransp_other (2 * i + 1) _ (by dsimp; omega) (by dsimp; omega)]
  else if h3 : k.val = 2 * i + 3 then
    rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3,
        adjTransp_other (2 * i + 1) _ (k := k) (by omega) (by omega),
        adjTransp_at1 (2 * i + 2) _ h3,
        adjTransp_other (2 * i) _ (by dsimp; omega) (by dsimp; omega),
        adjTransp_at1 (2 * i + 1) _ (by dsimp)]
  else
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3,
        adjTransp_other (2 * i + 1) _ (k := k) h1 h2,
        adjTransp_other (2 * i + 2) _ (k := k) h2 h3,
        adjTransp_other (2 * i) _ (k := k) h0 h1,
        adjTransp_other (2 * i + 1) _ (k := k) h1 h2]

private theorem part1 (n : Nat) :
    ∃ (φ : PresHom (R₁ := BraidRel n) (R₂ := TBraidRel (2 * n)))
      (ψ : PresHom (R₁ := TBraidRel n) (R₂ := BraidRel n))
      (ψ₂ : PresHom (R₁ := TBraidRel (2 * n)) (R₂ := BraidRel (2 * n)))
      (π : BraidGroup (2 * n) → Fin (2 * n) → Fin (2 * n)),
      (∀ i (h : i + 1 < n),
        φ.toFun (braidGen i h) =
          PresGroup.mul (tbraidGen (2 * i) (by omega)) (tbraidGen (2 * i + 1) (by omega))) ∧
      (∀ i (h : i + 2 < n),
        ψ.toFun (tbraidGen i h) =
          PresGroup.mul (braidGen (i + 1) h) (braidGen i (by omega))) ∧
      (∀ i (h : i + 1 < n),
        ψ₂.toFun (φ.toFun (braidGen i h)) =
          PresGroup.mul
            (PresGroup.mul (braidGen (2 * i + 1) (by omega)) (braidGen (2 * i) (by omega)))
            (PresGroup.mul (braidGen (2 * i + 2) (by omega)) (braidGen (2 * i + 1) (by omega)))) ∧
      (∀ x y k, π (PresGroup.mul x y) k = π x (π y k)) ∧
      (∀ k, π PresGroup.one k = k) ∧
      (∀ i (h : i + 1 < 2 * n) k, π (braidGen i h) k = adjTransp i h k) ∧
      (∀ i (h : i + 1 < n) k,
        π (ψ₂.toFun (φ.toFun (braidGen i h))) k = pairBlockSwap i h k) := by
  have hφ : ∀ i (h : i + 1 < n),
      (doublingHom n).toFun (braidGen i h) =
        PresGroup.mul (tbraidGen (2 * i) (by omega)) (tbraidGen (2 * i + 1) (by omega)) :=
    fun i h => by unfold doublingHom braidGen; exact liftPresHom_gen _ _ (Subtype.mk i h)
  have hψ : ∀ m i (h : i + 2 < m),
      (toBraidHom m).toFun (tbraidGen i h) =
        PresGroup.mul (braidGen (i + 1) h) (braidGen i (by omega)) :=
    fun _ i h => by unfold toBraidHom tbraidGen; exact liftPresHom_gen _ _ (Subtype.mk i h)
  have hπ_mul : ∀ x y k, permRep (2 * n) (PresGroup.mul x y) k =
      permRep (2 * n) x (permRep (2 * n) y k) := fun x y k =>
    congrFun (liftMonoid_mul (R := BraidRel (2 * n)) _ _ _ _ _ _ _ _ _ _ x y) k
  have hπ_gen : ∀ i (h : i + 1 < 2 * n) k, permRep (2 * n) (braidGen i h) k = adjTransp i h k :=
    fun _ _ _ => rfl
  refine ⟨doublingHom n, toBraidHom n, toBraidHom (2 * n), permRep (2 * n),
    hφ, hψ n, ?_, hπ_mul, fun _ => rfl, hπ_gen, ?_⟩
  · intro i h
    rw [hφ i h, (toBraidHom (2 * n)).map_mul, hψ (2 * n) (2 * i) (by omega),
        hψ (2 * n) (2 * i + 1) (by omega)]
  · intro i h k
    rw [hφ i h, (toBraidHom (2 * n)).map_mul, hψ (2 * n) (2 * i) (by omega),
        hψ (2 * n) (2 * i + 1) (by omega), hπ_mul, hπ_mul, hπ_mul,
        hπ_gen, hπ_gen, hπ_gen, hπ_gen]
    exact pairBlockSwap_eq i h k

/-! ### Section 3: Abelianization obstruction (`TB_n ≇ B_m` for `n ≥ 4`) -/

private def z2Add (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)

private theorem z2Add_assoc (a b c : Int × Int) :
    z2Add (z2Add a b) c = z2Add a (z2Add b c) := by
  cases a; cases b; cases c
  simp only [z2Add, Prod.mk.injEq]
  constructor <;> omega

private theorem z2Add_zero_l (a : Int × Int) : z2Add (0, 0) a = a := by
  cases a; simp [z2Add]

private theorem z2Add_zero_r (a : Int × Int) : z2Add a (0, 0) = a := by
  cases a; simp [z2Add]

private def parityVec (i : Nat) : Int × Int :=
  if i % 2 = 0 then (1, 0) else (0, 1)

private def parityVecNeg (i : Nat) : Int × Int :=
  if i % 2 = 0 then (-1, 0) else (0, -1)

private def parityAb (n : Nat) : TernaryBraidGroup n → Int × Int :=
  liftMonoid (0, 0) z2Add z2Add_assoc z2Add_zero_l z2Add_zero_r
    (fun g => parityVec g.1) (fun g => parityVecNeg g.1)
    (fun g => by unfold parityVec parityVecNeg z2Add; split <;> simp)
    (fun g => by unfold parityVec parityVecNeg z2Add; split <;> simp)
    (by
      intro u v hr
      cases hr with
      | tbraid i h =>
        simp only [evalWord, parityVec, z2Add, Prod.mk.injEq]
        have hmod : (i + 2) % 2 = i % 2 := by omega
        rw [hmod]
        split <;> split <;> omega
      | comm i j hi hj hsep =>
        simp only [evalWord, parityVec, z2Add, Prod.mk.injEq]
        split <;> split <;> omega)

private def pgNatPow {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : Nat → PresGroup G R
  | 0 => PresGroup.one
  | k + 1 => PresGroup.mul x (pgNatPow x k)

private def pgIntPow {G : Type} {R : Word G → Word G → Prop}
    (x : PresGroup G R) : Int → PresGroup G R
  | Int.ofNat k => pgNatPow x k
  | Int.negSucc k => pgNatPow (PresGroup.inv x) (k + 1)

private theorem parityAb_mul (n : Nat) (x y : TernaryBraidGroup n) :
    parityAb n (PresGroup.mul x y) =
      ((parityAb n x).1 + (parityAb n y).1, (parityAb n x).2 + (parityAb n y).2) :=
  liftMonoid_mul (0, 0) z2Add z2Add_assoc z2Add_zero_l z2Add_zero_r _ _ _ _ _ x y

private theorem parityAb_inv (n : Nat) (x : TernaryBraidGroup n) :
    parityAb n (PresGroup.inv x) = (-(parityAb n x).1, -(parityAb n x).2) := by
  have h := parityAb_mul n x (PresGroup.inv x)
  rw [pg_mul_inv] at h
  change (0, 0) = ((parityAb n x).1 + (parityAb n (PresGroup.inv x)).1,
                   (parityAb n x).2 + (parityAb n (PresGroup.inv x)).2) at h
  cases hx : parityAb n x with
  | mk a b =>
    cases hix : parityAb n (PresGroup.inv x) with
    | mk c d =>
      rw [hx, hix] at h
      simp only [Prod.mk.injEq] at h ⊢
      omega

private theorem parityAb_natPow (n : Nat) (x : TernaryBraidGroup n) (k : Nat) :
    parityAb n (pgNatPow x k) = (Int.ofNat k * (parityAb n x).1, Int.ofNat k * (parityAb n x).2) := by
  induction k with
  | zero =>
    change (0, 0) = _
    simp
  | succ k ih =>
    simp only [pgNatPow, parityAb_mul, ih, Prod.mk.injEq]
    have hs : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    constructor <;> (rw [hs, Int.add_mul, Int.one_mul]; omega)

private theorem parityAb_intPow (n : Nat) (x : TernaryBraidGroup n) (a : Int) :
    parityAb n (pgIntPow x a) = (a * (parityAb n x).1, a * (parityAb n x).2) := by
  cases a with
  | ofNat k => exact parityAb_natPow n x k
  | negSucc k =>
    simp only [pgIntPow, parityAb_natPow, parityAb_inv, Prod.mk.injEq]
    constructor <;> (rw [Int.negSucc_eq, Int.mul_neg, Int.neg_mul]; rfl)

private theorem z2_hom_braid_const {m : Nat} (g : BraidGroup m → Int × Int)
    (hg_mul : ∀ x y, g (PresGroup.mul x y) = ((g x).1 + (g y).1, (g x).2 + (g y).2))
    (hm : 2 ≤ m) :
    ∀ (i : Nat) (hi : i + 1 < m), g (braidGen i hi) = g (braidGen 0 (by omega)) := by
  intro i
  induction i with
  | zero => intro hi; rfl
  | succ i ih =>
    intro hi
    have hrel : PresGroup.mul (PresGroup.mul (braidGen i (by omega)) (braidGen (i + 1) hi))
        (braidGen i (by omega)) =
      PresGroup.mul (PresGroup.mul (braidGen (i + 1) hi) (braidGen i (by omega)))
        (braidGen (i + 1) hi) := braid_rel_eq i hi
    have heq := congrArg g hrel
    rw [hg_mul, hg_mul, hg_mul, hg_mul] at heq
    have hstep : g (braidGen (i + 1) hi) = g (braidGen i (by omega)) := by
      cases h1 : g (braidGen i (by omega)) with
      | mk a₁ b₁ =>
        cases h2 : g (braidGen (i + 1) hi) with
        | mk a₂ b₂ =>
          rw [h1, h2] at heq
          simp only [Prod.mk.injEq] at heq ⊢
          omega
    exact hstep.trans (ih (by omega))

private theorem z2_hom_braid_inv {m : Nat} (g : BraidGroup m → Int × Int)
    (hg_one : g PresGroup.one = (0, 0))
    (hg_mul : ∀ x y, g (PresGroup.mul x y) = ((g x).1 + (g y).1, (g x).2 + (g y).2))
    (x : BraidGroup m) :
    g (PresGroup.inv x) = (-(g x).1, -(g x).2) := by
  have h := hg_mul x (PresGroup.inv x)
  rw [pg_mul_inv, hg_one] at h
  cases hx : g x with
  | mk a b =>
    cases hix : g (PresGroup.inv x) with
    | mk c d =>
      rw [hx, hix] at h
      simp only [Prod.mk.injEq] at h ⊢
      omega

private theorem z2_hom_braid_collinear {m : Nat} (g : BraidGroup m → Int × Int)
    (hg_one : g PresGroup.one = (0, 0))
    (hg_mul : ∀ x y, g (PresGroup.mul x y) = ((g x).1 + (g y).1, (g x).2 + (g y).2)) :
    ∃ c : Int × Int, ∀ x : BraidGroup m, ∃ k : Int, g x = (k * c.1, k * c.2) := by
  if hm : 2 ≤ m then
    refine ⟨g (braidGen 0 (by omega)), ?_⟩
    have hconst := z2_hom_braid_const g hg_mul hm
    intro x
    induction x using Quot.ind with
    | _ w =>
      induction w with
      | nil =>
        refine ⟨0, ?_⟩
        change g PresGroup.one = _
        rw [hg_one]
        simp
      | cons p ws ih =>
        rcases ih with ⟨k, hk⟩
        have hstep : g (Quot.mk (WordRel (BraidRel m)) (p :: ws)) =
            ((g (Quot.mk (WordRel (BraidRel m)) [p])).1 + (g (Quot.mk (WordRel (BraidRel m)) ws)).1,
             (g (Quot.mk (WordRel (BraidRel m)) [p])).2 + (g (Quot.mk (WordRel (BraidRel m)) ws)).2) :=
          hg_mul (Quot.mk (WordRel (BraidRel m)) [p]) (Quot.mk (WordRel (BraidRel m)) ws)
        rw [hstep, hk]
        cases p with
        | mk gen b =>
          cases b
          · have hinv : Quot.mk (WordRel (BraidRel m)) [(gen, false)] =
                PresGroup.inv (braidGen gen.1 gen.2) := rfl
            rw [hinv, z2_hom_braid_inv g hg_one hg_mul, hconst gen.1 gen.2]
            refine ⟨k - 1, ?_⟩
            simp only [Prod.mk.injEq]
            constructor <;> (rw [Int.sub_mul, Int.one_mul]; omega)
          · have hpos : Quot.mk (WordRel (BraidRel m)) [(gen, true)] =
                braidGen gen.1 gen.2 := rfl
            rw [hpos, hconst gen.1 gen.2]
            refine ⟨k + 1, ?_⟩
            simp only [Prod.mk.injEq]
            constructor <;> (rw [Int.add_mul, Int.one_mul]; omega)
  else
    refine ⟨(0, 0), ?_⟩
    intro x
    induction x using Quot.ind with
    | _ w =>
      cases w with
      | nil =>
        refine ⟨0, ?_⟩
        change g PresGroup.one = _
        rw [hg_one]
        simp
      | cons p _ =>
        exact absurd p.1.2 (by omega)

private theorem part2 (n : Nat) (hn : 4 ≤ n) :
    (∃ ε : TernaryBraidGroup n → Int × Int,
      ε PresGroup.one = (0, 0) ∧
      (∀ x y, ε (PresGroup.mul x y) = ((ε x).1 + (ε y).1, (ε x).2 + (ε y).2)) ∧
      (∀ a b : Int, ∃ x : TernaryBraidGroup n, ε x = (a, b))) ∧
    (∀ m : Nat, ∀ f : PresHom (R₁ := BraidRel m) (R₂ := TBraidRel n),
      ¬ (∀ y : TernaryBraidGroup n, ∃ x : BraidGroup m, f.toFun x = y)) := by
  have hε_surj : ∀ a b : Int, ∃ x : TernaryBraidGroup n, parityAb n x = (a, b) := by
    intro a b
    refine ⟨PresGroup.mul (pgIntPow (tbraidGen 0 (by omega)) a)
      (pgIntPow (tbraidGen 1 (by omega)) b), ?_⟩
    rw [parityAb_mul, parityAb_intPow, parityAb_intPow]
    have h0 : parityAb n (tbraidGen 0 (by omega)) = (1, 0) := rfl
    have h1 : parityAb n (tbraidGen 1 (by omega)) = (0, 1) := rfl
    rw [h0, h1]
    simp
  refine ⟨⟨parityAb n, rfl, parityAb_mul n, hε_surj⟩, ?_⟩
  intro m f hsurj
  let g : BraidGroup m → Int × Int := fun x => parityAb n (f.toFun x)
  have hg_one : g PresGroup.one = (0, 0) := by
    show parityAb n (f.toFun PresGroup.one) = (0, 0)
    rw [f.map_one]
    rfl
  have hg_mul : ∀ x y, g (PresGroup.mul x y) = ((g x).1 + (g y).1, (g x).2 + (g y).2) := by
    intro x y
    show parityAb n (f.toFun (PresGroup.mul x y)) = _
    rw [f.map_mul, parityAb_mul]
  rcases z2_hom_braid_collinear g hg_one hg_mul with ⟨c, hc⟩
  rcases hε_surj 1 0 with ⟨y₁, hy₁⟩
  rcases hε_surj 0 1 with ⟨y₂, hy₂⟩
  rcases hsurj y₁ with ⟨x₁, hx₁⟩
  rcases hsurj y₂ with ⟨x₂, hx₂⟩
  rcases hc x₁ with ⟨k₁, hk₁⟩
  rcases hc x₂ with ⟨k₂, hk₂⟩
  have h1 : (1 : Int) = k₁ * c.1 ∧ (0 : Int) = k₁ * c.2 := by
    have : g x₁ = (1, 0) := by show parityAb n (f.toFun x₁) = (1, 0); rw [hx₁, hy₁]
    rw [hk₁] at this
    exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
  have h2 : (0 : Int) = k₂ * c.1 ∧ (1 : Int) = k₂ * c.2 := by
    have : g x₂ = (0, 1) := by show parityAb n (f.toFun x₂) = (0, 1); rw [hx₂, hy₂]
    rw [hk₂] at this
    exact ⟨(Prod.mk.inj this).1.symm, (Prod.mk.inj this).2.symm⟩
  have hk1_ne : k₁ ≠ 0 := by
    intro hk0
    rw [hk0, Int.zero_mul] at h1
    exact absurd h1.1 (by decide)
  have hc2_zero : c.2 = 0 := by
    rcases Int.mul_eq_zero.mp h1.2.symm with hk0 | hc0
    · exact absurd hk0 hk1_ne
    · exact hc0
  rw [hc2_zero, Int.mul_zero] at h2
  exact absurd h2.2 (by decide)

/-! ### Section 4: Ternary shifted conjugacy on `TB_∞` -/

private theorem inf_tbraid_rel_eq (i : Nat) :
    PresGroup.mul (PresGroup.mul (PresGroup.mul
        (infTBraidGen i) (infTBraidGen (i + 1)))
        (infTBraidGen (i + 2))) (infTBraidGen i) =
    PresGroup.mul (PresGroup.mul (PresGroup.mul
        (infTBraidGen (i + 2)) (infTBraidGen i))
        (infTBraidGen (i + 1))) (infTBraidGen (i + 2)) :=
  Quot.sound (WordRel.rel (InfTBraidRel.tbraid i))

private theorem inf_tbraid_comm_eq (i j : Nat) (hsep : i + 3 ≤ j) :
    PresGroup.mul (infTBraidGen i) (infTBraidGen j) =
    PresGroup.mul (infTBraidGen j) (infTBraidGen i) :=
  Quot.sound (WordRel.rel (InfTBraidRel.comm i j hsep))

private def shiftHom : PresHom (R₁ := InfTBraidRel) (R₂ := InfTBraidRel) :=
  liftPresHom (fun i => infTBraidGen (i + 1))
    (by
      intro u v hr
      cases hr with
      | tbraid i =>
        simp only [evalWord, pg_mul_one]
        have h := inf_tbraid_rel_eq (i + 1)
        simpa only [pg_mul_assoc] using h
      | comm i j hsep =>
        simp only [evalWord, pg_mul_one]
        exact inf_tbraid_comm_eq (i + 1) (j + 1) (by omega))

private theorem shiftHom_gen (i : Nat) :
    shiftHom.toFun (infTBraidGen i) = infTBraidGen (i + 1) :=
  liftPresHom_gen _ _ i

private theorem comm_inv_right {G : Type} {R : Word G → Word G → Prop}
    (a b : PresGroup G R) (h : PresGroup.mul a b = PresGroup.mul b a) :
    PresGroup.mul a (PresGroup.inv b) = PresGroup.mul (PresGroup.inv b) a := by
  calc
    PresGroup.mul a (PresGroup.inv b)
        = PresGroup.mul PresGroup.one (PresGroup.mul a (PresGroup.inv b)) := (pg_one_mul _).symm
    _ = PresGroup.mul (PresGroup.mul (PresGroup.inv b) b) (PresGroup.mul a (PresGroup.inv b)) := by
        rw [pg_inv_mul]
    _ = PresGroup.mul (PresGroup.inv b) (PresGroup.mul (PresGroup.mul b a) (PresGroup.inv b)) := by
        simp only [pg_mul_assoc]
    _ = PresGroup.mul (PresGroup.inv b) (PresGroup.mul (PresGroup.mul a b) (PresGroup.inv b)) := by
        rw [h]
    _ = PresGroup.mul (PresGroup.inv b) (PresGroup.mul a (PresGroup.mul b (PresGroup.inv b))) := by
        simp only [pg_mul_assoc]
    _ = PresGroup.mul (PresGroup.inv b) (PresGroup.mul a PresGroup.one) := by rw [pg_mul_inv]
    _ = PresGroup.mul (PresGroup.inv b) a := by rw [pg_mul_one]

private theorem comm_inv_left {G : Type} {R : Word G → Word G → Prop}
    (a b : PresGroup G R) (h : PresGroup.mul a b = PresGroup.mul b a) :
    PresGroup.mul (PresGroup.inv a) b = PresGroup.mul b (PresGroup.inv a) :=
  (comm_inv_right b a h.symm).symm

private theorem comm_t0_sh3 (x : InfTernaryBraidGroup) :
    PresGroup.mul (infTBraidGen 0) (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x))) =
    PresGroup.mul (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x))) (infTBraidGen 0) := by
  induction x using Quot.ind with
  | _ w =>
    induction w with
    | nil =>
      change PresGroup.mul (infTBraidGen 0)
          (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun PresGroup.one))) =
        PresGroup.mul (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun PresGroup.one)))
          (infTBraidGen 0)
      rw [shiftHom.map_one, shiftHom.map_one, shiftHom.map_one, pg_mul_one, pg_one_mul]
    | cons p ws ih =>
      have hsh3 :
          shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (Quot.mk (WordRel InfTBraidRel) (p :: ws)))) =
          PresGroup.mul
            (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (Quot.mk (WordRel InfTBraidRel) [p]))))
            (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (Quot.mk (WordRel InfTBraidRel) ws)))) := by
        let q1 : InfTernaryBraidGroup := Quot.mk (WordRel InfTBraidRel) [p]
        let q2 : InfTernaryBraidGroup := Quot.mk (WordRel InfTBraidRel) ws
        change shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (PresGroup.mul q1 q2))) =
          PresGroup.mul (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun q1)))
            (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun q2)))
        rw [shiftHom.map_mul, shiftHom.map_mul, shiftHom.map_mul]
      rw [hsh3]
      have hhead : PresGroup.mul (infTBraidGen 0)
          (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (Quot.mk (WordRel InfTBraidRel) [p])))) =
        PresGroup.mul
          (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (Quot.mk (WordRel InfTBraidRel) [p]))))
          (infTBraidGen 0) := by
        cases p with
        | mk i b =>
          cases b
          · have hinv : Quot.mk (WordRel InfTBraidRel) [(i, false)] =
                PresGroup.inv (infTBraidGen i) := rfl
            rw [hinv, pg_hom_inv, pg_hom_inv, pg_hom_inv, shiftHom_gen, shiftHom_gen, shiftHom_gen]
            exact comm_inv_right _ _ (inf_tbraid_comm_eq 0 (i + 3) (by omega))
          · have hpos : Quot.mk (WordRel InfTBraidRel) [(i, true)] = infTBraidGen i := rfl
            rw [hpos, shiftHom_gen, shiftHom_gen, shiftHom_gen]
            exact inf_tbraid_comm_eq 0 (i + 3) (by omega)
      calc
        PresGroup.mul (infTBraidGen 0) (PresGroup.mul _ _)
            = PresGroup.mul (PresGroup.mul (infTBraidGen 0) _) _ := (pg_mul_assoc _ _ _).symm
        _ = PresGroup.mul (PresGroup.mul _ (infTBraidGen 0)) _ := by rw [hhead]
        _ = PresGroup.mul _ (PresGroup.mul (infTBraidGen 0) _) := pg_mul_assoc _ _ _
        _ = PresGroup.mul _ (PresGroup.mul _ (infTBraidGen 0)) := by rw [ih]
        _ = PresGroup.mul (PresGroup.mul _ _) (infTBraidGen 0) := (pg_mul_assoc _ _ _).symm

private theorem comm_t1_sh4 (x : InfTernaryBraidGroup) :
    PresGroup.mul (infTBraidGen 1)
      (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x)))) =
    PresGroup.mul
      (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x))))
      (infTBraidGen 1) := by
  have h := congrArg shiftHom.toFun (comm_t0_sh3 x)
  rw [shiftHom.map_mul, shiftHom.map_mul, shiftHom_gen] at h
  exact h

private theorem comm_t0_sh4 (x : InfTernaryBraidGroup) :
    PresGroup.mul (infTBraidGen 0)
      (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x)))) =
    PresGroup.mul
      (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun (shiftHom.toFun x))))
      (infTBraidGen 0) :=
  comm_t0_sh3 (shiftHom.toFun x)

private theorem inf_core_identity :
    PresGroup.mul (infTBraidGen 0)
      (PresGroup.mul (infTBraidGen 1)
        (PresGroup.mul (infTBraidGen 2)
          (PresGroup.mul (infTBraidGen 0)
            (PresGroup.mul (PresGroup.inv (infTBraidGen 2)) (PresGroup.inv (infTBraidGen 1)))))) =
    PresGroup.mul (infTBraidGen 2) (infTBraidGen 0) := by
  have hrel := inf_tbraid_rel_eq 0
  calc
    PresGroup.mul (infTBraidGen 0)
        (PresGroup.mul (infTBraidGen 1)
          (PresGroup.mul (infTBraidGen 2)
            (PresGroup.mul (infTBraidGen 0)
              (PresGroup.mul (PresGroup.inv (infTBraidGen 2)) (PresGroup.inv (infTBraidGen 1))))))
        = PresGroup.mul
            (PresGroup.mul (PresGroup.mul (PresGroup.mul (infTBraidGen 0) (infTBraidGen 1))
              (infTBraidGen 2)) (infTBraidGen 0))
            (PresGroup.mul (PresGroup.inv (infTBraidGen 2)) (PresGroup.inv (infTBraidGen 1))) := by
          simp only [pg_mul_assoc]
    _ = PresGroup.mul
            (PresGroup.mul (PresGroup.mul (PresGroup.mul (infTBraidGen 2) (infTBraidGen 0))
              (infTBraidGen 1)) (infTBraidGen 2))
            (PresGroup.mul (PresGroup.inv (infTBraidGen 2)) (PresGroup.inv (infTBraidGen 1))) := by
          rw [hrel]
    _ = PresGroup.mul (PresGroup.mul (infTBraidGen 2) (infTBraidGen 0))
            (PresGroup.mul (infTBraidGen 1)
              (PresGroup.mul (PresGroup.mul (infTBraidGen 2) (PresGroup.inv (infTBraidGen 2)))
                (PresGroup.inv (infTBraidGen 1)))) := by
          simp only [pg_mul_assoc]
    _ = PresGroup.mul (PresGroup.mul (infTBraidGen 2) (infTBraidGen 0))
            (PresGroup.mul (infTBraidGen 1) (PresGroup.inv (infTBraidGen 1))) := by
          rw [pg_mul_inv, pg_one_mul]
    _ = PresGroup.mul (infTBraidGen 2) (infTBraidGen 0) := by
          rw [pg_mul_inv, pg_mul_one]

private theorem part3 :
    ∃ sh : PresHom (R₁ := InfTBraidRel) (R₂ := InfTBraidRel),
      (∀ i : Nat, sh.toFun (infTBraidGen i) = infTBraidGen (i + 1)) ∧
      let op : InfTernaryBraidGroup → InfTernaryBraidGroup →
               InfTernaryBraidGroup → InfTernaryBraidGroup :=
        fun a b c =>
          PresGroup.mul
            (PresGroup.mul
              (PresGroup.mul a (sh.toFun b))
              (sh.toFun (sh.toFun c)))
            (PresGroup.mul
              (infTBraidGen 0)
              (PresGroup.mul
                (PresGroup.inv (sh.toFun (sh.toFun b)))
                (PresGroup.inv (sh.toFun a))))
      ∀ a b c d e : InfTernaryBraidGroup,
        op a b (op c d e) = op (op a b c) (op a b d) (op a b e) := by
  refine ⟨shiftHom, shiftHom_gen, ?_⟩
  intro op a b c d e
  dsimp only [op]
  let s := shiftHom.toFun
  let mul := @PresGroup.mul Nat InfTBraidRel
  let inv := @PresGroup.inv Nat InfTBraidRel
  let t0 := infTBraidGen 0
  let t1 := infTBraidGen 1
  let t2 := infTBraidGen 2
  have hs_mul : ∀ x y, s (mul x y) = mul (s x) (s y) := shiftHom.map_mul
  have hs_inv : ∀ x, s (inv x) = inv (s x) := pg_hom_inv shiftHom
  have hs_t0 : s t0 = t1 := shiftHom_gen 0
  have hs_t1 : s t1 = t2 := shiftHom_gen 1
  have hmul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z) := pg_mul_assoc
  have hone_mul : ∀ x, mul PresGroup.one x = x := pg_one_mul
  have hmul_one : ∀ x, mul x PresGroup.one = x := pg_mul_one
  have hinv_mul : ∀ x, mul (inv x) x = PresGroup.one := pg_inv_mul
  have hinv_mul_rev : ∀ x y, inv (mul x y) = mul (inv y) (inv x) := pg_inv_mul_rev
  have hcancel2 : ∀ x y, mul (mul (inv y) (inv x)) (mul x y) = PresGroup.one := fun x y => by
    calc
      mul (mul (inv y) (inv x)) (mul x y)
          = mul (inv y) (mul (mul (inv x) x) y) := by simp only [hmul_assoc]
      _ = mul (inv y) y := by rw [hinv_mul, hone_mul]
      _ = PresGroup.one := hinv_mul y
  have hLHS :
      mul (mul (mul a (s b)) (s (s (mul (mul (mul c (s d)) (s (s e)))
          (mul t0 (mul (inv (s (s d))) (inv (s c))))))))
        (mul t0 (mul (inv (s (s b))) (inv (s a)))) =
      mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
        (mul (mul t2 t0) (mul (inv (s (s (s (s d)))))
          (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))) := by
    simp only [hs_mul, hs_inv, hs_t0, hs_t1]
    have hc1 : mul (inv (s (s (s c)))) t0 = mul t0 (inv (s (s (s c)))) :=
      (comm_inv_right t0 (s (s (s c))) (comm_t0_sh3 c)).symm
    have hd1 : mul (inv (s (s (s (s d))))) t0 = mul t0 (inv (s (s (s (s d))))) :=
      (comm_inv_right t0 (s (s (s (s d)))) (comm_t0_sh4 d)).symm
    calc
      mul (mul (mul a (s b)) (mul (mul (mul (s (s c)) (s (s (s d)))) (s (s (s (s e)))))
          (mul t2 (mul (inv (s (s (s (s d))))) (inv (s (s (s c))))))))
        (mul t0 (mul (inv (s (s b))) (inv (s a))))
          = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
              (mul t2 (mul (inv (s (s (s (s d)))))
                (mul (mul (inv (s (s (s c)))) t0)
                  (mul (inv (s (s b))) (inv (s a)))))))))) := by simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
              (mul t2 (mul (mul (inv (s (s (s (s d))))) t0)
                (mul (inv (s (s (s c))))
                  (mul (inv (s (s b))) (inv (s a)))))))))) := by
            rw [hc1]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
              (mul (mul t2 t0) (mul (inv (s (s (s (s d)))))
                (mul (inv (s (s (s c))))
                  (mul (inv (s (s b))) (inv (s a)))))))))) := by
            rw [hd1]; simp only [hmul_assoc]
  have hRHS :
      mul
        (mul
          (mul
            (mul (mul (mul a (s b)) (s (s c))) (mul t0 (mul (inv (s (s b))) (inv (s a)))))
            (s (mul (mul (mul a (s b)) (s (s d))) (mul t0 (mul (inv (s (s b))) (inv (s a)))))))
          (s (s (mul (mul (mul a (s b)) (s (s e))) (mul t0 (mul (inv (s (s b))) (inv (s a))))))))
        (mul t0
          (mul
            (inv (s (s (mul (mul (mul a (s b)) (s (s d))) (mul t0 (mul (inv (s (s b))) (inv (s a))))))))
            (inv (s (mul (mul (mul a (s b)) (s (s c))) (mul t0 (mul (inv (s (s b))) (inv (s a))))))))) =
      mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
        (mul (mul t2 t0) (mul (inv (s (s (s (s d)))))
          (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))) := by
    simp only [hs_mul, hs_inv, hs_t0, hs_t1, hinv_mul_rev]
    have hinv_inv : ∀ x : InfTernaryBraidGroup, inv (inv x) = x := fun x => by
      calc
        inv (inv x) = mul (inv (inv x)) PresGroup.one := (hmul_one _).symm
        _ = mul (inv (inv x)) (mul (inv x) x) := by rw [hinv_mul]
        _ = mul (mul (inv (inv x)) (inv x)) x := (hmul_assoc _ _ _).symm
        _ = x := by rw [hinv_mul, hone_mul]
    simp only [hinv_inv]
    have hP1 :
        mul (mul (mul (mul a (s b)) (s (s c))) (mul t0 (mul (inv (s (s b))) (inv (s a)))))
            (mul (mul (mul (s a) (s (s b))) (s (s (s d))))
              (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a)))))) =
        mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
          (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a))))))))) := by
      calc
        mul (mul (mul (mul a (s b)) (s (s c))) (mul t0 (mul (inv (s (s b))) (inv (s a)))))
            (mul (mul (mul (s a) (s (s b))) (s (s (s d))))
              (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a))))))
            = mul a (mul (s b) (mul (s (s c)) (mul t0
                (mul (mul (mul (inv (s (s b))) (inv (s a))) (mul (s a) (s (s b))))
                  (mul (s (s (s d))) (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a)))))))))) := by
              simp only [hmul_assoc]
        _ = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a))))))))) := by
              rw [hcancel2 (s a) (s (s b)), hone_mul]
    have hP2 :
        mul (mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a))))))))))
            (mul (mul (mul (s (s a)) (s (s (s b)))) (s (s (s (s e)))))
              (mul t2 (mul (inv (s (s (s (s b))))) (inv (s (s (s a))))))) =
        mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
          (mul t1 (mul (s (s (s (s e)))) (mul t2
            (mul (inv (s (s (s (s b))))) (inv (s (s (s a)))))))))))) := by
      calc
        mul (mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (inv (s (s (s b)))) (inv (s (s a))))))))))
            (mul (mul (mul (s (s a)) (s (s (s b)))) (s (s (s (s e)))))
              (mul t2 (mul (inv (s (s (s (s b))))) (inv (s (s (s a)))))))
            = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d))) (mul t1
                (mul (mul (mul (inv (s (s (s b)))) (inv (s (s a)))) (mul (s (s a)) (s (s (s b)))))
                  (mul (s (s (s (s e)))) (mul t2
                    (mul (inv (s (s (s (s b))))) (inv (s (s (s a))))))))))))) := by
              simp only [hmul_assoc]
        _ = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (s (s (s (s e)))) (mul t2
                (mul (inv (s (s (s (s b))))) (inv (s (s (s a)))))))))))) := by
              rw [hcancel2 (s (s a)) (s (s (s b))), hone_mul]
    have hS :
        mul
          (mul (mul (mul (s (s (s a))) (s (s (s (s b))))) (inv t2))
            (mul (inv (s (s (s (s d))))) (mul (inv (s (s (s b)))) (inv (s (s a))))))
          (mul (mul (mul (s (s a)) (s (s (s b)))) (inv t1))
            (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a))))) =
        mul (mul (s (s (s a))) (s (s (s (s b)))))
          (mul (inv t2) (mul (inv (s (s (s (s d)))))
            (mul (inv t1) (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a))))))) := by
      calc
        mul
          (mul (mul (mul (s (s (s a))) (s (s (s (s b))))) (inv t2))
            (mul (inv (s (s (s (s d))))) (mul (inv (s (s (s b)))) (inv (s (s a))))))
          (mul (mul (mul (s (s a)) (s (s (s b)))) (inv t1))
            (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))
            = mul (mul (s (s (s a))) (s (s (s (s b)))))
                (mul (inv t2) (mul (inv (s (s (s (s d)))))
                  (mul (mul (mul (inv (s (s (s b)))) (inv (s (s a)))) (mul (s (s a)) (s (s (s b)))))
                    (mul (inv t1) (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))) := by
              simp only [hmul_assoc]
        _ = mul (mul (s (s (s a))) (s (s (s (s b)))))
              (mul (inv t2) (mul (inv (s (s (s (s d)))))
                (mul (inv t1) (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a))))))) := by
              rw [hcancel2 (s (s a)) (s (s (s b))), hone_mul]
    rw [hP1, hP2, hS]
    have ht0_a : mul (inv (s (s (s a)))) t0 = mul t0 (inv (s (s (s a)))) :=
      (comm_inv_right t0 (s (s (s a))) (comm_t0_sh3 a)).symm
    have ht0_b : mul (inv (s (s (s (s b))))) t0 = mul t0 (inv (s (s (s (s b))))) :=
      (comm_inv_right t0 (s (s (s (s b)))) (comm_t0_sh4 b)).symm
    have ht0_d : mul t0 (s (s (s d))) = mul (s (s (s d))) t0 := comm_t0_sh3 d
    have ht0_e : mul t0 (s (s (s (s e)))) = mul (s (s (s (s e)))) t0 := comm_t0_sh4 e
    have ht1_e : mul t1 (s (s (s (s e)))) = mul (s (s (s (s e)))) t1 := comm_t1_sh4 e
    have ht1i_di : mul (inv (s (s (s (s d))))) (inv t1) = mul (inv t1) (inv (s (s (s (s d))))) :=
      (comm_inv_left t1 (inv (s (s (s (s d)))))
        (comm_inv_right t1 (s (s (s (s d)))) (comm_t1_sh4 d))).symm
    calc
      mul (mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
            (mul t1 (mul (s (s (s (s e)))) (mul t2
              (mul (inv (s (s (s (s b))))) (inv (s (s (s a)))))))))))))
          (mul t0 (mul (mul (s (s (s a))) (s (s (s (s b)))))
            (mul (inv t2) (mul (inv (s (s (s (s d)))))
              (mul (inv t1) (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))
          = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (s (s (s (s e)))) (mul t2
                (mul (inv (s (s (s (s b)))))
                  (mul (mul (inv (s (s (s a)))) t0)
                    (mul (mul (s (s (s a))) (s (s (s (s b)))))
                      (mul (inv t2) (mul (inv (s (s (s (s d)))))
                        (mul (inv t1) (mul (inv (s (s (s c))))
                          (mul (inv (s (s b))) (inv (s a))))))))))))))))) := by
            simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (s (s (s (s e)))) (mul t2
                (mul (mul (inv (s (s (s (s b))))) t0)
                  (mul (mul (inv (s (s (s a)))) (mul (s (s (s a))) (s (s (s (s b))))))
                    (mul (inv t2) (mul (inv (s (s (s (s d)))))
                      (mul (inv t1) (mul (inv (s (s (s c))))
                        (mul (inv (s (s b))) (inv (s a)))))))))))))))) := by
            rw [ht0_a]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul t0 (mul (s (s (s d)))
              (mul t1 (mul (s (s (s (s e)))) (mul t2 (mul t0
                (mul (mul (mul (inv (s (s (s (s b))))) (inv (s (s (s a)))))
                    (mul (s (s (s a))) (s (s (s (s b))))))
                  (mul (inv t2) (mul (inv (s (s (s (s d)))))
                    (mul (inv t1) (mul (inv (s (s (s c))))
                      (mul (inv (s (s b))) (inv (s a)))))))))))))))) := by
            rw [ht0_b]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (mul t0 (s (s (s d))))
              (mul t1 (mul (s (s (s (s e)))) (mul t2 (mul t0
                (mul (inv t2) (mul (mul (inv (s (s (s (s d))))) (inv t1))
                  (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a))))))))))))) := by
            rw [hcancel2 (s (s (s a))) (s (s (s (s b)))), hone_mul]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d)))
              (mul t0 (mul (mul t1 (s (s (s (s e))))) (mul t2 (mul t0
                (mul (inv t2) (mul (inv t1) (mul (inv (s (s (s (s d)))))
                  (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))))))) := by
            rw [ht0_d, ht1i_di]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d)))
              (mul (mul t0 (s (s (s (s e))))) (mul t1 (mul t2 (mul t0
                (mul (inv t2) (mul (inv t1) (mul (inv (s (s (s (s d)))))
                  (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))))))) := by
            rw [ht1_e]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
              (mul (mul t0 (mul t1 (mul t2 (mul t0 (mul (inv t2) (inv t1))))))
                (mul (inv (s (s (s (s d)))))
                  (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))) := by
            rw [ht0_e]; simp only [hmul_assoc]
      _ = mul a (mul (s b) (mul (s (s c)) (mul (s (s (s d))) (mul (s (s (s (s e))))
              (mul (mul t2 t0) (mul (inv (s (s (s (s d)))))
                (mul (inv (s (s (s c)))) (mul (inv (s (s b))) (inv (s a)))))))))) := by
            have hcore : mul t0 (mul t1 (mul t2 (mul t0 (mul (inv t2) (inv t1))))) = mul t2 t0 := inf_core_identity
            rw [hcore]
  exact hLHS.trans hRHS.symm

/-! ### Section 5: Canonical action of `TB_n` on ternary racks -/

private def ternaryRackStepInv {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) : Fin n → X :=
  fun k =>
    if k.val = i then R.invOp (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) (v ⟨i + 2, h⟩)
    else if k.val = i + 1 then v ⟨i, by omega⟩
    else if k.val = i + 2 then v ⟨i + 1, by omega⟩
    else v k

private theorem rackStep_at0 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i) :
    ternaryRackStep R i h v k = v ⟨i + 1, by omega⟩ := by
  unfold ternaryRackStep; rw [if_pos hk]

private theorem rackStep_at1 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i + 1) :
    ternaryRackStep R i h v k = v ⟨i + 2, h⟩ := by
  unfold ternaryRackStep; rw [if_neg (by omega), if_pos hk]

private theorem rackStep_at2 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i + 2) :
    ternaryRackStep R i h v k = R.op (v ⟨i + 1, by omega⟩) (v ⟨i + 2, h⟩) (v ⟨i, by omega⟩) := by
  unfold ternaryRackStep; rw [if_neg (by omega), if_neg (by omega), if_pos hk]

private theorem rackStep_other {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n}
    (h0 : k.val ≠ i) (h1 : k.val ≠ i + 1) (h2 : k.val ≠ i + 2) :
    ternaryRackStep R i h v k = v k := by
  unfold ternaryRackStep; rw [if_neg h0, if_neg h1, if_neg h2]

private theorem rackStepInv_at0 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i) :
    ternaryRackStepInv R i h v k = R.invOp (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) (v ⟨i + 2, h⟩) := by
  unfold ternaryRackStepInv; rw [if_pos hk]

private theorem rackStepInv_at1 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i + 1) :
    ternaryRackStepInv R i h v k = v ⟨i, by omega⟩ := by
  unfold ternaryRackStepInv; rw [if_neg (by omega), if_pos hk]

private theorem rackStepInv_at2 {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n} (hk : k.val = i + 2) :
    ternaryRackStepInv R i h v k = v ⟨i + 1, by omega⟩ := by
  unfold ternaryRackStepInv; rw [if_neg (by omega), if_neg (by omega), if_pos hk]

private theorem rackStepInv_other {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) {k : Fin n}
    (h0 : k.val ≠ i) (h1 : k.val ≠ i + 1) (h2 : k.val ≠ i + 2) :
    ternaryRackStepInv R i h v k = v k := by
  unfold ternaryRackStepInv; rw [if_neg h0, if_neg h1, if_neg h2]

private theorem rackStep_inv_r {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) :
    ternaryRackStep R i h (ternaryRackStepInv R i h v) = v := by
  funext k
  if h0 : k.val = i then
    rw [rackStep_at0 R i h _ h0, rackStepInv_at1 R i h v rfl]
    exact congrArg v (Fin.ext h0.symm)
  else if h1 : k.val = i + 1 then
    rw [rackStep_at1 R i h _ h1, rackStepInv_at2 R i h v rfl]
    exact congrArg v (Fin.ext h1.symm)
  else if h2 : k.val = i + 2 then
    rw [rackStep_at2 R i h _ h2, rackStepInv_at1 R i h v rfl, rackStepInv_at2 R i h v rfl,
        rackStepInv_at0 R i h v rfl, R.op_invOp]
    exact congrArg v (Fin.ext h2.symm)
  else
    rw [rackStep_other R i h _ h0 h1 h2, rackStepInv_other R i h v h0 h1 h2]

private theorem rackStep_inv_l {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 2 < n) (v : Fin n → X) :
    ternaryRackStepInv R i h (ternaryRackStep R i h v) = v := by
  funext k
  if h0 : k.val = i then
    rw [rackStepInv_at0 R i h _ h0, rackStep_at0 R i h v rfl, rackStep_at1 R i h v rfl,
        rackStep_at2 R i h v rfl, R.invOp_op]
    exact congrArg v (Fin.ext h0.symm)
  else if h1 : k.val = i + 1 then
    rw [rackStepInv_at1 R i h _ h1, rackStep_at0 R i h v rfl]
    exact congrArg v (Fin.ext h1.symm)
  else if h2 : k.val = i + 2 then
    rw [rackStepInv_at2 R i h _ h2, rackStep_at1 R i h v rfl]
    exact congrArg v (Fin.ext h2.symm)
  else
    rw [rackStepInv_other R i h _ h0 h1 h2, rackStep_other R i h v h0 h1 h2]

private theorem rackStep_tbraid {X : Type} (R : TernaryRack X) {n : Nat}
    (i : Nat) (h : i + 4 < n) (v : Fin n → X) :
    ternaryRackStep R i (by omega)
      (ternaryRackStep R (i + 1) (by omega)
        (ternaryRackStep R (i + 2) h
          (ternaryRackStep R i (by omega) v))) =
    ternaryRackStep R (i + 2) h
      (ternaryRackStep R i (by omega)
        (ternaryRackStep R (i + 1) (by omega)
          (ternaryRackStep R (i + 2) h v))) := by
  funext k
  if h0 : k.val = i then
    rw [rackStep_at0 R i _ _ h0,
        rackStep_at0 R (i + 1) _ _ rfl,
        rackStep_at0 R (i + 2) h _ rfl,
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R (i + 2) h _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R i _ _ h0,
        rackStep_at0 R (i + 1) _ _ rfl,
        rackStep_at0 R (i + 2) h v rfl]
  else if h1 : k.val = i + 1 then
    rw [rackStep_at1 R i _ _ h1,
        rackStep_at1 R (i + 1) _ _ rfl,
        rackStep_at1 R (i + 2) h _ rfl,
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R (i + 2) h _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at1 R i _ _ h1,
        rackStep_at1 R (i + 1) _ _ rfl,
        rackStep_at1 R (i + 2) h v rfl]
  else if h2 : k.val = i + 2 then
    rw [rackStep_at2 R i _ _ h2,
        rackStep_at0 R (i + 1) _ _ rfl,
        rackStep_at1 R (i + 1) _ _ rfl,
        rackStep_other R (i + 1) _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R (i + 2) h _ rfl,
        rackStep_at1 R (i + 2) h _ rfl,
        rackStep_other R (i + 2) h _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R i _ v rfl,
        rackStep_at0 R (i + 2) h _ h2,
        rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R (i + 1) _ _ rfl,
        rackStep_at0 R (i + 2) h v rfl,
        rackStep_at1 R (i + 2) h v rfl,
        rackStep_other R (i + 2) h v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega)]
  else if h3 : k.val = i + 3 then
    rw [rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R (i + 1) _ _ h3,
        rackStep_at0 R (i + 2) h _ rfl,
        rackStep_at1 R (i + 2) h _ rfl,
        rackStep_other R (i + 2) h _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at1 R i _ v rfl,
        rackStep_at1 R (i + 2) h _ h3,
        rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R (i + 1) _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R (i + 2) h v rfl]
  else if h4 : k.val = i + 4 then
    rw [rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R (i + 1) _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R (i + 2) h _ h4,
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R i _ v rfl,
        rackStep_at2 R (i + 2) h _ h4,
        rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R i _ _ rfl,
        rackStep_at2 R (i + 1) _ _ rfl,
        rackStep_other R (i + 1) _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R (i + 1) _ _ rfl,
        rackStep_at1 R (i + 1) _ _ rfl,
        rackStep_other R (i + 1) _ _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R (i + 2) h v rfl,
        rackStep_at1 R (i + 2) h v rfl,
        rackStep_other R (i + 2) h v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R (i + 2) h v rfl,
        rackStep_other R (i + 2) h v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        R.left_sd]
  else
    rw [rackStep_other R i _ _ h0 h1 h2,
        rackStep_other R (i + 1) _ _ h1 h2 h3,
        rackStep_other R (i + 2) h _ h2 h3 h4,
        rackStep_other R i _ v h0 h1 h2,
        rackStep_other R (i + 2) h _ h2 h3 h4,
        rackStep_other R i _ _ h0 h1 h2,
        rackStep_other R (i + 1) _ _ h1 h2 h3,
        rackStep_other R (i + 2) h v h2 h3 h4]

private theorem rackStep_comm {X : Type} (R : TernaryRack X) {n : Nat}
    (i j : Nat) (hi : i + 2 < n) (hj : j + 2 < n) (hsep : i + 3 ≤ j) (v : Fin n → X) :
    ternaryRackStep R i hi (ternaryRackStep R j hj v) =
    ternaryRackStep R j hj (ternaryRackStep R i hi v) := by
  funext k
  if h0 : k.val = i then
    rw [rackStep_at0 R i hi _ h0,
        rackStep_other R j hj v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R j hj _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R i hi v h0]
  else if h1 : k.val = i + 1 then
    rw [rackStep_at1 R i hi _ h1,
        rackStep_other R j hj v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R j hj _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at1 R i hi v h1]
  else if h2 : k.val = i + 2 then
    rw [rackStep_at2 R i hi _ h2,
        rackStep_other R j hj v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R j hj v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R j hj v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R j hj _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R i hi v h2]
  else if h3 : k.val = j then
    rw [rackStep_other R i hi _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at0 R j hj v h3,
        rackStep_at0 R j hj _ h3,
        rackStep_other R i hi v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega)]
  else if h4 : k.val = j + 1 then
    rw [rackStep_other R i hi _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at1 R j hj v h4,
        rackStep_at1 R j hj _ h4,
        rackStep_other R i hi v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega)]
  else if h5 : k.val = j + 2 then
    rw [rackStep_other R i hi _ (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_at2 R j hj v h5,
        rackStep_at2 R j hj _ h5,
        rackStep_other R i hi v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i hi v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega),
        rackStep_other R i hi v (by (try dsimp); omega) (by (try dsimp); omega) (by (try dsimp); omega)]
  else
    rw [rackStep_other R i hi _ h0 h1 h2,
        rackStep_other R j hj v h3 h4 h5,
        rackStep_other R j hj _ h3 h4 h5,
        rackStep_other R i hi v h0 h1 h2]

private theorem part4 (X : Type) (R : TernaryRack X) (n : Nat) :
    ∃ act : TernaryBraidGroup n → (Fin n → X) → (Fin n → X),
      (∀ v, act PresGroup.one v = v) ∧
      (∀ x y v, act (PresGroup.mul x y) v = act x (act y v)) ∧
      (∀ i (h : i + 2 < n) v, act (tbraidGen i h) v = ternaryRackStep R i h v) := by
  let act : TernaryBraidGroup n → (Fin n → X) → (Fin n → X) :=
    liftMonoid id (fun f g => fun v => f (g v))
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun g => ternaryRackStep R g.1 g.2)
      (fun g => ternaryRackStepInv R g.1 g.2)
      (fun g => funext (rackStep_inv_r R g.1 g.2))
      (fun g => funext (rackStep_inv_l R g.1 g.2))
      (by
        intro u v hr
        cases hr with
        | tbraid i h =>
          funext w
          exact rackStep_tbraid R i h w
        | comm i j hi hj hsep =>
          funext w
          exact rackStep_comm R i j hi hj hsep w)
  refine ⟨act, ?_, ?_, ?_⟩
  · intro v; rfl
  · intro x y v
    exact congrFun (liftMonoid_mul (R := TBraidRel n) _ _ _ _ _ _ _ _ _ _ x y) v
  · intro i h v
    exact congrFun (liftMonoid_gen (R := TBraidRel n) _ _ _ _ _ _ _ _ _ _ ⟨i, h⟩) v

theorem OMA.solution : type_of% @OMA.S_mo_320599.main :=
  ⟨part1, part2, part3, part4⟩
