import OMAStatements.S_mo_71997

/-!
# Proof of MO #71997: Locally free resolution of a coherent sheaf on a smooth projective variety

Complete first-principles proof of `OMA.S_mo_71997.main` using only `Mathlib.Init`:
1. Ring/module arithmetic, homomorphisms, isomorphisms, direct sums, and projectivity of free modules;
2. Schanuel's Lemma via pullback and projective splitting;
3. Generalized Schanuel's Lemma / syzygy dimension shifting and global dimension syzygy theorem;
4. Coherent sheaf locally free resolution of length `n = dim X` via Serre surjections, exact stalks,
   Auslander-Buchsbaum-Serre local global dimension `<= n`, and stalk-free-to-locally-free;
5. Non-vacuous dimension-0 smooth projective variety over `F_2` (with Zorn's Lemma proving
   `HasGlobalDimLe F2Ring 0` for all `F_2`-modules and inductive finite-dimensional kernels);
6. Dimension-1 sharpness (`Z/2Z` over `Z`) and dimension-2 Koszul resolution + non-freeness of
   `(x, y) ⊂ F_2[x, y]`.
-/

open OMA.S_mo_71997

/-! ## Section 1: Basic Ring, Module, Homomorphism, and Projectivity Lemmas -/

private theorem ring_add_zero (R : CommRingData) (a : R.C) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (R : CommRingData) (a : R.C) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_add_left_cancel (R : CommRingData) {a b c : R.C}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, ring_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_mul_zero (R : CommRingData) (a : R.C) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  exact ring_add_left_cancel R h

private theorem ring_mul_one (R : CommRingData) (a : R.C) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem mod_add_zero {R : CommRingData} (M : ModData R) (x : M.C) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_neg_add {R : CommRingData} (M : ModData R) (x : M.C) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem mod_add_left_cancel {R : CommRingData} (M : ModData R) {x y z : M.C}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 : M.add (M.neg x) (M.add x y) = M.add (M.neg x) (M.add x z) :=
    congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, mod_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_smul_zero {R : CommRingData} (M : ModData R) (r : R.C) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel M h

private theorem mod_neg_unique {R : CommRingData} (M : ModData R) {x y : M.C}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel M (x := x)
  rw [h, M.add_neg]

private theorem mod_smul_neg {R : CommRingData} (M : ModData R) (r : R.C) (x : M.C) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply mod_neg_unique M
  rw [← M.smul_add, M.add_neg, mod_smul_zero]

private theorem hom_map_zero {R : CommRingData} {M N : ModData R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero]
  exact mod_add_left_cancel N h

private theorem hom_map_neg {R : CommRingData} {M N : ModData R} (f : ModHom R M N) (x : M.C) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply mod_neg_unique N
  rw [← f.map_add, M.add_neg, hom_map_zero]

private def hom_id {R : CommRingData} (M : ModData R) : ModHom R M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def hom_comp {R : CommRingData} {M N P : ModData R}
    (g : ModHom R N P) (f : ModHom R M N) : ModHom R M P where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

private def iso_refl {R : CommRingData} (M : ModData R) : ModIso R M M where
  toHom := hom_id M
  invHom := hom_id M
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def iso_symm {R : CommRingData} {M N : ModData R} (e : ModIso R M N) : ModIso R N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def iso_trans {R : CommRingData} {M N P : ModData R}
    (e1 : ModIso R M N) (e2 : ModIso R N P) : ModIso R M P where
  toHom := hom_comp e2.toHom e1.toHom
  invHom := hom_comp e1.invHom e2.invHom
  left_inv := fun x => by simp only [hom_comp]; rw [e2.left_inv, e1.left_inv]
  right_inv := fun z => by simp only [hom_comp]; rw [e1.right_inv, e2.right_inv]

private def iso_directSum {R : CommRingData} {M1 M2 N1 N2 : ModData R}
    (e1 : ModIso R M1 M2) (e2 : ModIso R N1 N2) :
    ModIso R (DirectSumMod M1 N1) (DirectSumMod M2 N2) where
  toHom := {
    toFun := fun p => (e1.toHom.toFun p.1, e2.toHom.toFun p.2)
    map_add := fun a b => Prod.ext (e1.toHom.map_add a.1 b.1) (e2.toHom.map_add a.2 b.2)
    map_smul := fun r a => Prod.ext (e1.toHom.map_smul r a.1) (e2.toHom.map_smul r a.2)
  }
  invHom := {
    toFun := fun p => (e1.invHom.toFun p.1, e2.invHom.toFun p.2)
    map_add := fun a b => Prod.ext (e1.invHom.map_add a.1 b.1) (e2.invHom.map_add a.2 b.2)
    map_smul := fun r a => Prod.ext (e1.invHom.map_smul r a.1) (e2.invHom.map_smul r a.2)
  }
  left_inv := fun p => Prod.ext (e1.left_inv p.1) (e2.left_inv p.2)
  right_inv := fun p => Prod.ext (e1.right_inv p.1) (e2.right_inv p.2)

private theorem isProj_of_iso {R : CommRingData} {P Q : ModData R}
    (e : ModIso R P Q) (hP : IsProj R P) : IsProj R Q := by
  intro M N p f hp
  rcases hP M N p (hom_comp f e.toHom) hp with ⟨g, hg⟩
  refine ⟨hom_comp g e.invHom, ?_⟩
  intro y
  simp only [hom_comp] at hg ⊢
  rw [hg (e.invHom.toFun y), e.right_inv]

private theorem isProj_of_retract {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (s : ModHom R Q P) (r : ModHom R P Q)
    (hrs : ∀ x, r.toFun (s.toFun x) = x) : IsProj R Q := by
  intro M N p f hp
  rcases hP M N p (hom_comp f r) hp with ⟨g, hg⟩
  refine ⟨hom_comp g s, ?_⟩
  intro x
  simp only [hom_comp] at hg ⊢
  rw [hg (s.toFun x), hrs x]

private theorem isProj_directSum {R : CommRingData} {P Q : ModData R}
    (hP : IsProj R P) (hQ : IsProj R Q) : IsProj R (DirectSumMod P Q) := by
  intro M N p f hp
  let inl : ModHom R P (DirectSumMod P Q) := {
    toFun := fun x => (x, Q.zero)
    map_add := fun _ _ => Prod.ext rfl (Q.zero_add Q.zero).symm
    map_smul := fun r _ => Prod.ext rfl (mod_smul_zero Q r).symm
  }
  let inr : ModHom R Q (DirectSumMod P Q) := {
    toFun := fun y => (P.zero, y)
    map_add := fun _ _ => Prod.ext (P.zero_add P.zero).symm rfl
    map_smul := fun r _ => Prod.ext (mod_smul_zero P r).symm rfl
  }
  rcases hP M N p (hom_comp f inl) hp with ⟨g1, hg1⟩
  rcases hQ M N p (hom_comp f inr) hp with ⟨g2, hg2⟩
  refine ⟨{
    toFun := fun pq => M.add (g1.toFun pq.1) (g2.toFun pq.2)
    map_add := fun a b => by
      change M.add (g1.toFun (P.add a.1 b.1)) (g2.toFun (Q.add a.2 b.2)) =
        M.add (M.add (g1.toFun a.1) (g2.toFun a.2)) (M.add (g1.toFun b.1) (g2.toFun b.2))
      rw [g1.map_add, g2.map_add]
      rw [M.add_assoc, ← M.add_assoc (g1.toFun b.1), M.add_comm (g1.toFun b.1) (g2.toFun a.2),
        M.add_assoc (g2.toFun a.2), ← M.add_assoc]
    map_smul := fun r a => by
      change M.add (g1.toFun (P.smul r a.1)) (g2.toFun (Q.smul r a.2)) =
        M.smul r (M.add (g1.toFun a.1) (g2.toFun a.2))
      rw [g1.map_smul, g2.map_smul, M.smul_add]
  }, ?_⟩
  intro pq
  rw [p.map_add, hg1 pq.1, hg2 pq.2]
  simp only [hom_comp, inl, inr]
  have hsum : (DirectSumMod P Q).add (pq.1, Q.zero) (P.zero, pq.2) = pq :=
    Prod.ext (mod_add_zero P pq.1) (Q.zero_add pq.2)
  rw [← f.map_add (pq.1, Q.zero) (P.zero, pq.2), hsum]

private theorem isProj_directSum_left {R : CommRingData} {P Q : ModData R}
    (h : IsProj R (DirectSumMod P Q)) : IsProj R P := by
  let s : ModHom R P (DirectSumMod P Q) := {
    toFun := fun x => (x, Q.zero)
    map_add := fun _ _ => Prod.ext rfl (Q.zero_add Q.zero).symm
    map_smul := fun r _ => Prod.ext rfl (mod_smul_zero Q r).symm
  }
  let r : ModHom R (DirectSumMod P Q) P := {
    toFun := fun pq => pq.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  exact isProj_of_retract h s r (fun _ => rfl)

/-- Finite `R`-linear combination `∑_{i < k} u i • v i` inside a module `M`. -/
private def finLinComb {R : CommRingData} (M : ModData R) :
    (k : Nat) → (Fin k → R.C) → (Fin k → M.C) → M.C
  | 0, _, _ => M.zero
  | k + 1, u, v =>
    M.add (finLinComb M k (fun i => u i.castSucc) (fun i => v i.castSucc))
          (M.smul (u (Fin.last k)) (v (Fin.last k)))

private theorem finLinComb_add {R : CommRingData} (M : ModData R) :
    ∀ (k : Nat) (u1 u2 : Fin k → R.C) (v : Fin k → M.C),
      finLinComb M k (fun i => R.add (u1 i) (u2 i)) v =
      M.add (finLinComb M k u1 v) (finLinComb M k u2 v)
  | 0, _, _, _ => (M.zero_add M.zero).symm
  | k + 1, u1, u2, v => by
    simp only [finLinComb]
    rw [finLinComb_add M k (fun i => u1 i.castSucc) (fun i => u2 i.castSucc) (fun i => v i.castSucc),
      M.add_smul]
    rw [M.add_assoc, ← M.add_assoc (finLinComb M k (fun i => u2 i.castSucc) _),
      M.add_comm (finLinComb M k (fun i => u2 i.castSucc) _) (M.smul (u1 (Fin.last k)) _),
      M.add_assoc (M.smul (u1 (Fin.last k)) _), ← M.add_assoc]

private theorem finLinComb_smul {R : CommRingData} (M : ModData R) :
    ∀ (k : Nat) (r : R.C) (u : Fin k → R.C) (v : Fin k → M.C),
      finLinComb M k (fun i => R.mul r (u i)) v = M.smul r (finLinComb M k u v)
  | 0, r, _, _ => (mod_smul_zero M r).symm
  | k + 1, r, u, v => by
    simp only [finLinComb]
    rw [finLinComb_smul M k r (fun i => u i.castSucc) (fun i => v i.castSucc),
      M.mul_smul, M.smul_add]

private theorem finLinComb_map {R : CommRingData} {M N : ModData R} (f : ModHom R M N) :
    ∀ (k : Nat) (u : Fin k → R.C) (v : Fin k → M.C),
      f.toFun (finLinComb M k u v) = finLinComb N k u (fun i => f.toFun (v i))
  | 0, _, _ => hom_map_zero f
  | k + 1, u, v => by
    simp only [finLinComb]
    rw [f.map_add, f.map_smul, finLinComb_map f k (fun i => u i.castSucc) (fun i => v i.castSucc)]

/-- Standard basis vector `e_j` in `FreeMod R k`. -/
private def stdBasis (R : CommRingData) (k : Nat) (j : Fin k) : (FreeMod R k).C :=
  fun i => if i.val = j.val then R.one else R.zero

private theorem finLinComb_stdBasis_aux (R : CommRingData) (n : Nat) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ n) (w : Fin m → R.C),
      (finLinComb (FreeMod R n) m w
        (fun j => stdBasis R n ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)) i =
      if h : i.val < m then w ⟨i.val, h⟩ else R.zero
  | 0, _, _ => by
    dsimp only [finLinComb]
    rw [dif_neg (Nat.not_lt_zero i.val)]; rfl
  | m + 1, hm, w => by
    dsimp only [finLinComb]
    change R.add
      ((finLinComb (FreeMod R n) m (fun j => w j.castSucc)
        (fun j => stdBasis R n ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩)) i)
      (R.mul (w (Fin.last m)) (stdBasis R n ⟨m, hm⟩ i)) =
      if h : i.val < m + 1 then w ⟨i.val, h⟩ else R.zero
    rw [finLinComb_stdBasis_aux R n i m (Nat.le_of_succ_le hm) (fun j => w j.castSucc)]
    cases Nat.decLt i.val m with
    | isTrue hlt =>
      have hlt' : i.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : i.val ≠ m := Nat.ne_of_lt hlt
      rw [dif_pos hlt, dif_pos hlt']
      have hstd : stdBasis R n ⟨m, hm⟩ i = R.zero := if_neg hne
      rw [hstd, ring_mul_zero, ring_add_zero]
      rfl
    | isFalse hge =>
      rw [dif_neg hge]
      cases Nat.decEq i.val m with
      | isTrue heq =>
        have hlt' : i.val < m + 1 := by omega
        rw [dif_pos hlt']
        have hstd : stdBasis R n ⟨m, hm⟩ i = R.one := if_pos heq
        rw [hstd, R.zero_add, ring_mul_one]
        congr 1
        exact Fin.ext heq.symm
      | isFalse hne =>
        have hge' : ¬ (i.val < m + 1) := by omega
        rw [dif_neg hge']
        have hstd : stdBasis R n ⟨m, hm⟩ i = R.zero := if_neg hne
        rw [hstd, ring_mul_zero, R.zero_add]

private theorem finLinComb_stdBasis (R : CommRingData) (k : Nat) (u : Fin k → R.C) :
    finLinComb (FreeMod R k) k u (stdBasis R k) = u := by
  funext i
  have h := finLinComb_stdBasis_aux R k i k (Nat.le_refl k) u
  rw [dif_pos i.isLt] at h
  exact h

/-- Every finite-rank free module `FreeMod R k` is projective. -/
private theorem isProj_freeMod (R : CommRingData) (k : Nat) : IsProj R (FreeMod R k) := by
  intro M N p f hp
  have hpick : ∀ (m : Nat) (t : Fin m → N.C), ∃ v : Fin m → M.C, ∀ j, p.toFun (v j) = t j := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro t
      rcases ih (fun j => t j.castSucc) with ⟨v0, hv0⟩
      rcases hp (t (Fin.last m)) with ⟨vm, hvm⟩
      refine ⟨fun j => if h : j.val < m then v0 ⟨j.val, h⟩ else vm, ?_⟩
      intro j
      dsimp only
      cases Nat.decLt j.val m with
      | isTrue hlt =>
        rw [dif_pos hlt]
        exact hv0 ⟨j.val, hlt⟩
      | isFalse hge =>
        rw [dif_neg hge]
        have heq : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
        rw [heq]; exact hvm
  rcases hpick k (fun j => f.toFun (stdBasis R k j)) with ⟨v, hv⟩
  refine ⟨{
    toFun := fun u => finLinComb M k u v
    map_add := fun u1 u2 => finLinComb_add M k u1 u2 v
    map_smul := fun r u => finLinComb_smul M k r u v
  }, ?_⟩
  intro u
  rw [finLinComb_map p k u v]
  have hfun : (fun j => p.toFun (v j)) = (fun j => f.toFun (stdBasis R k j)) := funext hv
  rw [hfun, ← finLinComb_map f k u (stdBasis R k), finLinComb_stdBasis R k u]

/-! ## Section 2: Schanuel's Lemma -/

/-- Pullback module `P ×_M P' = { (x, y) | p x = p' y }`. -/
private def PullbackMod {R : CommRingData} {P P' M : ModData R}
    (p : ModHom R P M) (p' : ModHom R P' M) : ModData R where
  C := { q : P.C × P'.C // p.toFun q.1 = p'.toFun q.2 }
  zero := ⟨(P.zero, P'.zero), by rw [hom_map_zero, hom_map_zero]⟩
  add := fun a b => ⟨(P.add a.1.1 b.1.1, P'.add a.1.2 b.1.2), by
    rw [p.map_add, p'.map_add, a.2, b.2]⟩
  neg := fun a => ⟨(P.neg a.1.1, P'.neg a.1.2), by
    rw [hom_map_neg, hom_map_neg, a.2]⟩
  smul := fun r a => ⟨(P.smul r a.1.1, P'.smul r a.1.2), by
    rw [p.map_smul, p'.map_smul, a.2]⟩
  add_assoc := fun a b c => Subtype.ext (Prod.ext (P.add_assoc _ _ _) (P'.add_assoc _ _ _))
  add_comm := fun a b => Subtype.ext (Prod.ext (P.add_comm _ _) (P'.add_comm _ _))
  zero_add := fun a => Subtype.ext (Prod.ext (P.zero_add _) (P'.zero_add _))
  add_neg := fun a => Subtype.ext (Prod.ext (P.add_neg _) (P'.add_neg _))
  smul_add := fun r a b => Subtype.ext (Prod.ext (P.smul_add r _ _) (P'.smul_add r _ _))
  add_smul := fun r s a => Subtype.ext (Prod.ext (P.add_smul r s _) (P'.add_smul r s _))
  mul_smul := fun r s a => Subtype.ext (Prod.ext (P.mul_smul r s _) (P'.mul_smul r s _))
  one_smul := fun a => Subtype.ext (Prod.ext (P.one_smul _) (P'.one_smul _))

/-- Splitting isomorphism `K ⊕ P' ≅ P ×_M P'` when `P'` is projective and `0 -> K -> P -> M -> 0` is exact. -/
private theorem pullback_split_left {R : CommRingData} {K P P' M : ModData R}
    (hP' : IsProj R P') (s : SES R K P M) (p' : ModHom R P' M) :
    Nonempty (ModIso R (DirectSumMod K P') (PullbackMod s.p p')) := by
  let pi2 : ModHom R (PullbackMod s.p p') P' := {
    toFun := fun q => q.1.2
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  have hpi2 : IsSurj pi2 := by
    intro y
    rcases s.surj (p'.toFun y) with ⟨x, hx⟩
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  rcases hP' (PullbackMod s.p p') P' pi2 (hom_id P') hpi2 with ⟨sec, hsec⟩
  have hsec2 : ∀ y : P'.C, (sec.toFun y).1.2 = y := fun y => hsec y
  let toH : ModHom R (DirectSumMod K P') (PullbackMod s.p p') := {
    toFun := fun ky => ⟨(P.add (s.i.toFun ky.1) (sec.toFun ky.2).1.1, ky.2), by
      rw [s.p.map_add, s.exact.1 ky.1, M.zero_add]
      have hq := (sec.toFun ky.2).2
      rw [hsec2 ky.2] at hq
      exact hq⟩
    map_add := fun a b => Subtype.ext (Prod.ext (by
      change P.add (s.i.toFun (K.add a.1 b.1)) (sec.toFun (P'.add a.2 b.2)).1.1 =
        P.add (P.add (s.i.toFun a.1) (sec.toFun a.2).1.1) (P.add (s.i.toFun b.1) (sec.toFun b.2).1.1)
      rw [s.i.map_add, sec.map_add]
      change P.add (P.add (s.i.toFun a.1) (s.i.toFun b.1)) (P.add (sec.toFun a.2).1.1 (sec.toFun b.2).1.1) = _
      rw [P.add_assoc, ← P.add_assoc (s.i.toFun b.1), P.add_comm (s.i.toFun b.1) (sec.toFun a.2).1.1,
        P.add_assoc (sec.toFun a.2).1.1, ← P.add_assoc]) rfl)
    map_smul := fun r a => Subtype.ext (Prod.ext (by
      change P.add (s.i.toFun (K.smul r a.1)) (sec.toFun (P'.smul r a.2)).1.1 =
        P.smul r (P.add (s.i.toFun a.1) (sec.toFun a.2).1.1)
      rw [s.i.map_smul, sec.map_smul]
      change P.add (P.smul r (s.i.toFun a.1)) (P.smul r (sec.toFun a.2).1.1) = _
      rw [P.smul_add]) rfl)
  }
  have hex : ∀ q : (PullbackMod s.p p').C,
      ∃ k : K.C, s.i.toFun k = P.add q.1.1 (P.neg (sec.toFun q.1.2).1.1) := by
    intro q
    apply s.exact.2
    rw [s.p.map_add, hom_map_neg, q.2]
    have hq := (sec.toFun q.1.2).2
    rw [hsec2 q.1.2] at hq
    rw [hq, M.add_neg]
  let invK : (PullbackMod s.p p').C → K.C := fun q => Classical.choose (hex q)
  have hinvK : ∀ q, s.i.toFun (invK q) = P.add q.1.1 (P.neg (sec.toFun q.1.2).1.1) :=
    fun q => Classical.choose_spec (hex q)
  let invH : ModHom R (PullbackMod s.p p') (DirectSumMod K P') := {
    toFun := fun q => (invK q, q.1.2)
    map_add := fun a b => Prod.ext (by
      apply s.inj
      change s.i.toFun (invK ((PullbackMod s.p p').add a b)) = s.i.toFun (K.add (invK a) (invK b))
      rw [s.i.map_add, hinvK, hinvK, hinvK]
      change P.add (P.add a.1.1 b.1.1) (P.neg (sec.toFun (P'.add a.1.2 b.1.2)).1.1) =
        P.add (P.add a.1.1 (P.neg (sec.toFun a.1.2).1.1)) (P.add b.1.1 (P.neg (sec.toFun b.1.2).1.1))
      rw [sec.map_add]
      change P.add (P.add a.1.1 b.1.1) (P.neg (P.add (sec.toFun a.1.2).1.1 (sec.toFun b.1.2).1.1)) = _
      have hneg : P.neg (P.add (sec.toFun a.1.2).1.1 (sec.toFun b.1.2).1.1) =
          P.add (P.neg (sec.toFun a.1.2).1.1) (P.neg (sec.toFun b.1.2).1.1) := by
        symm
        apply mod_neg_unique P
        rw [P.add_assoc, ← P.add_assoc (sec.toFun b.1.2).1.1,
          P.add_comm (sec.toFun b.1.2).1.1 (P.neg (sec.toFun a.1.2).1.1),
          P.add_assoc (P.neg (sec.toFun a.1.2).1.1), P.add_neg, mod_add_zero, P.add_neg]
      rw [hneg]
      rw [P.add_assoc, ← P.add_assoc b.1.1, P.add_comm b.1.1 (P.neg (sec.toFun a.1.2).1.1),
        P.add_assoc (P.neg (sec.toFun a.1.2).1.1), ← P.add_assoc]) rfl
    map_smul := fun r a => Prod.ext (by
      apply s.inj
      change s.i.toFun (invK ((PullbackMod s.p p').smul r a)) = s.i.toFun (K.smul r (invK a))
      rw [s.i.map_smul, hinvK, hinvK]
      change P.add (P.smul r a.1.1) (P.neg (sec.toFun (P'.smul r a.1.2)).1.1) =
        P.smul r (P.add a.1.1 (P.neg (sec.toFun a.1.2).1.1))
      rw [sec.map_smul]
      change P.add (P.smul r a.1.1) (P.neg (P.smul r (sec.toFun a.1.2).1.1)) = _
      rw [P.smul_add, mod_smul_neg]) rfl
  }
  exact ⟨{
    toHom := toH
    invHom := invH
    left_inv := fun ky => Prod.ext (by
      apply s.inj
      change s.i.toFun (invK (toH.toFun ky)) = s.i.toFun ky.1
      rw [hinvK]
      change P.add (P.add (s.i.toFun ky.1) (sec.toFun ky.2).1.1) (P.neg (sec.toFun ky.2).1.1) =
        s.i.toFun ky.1
      rw [P.add_assoc, P.add_neg, mod_add_zero]) rfl
    right_inv := fun q => Subtype.ext (Prod.ext (by
      change P.add (s.i.toFun (invK q)) (sec.toFun q.1.2).1.1 = q.1.1
      rw [hinvK, P.add_assoc, mod_neg_add, mod_add_zero]) rfl)
  }⟩

/-- Symmetry isomorphism `P ×_M P' ≅ P' ×_M P`. -/
private def pullback_swap {R : CommRingData} {P P' M : ModData R}
    (p : ModHom R P M) (p' : ModHom R P' M) :
    ModIso R (PullbackMod p p') (PullbackMod p' p) where
  toHom := {
    toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    toFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Schanuel's Lemma: `K ⊕ P' ≅ K' ⊕ P` for two SESs with projective middle terms. -/
private theorem schanuel_lemma (R : CommRingData) (M P P' K K' : ModData R)
    (hP : IsProj R P) (hP' : IsProj R P') (s : SES R K P M) (s' : SES R K' P' M) :
    Nonempty (ModIso R (DirectSumMod K P') (DirectSumMod K' P)) :=
  (pullback_split_left hP' s s'.p).elim (fun e1 =>
    (pullback_split_left hP s' s.p).elim (fun e2 =>
      ⟨iso_trans e1 (iso_trans (pullback_swap s.p s'.p) (iso_symm e2))⟩))

/-! ## Section 3: Generalized Schanuel's Lemma / Syzygy Dimension Shifting -/

private def ses_of_iso_right {R : CommRingData} {K P M N : ModData R}
    (s : SES R K P M) (e : ModIso R M N) : SES R K P N where
  i := s.i
  p := hom_comp e.toHom s.p
  inj := s.inj
  surj := fun y =>
    (s.surj (e.invHom.toFun y)).elim (fun x hx => ⟨x, by
      simp only [hom_comp]; rw [hx, e.right_inv]⟩)
  exact := ⟨fun x => by simp only [hom_comp]; rw [s.exact.1 x, hom_map_zero],
    fun y hy => by
      simp only [hom_comp] at hy
      apply s.exact.2
      have h1 : e.invHom.toFun (e.toHom.toFun (s.p.toFun y)) = e.invHom.toFun N.zero :=
        congrArg e.invHom.toFun hy
      rw [e.left_inv, hom_map_zero] at h1
      exact h1⟩

private def projRes_of_iso {R : CommRingData} {M N : ModData R} {n : Nat}
    (e : ModIso R M N) : ProjRes R M n → ProjRes R N n
  | ProjRes.base hP eP => ProjRes.base hP (iso_trans eP e)
  | ProjRes.step hP s tail => ProjRes.step hP (ses_of_iso_right s e) tail

private def ses_add_proj {R : CommRingData} {K P M Q : ModData R}
    (s : SES R K P M) : SES R K (DirectSumMod P Q) (DirectSumMod M Q) where
  i := {
    toFun := fun k => (s.i.toFun k, Q.zero)
    map_add := fun a b => Prod.ext (s.i.map_add a b) (Q.zero_add Q.zero).symm
    map_smul := fun r a => Prod.ext (s.i.map_smul r a) (mod_smul_zero Q r).symm
  }
  p := {
    toFun := fun pq => (s.p.toFun pq.1, pq.2)
    map_add := fun a b => Prod.ext (s.p.map_add a.1 b.1) rfl
    map_smul := fun r a => Prod.ext (s.p.map_smul r a.1) rfl
  }
  inj := fun x y h => s.inj x y (congrArg Prod.fst h)
  surj := fun mq =>
    (s.surj mq.1).elim (fun x hx => ⟨(x, mq.2), Prod.ext hx rfl⟩)
  exact := ⟨fun k => Prod.ext (s.exact.1 k) rfl,
    fun pq hpq =>
      (s.exact.2 pq.1 (congrArg Prod.fst hpq)).elim (fun k hk =>
        ⟨k, Prod.ext hk (congrArg Prod.snd hpq).symm⟩)⟩

private def projRes_directSum_proj {R : CommRingData} {M Q : ModData R} {n : Nat}
    (hQ : IsProj R Q) : ProjRes R M n → ProjRes R (DirectSumMod M Q) n
  | ProjRes.base hP eP =>
    ProjRes.base (isProj_directSum hP hQ) (iso_directSum eP (iso_refl Q))
  | ProjRes.step hP s tail =>
    ProjRes.step (isProj_directSum hP hQ) (ses_add_proj s) tail

private def partialProjRes_add_proj {R : CommRingData} {M K Q : ModData R} {m : Nat}
    (hQ : IsProj R Q) :
    PartialProjRes R M K (m + 1) → PartialProjRes R (DirectSumMod M Q) K (m + 1)
  | PartialProjRes.step hP s tail =>
    PartialProjRes.step (isProj_directSum hP hQ) (ses_add_proj s) tail

/-- Generalized Schanuel's Lemma (syzygy dimension shifting). -/
private theorem syzygy_proj_of_projRes (R : CommRingData) :
    ∀ (n : Nat) (M K : ModData R),
      ProjRes R M n → PartialProjRes R M K n → IsProj R K
  | 0, _, _, ProjRes.base hP eP, PartialProjRes.base eK =>
    isProj_of_iso (iso_trans eP (iso_symm eK)) hP
  | 1, M, _, ProjRes.step hP' s' (ProjRes.base hK' eK'),
      PartialProjRes.step hP s (PartialProjRes.base eK) =>
    (schanuel_lemma R M _ _ _ _ hP hP' s s').elim (fun eSch =>
      let hK'P : IsProj R (DirectSumMod _ _) :=
        isProj_directSum (isProj_of_iso eK' hK') hP
      let hK1P' : IsProj R (DirectSumMod _ _) :=
        isProj_of_iso (iso_symm eSch) hK'P
      let hK1 : IsProj R _ := isProj_directSum_left hK1P'
      isProj_of_iso (iso_symm eK) hK1)
  | m + 2, M, K, ProjRes.step hP' s' tail', PartialProjRes.step hP s tail =>
    (schanuel_lemma R M _ _ _ _ hP hP' s s').elim (fun eSch =>
      let resSum : ProjRes R (DirectSumMod _ _) (m + 1) :=
        projRes_of_iso (iso_symm eSch) (projRes_directSum_proj hP tail')
      let partSum : PartialProjRes R (DirectSumMod _ _) K (m + 1) :=
        partialProjRes_add_proj hP' tail
      syzygy_proj_of_projRes R (m + 1) _ K resSum partSum)

/-- Global dimension syzygy criterion: if `HasGlobalDimLe R n`, every `n`-th syzygy is projective. -/
private theorem syzygy_proj_of_gldim (R : CommRingData) (n : Nat) (M K : ModData R)
    (hg : HasGlobalDimLe R n) (hp : PartialProjRes R M K n) : IsProj R K :=
  (hg M).elim (fun res => syzygy_proj_of_projRes R n M K res hp)

/-! ## Section 4: Locally Free Resolutions of Coherent Sheaves (MO #71997) -/

/-- An `m`-step partial locally free resolution of a coherent sheaf `F` ending at syzygy `K`. -/
private inductive CohPartialRes {dim : Nat} (X : CohSheafData dim) :
    X.Obj → X.Obj → Nat → Type where
  | base {F : X.Obj} : CohPartialRes X F F 0
  | step {F E K1 K : X.Obj} {m : Nat} (hE : X.IsLocFree E)
      (ses : CohSES X K1 E F) (tail : CohPartialRes X K1 K m) : CohPartialRes X F K (m + 1)

private def cohPartialRes_stalk {dim : Nat} (X : CohSheafData dim) (x : X.Pt) :
    ∀ {F K : X.Obj} {m : Nat},
      CohPartialRes X F K m → PartialProjRes (X.localRing x) (X.stalk x F) (X.stalk x K) m
  | _, _, 0, CohPartialRes.base => PartialProjRes.base (iso_refl _)
  | _, _, _ + 1, CohPartialRes.step hE ses tail =>
    have hProjE : IsProj (X.localRing x) (X.stalk x _) :=
      (X.locFree_stalk_free hE x).elim (fun k hk =>
        hk.elim (fun e => isProj_of_iso (iso_symm e) (isProj_freeMod (X.localRing x) k)))
    PartialProjRes.step hProjE (ses.stalk_ses x) (cohPartialRes_stalk X x tail)

private theorem coh_build_partial {dim : Nat} (X : CohSheafData dim) :
    ∀ (m : Nat) (F : X.Obj), ∃ K : X.Obj, Nonempty (CohPartialRes X F K m)
  | 0, F => ⟨F, ⟨CohPartialRes.base⟩⟩
  | m + 1, F =>
    (X.serre_surj F).elim (fun E hEall =>
      hEall.2.elim (fun p hp =>
        (X.coh_kernel p hp).elim (fun K1 hK1 =>
          hK1.elim (fun i hi =>
            (coh_build_partial X m K1).elim (fun K htail =>
              htail.elim (fun tail =>
                let ses : CohSES X K1 E F := {
                  i := i
                  p := p
                  stalk_ses := fun x => {
                    i := X.stalkMap x i
                    p := X.stalkMap x p
                    inj := (hi x).1
                    surj := hp x
                    exact := (hi x).2
                  }
                  stalk_i_eq := fun _ => rfl
                  stalk_p_eq := fun _ => rfl
                }
                ⟨K, ⟨CohPartialRes.step hEall.1 ses tail⟩⟩))))))

private def cohPartialRes_to_locFreeRes {dim : Nat} (X : CohSheafData dim) :
    ∀ {F K : X.Obj} {m : Nat},
      CohPartialRes X F K m → X.IsLocFree K → LocFreeRes X F m
  | F, _, 0, CohPartialRes.base, hF =>
    LocFreeRes.base hF {
      toHom := X.idHom F
      invHom := X.idHom F
      left_inv := X.id_comp (X.idHom F)
      right_inv := X.id_comp (X.idHom F)
    }
  | _, _, _ + 1, CohPartialRes.step hE ses tail, hK =>
    LocFreeRes.step hE ses (cohPartialRes_to_locFreeRes X tail hK)

/-- Main coherent sheaf theorem (MO #71997): every coherent sheaf on a smooth projective variety
of dimension `n` admits a locally free resolution of length `n`. -/
private theorem coh_locFreeRes (n : Nat) (X : CohSheafData n) (F : X.Obj) :
    Nonempty (LocFreeRes X F n) :=
  (coh_build_partial X n F).elim (fun K htower =>
    htower.elim (fun tower =>
      have hFreeStalk : ∀ x : X.Pt,
          ∃ k : Nat, Nonempty (ModIso (X.localRing x) (X.stalk x K) (FreeMod (X.localRing x) k)) := by
        intro x
        have hProj : IsProj (X.localRing x) (X.stalk x K) :=
          syzygy_proj_of_gldim (X.localRing x) n (X.stalk x F) (X.stalk x K)
            (X.smooth_gldim x) (cohPartialRes_stalk X x tower)
        exact X.local_proj_free x K hProj
      have hLocFreeK : X.IsLocFree K := X.stalk_free_locFree hFreeStalk
      ⟨cohPartialRes_to_locFreeRes X tower hLocFreeK⟩))

/-! ## Section 5: Non-Vacuous Dimension-0 Smooth Projective Variety over `F_2` -/

/-- The finite field `F_2` as a `CommRingData`. -/
private def F2Ring : CommRingData where
  C := Bool
  zero := false
  one := true
  add := xor
  neg := fun b => b
  mul := and
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-- Self-contained Zorn's Lemma (Lewin's proof via well-ordered conforming chains) in `Mathlib.Init`. -/
private theorem zorn_lemma {α : Type} (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (htrans : ∀ x y z, le x y → le y z → le x z)
    (hantisym : ∀ x y, le x y → le y x → x = y)
    (hchain : ∀ c : α → Prop,
      (∀ x y, c x → c y → le x y ∨ le y x) →
      ∃ u, ∀ x, c x → le x u) :
    ∃ m : α, ∀ x, le m x → x = m := by
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ x : α, ∃ y : α, le x y ∧ y ≠ x := by
    intro x
    apply Classical.byContradiction
    intro hmax
    apply hno
    refine ⟨x, fun y hy => Classical.byContradiction (fun hne => hmax ⟨y, hy, hne⟩)⟩
  let next : α → α := fun x => Classical.choose (hstep x)
  have hnext_le : ∀ x, le x (next x) := fun x => (Classical.choose_spec (hstep x)).1
  have hnext_ne : ∀ x, next x ≠ x := fun x => (Classical.choose_spec (hstep x)).2
  let lt : α → α → Prop := fun x y => le x y ∧ x ≠ y
  have hlt_irrefl : ∀ x, ¬ lt x x := fun _ h => h.2 rfl
  have hlt_trans : ∀ x y z, lt x y → lt y z → lt x z := fun x y z h1 h2 =>
    ⟨htrans x y z h1.1 h2.1, fun heq => h1.2 (hantisym x y h1.1 (heq ▸ h2.1))⟩
  let IsChain (c : α → Prop) : Prop := ∀ x y, c x → c y → le x y ∨ le y x
  let ub (c : α → Prop) (hc : IsChain c) : α :=
    next (Classical.choose (hchain c hc))
  have hub_strict : ∀ c (hc : IsChain c) x, c x → lt x (ub c hc) := by
    intro c hc x hx
    have hle0 : le x (Classical.choose (hchain c hc)) := Classical.choose_spec (hchain c hc) x hx
    refine ⟨htrans _ _ _ hle0 (hnext_le _), fun heq => ?_⟩
    have hge : le (next (Classical.choose (hchain c hc))) (Classical.choose (hchain c hc)) := by
      change le (ub c hc) (Classical.choose (hchain c hc))
      rw [← heq]; exact hle0
    exact hnext_ne _ (hantisym _ _ hge (hnext_le _))
  let Conforming (A : α → Prop) : Prop :=
    (∀ S : α → Prop, (∀ x, S x → A x) → (∃ x, S x) → ∃ m, S m ∧ ∀ x, S x → le m x) ∧
    (∀ x, A x → ∀ hc : IsChain (fun a => A a ∧ lt a x), x = ub (fun a => A a ∧ lt a x) hc)
  have hconf_chain : ∀ A, Conforming A → IsChain A := by
    intro A hA x y hx hy
    have hpair : ∃ m, (m = x ∨ m = y) ∧ ∀ z, (z = x ∨ z = y) → le m z :=
      hA.1 (fun z => z = x ∨ z = y) (fun z hz => by rcases hz with rfl | rfl <;> assumption) ⟨x, Or.inl rfl⟩
    rcases hpair with ⟨m, rfl | rfl, hm⟩
    · exact Or.inl (hm y (Or.inr rfl))
    · exact Or.inr (hm x (Or.inl rfl))
  have hconf_init : ∀ A B, Conforming A → Conforming B →
      (∀ x, A x → B x) ∨ (∀ x, B x → A x) := by
    intro A B hA hB
    let D (x : α) : Prop := A x ∧ ¬ B x
    let E (x : α) : Prop := B x ∧ ¬ A x
    rcases Classical.em (∃ x, D x) with hD | hD
    · rcases Classical.em (∃ y, E y) with hE | hE
      · rcases hA.1 D (fun _ h => h.1) hD with ⟨x0, hx0D, hx0min⟩
        rcases hB.1 E (fun _ h => h.1) hE with ⟨y0, hy0E, hy0min⟩
        have hlt_A : ∀ a, A a → lt a x0 → B a := fun a ha hlt =>
          Classical.byContradiction (fun hnb => hlt.2 (hantisym a x0 hlt.1 (hx0min a ⟨ha, hnb⟩)))
        have hlt_B : ∀ b, B b → lt b y0 → A b := fun b hb hlt =>
          Classical.byContradiction (fun hna => hlt.2 (hantisym b y0 hlt.1 (hy0min b ⟨hb, hna⟩)))
        rcases Classical.em (∀ a, A a → lt a x0 → lt a y0) with hsub1 | hsub1
        · rcases Classical.em (∀ b, B b → lt b y0 → lt b x0) with hsub2 | hsub2
          · have hset : (fun a => A a ∧ lt a x0) = (fun b => B b ∧ lt b y0) := by
              funext z; apply propext
              exact ⟨fun h => ⟨hlt_A z h.1 h.2, hsub1 z h.1 h.2⟩,
                     fun h => ⟨hlt_B z h.1 h.2, hsub2 z h.1 h.2⟩⟩
            have hcA : IsChain (fun a => A a ∧ lt a x0) := fun u v hu hv => hconf_chain A hA u v hu.1 hv.1
            have hcB : IsChain (fun b => B b ∧ lt b y0) := fun u v hu hv => hconf_chain B hB u v hu.1 hv.1
            have heq : x0 = y0 := by
              rw [hA.2 x0 hx0D.1 hcA, hB.2 y0 hy0E.1 hcB]
              congr 1
            exact False.elim (hx0D.2 (heq ▸ hy0E.1))
          · have hex : ∃ b, B b ∧ lt b y0 ∧ ¬ lt b x0 :=
              Classical.byContradiction (fun h => hsub2 (fun b hb hlt =>
                Classical.byContradiction (fun hnb => h ⟨b, hb, hlt, hnb⟩)))
            rcases hex with ⟨b, hbB, hby0, hnbx0⟩
            have hbA : A b := hlt_B b hbB hby0
            have hx0le : le x0 b := by
              rcases hconf_chain A hA b x0 hbA hx0D.1 with hle | hle
              · rcases Classical.em (b = x0) with rfl | hne
                · exact hrefl _
                · exact False.elim (hnbx0 ⟨hle, hne⟩)
              · exact hle
            have hminB : ∃ b0, (B b0 ∧ le x0 b0) ∧ ∀ z, (B z ∧ le x0 z) → le b0 z :=
              hB.1 (fun z => B z ∧ le x0 z) (fun _ h => h.1) ⟨b, hbB, hx0le⟩
            rcases hminB with ⟨b0, ⟨hb0B, hx0b0⟩, hb0min⟩
            have hset : (fun a => A a ∧ lt a x0) = (fun z => B z ∧ lt z b0) := by
              funext z; apply propext
              constructor
              · intro ⟨hzA, hzx0⟩
                exact ⟨hlt_A z hzA hzx0, ⟨htrans z x0 b0 hzx0.1 hx0b0,
                  fun heq => hzx0.2 (hantisym z x0 hzx0.1 (heq ▸ hx0b0))⟩⟩
              · intro ⟨hzB, hzb0⟩
                have hzlt_y0 : lt z y0 := hlt_trans z b0 y0 hzb0
                  ⟨htrans b0 b y0 (hb0min b ⟨hbB, hx0le⟩) hby0.1,
                   fun heq => hby0.2 (hantisym b y0 hby0.1 (heq ▸ hb0min b ⟨hbB, hx0le⟩))⟩
                have hzA : A z := hlt_B z hzB hzlt_y0
                have hzx0 : lt z x0 := by
                  rcases hconf_chain A hA z x0 hzA hx0D.1 with hle | hle
                  · exact ⟨hle, fun heq => hx0D.2 (heq ▸ hzB)⟩
                  · exact False.elim (hzb0.2 (hantisym z b0 hzb0.1 (hb0min z ⟨hzB, hle⟩)))
                exact ⟨hzA, hzx0⟩
            have hcA : IsChain (fun a => A a ∧ lt a x0) := fun u v hu hv => hconf_chain A hA u v hu.1 hv.1
            have hcB : IsChain (fun z => B z ∧ lt z b0) := fun u v hu hv => hconf_chain B hB u v hu.1 hv.1
            have heq : x0 = b0 := by
              rw [hA.2 x0 hx0D.1 hcA, hB.2 b0 hb0B hcB]
              congr 1
            exact False.elim (hx0D.2 (heq ▸ hb0B))
        · have hex : ∃ a, A a ∧ lt a x0 ∧ ¬ lt a y0 :=
            Classical.byContradiction (fun h => hsub1 (fun a ha hlt =>
              Classical.byContradiction (fun hna => h ⟨a, ha, hlt, hna⟩)))
          rcases hex with ⟨a, haA, hax0, hnay0⟩
          have haB : B a := hlt_A a haA hax0
          have hy0le : le y0 a := by
            rcases hconf_chain B hB a y0 haB hy0E.1 with hle | hle
            · rcases Classical.em (a = y0) with rfl | hne
              · exact hrefl _
              · exact False.elim (hnay0 ⟨hle, hne⟩)
            · exact hle
          have hminA : ∃ a0, (A a0 ∧ le y0 a0) ∧ ∀ z, (A z ∧ le y0 z) → le a0 z :=
            hA.1 (fun z => A z ∧ le y0 z) (fun _ h => h.1) ⟨a, haA, hy0le⟩
          rcases hminA with ⟨a0, ⟨ha0A, hy0a0⟩, ha0min⟩
          have hset : (fun b => B b ∧ lt b y0) = (fun z => A z ∧ lt z a0) := by
            funext z; apply propext
            constructor
            · intro ⟨hzB, hzy0⟩
              exact ⟨hlt_B z hzB hzy0, ⟨htrans z y0 a0 hzy0.1 hy0a0,
                fun heq => hzy0.2 (hantisym z y0 hzy0.1 (heq ▸ hy0a0))⟩⟩
            · intro ⟨hzA, hza0⟩
              have hzlt_x0 : lt z x0 := hlt_trans z a0 x0 hza0
                ⟨htrans a0 a x0 (ha0min a ⟨haA, hy0le⟩) hax0.1,
                 fun heq => hax0.2 (hantisym a x0 hax0.1 (heq ▸ ha0min a ⟨haA, hy0le⟩))⟩
              have hzB : B z := hlt_A z hzA hzlt_x0
              have hzy0 : lt z y0 := by
                rcases hconf_chain B hB z y0 hzB hy0E.1 with hle | hle
                · exact ⟨hle, fun heq => hy0E.2 (heq ▸ hzA)⟩
                · exact False.elim (hza0.2 (hantisym z a0 hza0.1 (ha0min z ⟨hzA, hle⟩)))
              exact ⟨hzB, hzy0⟩
          have hcB : IsChain (fun b => B b ∧ lt b y0) := fun u v hu hv => hconf_chain B hB u v hu.1 hv.1
          have hcA : IsChain (fun z => A z ∧ lt z a0) := fun u v hu hv => hconf_chain A hA u v hu.1 hv.1
          have heq : y0 = a0 := by
            rw [hB.2 y0 hy0E.1 hcB, hA.2 a0 ha0A hcA]
            congr 1
          exact False.elim (hy0E.2 (heq ▸ ha0A))
      · right; intro x hx; exact Classical.byContradiction (fun hna => hE ⟨x, hx, hna⟩)
    · left; intro x hx; exact Classical.byContradiction (fun hnb => hD ⟨x, hx, hnb⟩)
  have hconf_seg : ∀ A B, Conforming A → Conforming B → (∀ x, A x → B x) →
      ∀ x y, A x → B y → lt y x → A y := by
    intro A B hA hB hsub x y hxA hyB hyx
    apply Classical.byContradiction
    intro hnyA
    have hminB : ∃ y0, (B y0 ∧ ¬ A y0) ∧ ∀ z, (B z ∧ ¬ A z) → le y0 z :=
      hB.1 (fun z => B z ∧ ¬ A z) (fun _ h => h.1) ⟨y, hyB, hnyA⟩
    rcases hminB with ⟨y0, ⟨hy0B, hny0A⟩, hy0min⟩
    have hy0x : lt y0 x := ⟨htrans y0 y x (hy0min y ⟨hyB, hnyA⟩) hyx.1,
      fun heq => hny0A (heq ▸ hxA)⟩
    have hminA : ∃ x0, (A x0 ∧ lt y0 x0) ∧ ∀ z, (A z ∧ lt y0 z) → le x0 z :=
      hA.1 (fun z => A z ∧ lt y0 z) (fun _ h => h.1) ⟨x, hxA, hy0x⟩
    rcases hminA with ⟨x0, ⟨hx0A, hy0x0⟩, hx0min⟩
    have hset : (fun z => A z ∧ lt z x0) = (fun z => B z ∧ lt z y0) := by
      funext z; apply propext
      constructor
      · intro ⟨hzA, hzx0⟩
        have hzB := hsub z hzA
        rcases hconf_chain B hB z y0 hzB hy0B with hle | hle
        · exact ⟨hzB, ⟨hle, fun heq => hny0A (heq ▸ hzA)⟩⟩
        · have hy0z : lt y0 z := ⟨hle, fun heq => hny0A (heq ▸ hzA)⟩
          exact False.elim (hzx0.2 (hantisym z x0 hzx0.1 (hx0min z ⟨hzA, hy0z⟩)))
      · intro ⟨hzB, hzy0⟩
        have hzA : A z := Classical.byContradiction (fun hnzA =>
          hzy0.2 (hantisym z y0 hzy0.1 (hy0min z ⟨hzB, hnzA⟩)))
        exact ⟨hzA, hlt_trans z y0 x0 hzy0 hy0x0⟩
    have hcA : IsChain (fun z => A z ∧ lt z x0) := fun u v hu hv => hconf_chain A hA u v hu.1 hv.1
    have hcB : IsChain (fun z => B z ∧ lt z y0) := fun u v hu hv => hconf_chain B hB u v hu.1 hv.1
    have heq : x0 = y0 := by
      rw [hA.2 x0 hx0A hcA, hB.2 y0 hy0B hcB]
      congr 1
    exact hny0A (heq ▸ hx0A)
  let U (x : α) : Prop := ∃ A, Conforming A ∧ A x
  have hU_conf : Conforming U := by
    constructor
    · intro S hSU ⟨x, hxS⟩
      rcases hSU x hxS with ⟨A, hA, hxA⟩
      rcases hA.1 (fun z => S z ∧ A z) (fun _ h => h.2) ⟨x, hxS, hxA⟩ with ⟨m, ⟨hmS, hmA⟩, hmmin⟩
      refine ⟨m, hmS, fun z hzS => ?_⟩
      rcases hSU z hzS with ⟨B, hB, hzB⟩
      rcases hconf_init A B hA hB with hAB | hBA
      · rcases Classical.em (A z) with hzA | hzA
        · exact hmmin z ⟨hzS, hzA⟩
        · rcases hconf_chain B hB m z (hAB m hmA) hzB with hle | hle
          · exact hle
          · have hlt : lt z m := ⟨hle, fun heq => hzA (heq ▸ hmA)⟩
            exact False.elim (hzA (hconf_seg A B hA hB hAB m z hmA hzB hlt))
      · exact hmmin z ⟨hzS, hBA z hzB⟩
    · intro x ⟨A, hA, hxA⟩ hcU
      have hset : (fun a => U a ∧ lt a x) = (fun a => A a ∧ lt a x) := by
        funext z; apply propext
        constructor
        · intro ⟨⟨B, hB, hzB⟩, hzx⟩
          rcases hconf_init A B hA hB with hAB | hBA
          · exact ⟨hconf_seg A B hA hB hAB x z hxA hzB hzx, hzx⟩
          · exact ⟨hBA z hzB, hzx⟩
        · intro ⟨hzA, hzx⟩
          exact ⟨⟨A, hA, hzA⟩, hzx⟩
      have hcA : IsChain (fun a => A a ∧ lt a x) := fun u v hu hv => hconf_chain A hA u v hu.1 hv.1
      refine (hA.2 x hxA hcA).trans ?_
      congr 1
      exact hset.symm
  have hcU : IsChain U := hconf_chain U hU_conf
  let u : α := ub U hcU
  have hu_gt : ∀ x, U x → lt x u := hub_strict U hcU
  have hu_not_U : ¬ U u := fun hu => hlt_irrefl u (hu_gt u hu)
  let U' (x : α) : Prop := U x ∨ x = u
  have hU'_conf : Conforming U' := by
    constructor
    · intro S hSU' ⟨x, hxS⟩
      rcases Classical.em (∃ y, S y ∧ U y) with hexU | hexU
      · rcases hU_conf.1 (fun y => S y ∧ U y) (fun _ h => h.2) hexU with ⟨m, ⟨hmS, hmU⟩, hmmin⟩
        refine ⟨m, hmS, fun z hzS => ?_⟩
        rcases hSU' z hzS with hzU | rfl
        · exact hmmin z ⟨hzS, hzU⟩
        · exact (hu_gt m hmU).1
      · refine ⟨u, ?_, fun z hzS => ?_⟩
        · rcases hSU' x hxS with hxU | rfl
          · exact False.elim (hexU ⟨x, hxS, hxU⟩)
          · exact hxS
        · rcases hSU' z hzS with hzU | rfl
          · exact False.elim (hexU ⟨z, hzS, hzU⟩)
          · exact hrefl u
    · intro x hxU' hc'
      rcases hxU' with hxU | rfl
      · have hset : (fun a => U' a ∧ lt a x) = (fun a => U a ∧ lt a x) := by
          funext z; apply propext
          constructor
          · intro ⟨hzU', hzx⟩
            rcases hzU' with hzU | rfl
            · exact ⟨hzU, hzx⟩
            · exact False.elim (hlt_irrefl u (hlt_trans u x u hzx (hu_gt x hxU)))
          · intro ⟨hzU, hzx⟩; exact ⟨Or.inl hzU, hzx⟩
        have hcA : IsChain (fun a => U a ∧ lt a x) := fun a b ha hb => hcU a b ha.1 hb.1
        refine (hU_conf.2 x hxU hcA).trans ?_
        congr 1
        exact hset.symm
      · have hset : (fun a => U' a ∧ lt a u) = U := by
          funext z; apply propext
          constructor
          · intro ⟨hzU', hzu⟩
            rcases hzU' with hzU | rfl
            · exact hzU
            · exact False.elim (hlt_irrefl u hzu)
          · intro hzU; exact ⟨Or.inl hzU, hu_gt z hzU⟩
        show u = ub (fun a => U' a ∧ lt a u) hc'
        change ub U hcU = ub (fun a => U' a ∧ lt a u) hc'
        congr 1
        exact hset.symm
  exact hu_not_U ⟨U', hU'_conf, Or.inr rfl⟩

/-- Partial `F_2`-linear lift of `f : M -> N` along `p : A -> N`. -/
private structure F2PartialLift {M A N : ModData F2Ring}
    (p : ModHom F2Ring A N) (f : ModHom F2Ring M N) where
  dom : M.C → Prop
  dom_zero : dom M.zero
  dom_add : ∀ x y, dom x → dom y → dom (M.add x y)
  lift : M.C → A.C
  lift_zero : lift M.zero = A.zero
  lift_add : ∀ x y, dom x → dom y → lift (M.add x y) = A.add (lift x) (lift y)
  lift_out : ∀ x, ¬ dom x → lift x = A.zero
  lift_comm : ∀ x, dom x → p.toFun (lift x) = f.toFun x

private theorem f2_add_self {M : ModData F2Ring} (x : M.C) : M.add x x = M.zero := by
  have h : M.add x x = M.smul (F2Ring.add F2Ring.one F2Ring.one) x := by
    rw [M.add_smul, M.one_smul]
  rw [h]
  change M.smul F2Ring.zero x = M.zero
  have hz : M.add (M.smul F2Ring.zero x) (M.smul F2Ring.zero x) =
      M.add (M.smul F2Ring.zero x) M.zero := by
    rw [← M.add_smul, F2Ring.zero_add, mod_add_zero]
  exact mod_add_left_cancel M hz

private theorem f2_smul_eq {M : ModData F2Ring} (r : Bool) (x : M.C) :
    M.smul r x = if r then x else M.zero := by
  cases r
  · show M.smul F2Ring.zero x = M.zero
    have hz : M.add (M.smul F2Ring.zero x) (M.smul F2Ring.zero x) =
        M.add (M.smul F2Ring.zero x) M.zero := by
      rw [← M.add_smul, F2Ring.zero_add, mod_add_zero]
    exact mod_add_left_cancel M hz
  · exact M.one_smul x

/-- Every `F_2`-module (finite or infinite dimensional) is projective, proved via Zorn's Lemma. -/
private theorem f2_isProj (M : ModData F2Ring) : IsProj F2Ring M := by
  intro A N p f hp
  let le : F2PartialLift p f → F2PartialLift p f → Prop := fun L1 L2 =>
    (∀ x, L1.dom x → L2.dom x) ∧ (∀ x, L1.dom x → L1.lift x = L2.lift x)
  have hrefl : ∀ L, le L L := fun _ => ⟨fun _ h => h, fun _ _ => rfl⟩
  have htrans : ∀ L1 L2 L3, le L1 L2 → le L2 L3 → le L1 L3 := fun _ _ _ h1 h2 =>
    ⟨fun x hx => h2.1 x (h1.1 x hx), fun x hx => (h1.2 x hx).trans (h2.2 x (h1.1 x hx))⟩
  have hantisym : ∀ L1 L2, le L1 L2 → le L2 L1 → L1 = L2 := by
    intro L1 L2 h1 h2
    have hdom : L1.dom = L2.dom := funext (fun x => propext ⟨h1.1 x, h2.1 x⟩)
    have hlift : L1.lift = L2.lift := funext (fun x => by
      rcases Classical.em (L1.dom x) with hx | hx
      · exact h1.2 x hx
      · have hx2 : ¬ L2.dom x := fun h => hx (h2.1 x h)
        rw [L1.lift_out x hx, L2.lift_out x hx2])
    cases L1; cases L2
    simp only at hdom hlift
    subst hdom; subst hlift; rfl
  have hchain : ∀ c : F2PartialLift p f → Prop,
      (∀ L1 L2, c L1 → c L2 → le L1 L2 ∨ le L2 L1) →
      ∃ U, ∀ L, c L → le L U := by
    intro c hc
    rcases Classical.em (∃ L, c L) with hne | hne
    · let Udom (x : M.C) : Prop := ∃ L, c L ∧ L.dom x
      let Ulift (x : M.C) : A.C :=
        @dite A.C (Udom x) (Classical.propDecidable _) (fun hx => (Classical.choose hx).lift x) (fun _ => A.zero)
      have hUval : ∀ L, c L → ∀ x, L.dom x → Ulift x = L.lift x := by
        intro L hL x hx
        have hU : Udom x := ⟨L, hL, hx⟩
        change @dite A.C (Udom x) (Classical.propDecidable _) _ _ = L.lift x
        rw [dif_pos hU]
        have hspec := Classical.choose_spec hU
        rcases hc (Classical.choose hU) L hspec.1 hL with hle | hle
        · exact hle.2 x hspec.2
        · exact (hle.2 x hx).symm
      refine ⟨{
        dom := Udom
        dom_zero := hne.elim (fun L hL => ⟨L, hL, L.dom_zero⟩)
        dom_add := fun x y ⟨L1, hL1, hx1⟩ ⟨L2, hL2, hy2⟩ => by
          rcases hc L1 L2 hL1 hL2 with hle | hle
          · exact ⟨L2, hL2, L2.dom_add x y (hle.1 x hx1) hy2⟩
          · exact ⟨L1, hL1, L1.dom_add x y hx1 (hle.1 y hy2)⟩
        lift := Ulift
        lift_zero := hne.elim (fun L hL => (hUval L hL M.zero L.dom_zero).trans L.lift_zero)
        lift_add := fun x y ⟨L1, hL1, hx1⟩ ⟨L2, hL2, hy2⟩ => by
          rcases hc L1 L2 hL1 hL2 with hle | hle
          · have hx2 := hle.1 x hx1
            have h1 := hUval L2 hL2 (M.add x y) (L2.dom_add x y hx2 hy2)
            have h2 := hUval L2 hL2 x hx2
            have h3 := hUval L2 hL2 y hy2
            rw [h1, h2, h3, L2.lift_add x y hx2 hy2]
          · have hy1 := hle.1 y hy2
            have h1 := hUval L1 hL1 (M.add x y) (L1.dom_add x y hx1 hy1)
            have h2 := hUval L1 hL1 x hx1
            have h3 := hUval L1 hL1 y hy1
            rw [h1, h2, h3, L1.lift_add x y hx1 hy1]
        lift_out := fun x hnx => by
          change @dite A.C (Udom x) (Classical.propDecidable _) _ _ = A.zero
          exact dif_neg hnx
        lift_comm := fun x ⟨L, hL, hx⟩ => by
          rw [hUval L hL x hx]; exact L.lift_comm x hx
      }, fun L hL => ⟨fun x hx => ⟨L, hL, hx⟩, fun x hx => (hUval L hL x hx).symm⟩⟩
    · refine ⟨{
        dom := fun x => x = M.zero
        dom_zero := rfl
        dom_add := fun x y hx hy => by rw [hx, hy, M.zero_add]
        lift := fun _ => A.zero
        lift_zero := rfl
        lift_add := fun _ _ _ _ => (A.zero_add A.zero).symm
        lift_out := fun _ _ => rfl
        lift_comm := fun x hx => by rw [hx, hom_map_zero, hom_map_zero]
      }, fun L hL => False.elim (hne ⟨L, hL⟩)⟩
  rcases zorn_lemma le hrefl htrans hantisym hchain with ⟨Lmax, hmax⟩
  have hfull : ∀ x : M.C, Lmax.dom x := by
    intro x
    apply Classical.byContradiction
    intro hnx
    rcases hp (f.toFun x) with ⟨a, ha⟩
    let dom' (y : M.C) : Prop := Lmax.dom y ∨ Lmax.dom (M.add y x)
    let lift' (y : M.C) : A.C :=
      @ite A.C (Lmax.dom y) (Classical.propDecidable _) (Lmax.lift y)
        (@ite A.C (Lmax.dom (M.add y x)) (Classical.propDecidable _)
          (A.add (Lmax.lift (M.add y x)) a) A.zero)
    have hdisj : ∀ y, Lmax.dom y → ¬ Lmax.dom (M.add y x) := by
      intro y hy hyx
      have hx : M.add y (M.add y x) = x := by rw [← M.add_assoc, f2_add_self, M.zero_add]
      exact hnx (hx ▸ Lmax.dom_add y (M.add y x) hy hyx)
    let hL' : F2PartialLift p f := {
      dom := dom'
      dom_zero := Or.inl Lmax.dom_zero
      dom_add := fun y z hy hz => by
        rcases hy with hy | hyx <;> rcases hz with hz | hzx
        · exact Or.inl (Lmax.dom_add y z hy hz)
        · right
          rw [M.add_assoc]
          exact Lmax.dom_add y (M.add z x) hy hzx
        · right
          have h1 : M.add (M.add y z) x = M.add (M.add y x) z := by
            rw [M.add_assoc, M.add_comm z x, ← M.add_assoc]
          rw [h1]
          exact Lmax.dom_add (M.add y x) z hyx hz
        · left
          have h1 : M.add y z = M.add (M.add y x) (M.add z x) := by
            rw [M.add_assoc, ← M.add_assoc x, M.add_comm x z, M.add_assoc z, f2_add_self, mod_add_zero]
          rw [h1]
          exact Lmax.dom_add (M.add y x) (M.add z x) hyx hzx
      lift := lift'
      lift_zero := by
        dsimp only [lift']
        rw [if_pos Lmax.dom_zero, Lmax.lift_zero]
      lift_add := fun y z hy hz => by
        rcases hy with hy | hyx <;> rcases hz with hz | hzx
        · have hyz := Lmax.dom_add y z hy hz
          dsimp only [lift']
          rw [if_pos hy, if_pos hz, if_pos hyz, Lmax.lift_add y z hy hz]
        · have hnz : ¬ Lmax.dom z := fun h => hdisj z h hzx
          have hyzx : Lmax.dom (M.add (M.add y z) x) := by
            rw [M.add_assoc]; exact Lmax.dom_add y (M.add z x) hy hzx
          have hnyz : ¬ Lmax.dom (M.add y z) := fun h => hdisj (M.add y z) h hyzx
          dsimp only [lift']
          rw [if_pos hy, if_neg hnz, if_pos hzx, if_neg hnyz, if_pos hyzx]
          rw [M.add_assoc, Lmax.lift_add y (M.add z x) hy hzx, A.add_assoc]
        · have hny : ¬ Lmax.dom y := fun h => hdisj y h hyx
          have h1 : M.add (M.add y z) x = M.add (M.add y x) z := by
            rw [M.add_assoc, M.add_comm z x, ← M.add_assoc]
          have hyzx : Lmax.dom (M.add (M.add y z) x) := by
            rw [h1]; exact Lmax.dom_add (M.add y x) z hyx hz
          have hnyz : ¬ Lmax.dom (M.add y z) := fun h => hdisj (M.add y z) h hyzx
          dsimp only [lift']
          rw [if_neg hny, if_pos hyx, if_pos hz, if_neg hnyz, if_pos hyzx]
          rw [h1, Lmax.lift_add (M.add y x) z hyx hz, A.add_assoc, A.add_comm (Lmax.lift z) a, ← A.add_assoc]
        · have hny : ¬ Lmax.dom y := fun h => hdisj y h hyx
          have hnz : ¬ Lmax.dom z := fun h => hdisj z h hzx
          have h1 : M.add y z = M.add (M.add y x) (M.add z x) := by
            rw [M.add_assoc, ← M.add_assoc x, M.add_comm x z, M.add_assoc z, f2_add_self, mod_add_zero]
          have hyz : Lmax.dom (M.add y z) := by
            rw [h1]; exact Lmax.dom_add (M.add y x) (M.add z x) hyx hzx
          dsimp only [lift']
          rw [if_neg hny, if_pos hyx, if_neg hnz, if_pos hzx, if_pos hyz]
          rw [h1, Lmax.lift_add (M.add y x) (M.add z x) hyx hzx]
          rw [A.add_assoc, ← A.add_assoc a, A.add_comm a (Lmax.lift (M.add z x)),
            A.add_assoc (Lmax.lift (M.add z x)) a a, f2_add_self, mod_add_zero]
      lift_out := fun y hny => by
        have h1 : ¬ Lmax.dom y := fun h => hny (Or.inl h)
        have h2 : ¬ Lmax.dom (M.add y x) := fun h => hny (Or.inr h)
        dsimp only [lift']
        rw [if_neg h1, if_neg h2]
      lift_comm := fun y hy => by
        rcases hy with hy | hyx
        · dsimp only [lift']
          rw [if_pos hy, Lmax.lift_comm y hy]
        · have hny : ¬ Lmax.dom y := fun h => hdisj y h hyx
          dsimp only [lift']
          rw [if_neg hny, if_pos hyx]
          rw [p.map_add, Lmax.lift_comm (M.add y x) hyx, ha, f.map_add, N.add_assoc, f2_add_self, mod_add_zero]
    }
    have hle : le Lmax hL' := ⟨fun y hy => Or.inl hy, fun y hy => by
      dsimp only [hL', lift']; rw [if_pos hy]⟩
    have heq : hL' = Lmax := hmax hL' hle
    have hxdom' : hL'.dom x := Or.inr (by rw [f2_add_self]; exact Lmax.dom_zero)
    rw [heq] at hxdom'
    exact hnx hxdom'
  refine ⟨{
    toFun := Lmax.lift
    map_add := fun x y => Lmax.lift_add x y (hfull x) (hfull y)
    map_smul := fun (r : Bool) x => by
      rw [f2_smul_eq, f2_smul_eq]
      cases r
      · exact Lmax.lift_zero
      · rfl
  }, fun x => Lmax.lift_comm x (hfull x)⟩

private theorem f2_gldim_zero : HasGlobalDimLe F2Ring 0 :=
  fun M => ⟨ProjRes.base (f2_isProj M) (iso_refl M)⟩

/-- Constructive kernel basis for any `F_2`-linear map `FreeMod F2Ring d1 -> FreeMod F2Ring d2`. -/
private theorem f2_free_kernel (d2 : Nat) :
    ∀ (d1 : Nat) (p : ModHom F2Ring (FreeMod F2Ring d1) (FreeMod F2Ring d2)),
      ∃ (k : Nat) (i : ModHom F2Ring (FreeMod F2Ring k) (FreeMod F2Ring d1)),
        IsInj i ∧ IsExact i p
  | 0, p =>
    ⟨0, hom_id (FreeMod F2Ring 0),
      fun _ _ _ => funext (fun j => Fin.elim0 j),
      ⟨fun x => by
        have hx : x = (FreeMod F2Ring 0).zero := funext (fun j => Fin.elim0 j)
        rw [hx]; exact hom_map_zero p,
       fun y _ => ⟨y, rfl⟩⟩⟩
  | d1 + 1, p => by
    let emb : ModHom F2Ring (FreeMod F2Ring d1) (FreeMod F2Ring (d1 + 1)) := {
      toFun := fun u j => if h : j.val < d1 then u ⟨j.val, h⟩ else false
      map_add := fun u v => funext (fun j => by
        change (if h : j.val < d1 then xor (u ⟨j.val, h⟩) (v ⟨j.val, h⟩) else false) =
          xor (if h : j.val < d1 then u ⟨j.val, h⟩ else false)
              (if h : j.val < d1 then v ⟨j.val, h⟩ else false)
        split <;> simp [*])
      map_smul := fun (r : Bool) u => funext (fun j => by
        change (if h : j.val < d1 then (r && u ⟨j.val, h⟩) else false) =
          (r && (if h : j.val < d1 then u ⟨j.val, h⟩ else false))
        split <;> simp [*])
    }
    have hemb_last : ∀ u, emb.toFun u (Fin.last d1) = false := fun u => by
      dsimp only [emb, Fin.last]
      exact dif_neg (Nat.lt_irrefl d1)
    have hemb_cast : ∀ u (j : Fin d1), emb.toFun u j.castSucc = u j := fun u j => by
      dsimp only [emb, Fin.castSucc]
      exact dif_pos j.isLt
    let p0 : ModHom F2Ring (FreeMod F2Ring d1) (FreeMod F2Ring d2) := hom_comp p emb
    rcases f2_free_kernel d2 d1 p0 with ⟨k0, i0, hi0_inj, hi0_ex⟩
    let elast : (FreeMod F2Ring (d1 + 1)).C := stdBasis F2Ring (d1 + 1) (Fin.last d1)
    have helast_last : elast (Fin.last d1) = true := if_pos rfl
    rcases Classical.em (∃ u0 : (FreeMod F2Ring d1).C, p0.toFun u0 = p.toFun elast) with hex | hex
    · rcases hex with ⟨u0, hu0⟩
      let v : (FreeMod F2Ring (d1 + 1)).C := (FreeMod F2Ring (d1 + 1)).add (emb.toFun u0) elast
      have hv_ker : p.toFun v = (FreeMod F2Ring d2).zero := by
        rw [p.map_add]
        change (FreeMod F2Ring d2).add (p0.toFun u0) (p.toFun elast) = (FreeMod F2Ring d2).zero
        rw [hu0]
        exact f2_add_self (p.toFun elast)
      have hv_last : v (Fin.last d1) = true := by
        change xor (emb.toFun u0 (Fin.last d1)) (elast (Fin.last d1)) = true
        rw [hemb_last, helast_last]; rfl
      let i : ModHom F2Ring (FreeMod F2Ring (k0 + 1)) (FreeMod F2Ring (d1 + 1)) := {
        toFun := fun c =>
          (FreeMod F2Ring (d1 + 1)).add
            (emb.toFun (i0.toFun (fun j => c j.castSucc)))
            ((FreeMod F2Ring (d1 + 1)).smul (c (Fin.last k0)) v)
        map_add := fun c1 c2 => by
          let a1 : (FreeMod F2Ring k0).C := fun j => c1 j.castSucc
          let a2 : (FreeMod F2Ring k0).C := fun j => c2 j.castSucc
          change (FreeMod F2Ring (d1 + 1)).add (emb.toFun (i0.toFun ((FreeMod F2Ring k0).add a1 a2)))
            ((FreeMod F2Ring (d1 + 1)).smul (F2Ring.add (c1 (Fin.last k0)) (c2 (Fin.last k0))) v) = _
          rw [i0.map_add a1 a2, emb.map_add]
          change (FreeMod F2Ring (d1 + 1)).add
            ((FreeMod F2Ring (d1 + 1)).add (emb.toFun (i0.toFun (fun j => c1 j.castSucc)))
              (emb.toFun (i0.toFun (fun j => c2 j.castSucc))))
            ((FreeMod F2Ring (d1 + 1)).smul (F2Ring.add (c1 (Fin.last k0)) (c2 (Fin.last k0))) v) = _
          rw [(FreeMod F2Ring (d1 + 1)).add_smul]
          rw [(FreeMod F2Ring (d1 + 1)).add_assoc,
            ← (FreeMod F2Ring (d1 + 1)).add_assoc (emb.toFun (i0.toFun (fun j => c2 j.castSucc))),
            (FreeMod F2Ring (d1 + 1)).add_comm (emb.toFun (i0.toFun (fun j => c2 j.castSucc)))
              ((FreeMod F2Ring (d1 + 1)).smul (c1 (Fin.last k0)) v),
            (FreeMod F2Ring (d1 + 1)).add_assoc ((FreeMod F2Ring (d1 + 1)).smul (c1 (Fin.last k0)) v),
            ← (FreeMod F2Ring (d1 + 1)).add_assoc]
        map_smul := fun r c => by
          let a : (FreeMod F2Ring k0).C := fun j => c j.castSucc
          change (FreeMod F2Ring (d1 + 1)).add (emb.toFun (i0.toFun ((FreeMod F2Ring k0).smul r a)))
            ((FreeMod F2Ring (d1 + 1)).smul (F2Ring.mul r (c (Fin.last k0))) v) = _
          rw [i0.map_smul r a, emb.map_smul]
          change (FreeMod F2Ring (d1 + 1)).add
            ((FreeMod F2Ring (d1 + 1)).smul r (emb.toFun (i0.toFun (fun j => c j.castSucc))))
            ((FreeMod F2Ring (d1 + 1)).smul (F2Ring.mul r (c (Fin.last k0))) v) = _
          rw [(FreeMod F2Ring (d1 + 1)).mul_smul, ← (FreeMod F2Ring (d1 + 1)).smul_add]
      }
      refine ⟨k0 + 1, i, ?_, ?_, ?_⟩
      · intro c1 c2 heq
        have hlast : c1 (Fin.last k0) = c2 (Fin.last k0) := by
          have h := congrFun heq (Fin.last d1)
          change xor (emb.toFun (i0.toFun (fun j => c1 j.castSucc)) (Fin.last d1))
            ((c1 (Fin.last k0) : Bool) && (v (Fin.last d1) : Bool)) =
            xor (emb.toFun (i0.toFun (fun j => c2 j.castSucc)) (Fin.last d1))
            ((c2 (Fin.last k0) : Bool) && (v (Fin.last d1) : Bool)) at h
          rw [hemb_last, hemb_last, hv_last] at h
          cases hc1 : (c1 (Fin.last k0) : Bool) <;> cases hc2 : (c2 (Fin.last k0) : Bool)
          · rfl
          · rw [hc1, hc2] at h; cases h
          · rw [hc1, hc2] at h; cases h
          · rfl
        have hinit : (fun j : Fin k0 => c1 j.castSucc) = (fun j : Fin k0 => c2 j.castSucc) := by
          apply hi0_inj
          funext j
          have h := congrFun heq j.castSucc
          change xor (emb.toFun (i0.toFun (fun t => c1 t.castSucc)) j.castSucc)
            ((c1 (Fin.last k0) : Bool) && (v j.castSucc : Bool)) =
            xor (emb.toFun (i0.toFun (fun t => c2 t.castSucc)) j.castSucc)
            ((c2 (Fin.last k0) : Bool) && (v j.castSucc : Bool)) at h
          rw [hlast, hemb_cast, hemb_cast] at h
          cases ha : (i0.toFun (fun t => c1 t.castSucc) j : Bool) <;>
            cases hb : (i0.toFun (fun t => c2 t.castSucc) j : Bool) <;>
            cases hc : ((c2 (Fin.last k0) : Bool) && (v j.castSucc : Bool)) <;>
            (try rfl) <;> (rw [ha, hb, hc] at h; cases h)
        funext j
        cases Nat.decLt j.val k0 with
        | isTrue hlt => exact congrFun hinit ⟨j.val, hlt⟩
        | isFalse hge =>
          have hjk : j.val = k0 := by omega
          have hj : j = Fin.last k0 := Fin.ext hjk
          rw [hj]; exact hlast
      · intro c
        dsimp only [i]
        rw [p.map_add, p.map_smul, hv_ker, mod_smul_zero]
        have hz : p0.toFun (i0.toFun (fun j => c j.castSucc)) = (FreeMod F2Ring d2).zero :=
          hi0_ex.1 (fun j => c j.castSucc)
        change (FreeMod F2Ring d2).add (p0.toFun (i0.toFun (fun j => c j.castSucc)))
          (FreeMod F2Ring d2).zero = (FreeMod F2Ring d2).zero
        rw [hz, mod_add_zero]
      · intro w hw
        let b : Bool := w (Fin.last d1)
        let w' : (FreeMod F2Ring (d1 + 1)).C :=
          (FreeMod F2Ring (d1 + 1)).add w ((FreeMod F2Ring (d1 + 1)).smul b v)
        have hw'_last : w' (Fin.last d1) = false := by
          change xor (w (Fin.last d1) : Bool) (b && (v (Fin.last d1) : Bool)) = false
          rw [hv_last]
          change xor b (b && true) = false
          cases b <;> rfl
        let u : (FreeMod F2Ring d1).C := fun j => w' j.castSucc
        have hu_eq : emb.toFun u = w' := funext (fun j => by
          cases Nat.decLt j.val d1 with
          | isTrue hlt =>
            exact dif_pos hlt
          | isFalse hge =>
            have hjd : j.val = d1 := by omega
            have hj : j = Fin.last d1 := Fin.ext hjd
            rw [hj, hw'_last, hemb_last])
        have hp0u : p0.toFun u = (FreeMod F2Ring d2).zero := by
          change p.toFun (emb.toFun u) = (FreeMod F2Ring d2).zero
          rw [hu_eq, p.map_add, hw, p.map_smul, hv_ker, mod_smul_zero, (FreeMod F2Ring d2).zero_add]
        rcases hi0_ex.2 u hp0u with ⟨c0, hc0⟩
        refine ⟨fun j => if h : j.val < k0 then c0 ⟨j.val, h⟩ else b, ?_⟩
        have hc0eq : (fun j : Fin k0 => (if h : j.castSucc.val < k0 then c0 ⟨j.castSucc.val, h⟩ else b)) = c0 := by
          funext j; exact dif_pos j.isLt
        have hlast_eq : (if h : (Fin.last k0).val < k0 then c0 ⟨(Fin.last k0).val, h⟩ else b) = b := by
          exact dif_neg (Nat.lt_irrefl k0)
        dsimp only [i]
        rw [hc0eq, hlast_eq, hc0, hu_eq]
        change (FreeMod F2Ring (d1 + 1)).add
          ((FreeMod F2Ring (d1 + 1)).add w ((FreeMod F2Ring (d1 + 1)).smul b v))
          ((FreeMod F2Ring (d1 + 1)).smul b v) = w
        rw [(FreeMod F2Ring (d1 + 1)).add_assoc, f2_add_self, mod_add_zero]
    · let i : ModHom F2Ring (FreeMod F2Ring k0) (FreeMod F2Ring (d1 + 1)) := hom_comp emb i0
      refine ⟨k0, i, ?_, ?_, ?_⟩
      · intro c1 c2 heq
        apply hi0_inj
        funext j
        have h := congrFun heq j.castSucc
        change emb.toFun (i0.toFun c1) j.castSucc = emb.toFun (i0.toFun c2) j.castSucc at h
        rw [hemb_cast, hemb_cast] at h
        exact h
      · intro c; exact hi0_ex.1 c
      · intro w hw
        have hlast : w (Fin.last d1) = false := by
          apply Classical.byContradiction
          intro hne
          have htrue : (w (Fin.last d1) : Bool) = true := by
            cases hw' : (w (Fin.last d1) : Bool)
            · exact False.elim (hne hw')
            · rfl
          let u0 : (FreeMod F2Ring d1).C := fun j => w j.castSucc
          have hw_decomp : w = (FreeMod F2Ring (d1 + 1)).add (emb.toFun u0) elast := funext (fun j => by
            cases Nat.decLt j.val d1 with
            | isTrue hlt =>
              change (w j : Bool) = xor (emb.toFun u0 j : Bool) (elast j : Bool)
              have h1 : emb.toFun u0 j = w j := dif_pos hlt
              have h2 : (elast j : Bool) = false := if_neg (Nat.ne_of_lt hlt)
              rw [h1, h2]; cases (w j : Bool) <;> rfl
            | isFalse hge =>
              have hjd : j.val = d1 := by omega
              have hj : j = Fin.last d1 := Fin.ext hjd
              rw [hj]
              change (w (Fin.last d1) : Bool) = xor (emb.toFun u0 (Fin.last d1) : Bool) (elast (Fin.last d1) : Bool)
              rw [htrue, hemb_last, helast_last]; rfl)
          rw [hw_decomp, p.map_add] at hw
          have hp0eq : p0.toFun u0 = p.toFun elast := by
            have h1 : (FreeMod F2Ring d2).add (p0.toFun u0) (p.toFun elast) = (FreeMod F2Ring d2).zero := hw
            have h2 := congrArg (fun t => (FreeMod F2Ring d2).add t (p.toFun elast)) h1
            rw [(FreeMod F2Ring d2).add_assoc, f2_add_self, mod_add_zero, (FreeMod F2Ring d2).zero_add] at h2
            exact h2
          exact hex ⟨u0, hp0eq⟩
        let u : (FreeMod F2Ring d1).C := fun j => w j.castSucc
        have hu_eq : emb.toFun u = w := funext (fun j => by
          cases Nat.decLt j.val d1 with
          | isTrue hlt => exact dif_pos hlt
          | isFalse hge =>
            have hjd : j.val = d1 := by omega
            have hj : j = Fin.last d1 := Fin.ext hjd
            rw [hj, hlast, hemb_last])
        have hp0u : p0.toFun u = (FreeMod F2Ring d2).zero := by
          change p.toFun (emb.toFun u) = (FreeMod F2Ring d2).zero
          rw [hu_eq, hw]
        rcases hi0_ex.2 u hp0u with ⟨c0, hc0⟩
        exact ⟨c0, by change emb.toFun (i0.toFun c0) = w; rw [hc0, hu_eq]⟩

/-- Non-vacuous dimension-0 smooth projective variety `Spec(F_2)` (`CohSheafData 0`). -/
private def f2PointVariety : CohSheafData 0 where
  Obj := Nat
  Hom := fun d1 d2 => ModHom F2Ring (FreeMod F2Ring d1) (FreeMod F2Ring d2)
  idHom := fun d => hom_id (FreeMod F2Ring d)
  comp := fun g f => hom_comp g f
  id_comp := fun {_ _} f => by cases f; rfl
  IsLocFree := fun _ => True
  Pt := Unit
  localRing := fun _ => F2Ring
  stalk := fun _ d => FreeMod F2Ring d
  stalkMap := fun _ {_ _} f => f
  stalk_id := fun _ _ _ => rfl
  stalk_comp := fun _ {_ _ _} _ _ _ => rfl
  locFree_stalk_free := fun _ _ => ⟨_, ⟨iso_refl _⟩⟩
  stalk_free_locFree := fun _ => trivial
  serre_surj := fun d => ⟨d, trivial, hom_id (FreeMod F2Ring d), fun _ y => ⟨y, rfl⟩⟩
  coh_kernel := fun {d1 d2} p _ =>
    (f2_free_kernel d2 d1 p).elim (fun k hk =>
      hk.elim (fun i hi => ⟨k, i, fun _ => hi⟩))
  smooth_gldim := fun _ => f2_gldim_zero
  local_proj_free := fun _ d _ => ⟨d, ⟨iso_refl _⟩⟩

/-! ## Section 6: Dimension-1 Sharpness Witness (`Z/2Z` over `Z`) -/

private def intMod2Hom : ModHom IntRing (FreeMod IntRing 1) ZMod2Mod where
  toFun := fun u =>
    let a : Int := u ⟨0, Nat.zero_lt_one⟩
    !(a % 2 == 0)
  map_add := fun u v => by
    let a : Int := u ⟨0, Nat.zero_lt_one⟩
    let b : Int := v ⟨0, Nat.zero_lt_one⟩
    change (!((a + b) % 2 == 0)) = xor (!(a % 2 == 0)) (!(b % 2 == 0))
    have hmod : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by
      have h0 := Int.emod_nonneg a (by decide : (2 : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos a (by decide : (0 : Int) < 2)
      omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by
      have h0 := Int.emod_nonneg b (by decide : (2 : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos b (by decide : (0 : Int) < 2)
      omega
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hs : (a + b) % 2 = 0 := by rw [hmod, ha, hb]; rfl
      simp [ha, hb, hs]
    · have hs : (a + b) % 2 = 1 := by rw [hmod, ha, hb]; rfl
      simp [ha, hb, hs]
    · have hs : (a + b) % 2 = 1 := by rw [hmod, ha, hb]; rfl
      simp [ha, hb, hs]
    · have hs : (a + b) % 2 = 0 := by rw [hmod, ha, hb]; rfl
      simp [ha, hb, hs]
  map_smul := fun (r : Int) u => by
    let a : Int := u ⟨0, Nat.zero_lt_one⟩
    change (!((r * a) % 2 == 0)) = if r % 2 == 0 then false else !(a % 2 == 0)
    have hmod : (r * a) % 2 = ((r % 2) * (a % 2)) % 2 := Int.mul_emod r a 2
    have hr : r % 2 = 0 ∨ r % 2 = 1 := by
      have h0 := Int.emod_nonneg r (by decide : (2 : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos r (by decide : (0 : Int) < 2)
      omega
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by
      have h0 := Int.emod_nonneg a (by decide : (2 : Int) ≠ 0)
      have h1 := Int.emod_lt_of_pos a (by decide : (0 : Int) < 2)
      omega
    rcases hr with hr | hr <;> rcases ha with ha | ha
    · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
      simp [hr, hm]
    · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
      simp [hr, hm]
    · have hm : (r * a) % 2 = 0 := by rw [hmod, hr, ha]; rfl
      simp [hr, ha, hm]
    · have hm : (r * a) % 2 = 1 := by rw [hmod, hr, ha]; rfl
      simp [hr, ha, hm]

private theorem zmod2_projRes_1 : Nonempty (ProjRes IntRing ZMod2Mod 1) := by
  let mul2 : ModHom IntRing (FreeMod IntRing 1) (FreeMod IntRing 1) := {
    toFun := fun u i => Int.mul 2 (u i : Int)
    map_add := fun u v => funext (fun i => Int.mul_add 2 (u i : Int) (v i : Int))
    map_smul := fun (r : Int) u => funext (fun i => by
      let a : Int := u i
      change (2 : Int) * (r * a) = r * ((2 : Int) * a)
      rw [← Int.mul_assoc, Int.mul_comm (2 : Int) r, Int.mul_assoc])
  }
  have hses : SES IntRing (FreeMod IntRing 1) (FreeMod IntRing 1) ZMod2Mod := {
    i := mul2
    p := intMod2Hom
    inj := fun u v h => funext (fun j => by
      let a : Int := u j
      let b : Int := v j
      have hj : (2 : Int) * a = (2 : Int) * b := congrFun h j
      change a = b
      omega)
    surj := fun b => by
      cases b
      · exact ⟨fun _ => (0 : Int), rfl⟩
      · exact ⟨fun _ => (1 : Int), rfl⟩
    exact := ⟨fun u => by
        let a : Int := u ⟨0, Nat.zero_lt_one⟩
        change (!(((2 : Int) * a) % 2 == 0)) = false
        have h : ((2 : Int) * a) % 2 = 0 := Int.mul_emod_right 2 a
        rw [h]; rfl,
      fun u hu => by
        let a : Int := u ⟨0, Nat.zero_lt_one⟩
        change (!(a % 2 == 0)) = false at hu
        have hrem : a % 2 = 0 := by
          cases h : (a % 2 == 0)
          · rw [h] at hu; cases hu
          · exact beq_iff_eq.mp h
        refine ⟨fun _ => (a / 2 : Int), funext (fun j => ?_)⟩
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hj]
        change (2 : Int) * (a / 2) = a
        omega⟩
  }
  exact ⟨ProjRes.step (isProj_freeMod IntRing 1) hses
    (ProjRes.base (isProj_freeMod IntRing 1) (iso_refl _))⟩

private theorem zmod2_not_proj : ¬ IsProj IntRing ZMod2Mod := by
  intro hproj
  have hsurj : IsSurj intMod2Hom := fun b => by
    cases b
    · exact ⟨fun _ => (0 : Int), rfl⟩
    · exact ⟨fun _ => (1 : Int), rfl⟩
  rcases hproj (FreeMod IntRing 1) ZMod2Mod intMod2Hom (hom_id ZMod2Mod) hsurj with ⟨g, hg⟩
  have h2 : g.toFun (ZMod2Mod.smul (2 : Int) true) = (FreeMod IntRing 1).smul (2 : Int) (g.toFun true) :=
    g.map_smul (2 : Int) true
  have hzero : ZMod2Mod.smul (2 : Int) true = ZMod2Mod.zero := rfl
  rw [hzero, hom_map_zero] at h2
  let n : Int := g.toFun true ⟨0, Nat.zero_lt_one⟩
  have hn : (0 : Int) = (2 : Int) * n := congrFun h2 ⟨0, Nat.zero_lt_one⟩
  have hn0 : n = 0 := by omega
  have htrue := hg true
  change (!(n % 2 == 0)) = true at htrue
  rw [hn0] at htrue
  cases htrue

/-! ## Section 7: Dimension-2 Koszul Resolution and Sharpness over `F_2[x, y]` -/

private theorem poly2_ext {p q : Poly2} (h : ∀ i j, p.coeff i j = q.coeff i j) : p = q := by
  cases p; cases q
  have hc : _ = _ := funext (fun i => funext (fun j => h i j))
  subst hc; rfl

private theorem foldXor_eq_false_p (m : Nat) (f : Nat → Bool) (hf : ∀ k, k < m → f k = false) :
    foldXor m f = false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor, ih (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
    rfl

private theorem foldXor_delta0_p (n : Nat) (f : Nat → Bool) :
    foldXor (n + 1) (fun k => (k == 0) && f k) = f 0 := by
  induction n with
  | zero => simp only [foldXor]; cases f 0 <;> rfl
  | succ n ih =>
    change xor (foldXor (n + 1) (fun k => (k == 0) && f k)) (((n + 1) == 0) && f (n + 1)) = f 0
    rw [ih]
    have hne : ((n + 1) == 0) = false := beq_false_of_ne (by omega)
    rw [hne]; cases f 0 <;> rfl

private theorem foldXor_delta1_p (n : Nat) (f : Nat → Bool) :
    foldXor (n + 2) (fun k => (k == 1) && f k) = f 1 := by
  induction n with
  | zero =>
    simp only [foldXor]
    cases f 1 <;> rfl
  | succ n ih =>
    change xor (foldXor (n + 2) (fun k => (k == 1) && f k)) (((n + 2) == 1) && f (n + 2)) = f 1
    rw [ih]
    have hne : ((n + 2) == 1) = false := beq_false_of_ne (by omega)
    rw [hne]; cases f 1 <;> rfl

private theorem foldXor_and_left_p (b : Bool) (m : Nat) (f : Nat → Bool) :
    foldXor m (fun k => b && f k) = (b && foldXor m f) := by
  induction m with
  | zero => cases b <;> rfl
  | succ m ih =>
    simp only [foldXor, ih]
    cases b <;> cases foldXor m f <;> cases f m <;> rfl

private def xPoly : Poly2 where
  coeff := fun i j => i == 1 && j == 0
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 1) = false := beq_false_of_ne (by omega)
      simp [this]
    · have : (j == 0) = false := beq_false_of_ne (by omega)
      simp [this]⟩

private def yPoly : Poly2 where
  coeff := fun i j => i == 0 && j == 1
  finSupp := ⟨2, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 0) = false := beq_false_of_ne (by omega)
      simp [this]
    · have : (j == 1) = false := beq_false_of_ne (by omega)
      simp [this]⟩

private theorem xPoly_mul_coeff (p : Poly2) (i j : Nat) :
    (Poly2.mul xPoly p).coeff i j = match i with | 0 => false | i' + 1 => p.coeff i' j := by
  cases i with
  | zero =>
    simp only [Poly2.mul, xPoly]
    apply foldXor_eq_false_p
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    apply foldXor_eq_false_p
    intro _ _
    rfl
  | succ i' =>
    simp only [Poly2.mul, xPoly]
    have h1 : (fun a => foldXor (j + 1) (fun b => ((a == 1) && (b == 0)) && p.coeff (i' + 1 - a) (j - b))) =
        (fun a => (a == 1) && foldXor (j + 1) (fun b => (b == 0) && p.coeff (i' + 1 - a) (j - b))) := by
      funext a; rw [← foldXor_and_left_p]; congr 1; funext b; exact Bool.and_assoc _ _ _
    rw [h1, foldXor_delta1_p, foldXor_delta0_p]
    simp

private theorem yPoly_mul_coeff (p : Poly2) (i j : Nat) :
    (Poly2.mul yPoly p).coeff i j = match j with | 0 => false | j' + 1 => p.coeff i j' := by
  cases j with
  | zero =>
    simp only [Poly2.mul, yPoly]
    apply foldXor_eq_false_p
    intro a _
    apply foldXor_eq_false_p
    intro b hb
    have hb0 : b = 0 := by omega
    subst hb0
    cases (a == 0) <;> rfl
  | succ j' =>
    simp only [Poly2.mul, yPoly]
    have h1 : (fun a => foldXor (j' + 2) (fun b => ((a == 0) && (b == 1)) && p.coeff (i - a) (j' + 1 - b))) =
        (fun a => (a == 0) && foldXor (j' + 2) (fun b => (b == 1) && p.coeff (i - a) (j' + 1 - b))) := by
      funext a; rw [← foldXor_and_left_p]; congr 1; funext b; exact Bool.and_assoc _ _ _
    rw [h1, foldXor_delta0_p, foldXor_delta1_p]
    simp

/-- Explicit length-2 Koszul free resolution of `F_2 = F_2[x, y]/(x, y)` over `F_2[x, y]`. -/
private theorem skyscraper2_projRes_2 : Nonempty (ProjRes Poly2Ring Skyscraper2Mod 2) := by
  let incl : ModHom Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring 1) := {
    toFun := fun p _ => p.1
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  let eval00 : ModHom Poly2Ring (FreeMod Poly2Ring 1) Skyscraper2Mod := {
    toFun := fun u => (u ⟨0, Nat.zero_lt_one⟩).coeff 0 0
    map_add := fun _ _ => rfl
    map_smul := fun (r : Poly2) u => by
      let p : Poly2 := u ⟨0, Nat.zero_lt_one⟩
      change (Poly2.mul r p).coeff 0 0 = (r.coeff 0 0 && p.coeff 0 0)
      simp only [Poly2.mul, foldXor]
      cases (r.coeff 0 0 && p.coeff 0 0) <;> rfl
  }
  have hses1 : SES Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring 1) Skyscraper2Mod := {
    i := incl
    p := eval00
    inj := fun p q h => Subtype.ext (congrFun h ⟨0, Nat.zero_lt_one⟩)
    surj := fun b => by
      cases b
      · exact ⟨fun _ => Poly2.zero, rfl⟩
      · exact ⟨fun _ => Poly2.one, rfl⟩
    exact := ⟨fun p => p.2,
      fun u hu => ⟨⟨u ⟨0, Nat.zero_lt_one⟩, hu⟩, funext (fun j => by
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hj])⟩⟩
  }
  let k1 : ModHom Poly2Ring (FreeMod Poly2Ring 1) (FreeMod Poly2Ring 2) := {
    toFun := fun u j =>
      if j.val == 0 then Poly2.mul yPoly (u ⟨0, Nat.zero_lt_one⟩)
      else Poly2.mul xPoly (u ⟨0, Nat.zero_lt_one⟩)
    map_add := fun u v => funext (fun j => by
      dsimp only [FreeMod]
      cases (j.val == 0)
      · exact Poly2Ring.left_distrib xPoly (u ⟨0, Nat.zero_lt_one⟩) (v ⟨0, Nat.zero_lt_one⟩)
      · exact Poly2Ring.left_distrib yPoly (u ⟨0, Nat.zero_lt_one⟩) (v ⟨0, Nat.zero_lt_one⟩))
    map_smul := fun (r : Poly2) u => funext (fun j => by
      let a : Poly2 := u ⟨0, Nat.zero_lt_one⟩
      dsimp only [FreeMod]
      cases (j.val == 0)
      · change Poly2Ring.mul xPoly (Poly2Ring.mul r a) = Poly2Ring.mul r (Poly2Ring.mul xPoly a)
        rw [← Poly2Ring.mul_assoc xPoly r a, Poly2Ring.mul_comm xPoly r, Poly2Ring.mul_assoc r xPoly a]
      · change Poly2Ring.mul yPoly (Poly2Ring.mul r a) = Poly2Ring.mul r (Poly2Ring.mul yPoly a)
        rw [← Poly2Ring.mul_assoc yPoly r a, Poly2Ring.mul_comm yPoly r, Poly2Ring.mul_assoc r yPoly a])
  }
  let k0 : ModHom Poly2Ring (FreeMod Poly2Ring 2) MaxIdeal2Mod := {
    toFun := fun u =>
      let u0 : Poly2 := u ⟨0, by decide⟩
      let u1 : Poly2 := u ⟨1, by decide⟩
      ⟨Poly2.add (Poly2.mul xPoly u0) (Poly2.mul yPoly u1), by
        change xor ((Poly2.mul xPoly u0).coeff 0 0) ((Poly2.mul yPoly u1).coeff 0 0) = false
        rw [xPoly_mul_coeff, yPoly_mul_coeff]; rfl⟩
    map_add := fun u v => Subtype.ext (by
      let u0 : Poly2 := u ⟨0, by decide⟩
      let u1 : Poly2 := u ⟨1, by decide⟩
      let v0 : Poly2 := v ⟨0, by decide⟩
      let v1 : Poly2 := v ⟨1, by decide⟩
      change Poly2Ring.add (Poly2Ring.mul xPoly (Poly2Ring.add u0 v0))
          (Poly2Ring.mul yPoly (Poly2Ring.add u1 v1)) =
        Poly2Ring.add (Poly2Ring.add (Poly2Ring.mul xPoly u0) (Poly2Ring.mul yPoly u1))
          (Poly2Ring.add (Poly2Ring.mul xPoly v0) (Poly2Ring.mul yPoly v1))
      rw [Poly2Ring.left_distrib xPoly u0 v0, Poly2Ring.left_distrib yPoly u1 v1]
      rw [Poly2Ring.add_assoc, ← Poly2Ring.add_assoc (Poly2Ring.mul xPoly v0),
        Poly2Ring.add_comm (Poly2Ring.mul xPoly v0) (Poly2Ring.mul yPoly u1),
        Poly2Ring.add_assoc (Poly2Ring.mul yPoly u1), ← Poly2Ring.add_assoc])
    map_smul := fun (r : Poly2) u => Subtype.ext (by
      let u0 : Poly2 := u ⟨0, by decide⟩
      let u1 : Poly2 := u ⟨1, by decide⟩
      change Poly2Ring.add (Poly2Ring.mul xPoly (Poly2Ring.mul r u0))
          (Poly2Ring.mul yPoly (Poly2Ring.mul r u1)) =
        Poly2Ring.mul r (Poly2Ring.add (Poly2Ring.mul xPoly u0) (Poly2Ring.mul yPoly u1))
      rw [Poly2Ring.left_distrib r (Poly2Ring.mul xPoly u0) (Poly2Ring.mul yPoly u1),
        ← Poly2Ring.mul_assoc xPoly r u0, Poly2Ring.mul_comm xPoly r, Poly2Ring.mul_assoc r xPoly u0,
        ← Poly2Ring.mul_assoc yPoly r u1, Poly2Ring.mul_comm yPoly r, Poly2Ring.mul_assoc r yPoly u1])
  }
  have hses2 : SES Poly2Ring (FreeMod Poly2Ring 1) (FreeMod Poly2Ring 2) MaxIdeal2Mod := {
    i := k1
    p := k0
    inj := fun u v h => funext (fun j => by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hj]
      let u0 : Poly2 := u ⟨0, Nat.zero_lt_one⟩
      let v0 : Poly2 := v ⟨0, Nat.zero_lt_one⟩
      have h0 : Poly2.mul yPoly u0 = Poly2.mul yPoly v0 := congrFun h ⟨0, by decide⟩
      apply poly2_ext
      intro a b
      have hab := congrArg (fun q => q.coeff a (b + 1)) h0
      rw [yPoly_mul_coeff u0 a (b + 1), yPoly_mul_coeff v0 a (b + 1)] at hab
      exact hab)
    surj := fun p => by
      let q1 : Poly2 := {
        coeff := fun a b => p.1.coeff (a + 1) b
        finSupp := p.1.finSupp.elim (fun N hN => ⟨N, fun a b hab => hN (a + 1) b (by omega)⟩)
      }
      let q2 : Poly2 := {
        coeff := fun a b => if a == 0 then p.1.coeff 0 (b + 1) else false
        finSupp := p.1.finSupp.elim (fun N hN => ⟨N + 1, fun a b hab => by
          cases ha : (a == 0)
          · rfl
          · have ha0 : a = 0 := beq_iff_eq.mp ha
            have hbN : N ≤ b + 1 := by omega
            simp only [if_true]; exact hN 0 (b + 1) (Or.inr hbN)⟩)
      }
      refine ⟨fun j => if j.val == 0 then q1 else q2, Subtype.ext (poly2_ext (fun a b => ?_))⟩
      change xor ((Poly2.mul xPoly q1).coeff a b) ((Poly2.mul yPoly q2).coeff a b) = p.1.coeff a b
      rw [xPoly_mul_coeff, yPoly_mul_coeff]
      cases a with
      | zero =>
        cases b with
        | zero => rw [p.2]; rfl
        | succ b' => simp [q2]
      | succ a' =>
        cases b with
        | zero => simp [q1]
        | succ b' =>
          have hne : ((a' + 1) == 0) = false := beq_false_of_ne (by omega)
          simp [q1, q2, hne]
    exact := ⟨fun u => Subtype.ext (by
        let u0 : Poly2 := u ⟨0, Nat.zero_lt_one⟩
        change Poly2Ring.add (Poly2Ring.mul xPoly (Poly2Ring.mul yPoly u0))
            (Poly2Ring.mul yPoly (Poly2Ring.mul xPoly u0)) = Poly2Ring.zero
        rw [← Poly2Ring.mul_assoc xPoly yPoly u0, Poly2Ring.mul_comm xPoly yPoly,
          Poly2Ring.mul_assoc yPoly xPoly u0]
        exact Poly2Ring.add_neg _),
      fun u hu => by
        let p0 : Poly2 := u ⟨0, by decide⟩
        let p1 : Poly2 := u ⟨1, by decide⟩
        have hzero : Poly2.add (Poly2.mul xPoly p0) (Poly2.mul yPoly p1) = Poly2.zero :=
          congrArg Subtype.val hu
        let r : Poly2 := {
          coeff := fun a b => p0.coeff a (b + 1)
          finSupp := p0.finSupp.elim (fun N hN => ⟨N, fun a b hab => hN a (b + 1) (by omega)⟩)
        }
        have hp0_eq : Poly2.mul yPoly r = p0 := poly2_ext (fun a b => by
          rw [yPoly_mul_coeff]
          cases b with
          | zero =>
            have h := congrArg (fun q => q.coeff (a + 1) 0) hzero
            change xor ((Poly2.mul xPoly p0).coeff (a + 1) 0) ((Poly2.mul yPoly p1).coeff (a + 1) 0) = false at h
            rw [xPoly_mul_coeff, yPoly_mul_coeff] at h
            dsimp only at h
            cases hp : p0.coeff a 0
            · rfl
            · rw [hp] at h; cases h
          | succ b' => rfl)
        have hp1_eq : Poly2.mul xPoly r = p1 := poly2_ext (fun a b => by
          rw [xPoly_mul_coeff]
          cases a with
          | zero =>
            have h := congrArg (fun q => q.coeff 0 (b + 1)) hzero
            change xor ((Poly2.mul xPoly p0).coeff 0 (b + 1)) ((Poly2.mul yPoly p1).coeff 0 (b + 1)) = false at h
            rw [xPoly_mul_coeff, yPoly_mul_coeff] at h
            dsimp only at h
            cases hp : p1.coeff 0 b
            · rfl
            · rw [hp] at h; cases h
          | succ a' =>
            have h := congrArg (fun q => q.coeff (a' + 1) (b + 1)) hzero
            change xor ((Poly2.mul xPoly p0).coeff (a' + 1) (b + 1)) ((Poly2.mul yPoly p1).coeff (a' + 1) (b + 1)) = false at h
            rw [xPoly_mul_coeff, yPoly_mul_coeff] at h
            dsimp only at h
            show p0.coeff a' (b + 1) = p1.coeff (a' + 1) b
            cases h0 : p0.coeff a' (b + 1) <;> cases h1 : p1.coeff (a' + 1) b
            · rfl
            · rw [h0, h1] at h; cases h
            · rw [h0, h1] at h; cases h
            · rfl)
        refine ⟨fun _ => r, funext (fun j => ?_)⟩
        have hj : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj with hj0 | hj1
        · have hj' : j = ⟨0, by decide⟩ := Fin.ext hj0
          rw [hj']; exact hp0_eq
        · have hj' : j = ⟨1, by decide⟩ := Fin.ext hj1
          rw [hj']; exact hp1_eq⟩
  }
  exact ⟨ProjRes.step (isProj_freeMod Poly2Ring 1) hses1
    (ProjRes.step (isProj_freeMod Poly2Ring 2) hses2
      (ProjRes.base (isProj_freeMod Poly2Ring 1) (iso_refl _)))⟩

/-- Sharpness in dimension 2: `(x, y) ⊂ F_2[x, y]` is not isomorphic to `FreeMod Poly2Ring k` for any `k`. -/
private theorem maxIdeal2_not_free (k : Nat) :
    ¬ Nonempty (ModIso Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring k)) := by
  intro ⟨e⟩
  match k with
  | 0 =>
    let xEl : MaxIdeal2Mod.C := ⟨xPoly, rfl⟩
    have h0 : e.toHom.toFun xEl = (FreeMod Poly2Ring 0).zero := funext (fun j => Fin.elim0 j)
    have hx0 : xEl = MaxIdeal2Mod.zero := by
      have h1 := congrArg e.invHom.toFun h0
      rw [e.left_inv, hom_map_zero] at h1
      exact h1
    have hcoeff := congrArg (fun z => z.1.coeff 1 0) hx0
    cases hcoeff
  | 1 =>
    let g : MaxIdeal2Mod.C := e.invHom.toFun (stdBasis Poly2Ring 1 ⟨0, Nat.zero_lt_one⟩)
    let xEl : MaxIdeal2Mod.C := ⟨xPoly, rfl⟩
    let yEl : MaxIdeal2Mod.C := ⟨yPoly, rfl⟩
    let a : Poly2 := e.toHom.toFun xEl ⟨0, Nat.zero_lt_one⟩
    let b : Poly2 := e.toHom.toFun yEl ⟨0, Nat.zero_lt_one⟩
    have hax : Poly2.mul a g.1 = xPoly := by
      have hu : e.toHom.toFun xEl = (FreeMod Poly2Ring 1).smul a (stdBasis Poly2Ring 1 ⟨0, Nat.zero_lt_one⟩) :=
        funext (fun j => by
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [hj]; exact (ring_mul_one Poly2Ring a).symm)
      have h1 := congrArg e.invHom.toFun hu
      rw [e.left_inv, e.invHom.map_smul] at h1
      exact (congrArg Subtype.val h1).symm
    have hby : Poly2.mul b g.1 = yPoly := by
      have hu : e.toHom.toFun yEl = (FreeMod Poly2Ring 1).smul b (stdBasis Poly2Ring 1 ⟨0, Nat.zero_lt_one⟩) :=
        funext (fun j => by
          have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
          rw [hj]; exact (ring_mul_one Poly2Ring b).symm)
      have h1 := congrArg e.invHom.toFun hu
      rw [e.left_inv, e.invHom.map_smul] at h1
      exact (congrArg Subtype.val h1).symm
    have hax10 : (Poly2.mul a g.1).coeff 1 0 = true := by rw [hax]; rfl
    have hax01 : (Poly2.mul a g.1).coeff 0 1 = false := by rw [hax]; rfl
    have hby01 : (Poly2.mul b g.1).coeff 0 1 = true := by rw [hby]; rfl
    simp only [Poly2.mul, foldXor, g.2] at hax10 hax01 hby01
    have ha00 : a.coeff 0 0 = true := by
      cases ha : a.coeff 0 0 <;> simp [ha] at hax10 ⊢
    have hg01 : g.1.coeff 0 1 = true := by
      cases hg : g.1.coeff 0 1 <;> simp [hg] at hby01 ⊢
    simp [ha00, hg01] at hax01
  | m + 2 =>
    let e0 : (FreeMod Poly2Ring (m + 2)).C := stdBasis Poly2Ring (m + 2) ⟨0, by omega⟩
    let e1 : (FreeMod Poly2Ring (m + 2)).C := stdBasis Poly2Ring (m + 2) ⟨1, by omega⟩
    let g0 : MaxIdeal2Mod.C := e.invHom.toFun e0
    let g1 : MaxIdeal2Mod.C := e.invHom.toFun e1
    let r0 : Poly2Ring.C := g0.1
    let r1 : Poly2Ring.C := g1.1
    have hrel : MaxIdeal2Mod.add (MaxIdeal2Mod.smul r1 g0) (MaxIdeal2Mod.smul r0 g1) = MaxIdeal2Mod.zero :=
      Subtype.ext (by
        change Poly2Ring.add (Poly2Ring.mul r1 r0) (Poly2Ring.mul r0 r1) = Poly2Ring.zero
        rw [Poly2Ring.mul_comm r0 r1]
        exact Poly2Ring.add_neg _)
    have himg := congrArg e.toHom.toFun hrel
    rw [e.toHom.map_add, e.toHom.map_smul r1 g0, e.toHom.map_smul r0 g1,
      e.right_inv, e.right_inv, hom_map_zero] at himg
    have hcoord0 := congrFun himg ⟨0, by omega⟩
    change Poly2Ring.add (Poly2Ring.mul r1 (e0 ⟨0, by omega⟩))
      (Poly2Ring.mul r0 (e1 ⟨0, by omega⟩)) = Poly2Ring.zero at hcoord0
    have he00 : e0 ⟨0, by omega⟩ = Poly2Ring.one := rfl
    have he10 : e1 ⟨0, by omega⟩ = Poly2Ring.zero := rfl
    rw [he00, he10, ring_mul_one, ring_mul_zero, ring_add_zero] at hcoord0
    have hg1zero : g1 = MaxIdeal2Mod.zero := Subtype.ext hcoord0
    have he1zero : e1 = (FreeMod Poly2Ring (m + 2)).zero := by
      have h1 := congrArg e.toHom.toFun hg1zero
      rw [e.right_inv, hom_map_zero] at h1
      exact h1
    have h11 := congrFun he1zero ⟨1, by omega⟩
    have hcoeff := congrArg (fun p => p.coeff 0 0) h11
    cases hcoeff

/-! ## Section 8: Final Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_71997.main :=
  ⟨schanuel_lemma,
   fun R M K n hres hpart => syzygy_proj_of_projRes R n M K hres hpart,
   syzygy_proj_of_gldim,
   coh_locFreeRes,
   ⟨⟨f2PointVariety⟩, zmod2_projRes_1, zmod2_not_proj⟩,
   ⟨skyscraper2_projRes_2, maxIdeal2_not_free⟩⟩
