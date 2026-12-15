import OMAStatements.S_mo_412135

namespace OMA.P_mo_412135

open OMA.S_mo_412135

/-! ## Section 1: Elementary Arithmetic, `nscale`, and Homomorphism Lemmas -/

private lemma hom_map_zero {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom A B) :
    f.toFun 0 = 0 := by
  have h1 : f.toFun 0 + f.toFun 0 = f.toFun 0 := by
    rw [← f.map_add, zero_add]
  have h2 := congrArg (fun z => -f.toFun 0 + z) h1
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

private lemma hom_map_neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AddHom A B) (a : A) :
    f.toFun (-a) = -(f.toFun a) := by
  have h1 : f.toFun (-a) + f.toFun a = 0 := by
    rw [← f.map_add, neg_add_cancel, hom_map_zero]
  have h2 := congrArg (fun z => z + -(f.toFun a)) h1
  rw [add_assoc, add_comm (f.toFun a) (-(f.toFun a)), neg_add_cancel, add_zero, zero_add] at h2
  exact h2

private lemma nscale_zero_right {A : Type} [AddCommGroup A] (n : Nat) :
    nscale n (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp only [nscale]; rw [ih, add_zero]

private lemma nscale_one {A : Type} [AddCommGroup A] (a : A) :
    nscale 1 a = a := by
  dsimp only [nscale]; exact zero_add a

private lemma nscale_add_left {A : Type} [AddCommGroup A] (m n : Nat) (a : A) :
    nscale (m + n) a = nscale m a + nscale n a := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (add_zero _).symm
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [nscale]
    rw [ih, add_assoc]

private lemma nscale_add_right {A : Type} [AddCommGroup A] (n : Nat) (a b : A) :
    nscale n (a + b) = nscale n a + nscale n b := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    dsimp only [nscale]
    rw [ih, add_assoc, ← add_assoc (nscale k b) a b, add_comm (nscale k b) a,
        add_assoc a, ← add_assoc]

private lemma nscale_mul {A : Type} [AddCommGroup A] (m n : Nat) (a : A) :
    nscale (m * n) a = nscale m (nscale n a) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul]
    dsimp only [nscale]
    rw [nscale_add_left, ih]

private lemma hom_map_nscale {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) (n : Nat) (a : A) :
    f.toFun (nscale n a) = nscale n (f.toFun a) := by
  induction n with
  | zero => exact hom_map_zero f
  | succ k ih => dsimp only [nscale]; rw [f.map_add, ih]

private lemma fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    dsimp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

private lemma dvd_fact (d : Nat) (hd : d ≥ 1) : ∃ q : Nat, fact d = d * q := by
  cases d with
  | zero => omega
  | succ k => exact ⟨fact k, rfl⟩

private lemma fact_dvd_fact {a b : Nat} (hab : a ≤ b) : ∃ q : Nat, fact b = fact a * q := by
  induction hab with
  | refl => exact ⟨1, (Nat.mul_one _).symm⟩
  | @step m _ ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(m + 1) * q, ?_⟩
    dsimp only [fact]
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm (m + 1) (fact a), Nat.mul_assoc]

private lemma quot_exact_equiv {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (hsym : ∀ {x y}, R x y → R y x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {x y : α} (h : Quot.mk R x = Quot.mk R y) : R x y := by
  let f : Quot R → Prop := Quot.lift (fun z => R x z)
    (fun _ _ hab => propext ⟨fun hxa => htrans hxa hab, fun hxb => htrans hxb (hsym hab)⟩)
  have hf : f (Quot.mk R x) = f (Quot.mk R y) := congrArg f h
  exact hf.mp (hrefl x)

/-! ## Section 2: Part 1 — Natural Spectrum Morphism `φ : 𝔼 → scaledSpectrum 𝔼` -/

private def spectrumScaleHom {T : AdditiveEndofunctor} (𝔼 : TSpectrum T) :
    TSpectrumHom 𝔼 (scaledSpectrum 𝔼) where
  level := fun n => @AddHom.scale _ _ (𝔼.grp n) (𝔼.grp n) (fact n) (@AddHom.id (𝔼.E n) (𝔼.grp n))
  comm := fun n x => by
    change @nscale _ (𝔼.grp (n + 1)) (n + 1)
        ((𝔼.σ n).toFun ((T.map (𝔼.grp n) (𝔼.grp n)
          (@AddHom.scale _ _ (𝔼.grp n) (𝔼.grp n) (fact n) (@AddHom.id (𝔼.E n) (𝔼.grp n)))).toFun x)) =
      @nscale _ (𝔼.grp (n + 1)) (fact (n + 1)) ((𝔼.σ n).toFun x)
    rw [T.map_scale (𝔼.grp n) (𝔼.grp n) (fact n) (@AddHom.id (𝔼.E n) (𝔼.grp n)) x,
        T.map_id (𝔼.grp n) x]
    rw [@hom_map_nscale (T.obj (𝔼.E n) (𝔼.grp n)) (𝔼.E (n + 1))
          (T.grp (𝔼.E n) (𝔼.grp n)) (𝔼.grp (n + 1)) (𝔼.σ n) (fact n) x]
    rw [← @nscale_mul (𝔼.E (n + 1)) (𝔼.grp (n + 1)) (n + 1) (fact n) ((𝔼.σ n).toFun x)]
    rfl

/-! ## Section 3: Sequential Colimits and Their Additive Group Structure -/

private lemma iterStep_zero (D : DirSys) (k m : Nat) :
    iterStep D k m (0 : D.A k) = 0 := by
  induction m with
  | zero => rfl
  | succ l ih => dsimp only [iterStep]; rw [ih, hom_map_zero]

private lemma iterStep_add_val (D : DirSys) (k m : Nat) (a b : D.A k) :
    iterStep D k m (a + b) = iterStep D k m a + iterStep D k m b := by
  induction m with
  | zero => rfl
  | succ l ih => dsimp only [iterStep]; rw [ih, (D.step (k + l)).map_add]

private lemma iterStep_neg (D : DirSys) (k m : Nat) (a : D.A k) :
    iterStep D k m (-a) = -(iterStep D k m a) := by
  induction m with
  | zero => rfl
  | succ l ih => dsimp only [iterStep]; rw [ih, hom_map_neg]

private lemma iterStep_nscale (D : DirSys) (k m c : Nat) (a : D.A k) :
    iterStep D k m (nscale c a) = nscale c (iterStep D k m a) := by
  induction m with
  | zero => rfl
  | succ l ih => dsimp only [iterStep]; rw [ih, hom_map_nscale]

private lemma cast_add {D : DirSys} {n₁ n₂ : Nat} (h : n₁ = n₂) (a b : D.A n₁) :
    (h ▸ (a + b) : D.A n₂) = (h ▸ a) + (h ▸ b) := by
  cases h; rfl

private lemma cast_neg {D : DirSys} {n₁ n₂ : Nat} (h : n₁ = n₂) (a : D.A n₁) :
    (h ▸ (-a) : D.A n₂) = -(h ▸ a) := by
  cases h; rfl

private lemma cast_iterStep {D : DirSys} {n₁ n₂ : Nat} (h : n₁ = n₂) (m : Nat) (a : D.A n₁) :
    iterStep D n₂ m (h ▸ a) = (congrArg (· + m) h) ▸ iterStep D n₁ m a := by
  cases h; rfl

private lemma iterStep_comp (D : DirSys) (k m₁ m₂ : Nat) (a : D.A k) :
    iterStep D (k + m₁) m₂ (iterStep D k m₁ a) =
      (Nat.add_assoc k m₁ m₂).symm ▸ iterStep D k (m₁ + m₂) a := by
  induction m₂ with
  | zero => rfl
  | succ l ih =>
    dsimp only [iterStep]
    rw [ih]
    have hstep : ∀ {p q : Nat} (heq : p = q) (x : D.A p),
        (D.step q).toFun (heq ▸ x) = (congrArg (· + 1) heq) ▸ (D.step p).toFun x := by
      intro _ _ heq _; cases heq; rfl
    exact hstep (Nat.add_assoc k m₁ l).symm (iterStep D k (m₁ + l) a)


private lemma colim_ind {D : DirSys} {P : Colim D → Prop}
    (mk : ∀ k (a : D.A k), P (colimMk D k a)) (x : Colim D) : P x :=
  Quot.inductionOn x fun ⟨k, a⟩ => mk k a

private lemma colimMk_cast (D : DirSys) {u v : Nat} (e : u = v) (w : D.A u) :
    colimMk D u w = colimMk D v (e ▸ w) := by
  cases e; rfl

private lemma cast_symm (D : DirSys) {u v : Nat} (e : u = v) (x : D.A u) (y : D.A v)
    (h : e ▸ x = y) : e.symm ▸ y = x := by
  cases e; exact h.symm

private lemma cast_trans (D : DirSys) {u v w : Nat} (e1 : u = v) (e2 : v = w) (x : D.A u) :
    e2 ▸ (e1 ▸ x) = (e1.trans e2) ▸ x := by
  cases e1; cases e2; rfl

private lemma cast_apply (D : DirSys) {u v N : Nat} (e : u = v) (e1 : u = N) (e2 : v = N)
    (x : D.A u) (y : D.A v) (h : e ▸ x = y) : e1 ▸ x = e2 ▸ y := by
  cases e; exact congrArg (e1 ▸ ·) h

private lemma cast_iterStep_reidx (D : DirSys) {k a b N : Nat} (x : D.A k)
    (e1 : k + a = N) (e2 : k + b = N) (hab : a = b) :
    e1 ▸ iterStep D k a x = e2 ▸ iterStep D k b x := by
  subst hab; rfl

private lemma colimRel_refl (D : DirSys) (p : Σ k : Nat, D.A k) : ColimRel D p p :=
  ⟨0, 0, rfl, rfl⟩

private lemma colimRel_symm (D : DirSys) {p q : Σ k : Nat, D.A k} (h : ColimRel D p q) :
    ColimRel D q p := by
  rcases h with ⟨m₁, m₂, heq, hval⟩
  exact ⟨m₂, m₁, heq.symm, cast_symm D heq _ _ hval⟩

private lemma colimRel_trans (D : DirSys) {p q r : Σ k : Nat, D.A k}
    (hpq : ColimRel D p q) (hqr : ColimRel D q r) : ColimRel D p r := by
  rcases hpq with ⟨m₁, m₂, h1, hv1⟩
  rcases hqr with ⟨n₁, n₂, h2, hv2⟩
  refine ⟨m₁ + n₁, n₂ + m₂, by omega, ?_⟩
  have h1' : iterStep D (q.1 + m₂) n₁ (h1 ▸ iterStep D p.1 m₁ p.2) =
      iterStep D (q.1 + m₂) n₁ (iterStep D q.1 m₂ q.2) := congrArg _ hv1
  rw [cast_iterStep, iterStep_comp, iterStep_comp, cast_trans] at h1'
  have h2' : iterStep D (r.1 + n₂) m₂ (h2 ▸ iterStep D q.1 n₁ q.2) =
      iterStep D (r.1 + n₂) m₂ (iterStep D r.1 n₂ r.2) := congrArg _ hv2
  rw [cast_iterStep, iterStep_comp, iterStep_comp, cast_trans] at h2'
  have hp_to_q : (by omega : p.1 + (m₁ + n₁) = r.1 + (n₂ + m₂)) ▸ iterStep D p.1 (m₁ + n₁) p.2 =
      (by omega : q.1 + (m₂ + n₁) = r.1 + (n₂ + m₂)) ▸ iterStep D q.1 (m₂ + n₁) q.2 := by
    have h1'' := cast_apply D _ (by omega : p.1 + (m₁ + n₁) = r.1 + (n₂ + m₂))
      (by omega : q.1 + m₂ + n₁ = r.1 + (n₂ + m₂)) _ _ h1'
    rw [cast_trans] at h1''
    exact h1''
  have hq_reidx : (by omega : q.1 + (m₂ + n₁) = r.1 + (n₂ + m₂)) ▸ iterStep D q.1 (m₂ + n₁) q.2 =
      (by omega : q.1 + (n₁ + m₂) = r.1 + (n₂ + m₂)) ▸ iterStep D q.1 (n₁ + m₂) q.2 :=
    cast_iterStep_reidx D q.2 _ _ (Nat.add_comm m₂ n₁)
  have hq_to_r : (by omega : q.1 + (n₁ + m₂) = r.1 + (n₂ + m₂)) ▸ iterStep D q.1 (n₁ + m₂) q.2 =
      iterStep D r.1 (n₂ + m₂) r.2 := by
    have h2'' := cast_apply D _ (by omega : q.1 + (n₁ + m₂) = r.1 + (n₂ + m₂))
      (Nat.add_assoc r.1 n₂ m₂) _ _ h2'
    rw [cast_trans] at h2''
    exact h2''
  exact hp_to_q.trans (hq_reidx.trans hq_to_r)

private lemma colim_exact (D : DirSys) {k₁ k₂ : Nat} {a₁ : D.A k₁} {a₂ : D.A k₂}
    (h : colimMk D k₁ a₁ = colimMk D k₂ a₂) :
    ColimRel D ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ :=
  quot_exact_equiv (colimRel_refl D) (colimRel_symm D) (colimRel_trans D) h

private lemma colimMk_iterStep (D : DirSys) (k m : Nat) (a : D.A k) :
    colimMk D (k + m) (iterStep D k m a) = colimMk D k a :=
  Quot.sound ⟨0, m, rfl, rfl⟩

private lemma colim_exact_same (D : DirSys) {k : Nat} {a b : D.A k}
    (h : colimMk D k a = colimMk D k b) :
    ∃ m : Nat, iterStep D k m a = iterStep D k m b := by
  rcases colim_exact D h with ⟨m₁, m₂, heq, hval⟩
  dsimp only at heq hval
  have hm : m₁ = m₂ := by omega
  subst hm
  exact ⟨m₁, hval⟩

private lemma colim_add_respects (D : DirSys) {p₁ p₂ q₁ q₂ : Σ k : Nat, D.A k}
    (hp : ColimRel D p₁ p₂) (hq : ColimRel D q₁ q₂) :
    colimMk D (p₁.1 + q₁.1) (iterStep D p₁.1 q₁.1 p₁.2 + ((Nat.add_comm q₁.1 p₁.1) ▸ iterStep D q₁.1 p₁.1 q₁.2)) =
      colimMk D (p₂.1 + q₂.1) (iterStep D p₂.1 q₂.1 p₂.2 + ((Nat.add_comm q₂.1 p₂.1) ▸ iterStep D q₂.1 p₂.1 q₂.2)) := by
  rcases hp with ⟨m₁, m₂, hm, hvm⟩
  rcases hq with ⟨n₁, n₂, hn, hvn⟩
  let N := p₁.1 + m₁ + (q₁.1 + n₁)
  have h1 : p₁.1 + q₁.1 + (m₁ + n₁) = N := by omega
  have h2 : p₂.1 + q₂.1 + (m₂ + n₂) = N := by omega
  apply Quot.sound
  refine ⟨m₁ + n₁, m₂ + n₂, h1.trans h2.symm, ?_⟩
  have htoN : ∀ (a b : D.A (p₁.1 + q₁.1)) (c d : D.A (p₂.1 + q₂.1)),
      (h1 ▸ iterStep D (p₁.1 + q₁.1) (m₁ + n₁) a = h2 ▸ iterStep D (p₂.1 + q₂.1) (m₂ + n₂) c) →
      (h1 ▸ iterStep D (p₁.1 + q₁.1) (m₁ + n₁) b = h2 ▸ iterStep D (p₂.1 + q₂.1) (m₂ + n₂) d) →
      (h1.trans h2.symm) ▸ iterStep D (p₁.1 + q₁.1) (m₁ + n₁) (a + b) =
        iterStep D (p₂.1 + q₂.1) (m₂ + n₂) (c + d) := by
    intro a b c d ha hb
    have hsum : h1 ▸ iterStep D (p₁.1 + q₁.1) (m₁ + n₁) (a + b) =
        h2 ▸ iterStep D (p₂.1 + q₂.1) (m₂ + n₂) (c + d) := by
      rw [iterStep_add_val, iterStep_add_val, cast_add, cast_add, ha, hb]
    have hinv : ∀ {u v w : Nat} (e1 : u = w) (e2 : v = w) (x : D.A u) (y : D.A v),
        e1 ▸ x = e2 ▸ y → (e1.trans e2.symm) ▸ x = y := by
      intro _ _ _ e1 e2 _ _ he; cases e1; cases e2; exact he
    exact hinv h1 h2 _ _ hsum
  apply htoN
  · have hp_step : iterStep D (p₂.1 + m₂) (q₁.1 + n₁) (hm ▸ iterStep D p₁.1 m₁ p₁.2) =
        iterStep D (p₂.1 + m₂) (q₁.1 + n₁) (iterStep D p₂.1 m₂ p₂.2) := congrArg _ hvm
    rw [cast_iterStep, iterStep_comp, iterStep_comp, cast_trans] at hp_step
    rw [iterStep_comp, iterStep_comp, cast_trans, cast_trans]
    have hL := cast_iterStep_reidx D p₁.2
      ((Nat.add_assoc p₁.1 q₁.1 (m₁ + n₁)).symm.trans h1)
      (by omega : p₁.1 + (m₁ + (q₁.1 + n₁)) = N) (by omega)
    have hR := cast_iterStep_reidx D p₂.2
      ((Nat.add_assoc p₂.1 q₂.1 (m₂ + n₂)).symm.trans h2)
      (by omega : p₂.1 + (m₂ + (q₁.1 + n₁)) = N) (by omega)
    rw [hL, hR]
    have hp_N := cast_apply D _ (by omega : p₁.1 + (m₁ + (q₁.1 + n₁)) = N)
      (by omega : p₂.1 + m₂ + (q₁.1 + n₁) = N) _ _ hp_step
    rw [cast_trans] at hp_N
    exact hp_N
  · have hq_step : iterStep D (q₂.1 + n₂) (p₁.1 + m₁) (hn ▸ iterStep D q₁.1 n₁ q₁.2) =
        iterStep D (q₂.1 + n₂) (p₁.1 + m₁) (iterStep D q₂.1 n₂ q₂.2) := congrArg _ hvn
    rw [cast_iterStep, iterStep_comp, iterStep_comp, cast_trans] at hq_step
    rw [cast_iterStep, cast_iterStep, iterStep_comp, iterStep_comp,
        cast_trans, cast_trans, cast_trans, cast_trans]
    have hL := cast_iterStep_reidx D q₁.2
      ((Nat.add_assoc q₁.1 p₁.1 (m₁ + n₁)).symm.trans ((congrArg (· + (m₁ + n₁)) (Nat.add_comm q₁.1 p₁.1)).trans h1))
      (by omega : q₁.1 + (n₁ + (p₁.1 + m₁)) = N) (by omega)
    have hR := cast_iterStep_reidx D q₂.2
      ((Nat.add_assoc q₂.1 p₂.1 (m₂ + n₂)).symm.trans ((congrArg (· + (m₂ + n₂)) (Nat.add_comm q₂.1 p₂.1)).trans h2))
      (by omega : q₂.1 + (n₂ + (p₁.1 + m₁)) = N) (by omega)
    rw [hL, hR]
    have hq_N := cast_apply D _ (by omega : q₁.1 + (n₁ + (p₁.1 + m₁)) = N)
      (by omega : q₂.1 + n₂ + (p₁.1 + m₁) = N) _ _ hq_step
    rw [cast_trans] at hq_N
    exact hq_N

private def colimAddRaw (D : DirSys) (p : Σ k : Nat, D.A k) (y : Colim D) : Colim D :=
  Quot.lift
    (fun q => colimMk D (p.1 + q.1) (iterStep D p.1 q.1 p.2 + ((Nat.add_comm q.1 p.1) ▸ iterStep D q.1 p.1 q.2)))
    (fun _ _ hq => colim_add_respects D (colimRel_refl D p) hq) y

private def colimAddFn (D : DirSys) (x y : Colim D) : Colim D :=
  Quot.lift (fun p => colimAddRaw D p y)
    (fun p₁ p₂ hp => by
      induction y using colim_ind with
      | mk k a => exact colim_add_respects D hp (colimRel_refl D ⟨k, a⟩)) x

private def colimNegFn (D : DirSys) : Colim D → Colim D :=
  Quot.lift (fun p => colimMk D p.1 (-p.2)) (by
    rintro p q ⟨m₁, m₂, h, hval⟩
    apply Quot.sound
    refine ⟨m₁, m₂, h, ?_⟩
    rw [iterStep_neg, iterStep_neg, cast_neg, hval])

private lemma colimAddFn_same (D : DirSys) (k : Nat) (a b : D.A k) :
    colimAddFn D (colimMk D k a) (colimMk D k b) = colimMk D k (a + b) := by
  change colimMk D (k + k) (iterStep D k k a + ((Nat.add_comm k k) ▸ iterStep D k k b)) = colimMk D k (a + b)
  have hc : (Nat.add_comm k k) ▸ iterStep D k k b = iterStep D k k b := rfl
  rw [hc, ← iterStep_add_val]
  exact colimMk_iterStep D k k (a + b)

private lemma colimMk_zero_stage (D : DirSys) (k : Nat) :
    colimMk D k (0 : D.A k) = colimMk D 0 (0 : D.A 0) := by
  have h1 := colimMk_iterStep D 0 k 0
  rw [iterStep_zero] at h1
  have hcast : ∀ {u v : Nat} (e : u = v), colimMk D u (0 : D.A u) = colimMk D v (0 : D.A v) := by
    intro _ _ e; cases e; rfl
  exact (hcast (Nat.zero_add k).symm).trans h1

private abbrev colimAddCommGroup (D : DirSys) : AddCommGroup (Colim D) :=
  mkAddCommGroup
    (colimMk D 0 0)
    (colimAddFn D)
    (colimNegFn D)
    (fun x y z => by
      induction x using colim_ind with | mk k₁ a₁ =>
      induction y using colim_ind with | mk k₂ a₂ =>
      induction z using colim_ind with | mk k₃ a₃ =>
      have hx : colimMk D k₁ a₁ = colimMk D (k₁ + k₂ + k₃) ((by omega : k₁ + (k₂ + k₃) = k₁ + k₂ + k₃) ▸ iterStep D k₁ (k₂ + k₃) a₁) :=
        (colimMk_iterStep D k₁ (k₂ + k₃) a₁).symm.trans (colimMk_cast D _ _)
      have hy : colimMk D k₂ a₂ = colimMk D (k₁ + k₂ + k₃) ((by omega : k₂ + (k₁ + k₃) = k₁ + k₂ + k₃) ▸ iterStep D k₂ (k₁ + k₃) a₂) :=
        (colimMk_iterStep D k₂ (k₁ + k₃) a₂).symm.trans (colimMk_cast D _ _)
      have hz : colimMk D k₃ a₃ = colimMk D (k₁ + k₂ + k₃) ((by omega : k₃ + (k₁ + k₂) = k₁ + k₂ + k₃) ▸ iterStep D k₃ (k₁ + k₂) a₃) :=
        (colimMk_iterStep D k₃ (k₁ + k₂) a₃).symm.trans (colimMk_cast D _ _)
      rw [hx, hy, hz, colimAddFn_same, colimAddFn_same, colimAddFn_same, colimAddFn_same, add_assoc])
    (fun x => by
      induction x using colim_ind with | mk k a =>
      rw [← colimMk_zero_stage D k, colimAddFn_same, zero_add])
    (fun x => by
      induction x using colim_ind with | mk k a =>
      rw [← colimMk_zero_stage D k, colimAddFn_same, add_zero])
    (fun x => by
      induction x using colim_ind with | mk k a =>
      change colimAddFn D (colimMk D k (-a)) (colimMk D k a) = colimMk D 0 0
      rw [colimAddFn_same, neg_add_cancel]
      exact colimMk_zero_stage D k)
    (fun x y => by
      induction x using colim_ind with | mk k₁ a₁ =>
      induction y using colim_ind with | mk k₂ a₂ =>
      have hx : colimMk D k₁ a₁ = colimMk D (k₁ + k₂) (iterStep D k₁ k₂ a₁) :=
        (colimMk_iterStep D k₁ k₂ a₁).symm
      have hy : colimMk D k₂ a₂ = colimMk D (k₁ + k₂) ((Nat.add_comm k₂ k₁) ▸ iterStep D k₂ k₁ a₂) :=
        (colimMk_iterStep D k₂ k₁ a₂).symm.trans (colimMk_cast D (Nat.add_comm k₂ k₁) _)
      rw [hx, hy, colimAddFn_same, colimAddFn_same, add_comm])

local instance instColimGrp (D : DirSys) : AddCommGroup (Colim D) := colimAddCommGroup D

private lemma colim_add_same (D : DirSys) (k : Nat) (a b : D.A k) :
    (colimAddCommGroup D).add (colimMk D k a) (colimMk D k b) = colimMk D k (a + b) := by
  change colimAddFn D (colimMk D k a) (colimMk D k b) = colimMk D k (a + b)
  exact colimAddFn_same D k a b

private lemma colim_zero_stage (D : DirSys) (k : Nat) :
    colimMk D k (0 : D.A k) = (colimAddCommGroup D).zero := by
  change colimMk D k (0 : D.A k) = colimMk D 0 (0 : D.A 0)
  exact colimMk_zero_stage D k

private lemma colim_nscale_stage (D : DirSys) (d k : Nat) (a : D.A k) :
    @nscale _ (colimAddCommGroup D) d (colimMk D k a) = colimMk D k (nscale d a) := by
  induction d with
  | zero => exact (colim_zero_stage D k).symm
  | succ l ih =>
    change (colimAddCommGroup D).add (@nscale _ (colimAddCommGroup D) l (colimMk D k a)) (colimMk D k a) = _
    rw [ih, colim_add_same]
    rfl

/-! ## Section 4: Part 2 — Rationalization `Φ_s : Colim D → Colim (scaledDirSys D s)` -/

private def scaleProd (s k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => (k + m + s + 1) * scaleProd s k m

private lemma iterStep_scaled (D : DirSys) (s k m : Nat) (a : D.A k) :
    iterStep (scaledDirSys D s) k m a = nscale (scaleProd s k m) (iterStep D k m a) := by
  induction m with
  | zero => exact (nscale_one a).symm
  | succ l ih =>
    dsimp only [iterStep, scaleProd]
    change nscale (k + l + s + 1) ((D.step (k + l)).toFun (iterStep (scaledDirSys D s) k l a)) = _
    rw [ih, hom_map_nscale, nscale_mul]

private lemma scaleProd_mul_fact (s k m : Nat) :
    scaleProd s k m * fact (k + s) = fact (k + m + s) := by
  induction m with
  | zero => rw [Nat.add_zero]; exact Nat.one_mul _
  | succ l ih =>
    dsimp only [scaleProd]
    rw [Nat.mul_assoc, ih]
    have heq : k + (l + 1) + s = (k + l + s) + 1 := by omega
    rw [heq]
    rfl

private lemma scaleProd_add (s k m d : Nat) :
    scaleProd s k (m + d) = scaleProd s (k + m) d * scaleProd s k m := by
  induction d with
  | zero => rw [Nat.add_zero]; exact (Nat.one_mul _).symm
  | succ l ih =>
    rw [← Nat.add_assoc]
    dsimp only [scaleProd]
    rw [ih, Nat.mul_assoc]
    have hidx : k + m + l + s + 1 = k + (m + l) + s + 1 := by omega
    rw [hidx]

private lemma dvd_scaleProd_of_lt (s k m r : Nat) (hr : r < m) :
    ∃ q : Nat, scaleProd s k m = (k + r + s + 1) * q := by
  induction m with
  | zero => omega
  | succ l ih =>
    dsimp only [scaleProd]
    by_cases hrl : r = l
    · subst hrl; exact ⟨scaleProd s k r, rfl⟩
    · rcases ih (by omega) with ⟨q, hq⟩
      refine ⟨(k + l + s + 1) * q, ?_⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (k + l + s + 1) (k + r + s + 1), Nat.mul_assoc]

private lemma dvd_scaleProd (s k d : Nat) (hd : d ≥ 1) :
    ∃ q : Nat, scaleProd s k d = d * q := by
  let r := (d - (k + s + 1) % d) % d
  have hr_lt : r < d := Nat.mod_lt _ (by omega)
  have hdvd_elem : ∃ t : Nat, k + r + s + 1 = d * t := by
    have hmod_lt : (k + s + 1) % d < d := Nat.mod_lt _ (by omega)
    have hdiv : (k + r + s + 1) % d = 0 := by
      have heq : k + r + s + 1 = (k + s + 1) + r := by omega
      rw [heq, Nat.add_mod]
      dsimp only [r]
      rw [Nat.mod_mod]
      by_cases hz : (k + s + 1) % d = 0
      · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      · have hsub_lt : d - (k + s + 1) % d < d := by omega
        rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_cancel' (Nat.le_of_lt hmod_lt), Nat.mod_self]
    exact ⟨(k + r + s + 1) / d, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm⟩
  rcases hdvd_elem with ⟨t, ht⟩
  rcases dvd_scaleProd_of_lt s k d r hr_lt with ⟨u, hu⟩
  refine ⟨t * u, ?_⟩
  rw [hu, ht, Nat.mul_assoc]

private def phiFun (D : DirSys) (s : Nat) : Colim D → Colim (scaledDirSys D s) :=
  Quot.lift
    (fun p => colimMk (scaledDirSys D s) p.1 (nscale (fact (p.1 + s)) p.2))
    (by
      rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ ⟨m₁, m₂, h, hval⟩
      dsimp only at h hval
      apply Quot.sound
      refine ⟨m₁, m₂, h, ?_⟩
      dsimp only
      have hs1 := iterStep_scaled D s k₁ m₁ (nscale (fact (k₁ + s)) a₁)
      have hs2 := iterStep_scaled D s k₂ m₂ (nscale (fact (k₂ + s)) a₂)
      change h ▸ iterStep (scaledDirSys D s) k₁ m₁ (nscale (fact (k₁ + s)) a₁) =
        iterStep (scaledDirSys D s) k₂ m₂ (nscale (fact (k₂ + s)) a₂)
      erw [hs1, hs2]
      rw [iterStep_nscale, iterStep_nscale,
          ← nscale_mul, ← nscale_mul, scaleProd_mul_fact, scaleProd_mul_fact]
      have hcast_nscale : ∀ {u v : Nat} (e : u = v) (c : Nat) (x : D.A u),
          (e ▸ nscale c x : D.A v) = nscale c (e ▸ x) := by
        intro _ _ e _ _; cases e; rfl
      erw [hcast_nscale]
      rw [hval]
      have heq : k₁ + m₁ + s = k₂ + m₂ + s := by omega
      rw [heq])

private def phiHom (D : DirSys) (s : Nat) :
    @AddHom (Colim D) (Colim (scaledDirSys D s))
      (colimAddCommGroup D) (colimAddCommGroup (scaledDirSys D s)) where
  toFun := phiFun D s
  map_add := fun x y => by
    induction x using colim_ind with | mk k₁ a₁ =>
    induction y using colim_ind with | mk k₂ a₂ =>
    have hx : colimMk D k₁ a₁ = colimMk D (k₁ + k₂) (iterStep D k₁ k₂ a₁) :=
      (colimMk_iterStep D k₁ k₂ a₁).symm
    have hy : colimMk D k₂ a₂ = colimMk D (k₁ + k₂) ((Nat.add_comm k₂ k₁) ▸ iterStep D k₂ k₁ a₂) :=
      (colimMk_iterStep D k₂ k₁ a₂).symm.trans (colimMk_cast D (Nat.add_comm k₂ k₁) _)
    rw [hx, hy]
    change phiFun D s ((colimAddCommGroup D).add (colimMk D (k₁ + k₂) _) (colimMk D (k₁ + k₂) _)) =
      (colimAddCommGroup (scaledDirSys D s)).add
        (phiFun D s (colimMk D (k₁ + k₂) _)) (phiFun D s (colimMk D (k₁ + k₂) _))
    rw [colim_add_same]
    change colimMk (scaledDirSys D s) (k₁ + k₂) (nscale (fact (k₁ + k₂ + s)) (_ + _)) =
      (colimAddCommGroup (scaledDirSys D s)).add
        (colimMk (scaledDirSys D s) (k₁ + k₂) (nscale (fact (k₁ + k₂ + s)) _))
        (colimMk (scaledDirSys D s) (k₁ + k₂) (nscale (fact (k₁ + k₂ + s)) _))
    rw [colim_add_same]
    exact congrArg (colimMk (scaledDirSys D s) (k₁ + k₂)) (nscale_add_right (fact (k₁ + k₂ + s)) _ _)

private lemma scaledColim_divisible (D : DirSys) (s d : Nat) (hd : d ≥ 1) :
    (∀ y₁ y₂ : Colim (scaledDirSys D s),
      @nscale _ (colimAddCommGroup (scaledDirSys D s)) d y₁ =
        @nscale _ (colimAddCommGroup (scaledDirSys D s)) d y₂ → y₁ = y₂) ∧
    (∀ y : Colim (scaledDirSys D s), ∃ z : Colim (scaledDirSys D s),
      @nscale _ (colimAddCommGroup (scaledDirSys D s)) d z = y) := by
  constructor
  · intro y₁ y₂
    induction y₁ using colim_ind with | mk k₁ a₁ =>
    induction y₂ using colim_ind with | mk k₂ a₂ =>
    intro hmul
    rw [colim_nscale_stage, colim_nscale_stage] at hmul
    rcases colim_exact (scaledDirSys D s) hmul with ⟨m₁, m₂, heq, hval⟩
    dsimp only at heq hval
    have hs1 := iterStep_scaled D s k₁ m₁ (nscale d a₁)
    have hs2 := iterStep_scaled D s k₂ m₂ (nscale d a₂)
    change heq ▸ iterStep (scaledDirSys D s) k₁ m₁ (nscale d a₁) =
      iterStep (scaledDirSys D s) k₂ m₂ (nscale d a₂) at hval
    erw [hs1, hs2] at hval
    erw [iterStep_nscale, iterStep_nscale, ← nscale_mul, ← nscale_mul] at hval
    rcases dvd_scaleProd s (k₁ + m₁) d hd with ⟨q, hq⟩
    apply Quot.sound
    refine ⟨m₁ + d, m₂ + d, by dsimp only; omega, ?_⟩
    dsimp only
    have hs1' := iterStep_scaled D s k₁ (m₁ + d) a₁
    have hs2' := iterStep_scaled D s k₂ (m₂ + d) a₂
    change (by omega : k₁ + (m₁ + d) = k₂ + (m₂ + d)) ▸ iterStep (scaledDirSys D s) k₁ (m₁ + d) a₁ =
      iterStep (scaledDirSys D s) k₂ (m₂ + d) a₂
    erw [hs1', hs2']
    have hcomp1 : iterStep D k₁ (m₁ + d) a₁ =
        (Nat.add_assoc k₁ m₁ d) ▸ iterStep D (k₁ + m₁) d (iterStep D k₁ m₁ a₁) := by
      erw [iterStep_comp]
      have hc : ∀ {u v : Nat} (e : u = v) (x : D.A v), e ▸ (e.symm ▸ x) = x := by
        intro _ _ e _; cases e; rfl
      exact (hc _ _).symm
    have hcomp2 : iterStep D k₂ (m₂ + d) a₂ =
        (Nat.add_assoc k₂ m₂ d) ▸ iterStep D (k₂ + m₂) d (iterStep D k₂ m₂ a₂) := by
      erw [iterStep_comp]
      have hc : ∀ {u v : Nat} (e : u = v) (x : D.A v), e ▸ (e.symm ▸ x) = x := by
        intro _ _ e _; cases e; rfl
      exact (hc _ _).symm
    have hsp1 := scaleProd_add s k₁ m₁ d
    have hsp2 := scaleProd_add s k₂ m₂ d
    rw [hsp1, hsp2, ← heq, hq]
    have hmul_rearr : d * q * scaleProd s k₁ m₁ = q * (scaleProd s k₁ m₁ * d) := by
      rw [Nat.mul_comm d q, Nat.mul_assoc, Nat.mul_comm d (scaleProd s k₁ m₁)]
    have hmul_rearr2 : d * q * scaleProd s k₂ m₂ = q * (scaleProd s k₂ m₂ * d) := by
      rw [Nat.mul_comm d q, Nat.mul_assoc, Nat.mul_comm d (scaleProd s k₂ m₂)]
    have hcast_nscale : ∀ {u v : Nat} (e : u = v) (c : Nat) (x : D.A u),
        (e ▸ nscale c x : D.A v) = nscale c (e ▸ x) := by
      intro _ _ e _ _; cases e; rfl
    have hL : nscale (d * q * scaleProd s k₁ m₁) (iterStep D k₁ (m₁ + d) a₁) =
        (Nat.add_assoc k₁ m₁ d) ▸ nscale q (iterStep D (k₁ + m₁) d (nscale (scaleProd s k₁ m₁ * d) (iterStep D k₁ m₁ a₁))) := by
      rw [hmul_rearr, hcomp1]
      erw [← hcast_nscale, nscale_mul, ← iterStep_nscale]
    have hR : nscale (d * q * scaleProd s k₂ m₂) (iterStep D k₂ (m₂ + d) a₂) =
        (Nat.add_assoc k₂ m₂ d) ▸ nscale q (iterStep D (k₂ + m₂) d (nscale (scaleProd s k₂ m₂ * d) (iterStep D k₂ m₂ a₂))) := by
      rw [hmul_rearr2, hcomp2]
      erw [← hcast_nscale, nscale_mul, ← iterStep_nscale]
    rw [hL, hR]
    erw [cast_trans]
    have hstep_val := congrArg (iterStep D (k₂ + m₂) d) hval
    erw [cast_iterStep] at hstep_val
    have hfinal := congrArg (fun z : D.A (k₂ + m₂ + d) => (Nat.add_assoc k₂ m₂ d) ▸ nscale q z) hstep_val
    erw [← hcast_nscale, cast_trans] at hfinal
    exact hfinal
  · intro y
    induction y using colim_ind with | mk k a =>
    rcases dvd_scaleProd s k d hd with ⟨q, hq⟩
    refine ⟨colimMk (scaledDirSys D s) (k + d) (nscale q (iterStep D k d a)), ?_⟩
    rw [colim_nscale_stage (scaledDirSys D s) d (k + d)]
    let ha' : D.A k := a
    change colimMk (scaledDirSys D s) (k + d) (nscale d (nscale q (iterStep D k d ha'))) =
      colimMk (scaledDirSys D s) k ha'
    erw [← nscale_mul, ← hq, ← iterStep_scaled]
    exact colimMk_iterStep (scaledDirSys D s) k d ha'

private lemma phiHom_universal (D : DirSys) (s : Nat) (U : UniquelyDivisible)
    (ψ : @AddHom (Colim D) U.V (colimAddCommGroup D) U.grp) :
    (∃ ψt : @AddHom (Colim (scaledDirSys D s)) U.V (colimAddCommGroup (scaledDirSys D s)) U.grp,
      ∀ x, ψt.toFun ((phiHom D s).toFun x) = ψ.toFun x) ∧
    (∀ ψ₁ ψ₂ : @AddHom (Colim (scaledDirSys D s)) U.V (colimAddCommGroup (scaledDirSys D s)) U.grp,
      (∀ x, ψ₁.toFun ((phiHom D s).toFun x) = ψ₂.toFun ((phiHom D s).toFun x)) →
      ∀ y, ψ₁.toFun y = ψ₂.toFun y) := by
  have hdiv_inj : ∀ (d : Nat) (hd : d ≥ 1) (u v : U.V),
      @nscale U.V U.grp d u = @nscale U.V U.grp d v → u = v := by
    intro d hd u v h
    have h' := congrArg (U.div d hd) h
    rw [U.div_scale d hd u, U.div_scale d hd v] at h'
    exact h'
  have hdiv_add : ∀ (d : Nat) (hd : d ≥ 1) (u v : U.V),
      U.div d hd (u + v) = U.div d hd u + U.div d hd v := by
    intro d hd u v
    apply hdiv_inj d hd
    rw [U.scale_div d hd, nscale_add_right, U.scale_div d hd, U.scale_div d hd]
  constructor
  · let ψtFun : Colim (scaledDirSys D s) → U.V :=
      Quot.lift
        (fun p => U.div (fact (p.1 + s)) (fact_pos (p.1 + s)) (ψ.toFun (colimMk D p.1 p.2)))
        (by
          rintro ⟨k₁, a₁⟩ ⟨k₂, a₂⟩ ⟨m₁, m₂, h, hval⟩
          dsimp only at h hval
          have hs1 := iterStep_scaled D s k₁ m₁ a₁
          have hs2 := iterStep_scaled D s k₂ m₂ a₂
          change h ▸ iterStep (scaledDirSys D s) k₁ m₁ a₁ = iterStep (scaledDirSys D s) k₂ m₂ a₂ at hval
          rw [hs1, hs2] at hval
          dsimp only
          apply hdiv_inj (fact (k₁ + m₁ + s)) (fact_pos (k₁ + m₁ + s))
          have hL : nscale (fact (k₁ + m₁ + s)) (U.div (fact (k₁ + s)) (fact_pos _) (ψ.toFun (colimMk D k₁ a₁))) =
              nscale (scaleProd s k₁ m₁) (ψ.toFun (colimMk D k₁ a₁)) := by
            rw [← scaleProd_mul_fact s k₁ m₁, nscale_mul, U.scale_div (fact (k₁ + s)) (fact_pos _)]
          have hR : nscale (fact (k₁ + m₁ + s)) (U.div (fact (k₂ + s)) (fact_pos _) (ψ.toFun (colimMk D k₂ a₂))) =
              nscale (scaleProd s k₂ m₂) (ψ.toFun (colimMk D k₂ a₂)) := by
            have heq : k₁ + m₁ + s = k₂ + m₂ + s := by omega
            rw [heq, ← scaleProd_mul_fact s k₂ m₂, nscale_mul, U.scale_div (fact (k₂ + s)) (fact_pos _)]
          rw [hL, hR]
          rw [← @hom_map_nscale _ _ (colimAddCommGroup D) U.grp ψ,
              ← @hom_map_nscale _ _ (colimAddCommGroup D) U.grp ψ]
          apply congrArg ψ.toFun
          erw [colim_nscale_stage, colim_nscale_stage]
          have hstep1 : colimMk D k₁ (nscale (scaleProd s k₁ m₁) a₁) =
              colimMk D (k₁ + m₁) (nscale (scaleProd s k₁ m₁) (iterStep D k₁ m₁ a₁)) := by
            erw [← iterStep_nscale]
            exact (colimMk_iterStep D k₁ m₁ _).symm
          have hstep2 : colimMk D k₂ (nscale (scaleProd s k₂ m₂) a₂) =
              colimMk D (k₂ + m₂) (nscale (scaleProd s k₂ m₂) (iterStep D k₂ m₂ a₂)) := by
            erw [← iterStep_nscale]
            exact (colimMk_iterStep D k₂ m₂ _).symm
          rw [hstep1, hstep2, colimMk_cast D h]
          erw [hval])
    refine ⟨{
      toFun := ψtFun
      map_add := fun x y => by
        induction x using colim_ind with | mk k₁ a₁ =>
        induction y using colim_ind with | mk k₂ a₂ =>
        have hx : colimMk (scaledDirSys D s) k₁ a₁ =
            colimMk (scaledDirSys D s) (k₁ + k₂) (iterStep (scaledDirSys D s) k₁ k₂ a₁) :=
          (colimMk_iterStep (scaledDirSys D s) k₁ k₂ a₁).symm
        have hy : colimMk (scaledDirSys D s) k₂ a₂ =
            colimMk (scaledDirSys D s) (k₁ + k₂) ((Nat.add_comm k₂ k₁) ▸ iterStep (scaledDirSys D s) k₂ k₁ a₂) :=
          (colimMk_iterStep (scaledDirSys D s) k₂ k₁ a₂).symm.trans
            (colimMk_cast (scaledDirSys D s) (Nat.add_comm k₂ k₁) _)
        rw [hx, hy]
        change ψtFun ((colimAddCommGroup (scaledDirSys D s)).add
          (colimMk (scaledDirSys D s) (k₁ + k₂) _) (colimMk (scaledDirSys D s) (k₁ + k₂) _)) = _
        rw [colim_add_same]
        let u₁ : D.A (k₁ + k₂) := iterStep (scaledDirSys D s) k₁ k₂ a₁
        let u₂ : D.A (k₁ + k₂) := (Nat.add_comm k₂ k₁) ▸ iterStep (scaledDirSys D s) k₂ k₁ a₂
        change U.div (fact (k₁ + k₂ + s)) (fact_pos (k₁ + k₂ + s)) (ψ.toFun (colimMk D (k₁ + k₂) (u₁ + u₂))) =
          U.div (fact (k₁ + k₂ + s)) (fact_pos (k₁ + k₂ + s)) (ψ.toFun (colimMk D (k₁ + k₂) u₁)) +
          U.div (fact (k₁ + k₂ + s)) (fact_pos (k₁ + k₂ + s)) (ψ.toFun (colimMk D (k₁ + k₂) u₂))
        rw [← colim_add_same D (k₁ + k₂) u₁ u₂]
        erw [ψ.map_add, hdiv_add] }, ?_⟩
    intro x
    induction x using colim_ind with | mk k a =>
    change U.div (fact (k + s)) (fact_pos (k + s)) (ψ.toFun (colimMk D k (nscale (fact (k + s)) a))) =
      ψ.toFun (colimMk D k a)
    rw [← colim_nscale_stage, @hom_map_nscale _ _ (colimAddCommGroup D) U.grp ψ,
        U.div_scale (fact (k + s)) (fact_pos (k + s))]
  · intro ψ₁ ψ₂ h y
    induction y using colim_ind with | mk k a =>
    apply hdiv_inj (fact (k + s)) (fact_pos (k + s))
    rw [← @hom_map_nscale _ _ (colimAddCommGroup (scaledDirSys D s)) U.grp ψ₁,
        ← @hom_map_nscale _ _ (colimAddCommGroup (scaledDirSys D s)) U.grp ψ₂,
        colim_nscale_stage]
    exact h (colimMk D k a)

private lemma phiHom_kernel_iff (D : DirSys) (s : Nat) (x : Colim D) :
    ((phiHom D s).toFun x = (colimAddCommGroup (scaledDirSys D s)).zero ↔
      @IsTorsion _ (colimAddCommGroup D) x) ∧
    (@IsTorsion _ (colimAddCommGroup D) x ↔
      ∃ m : Nat, @nscale _ (colimAddCommGroup D) (fact m) x = (colimAddCommGroup D).zero) := by
  induction x using colim_ind with | mk k a =>
  have htor_fact : @IsTorsion _ (colimAddCommGroup D) (colimMk D k a) ↔
      ∃ m : Nat, @nscale _ (colimAddCommGroup D) (fact m) (colimMk D k a) = (colimAddCommGroup D).zero := by
    constructor
    · rintro ⟨d, hd, hdx⟩
      rcases dvd_fact d hd with ⟨q, hq⟩
      refine ⟨d, ?_⟩
      rw [hq, Nat.mul_comm d q, @nscale_mul _ (colimAddCommGroup D) q d, hdx]
      exact @nscale_zero_right _ (colimAddCommGroup D) q
    · rintro ⟨m, hm⟩
      exact ⟨fact m, fact_pos m, hm⟩
  refine ⟨?_, htor_fact⟩
  constructor
  · intro h0
    have h0' : colimMk (scaledDirSys D s) k (nscale (fact (k + s)) a) =
        colimMk (scaledDirSys D s) k 0 := h0.trans (colim_zero_stage (scaledDirSys D s) k).symm
    rcases colim_exact_same (scaledDirSys D s) h0' with ⟨m, hm⟩
    have hs1 := iterStep_scaled D s k m (nscale (fact (k + s)) a)
    have hs2 := iterStep_scaled D s k m (0 : D.A k)
    erw [hs1, hs2] at hm
    rw [iterStep_zero, nscale_zero_right, iterStep_nscale, ← nscale_mul, scaleProd_mul_fact] at hm
    refine ⟨fact (k + m + s), fact_pos (k + m + s), ?_⟩
    rw [colim_nscale_stage]
    have h1 := (colimMk_iterStep D k m (nscale (fact (k + m + s)) a)).symm
    rw [iterStep_nscale, hm, colim_zero_stage] at h1
    exact h1
  · rintro ⟨d, hd, hdx⟩
    have hphi : @nscale _ (colimAddCommGroup (scaledDirSys D s)) d ((phiHom D s).toFun (colimMk D k a)) =
        (colimAddCommGroup (scaledDirSys D s)).zero := by
      rw [← @hom_map_nscale _ _ (colimAddCommGroup D) (colimAddCommGroup (scaledDirSys D s)) (phiHom D s), hdx]
      exact @hom_map_zero _ _ (colimAddCommGroup D) (colimAddCommGroup (scaledDirSys D s)) (phiHom D s)
    have hzero : @nscale _ (colimAddCommGroup (scaledDirSys D s)) d
        (colimAddCommGroup (scaledDirSys D s)).zero = (colimAddCommGroup (scaledDirSys D s)).zero :=
      @nscale_zero_right _ (colimAddCommGroup (scaledDirSys D s)) d
    exact (scaledColim_divisible D s d hd).1 _ _ (hphi.trans hzero.symm)

/-! ## Section 5: Parts 3 & 4 — Explicit Counterexamples (`ℤ`, `ℤ/(n!+1)ℤ`, `∏_r ℤ/(r+2)ℤ`) -/

private lemma iterStep_const {G : Type} [AddCommGroup G] (k m : Nat) (a : G) :
    iterStep (constDirSys G) k m a = a := by
  induction m with
  | zero => rfl
  | succ _ ih => exact ih

private lemma nscale_int (n : Nat) (a : Int) :
    @nscale Int intAddCommGroup n a = (n : Int) * a := by
  induction n with
  | zero =>
    change (0 : Int) = (0 : Int) * a
    rw [Int.zero_mul]
  | succ k ih =>
    change @nscale Int intAddCommGroup k a + a = ((k + 1 : Nat) : Int) * a
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private lemma constInt_inj_not_surj (s : Nat) :
    (∀ x₁ x₂ : Colim (@constDirSys Int intAddCommGroup),
      (phiHom (@constDirSys Int intAddCommGroup) s).toFun x₁ =
        (phiHom (@constDirSys Int intAddCommGroup) s).toFun x₂ → x₁ = x₂) ∧
    (∃ y : Colim (scaledDirSys (@constDirSys Int intAddCommGroup) s),
      ∀ x : Colim (@constDirSys Int intAddCommGroup),
        (phiHom (@constDirSys Int intAddCommGroup) s).toFun x ≠ y) := by
  let D := @constDirSys Int intAddCommGroup
  constructor
  · intro x₁ x₂ h
    have hdiff : (phiHom D s).toFun (x₁ + -x₂) = (0 : Colim (scaledDirSys D s)) := by
      rw [(phiHom D s).map_add,
          @hom_map_neg _ _ (colimAddCommGroup D) (colimAddCommGroup (scaledDirSys D s)) (phiHom D s),
          h, add_comm, neg_add_cancel]
    have htor := ((phiHom_kernel_iff D s (x₁ + -x₂)).1.mp hdiff)
    rcases htor with ⟨d, hd, hdz⟩
    have hzero_diff : x₁ + -x₂ = (0 : Colim D) := by
      revert hdz
      generalize x₁ + -x₂ = w
      induction w using colim_ind with | mk k a =>
      intro hdz
      rw [colim_nscale_stage] at hdz
      have h0' : colimMk D k (@nscale Int intAddCommGroup d a) = colimMk D k (0 : Int) :=
        hdz.trans (colim_zero_stage D k).symm
      rcases colim_exact_same D h0' with ⟨m, hm⟩
      let a' : Int := a
      change iterStep D k m (@nscale Int intAddCommGroup d a') = iterStep D k m (0 : Int) at hm
      rw [@iterStep_const Int intAddCommGroup, @iterStep_const Int intAddCommGroup, nscale_int] at hm
      have ha : a = 0 := by
        rcases Int.mul_eq_zero.mp hm with hd0 | ha0
        · exfalso; omega
        · exact ha0
      change colimMk D k a = (colimAddCommGroup D).zero
      rw [ha]
      exact colim_zero_stage D k
    have hadd := congrArg (fun z : Colim D => z + x₂) hzero_diff
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at hadd
    exact hadd
  · refine ⟨colimMk (scaledDirSys D s) (s + 2) (1 : Int), fun x => ?_⟩
    induction x using colim_ind with | mk k a =>
    intro hEq
    rcases colim_exact (scaledDirSys D s) hEq with ⟨m₁, m₂, hlen, hval⟩
    dsimp only at hlen hval
    let a' : Int := a
    have hcast_id : ∀ {u v : Nat} (e : u = v) (z : Int),
        (e ▸ z : (scaledDirSys D s).A v) = z := by
      intro _ _ e _; cases e; rfl
    change (hlen ▸ iterStep (scaledDirSys D s) k m₁ (@nscale Int intAddCommGroup (fact (k + s)) a') :
        (scaledDirSys D s).A (s + 2 + m₂)) = iterStep (scaledDirSys D s) (s + 2) m₂ (1 : Int) at hval
    have hs1 := iterStep_scaled D s k m₁ (@nscale Int intAddCommGroup (fact (k + s)) a')
    have hs2 := iterStep_scaled D s (s + 2) m₂ (1 : Int)
    erw [hcast_id, hs1, hs2] at hval
    rw [@iterStep_const Int intAddCommGroup, @iterStep_const Int intAddCommGroup] at hval
    erw [← @nscale_mul Int intAddCommGroup, scaleProd_mul_fact, nscale_int, nscale_int] at hval
    have hmul : ((fact (k + m₁ + s) : Nat) : Int) * a' = ((scaleProd s (s + 2) m₂ : Nat) : Int) * 1 := hval
    rw [Int.mul_one] at hmul
    have hlen' : k + m₁ + s = (s + 2) + m₂ + s := by omega
    rw [hlen', ← scaleProd_mul_fact s (s + 2) m₂] at hmul
    have hpos : scaleProd s (s + 2) m₂ ≥ 1 := by
      have hfp := fact_pos ((s + 2) + m₂ + s)
      rw [← scaleProd_mul_fact s (s + 2) m₂] at hfp
      cases hsp : scaleProd s (s + 2) m₂ with
      | zero => rw [hsp, Nat.zero_mul] at hfp; omega
      | succ _ => omega
    have hfact_eq : ((fact (s + 2 + s) : Nat) : Int) * a' = 1 := by
      have h1 : ((scaleProd s (s + 2) m₂ : Nat) : Int) * (((fact (s + 2 + s) : Nat) : Int) * a') =
          ((scaleProd s (s + 2) m₂ : Nat) : Int) * 1 := by
        rw [← Int.mul_assoc, ← Int.natCast_mul, Int.mul_one]
        exact hmul
      exact Int.eq_of_mul_eq_mul_left (by omega : ((scaleProd s (s + 2) m₂ : Nat) : Int) ≠ 0) h1
    have hge2 : fact (s + 2 + s) ≥ 2 := by
      have h2le : 2 ≤ s + 2 + s := by omega
      rcases fact_dvd_fact h2le with ⟨q, hq⟩
      have hqpos : q ≥ 1 := by
        have hfp := fact_pos (s + 2 + s)
        rw [hq] at hfp
        cases q with
        | zero => rw [Nat.mul_zero] at hfp; omega
        | succ _ => omega
      have hf2 : fact 2 = 2 := rfl
      rw [hq, hf2]
      omega
    have hnatAbs := congrArg Int.natAbs hfact_eq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hnatAbs
    have h1eq : fact (s + 2 + s) * a'.natAbs = 1 := hnatAbs
    cases ha : a'.natAbs with
    | zero => rw [ha, Nat.mul_zero] at h1eq; omega
    | succ b => rw [ha, Nat.mul_succ] at h1eq; omega

private lemma nscale_mod (m k : Nat) (a : ModGroup m) :
    (@nscale (ModGroup m) (modAddCommGroup m) k a).val = (k * a.val) % (m + 1) := by
  induction k with
  | zero =>
    change 0 = (0 * a.val) % (m + 1)
    rw [Nat.zero_mul, Nat.zero_mod]
  | succ l ih =>
    change ((@nscale (ModGroup m) (modAddCommGroup m) l a).val + a.val) % (m + 1) =
      ((l + 1) * a.val) % (m + 1)
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

private lemma constMod_scaled_trivial (m s : Nat) :
    ∀ y : Colim (scaledDirSys (@constDirSys (ModGroup m) (modAddCommGroup m)) s),
      y = (colimAddCommGroup (scaledDirSys (@constDirSys (ModGroup m) (modAddCommGroup m)) s)).zero := by
  let D := @constDirSys (ModGroup m) (modAddCommGroup m)
  intro y
  induction y using colim_ind with | mk k a =>
  have hd : m + 1 ≥ 1 := Nat.succ_pos m
  have h0 : @nscale _ (colimAddCommGroup (scaledDirSys D s)) (m + 1)
      (colimMk (scaledDirSys D s) k a) =
      (colimAddCommGroup (scaledDirSys D s)).zero := by
    rw [colim_nscale_stage]
    let a' : ModGroup m := a
    have ha0 : @nscale (ModGroup m) (modAddCommGroup m) (m + 1) a' =
        (modAddCommGroup m).zero := by
      apply Fin.ext
      change (@nscale (ModGroup m) (modAddCommGroup m) (m + 1) a').val = 0
      rw [nscale_mod]
      exact Nat.mul_mod_right (m + 1) a'.val
    change colimMk (scaledDirSys D s) k (@nscale (ModGroup m) (modAddCommGroup m) (m + 1) a) = _
    rw [ha0]
    exact colim_zero_stage (scaledDirSys D s) k
  have hz : @nscale _ (colimAddCommGroup (scaledDirSys D s)) (m + 1)
      (colimAddCommGroup (scaledDirSys D s)).zero =
      (colimAddCommGroup (scaledDirSys D s)).zero :=
    @nscale_zero_right _ (colimAddCommGroup (scaledDirSys D s)) (m + 1)
  exact (scaledColim_divisible D s (m + 1) hd).1 _ _ (h0.trans hz.symm)

private lemma constMod_one_nscale_ne_zero (m d : Nat) (h1lt : 1 < m + 1)
    (hndvd : d % (m + 1) ≠ 0) :
    @nscale _ (colimAddCommGroup (@constDirSys (ModGroup m) (modAddCommGroup m))) d
      (colimMk (@constDirSys (ModGroup m) (modAddCommGroup m)) 0 ⟨1, h1lt⟩) ≠
      (colimAddCommGroup (@constDirSys (ModGroup m) (modAddCommGroup m))).zero := by
  let D := @constDirSys (ModGroup m) (modAddCommGroup m)
  intro h0
  have hst := colim_nscale_stage D d 0 (⟨1, h1lt⟩ : D.A 0)
  have h0' : colimMk D 0 (@nscale (ModGroup m) (modAddCommGroup m) d ⟨1, h1lt⟩) =
      colimMk D 0 ((modAddCommGroup m).zero) :=
    (hst.symm.trans h0).trans (colim_zero_stage D 0).symm
  rcases colim_exact_same D h0' with ⟨l, hl⟩
  change iterStep D 0 l (@nscale (ModGroup m) (modAddCommGroup m) d ⟨1, h1lt⟩) =
      iterStep D 0 l ((modAddCommGroup m).zero) at hl
  rw [@iterStep_const (ModGroup m) (modAddCommGroup m),
      @iterStep_const (ModGroup m) (modAddCommGroup m)] at hl
  have hval : (@nscale (ModGroup m) (modAddCommGroup m) d ⟨1, h1lt⟩).val = 0 := congrArg Fin.val hl
  erw [nscale_mod, Nat.mul_one] at hval
  exact hndvd hval

end OMA.P_mo_412135

/-! ## Solution Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_412135.main := by
  open OMA.S_mo_412135 OMA.P_mo_412135 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Natural spectrum morphism φ_n = n! · id : 𝔼 → 𝔼̄
    intro T 𝔼
    exact ⟨spectrumScaleHom 𝔼, fun _ _ => rfl⟩
  · -- Part 2: Rationalization universal property & exact torsion kernel
    intro D s
    exact ⟨colimAddCommGroup D, colimAddCommGroup (scaledDirSys D s), phiHom D s,
      colim_add_same D,
      colim_add_same (scaledDirSys D s),
      fun _ _ => rfl,
      fun d hd => scaledColim_divisible D s d hd,
      fun U ψ => phiHom_universal D s U ψ,
      fun x => phiHom_kernel_iff D s x⟩
  · -- Part 3: M̄_s ≠ im(Φ_s) for ℤ, and full torsion ≠ fixed n!-torsion
    refine ⟨?_, ?_⟩
    · intro s
      refine ⟨colimAddCommGroup (@constDirSys Int intAddCommGroup),
        colimAddCommGroup (scaledDirSys (@constDirSys Int intAddCommGroup) s),
        phiHom (@constDirSys Int intAddCommGroup) s,
        fun _ _ => rfl,
        (constInt_inj_not_surj s).1,
        (constInt_inj_not_surj s).2⟩
    · intro n s
      refine ⟨colimAddCommGroup (@constDirSys (ModGroup (fact n)) (modAddCommGroup (fact n))),
        colimAddCommGroup (scaledDirSys (@constDirSys (ModGroup (fact n)) (modAddCommGroup (fact n))) s),
        constMod_scaled_trivial (fact n) s, ?_⟩
      have h1lt : 1 < fact n + 1 := by
        have hp := fact_pos n; omega
      refine ⟨colimMk (@constDirSys (ModGroup (fact n)) (modAddCommGroup (fact n))) 0 ⟨1, h1lt⟩, ?_, ?_⟩
      · have h1 := constMod_one_nscale_ne_zero (fact n) 1 h1lt (by
          rw [Nat.mod_eq_of_lt h1lt]; omega)
        rw [@nscale_one _ (colimAddCommGroup (@constDirSys (ModGroup (fact n)) (modAddCommGroup (fact n))))] at h1
        exact h1
      · exact constMod_one_nscale_ne_zero (fact n) (fact n) h1lt (by
          rw [Nat.mod_eq_of_lt (Nat.lt_succ_self (fact n))]
          have hp := fact_pos n; omega)
  · -- Part 4: Non-compact infinite coproduct counterexample (∏_r ℤ/(r+2)ℤ)
    refine ⟨fun r => colimAddCommGroup (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))),
      fun r => colimAddCommGroup (scaledDirSys (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0),
      fun r => phiHom (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0,
      fun _ _ _ => rfl,
      fun r x => constMod_scaled_trivial (r + 1) 0 _, ?_⟩
    let u : ∀ r : Nat, Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) :=
      fun r => colimMk (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1))) 0 ⟨1, by omega⟩
    refine ⟨u, ?_⟩
    rintro ⟨d, hd, hdu⟩
    have hcomp : @nscale _ (colimAddCommGroup (@constDirSys (ModGroup (d + 1)) (modAddCommGroup (d + 1)))) d (u d) =
        (colimAddCommGroup (@constDirSys (ModGroup (d + 1)) (modAddCommGroup (d + 1)))).zero := by
      have hn : ∀ (k : Nat) (f : ∀ r : Nat, Colim (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1)))) (r : Nat),
          (@nscale _ (piAddCommGroup _ (fun j => colimAddCommGroup (@constDirSys (ModGroup (j + 1)) (modAddCommGroup (j + 1))))) k f) r =
            @nscale _ (colimAddCommGroup (@constDirSys (ModGroup (r + 1)) (modAddCommGroup (r + 1)))) k (f r) := by
        intro k f r
        induction k with
        | zero => rfl
        | succ l ih =>
          change (colimAddCommGroup _).add _ (f r) = (colimAddCommGroup _).add _ (f r)
          rw [ih]
      have h0 := congrFun hdu d
      rw [hn d u d] at h0
      exact h0
    exact constMod_one_nscale_ne_zero (d + 1) d (by omega) (by
      rw [Nat.mod_eq_of_lt (by omega : d < d + 1 + 1)]; omega) hcomp
