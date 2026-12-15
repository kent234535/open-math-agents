import OMAStatements.S_mo_425985

namespace OMA.P_mo_425985

open OMA.S_mo_425985

section AbGrpAndCast

theorem ab_add_zero (A : AbGrp) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem ab_neg_add_cancel (A : AbGrp) (x : A.carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg_cancel]

theorem ab_add_left_cancel (A : AbGrp) {a b c : A.carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, ab_neg_add_cancel A, A.zero_add, A.zero_add] at h1
  exact h1

theorem ab_eq_of_add_neg_eq_zero (A : AbGrp) {x y : A.carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun z => A.add z y) h
  rw [A.add_assoc, ab_neg_add_cancel A, ab_add_zero A, A.zero_add] at h1
  exact h1

theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h : A.add (A.neg A.zero) A.zero = A.zero := ab_neg_add_cancel A A.zero
  rw [ab_add_zero A] at h
  exact h

theorem d_zero (M : MixedComplex) (n : Int) :
    M.d n (M.obj n).zero = (M.obj (n - 1)).zero := by
  have h0 := M.d_add n (M.obj n).zero (M.obj n).zero
  rw [(M.obj n).zero_add] at h0
  have h1 : (M.obj (n - 1)).add (M.d n (M.obj n).zero) (M.obj (n - 1)).zero =
      (M.obj (n - 1)).add (M.d n (M.obj n).zero) (M.d n (M.obj n).zero) := by
    rw [ab_add_zero]; exact h0
  exact (ab_add_left_cancel (M.obj (n - 1)) h1).symm

theorem mCast_rfl (M : MixedComplex) {n : Int} (x : (M.obj n).carrier) :
    mCast M rfl x = x := rfl

theorem mCast_trans (M : MixedComplex) {a b c : Int} (h1 : a = b) (h2 : b = c)
    (x : (M.obj a).carrier) :
    mCast M h2 (mCast M h1 x) = mCast M (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem mCast_zero (M : MixedComplex) {a b : Int} (h : a = b) :
    mCast M h (M.obj a).zero = (M.obj b).zero := by
  subst h; rfl

theorem mCast_add (M : MixedComplex) {a b : Int} (h : a = b)
    (x y : (M.obj a).carrier) :
    mCast M h ((M.obj a).add x y) = (M.obj b).add (mCast M h x) (mCast M h y) := by
  subst h; rfl

theorem mCast_d (M : MixedComplex) {a b : Int} (h : a = b) (h' : a - 1 = b - 1)
    (x : (M.obj a).carrier) :
    mCast M h' (M.d a x) = M.d b (mCast M h x) := by
  subst h; rfl

theorem mCast_B (M : MixedComplex) {a b : Int} (h : a = b) (h' : a + 1 = b + 1)
    (x : (M.obj a).carrier) :
    mCast M h' (M.B a x) = M.B b (mCast M h x) := by
  subst h; rfl

theorem mCast_eq_zero_iff (M : MixedComplex) {a b : Int} (h : a = b)
    (x : (M.obj a).carrier) :
    mCast M h x = (M.obj b).zero ↔ x = (M.obj a).zero := by
  subst h; exact Iff.rfl

end AbGrpAndCast

section TateDiffSq

theorem tateDiff_sq (M : MixedComplex) (n : Int) (x : TateChain M n) :
    tateDiff M (n - 1) (tateDiff M n x) = tateZero M ((n - 1) - 1) := by
  funext k
  simp only [tateDiff, tateZero]
  rw [M.d_add, M.B_add, mCast_add M, mCast_add M]
  have h1 : ∀ (h1a : (n + 2 * k) - 1 = (n - 1) + 2 * k)
      (h1b : ((n - 1) + 2 * k) - 1 = ((n - 1) - 1) + 2 * k),
      mCast M h1b (M.d ((n - 1) + 2 * k) (mCast M h1a (M.d (n + 2 * k) (x k)))) =
        (M.obj (((n - 1) - 1) + 2 * k)).zero := by
    intro h1a h1b
    rw [← mCast_d M h1a (congrArg (· - 1) h1a), mCast_trans M, M.d_sq, mCast_zero M]
  have h4 : ∀ (h4a : (n + 2 * ((k - 1) - 1)) + 1 = (n - 1) + 2 * (k - 1))
      (h4b : ((n - 1) + 2 * (k - 1)) + 1 = ((n - 1) - 1) + 2 * k),
      mCast M h4b (M.B ((n - 1) + 2 * (k - 1))
        (mCast M h4a (M.B (n + 2 * ((k - 1) - 1)) (x ((k - 1) - 1))))) =
        (M.obj (((n - 1) - 1) + 2 * k)).zero := by
    intro h4a h4b
    rw [← mCast_B M h4a (congrArg (· + 1) h4a), mCast_trans M, M.B_sq, mCast_zero M]
  have h23 : ∀ (h2a : (n + 2 * (k - 1)) + 1 = (n - 1) + 2 * k)
      (h2b : ((n - 1) + 2 * k) - 1 = ((n - 1) - 1) + 2 * k)
      (h3a : (n + 2 * (k - 1)) - 1 = (n - 1) + 2 * (k - 1))
      (h3b : ((n - 1) + 2 * (k - 1)) + 1 = ((n - 1) - 1) + 2 * k),
      (M.obj (((n - 1) - 1) + 2 * k)).add
        (mCast M h2b (M.d ((n - 1) + 2 * k) (mCast M h2a (M.B (n + 2 * (k - 1)) (x (k - 1))))))
        (mCast M h3b (M.B ((n - 1) + 2 * (k - 1)) (mCast M h3a (M.d (n + 2 * (k - 1)) (x (k - 1)))))) =
      (M.obj (((n - 1) - 1) + 2 * k)).zero := by
    intro h2a h2b h3a h3b
    have hm : n + 2 * (k - 1) = ((n - 1) - 1) + 2 * k := by
      have hsub := congrArg (· - 1) h2a
      rw [Int.add_sub_cancel] at hsub
      exact hsub.trans h2b
    rw [← mCast_d M h2a (congrArg (· - 1) h2a), mCast_trans M,
      ← mCast_B M h3a (congrArg (· + 1) h3a), mCast_trans M]
    have hc1 : mCast M ((congrArg (· - 1) h2a).trans h2b)
        (M.d ((n + 2 * (k - 1)) + 1) (M.B (n + 2 * (k - 1)) (x (k - 1)))) =
        mCast M hm ((Int.add_sub_cancel (n + 2 * (k - 1)) 1) ▸
          M.d ((n + 2 * (k - 1)) + 1) (M.B (n + 2 * (k - 1)) (x (k - 1)))) := by
      rw [← mCast_trans M (Int.add_sub_cancel (n + 2 * (k - 1)) 1) hm]
      rfl
    have hc2 : mCast M ((congrArg (· + 1) h3a).trans h3b)
        (M.B ((n + 2 * (k - 1)) - 1) (M.d (n + 2 * (k - 1)) (x (k - 1)))) =
        mCast M hm ((Int.sub_add_cancel (n + 2 * (k - 1)) 1) ▸
          M.B ((n + 2 * (k - 1)) - 1) (M.d (n + 2 * (k - 1)) (x (k - 1)))) := by
      rw [← mCast_trans M (Int.sub_add_cancel (n + 2 * (k - 1)) 1) hm]
      rfl
    rw [hc1, hc2, ← mCast_add M hm, M.dB_anticomm (n + 2 * (k - 1)) (x (k - 1)), mCast_zero M]
  rw [h1, h4, (M.obj _).zero_add, ab_add_zero]
  exact h23 _ _ _ _

end TateDiffSq

section TrivialActionDegeneration

theorem tateDiff_trivial (M : MixedComplex) (htriv : HasTrivialAction M)
    (n : Int) (x : TateChain M n) (k : Int) :
    tateDiff M n x k =
      mCast M (by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm])
        (M.d (n + 2 * k) (x k)) := by
  simp only [tateDiff]
  rw [htriv, mCast_zero M, ab_add_zero]

theorem trivial_spec_degen (M : MixedComplex) (htriv : HasTrivialAction M)
    (n p : Int) (x : TateChain M n) (hx : IsSpecCycle M n p 1 x) :
    ∃ (x' : TateChain M n),
      InFilt M n p x' ∧
      InFilt M n (p + 1) (tateAdd M n x (tateNeg M n x')) ∧
      tateDiff M n x' = tateZero M (n - 1) ∧
      (∀ r : Int, IsSpecCycle M n p r x') := by
  let x' : TateChain M n := fun k =>
    if h : k = p then mCast M (by rw [h]) (x p) else (M.obj (n + 2 * k)).zero
  have hdp : M.d (n + 2 * p) (x p) = (M.obj ((n + 2 * p) - 1)).zero := by
    have hlt : p < p + 1 := Int.lt_add_one_iff.mpr (Int.le_refl p)
    have h0 := hx.2 p hlt
    rw [tateDiff_trivial M htriv] at h0
    exact (mCast_eq_zero_iff M _ _).mp h0
  have hfilt : InFilt M n p x' := by
    intro k hk
    have hne : k ≠ p := Int.ne_of_lt hk
    simp only [x', dif_neg hne]
  have hdiff_zero : tateDiff M n x' = tateZero M (n - 1) := by
    funext k
    rw [tateDiff_trivial M htriv]
    simp only [tateZero]
    by_cases h : k = p
    · subst h
      simp only [x', dif_pos rfl, mCast_rfl, hdp, mCast_zero M]
    · simp only [x', dif_neg h, d_zero M, mCast_zero M]
  have hcong : InFilt M n (p + 1) (tateAdd M n x (tateNeg M n x')) := by
    intro k hk
    have hle : k ≤ p := Int.lt_add_one_iff.mp hk
    by_cases h : k = p
    · subst h
      simp only [tateAdd, tateNeg, x', dif_pos rfl, mCast_rfl, (M.obj _).add_neg_cancel]
    · have hlt : k < p := Int.lt_iff_le_and_ne.mpr ⟨hle, h⟩
      simp only [tateAdd, tateNeg, x', dif_neg h, hx.1 k hlt, ab_neg_zero, (M.obj _).zero_add]
  refine ⟨x', hfilt, hcong, hdiff_zero, ?_⟩
  intro r
  exact ⟨hfilt, fun k _ => by rw [hdiff_zero]; rfl⟩

def projCycle (M : MixedComplex) (htriv : HasTrivialAction M) (n k : Int)
    (x : TateCycle M n) : ChainCycle M (n + 2 * k) :=
  ⟨x.1 k, by
    have h0 := congrFun x.2 k
    rw [tateDiff_trivial M htriv] at h0
    exact (mCast_eq_zero_iff M _ _).mp h0⟩

def projHom (M : MixedComplex) (htriv : HasTrivialAction M) (n k : Int) :
    TateHomology M n → ChainHomology M (n + 2 * k) :=
  Quot.lift (fun x => Quot.mk _ (projCycle M htriv n k x)) (by
    intro x y hrel
    apply Quot.sound
    rcases hrel with ⟨b, hb⟩
    have hbk := congrFun hb k
    rw [tateDiff_trivial M htriv] at hbk
    have hidx : (n + 1) + 2 * k = (n + 2 * k) + 1 := Int.add_right_comm n 1 (2 * k)
    refine ⟨mCast M hidx (b k), ?_⟩
    rw [← mCast_d M hidx (congrArg (· - 1) hidx), mCast_trans M]
    rw [mCast_trans M] at hbk
    exact hbk)

def inclChain (M : MixedComplex) (n k : Int) (v : (M.obj (n + 2 * k)).carrier) : TateChain M n :=
  fun j => if h : j = k then mCast M (by rw [h]) v else (M.obj (n + 2 * j)).zero

def inclCycle (M : MixedComplex) (htriv : HasTrivialAction M) (n k : Int)
    (c : ChainCycle M (n + 2 * k)) : TateCycle M n :=
  ⟨inclChain M n k c.1, by
    funext j
    rw [tateDiff_trivial M htriv]
    simp only [tateZero, inclChain]
    by_cases h : j = k
    · subst h
      simp only [dif_pos rfl, mCast_rfl, c.2, mCast_zero M]
    · simp only [dif_neg h, d_zero M, mCast_zero M]⟩

def inclHom (M : MixedComplex) (htriv : HasTrivialAction M) (n k : Int) :
    ChainHomology M (n + 2 * k) → TateHomology M n :=
  Quot.lift (fun c => Quot.mk _ (inclCycle M htriv n k c)) (by
    intro c1 c2 hrel
    apply Quot.sound
    rcases hrel with ⟨b, hb⟩
    have hidx : (n + 2 * k) + 1 = (n + 1) + 2 * k := (Int.add_right_comm n 1 (2 * k)).symm
    let bT : TateChain M (n + 1) := inclChain M (n + 1) k (mCast M hidx b)
    refine ⟨bT, ?_⟩
    funext j
    rw [tateDiff_trivial M htriv]
    by_cases h : j = k
    · subst h
      simp only [bT, inclChain, inclCycle, tateAdd, tateNeg, dif_pos rfl, mCast_rfl]
      rw [← mCast_d M hidx (congrArg (· - 1) hidx), mCast_trans M, mCast_trans M]
      exact hb
    · simp only [bT, inclChain, inclCycle, tateAdd, tateNeg, dif_neg h, d_zero M, mCast_zero M,
        ab_neg_zero, (M.obj _).zero_add])

theorem proj_incl (M : MixedComplex) (htriv : HasTrivialAction M) (n k : Int)
    (c : ChainHomology M (n + 2 * k)) :
    projHom M htriv n k (inclHom M htriv n k c) = c := by
  refine Quot.ind (β := fun c => projHom M htriv n k (inclHom M htriv n k c) = c)
    (fun x => ?_) c
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  simp only [projCycle, inclCycle, inclChain, dif_pos rfl, mCast_rfl]

theorem proj_incl_ne (M : MixedComplex) (htriv : HasTrivialAction M) (n k j : Int)
    (hne : j ≠ k) (c : ChainHomology M (n + 2 * k)) :
    projHom M htriv n j (inclHom M htriv n k c) = chainHomZero M (n + 2 * j) := by
  refine Quot.ind
    (β := fun c => projHom M htriv n j (inclHom M htriv n k c) = chainHomZero M (n + 2 * j))
    (fun x => ?_) c
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  simp only [projCycle, inclCycle, inclChain, dif_neg hne]

end TrivialActionDegeneration

section EilenbergMacLaneTate

theorem em_tateDiff_zero (A : AbGrp) (n : Int) (x : TateChain (emMixed A) n) :
    tateDiff (emMixed A) n x = tateZero (emMixed A) (n - 1) := by
  funext k
  change ((emMixed A).obj ((n - 1) + 2 * k)).add
      (mCast (emMixed A) _ ((emMixed A).obj ((n + 2 * k) - 1)).zero)
      (mCast (emMixed A) _ ((emMixed A).obj ((n + 2 * (k - 1)) + 1)).zero) =
    ((emMixed A).obj ((n - 1) + 2 * k)).zero
  rw [mCast_zero (emMixed A), mCast_zero (emMixed A), ((emMixed A).obj _).zero_add]

theorem even_idx_zero (k : Int) : 2 * k + 2 * (-k) = 0 := by
  rw [Int.mul_neg, Int.add_right_neg]

theorem even_idx_ne_zero (k j : Int) (hne : j ≠ -k) : 2 * k + 2 * j ≠ 0 := by
  intro h0
  rw [← Int.mul_add] at h0
  rcases Int.mul_eq_zero.mp h0 with h2 | hkj
  · cases h2
  · have heq : j = -k := by
      have h1 := congrArg (fun z => (-k) + z) hkj
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.add_zero] at h1
      exact h1
    exact hne heq

theorem odd_idx_ne_zero (k j : Int) : (2 * k + 1) + 2 * j ≠ 0 := by
  intro h0
  have h1 : (2 * (k + j) + 1) % 2 = 0 % 2 := by
    have heq : 2 * (k + j) + 1 = (2 * k + 1) + 2 * j := by
      rw [Int.mul_add, Int.add_right_comm]
    rw [heq, h0]
  rw [Int.mul_add_emod_self_left] at h1
  cases h1

theorem emObj_zero_eq (A : AbGrp) : (emMixed A).obj 0 = A := by change emObj A 0 = A; exact if_pos rfl

theorem emObj_ne_zero_eq_unit (A : AbGrp) {m : Int} (hm : m ≠ 0)
    (x y : (emObj A m).carrier) : x = y := by
  have h : emObj A m =
      { carrier := Unit, zero := (), add := fun _ _ => (), neg := fun _ => (),
        add_comm := fun _ _ => rfl, add_assoc := fun _ _ _ => rfl,
        zero_add := fun _ => rfl, add_neg_cancel := fun _ => rfl } := if_neg hm
  cases h ▸ x
  cases h ▸ y
  have hcast : ∀ {α β : Type} (heq : α = β) (u v : α),
      (heq ▸ u : β) = (heq ▸ v : β) → u = v := by
    intro α β heq u v huv; subst heq; exact huv
  exact hcast (congrArg AbGrp.carrier h) x y rfl

def emToA (A : AbGrp) (k : Int) : TateHomology (emMixed A) (2 * k) → A.carrier :=
  Quot.lift
    (fun x => (emObj_zero_eq A) ▸ (mCast (emMixed A) (even_idx_zero k) (x.1 (-k))))
    (by
      intro x y hrel
      rcases hrel with ⟨b, hb⟩
      have hbk := congrFun hb (-k)
      rw [em_tateDiff_zero A] at hbk
      simp only [tateZero, tateAdd, tateNeg, mCast_zero (emMixed A)] at hbk
      have hxy : x.1 (-k) = y.1 (-k) := ab_eq_of_add_neg_eq_zero _ hbk.symm
      rw [hxy])

def emOfACycle (A : AbGrp) (k : Int) (a : A.carrier) : TateCycle (emMixed A) (2 * k) :=
  ⟨fun j =>
    if h : j = -k then
      mCast (emMixed A) (by rw [h, even_idx_zero k]) ((emObj_zero_eq A).symm ▸ a)
    else
      ((emMixed A).obj (2 * k + 2 * j)).zero, em_tateDiff_zero A _ _⟩

def emOfA (A : AbGrp) (k : Int) (a : A.carrier) : TateHomology (emMixed A) (2 * k) :=
  Quot.mk _ (emOfACycle A k a)

theorem em_toA_ofA (A : AbGrp) (k : Int) (a : A.carrier) :
    emToA A k (emOfA A k a) = a := by
  change (emObj_zero_eq A) ▸
      (mCast (emMixed A) (even_idx_zero k)
        (if h : (-k) = -k then
          mCast (emMixed A) (by rw [h, even_idx_zero k]) ((emObj_zero_eq A).symm ▸ a)
        else
          ((emMixed A).obj (2 * k + 2 * (-k))).zero)) = a
  rw [dif_pos rfl, mCast_trans (emMixed A)]
  have hinv : ∀ {X Y : AbGrp} (heq : X = Y) (u : Y.carrier),
      (heq ▸ (heq.symm ▸ u : X.carrier) : Y.carrier) = u := by
    intro X Y heq u; subst heq; rfl
  exact hinv (emObj_zero_eq A) a

theorem em_ofA_toA (A : AbGrp) (k : Int) (c : TateHomology (emMixed A) (2 * k)) :
    emOfA A k (emToA A k c) = c := by
  refine Quot.ind (β := fun c => emOfA A k (emToA A k c) = c) (fun x => ?_) c
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  funext j
  by_cases h : j = -k
  · subst h
    change (if h' : (-k) = -k then
        mCast (emMixed A) (by rw [h', even_idx_zero k])
          ((emObj_zero_eq A).symm ▸ ((emObj_zero_eq A) ▸
            (mCast (emMixed A) (even_idx_zero k) (x.1 (-k)))))
      else ((emMixed A).obj (2 * k + 2 * (-k))).zero) = x.1 (-k)
    rw [dif_pos rfl]
    have hinv : ∀ {X Y : AbGrp} (heq : X = Y) (u : X.carrier),
        (heq.symm ▸ (heq ▸ u : Y.carrier) : X.carrier) = u := by
      intro X Y heq u; subst heq; rfl
    rw [hinv (emObj_zero_eq A), mCast_trans (emMixed A)]
    rfl
  · simp only [emOfACycle, dif_neg h]
    exact emObj_ne_zero_eq_unit A (even_idx_ne_zero k j h) _ _

theorem em_odd_zero (A : AbGrp) (k : Int) (c : TateHomology (emMixed A) (2 * k + 1)) :
    c = tateHomZero (emMixed A) (2 * k + 1) := by
  refine Quot.ind (β := fun c => c = tateHomZero (emMixed A) (2 * k + 1)) (fun x => ?_) c
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  funext j
  exact emObj_ne_zero_eq_unit A (odd_idx_ne_zero k j) _ _

end EilenbergMacLaneTate

section CircleMixedCounterexample

abbrev intAb : AbGrp where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg

abbrev unitAb : AbGrp where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl

def circleObj : Int → AbGrp
  | Int.ofNat 0 => intAb
  | Int.ofNat 1 => intAb
  | _ => unitAb

def circleB : (n : Int) → (circleObj n).carrier → (circleObj (n + 1)).carrier
  | Int.ofNat 0, x => x
  | Int.ofNat 1, _ => ()
  | Int.ofNat (_ + 2), _ => ()
  | Int.negSucc 0, _ => (0 : Int)
  | Int.negSucc (_ + 1), _ => ()

def circleMixed : MixedComplex where
  obj := circleObj
  d n _ := (circleObj (n - 1)).zero
  d_add n _ _ := ((circleObj (n - 1)).zero_add _).symm
  d_sq _ _ := rfl
  B := circleB
  B_add n x y := by
    cases n with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => rfl
    | negSucc m =>
      cases m with
      | zero => rfl
      | succ m => rfl
  B_sq n x := by
    cases n with
    | ofNat m =>
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => rfl
    | negSucc m =>
      cases m with
      | zero => rfl
      | succ m =>
        have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        cases m with
        | zero => rfl
        | succ m =>
          have h2 : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
          rfl
  dB_anticomm n x := by
    have hcz : ∀ {a b : Int} (h : a = b),
        (h ▸ (circleObj a).zero : (circleObj b).carrier) = (circleObj b).zero := by
      intro a b h; subst h; rfl
    have hB0 : circleB (n - 1) (circleObj (n - 1)).zero = (circleObj ((n - 1) + 1)).zero := by
      cases n with
      | ofNat m =>
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ m =>
              have h1 : Int.ofNat (m + 3) - 1 = Int.ofNat (m + 2) := by
                change Int.ofNat (m + 2) + 1 - 1 = Int.ofNat (m + 2)
                exact Int.add_sub_cancel _ _
              rw [h1]
              rfl
      | negSucc m =>
        have h1 : Int.negSucc m - 1 = Int.negSucc (m + 1) := rfl
        rw [h1]
        rfl
    rw [hcz, hB0, hcz, (circleObj n).zero_add]

theorem circle_nontrivial_action : ¬ HasTrivialAction circleMixed := by
  intro htriv
  have h1 := htriv 0 (1 : Int)
  cases h1

theorem circle_H0_nontrivial :
    ∃ c : ChainHomology circleMixed 0, c ≠ chainHomZero circleMixed 0 := by
  refine ⟨Quot.mk _ ⟨(1 : Int), rfl⟩, ?_⟩
  intro heq
  let eval0 : ChainHomology circleMixed 0 → Int :=
    Quot.lift (fun x => x.1) (by
      intro x y hrel
      rcases hrel with ⟨b, hb⟩
      have h0 : (0 : Int) = intAb.add x.1 (intAb.neg y.1) := hb
      exact ab_eq_of_add_neg_eq_zero intAb h0.symm)
  have h1 := congrArg eval0 heq
  cases h1

theorem circle_unit_eq (m : Int) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    (x y : (circleObj m).carrier) : x = y := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (hm0 rfl)
    | succ k =>
      cases k with
      | zero => exact False.elim (hm1 rfl)
      | succ k => cases x; cases y; rfl
  | negSucc k => cases x; cases y; rfl

theorem nat_even_or_odd (k : Nat) :
    (∃ q : Nat, k = 2 * q) ∨ (∃ q : Nat, k = 2 * q + 1) := by
  induction k with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨q + 1, by rw [Nat.mul_add]⟩

theorem int_even_or_odd (n : Int) :
    (∃ q : Int, n = 2 * q) ∨ (∃ q : Int, n = 2 * q + 1) := by
  cases n with
  | ofNat k =>
    rcases nat_even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨Int.ofNat q, rfl⟩
    · exact Or.inr ⟨Int.ofNat q, rfl⟩
  | negSucc k =>
    rcases nat_even_or_odd (k + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨-(Int.ofNat q), ?_⟩
      change -(Int.ofNat (k + 1)) = 2 * -(Int.ofNat q)
      rw [hq, Int.mul_neg]
      rfl
    · right
      refine ⟨-(Int.ofNat (q + 1)), ?_⟩
      change -(Int.ofNat (k + 1)) = 2 * -(Int.ofNat (q + 1)) + 1
      have hof : ∀ a b : Nat, Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := fun _ _ => rfl
      rw [hq, hof, hof, Int.neg_add, Int.neg_add, Int.mul_add, Int.mul_neg]
      have h2 : (2 : Int) * (-Int.ofNat 1) + 1 = -Int.ofNat 1 := rfl
      rw [Int.add_assoc, h2]
      rfl

theorem circle_tate_acyclic (n : Int) (c : TateHomology circleMixed n) :
    c = tateHomZero circleMixed n := by
  rcases int_even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine Quot.ind (β := fun c => c = tateHomZero circleMixed (2 * q)) (fun x => ?_) c
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    funext k
    by_cases hk : k = -q
    · subst hk
      have h0 := congrFun x.2 (-q + 1)
      have hd0 : ∀ m y, circleMixed.d m y = (circleMixed.obj (m - 1)).zero := fun _ _ => rfl
      simp only [tateDiff, tateZero] at h0
      rw [hd0, mCast_zero circleMixed, (circleMixed.obj _).zero_add] at h0
      have hB0 : circleMixed.B (2 * q + 2 * (-q + 1 - 1)) (x.1 (-q + 1 - 1)) =
          (circleMixed.obj ((2 * q + 2 * (-q + 1 - 1)) + 1)).zero :=
        (mCast_eq_zero_iff circleMixed _ _).mp h0
      have hsub : -q + 1 - 1 = -q := Int.add_sub_cancel (-q) 1
      have hdeg : 2 * q + 2 * (-q) = 0 := even_idx_zero q
      rw [hsub] at hB0
      have hx0 : mCast circleMixed hdeg (x.1 (-q)) = (0 : Int) := by
        have hB0' := mCast_B circleMixed hdeg (congrArg (· + 1) hdeg) (x.1 (-q))
        rw [hB0, mCast_zero circleMixed] at hB0'
        exact hB0'.symm
      exact (mCast_eq_zero_iff circleMixed hdeg (x.1 (-q))).mp hx0
    · exact circle_unit_eq (2 * q + 2 * k) (even_idx_ne_zero q k hk)
        (by
          intro h1
          have hmod : (2 * (q + k)) % 2 = 1 % 2 := by
            rw [Int.mul_add, h1]
          rw [Int.mul_emod_right] at hmod
          cases hmod) _ _
  · refine Quot.ind (β := fun c => c = tateHomZero circleMixed (2 * q + 1)) (fun x => ?_) c
    apply Quot.sound
    have hdeg1 : (2 * q + 1) + 2 * (-q) = 1 := by
      rw [Int.add_right_comm, even_idx_zero q, Int.zero_add]
    have hdeg0 : ((2 * q + 1) + 1) + 2 * (-q - 1) = 0 := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_eq_add_neg,
        Int.add_assoc (2 * q + 1) 1, Int.add_left_comm 1 (2 * (-q)) (-2)]
      have h1 : (2 * q + 1) + (2 * (-q) + (1 + -2)) = (2 * q + 2 * (-q)) + (1 + (1 + -2)) := by
        rw [← Int.add_assoc, Int.add_right_comm (2 * q) 1 (2 * (-q)), Int.add_assoc]
      rw [h1, even_idx_zero q]
      rfl
    let v0 : (circleMixed.obj 0).carrier := (mCast circleMixed hdeg1 (x.1 (-q)) : Int)
    let b : TateChain circleMixed ((2 * q + 1) + 1) := fun k =>
      if hk : k = -q - 1 then
        mCast circleMixed (show 0 = ((2 * q + 1) + 1) + 2 * k by rw [hk, hdeg0]) v0
      else
        (circleMixed.obj (((2 * q + 1) + 1) + 2 * k)).zero
    refine ⟨b, ?_⟩
    funext k
    by_cases hk : k = -q
    · subst hk
      have hd0 : ∀ m y, circleMixed.d m y = (circleMixed.obj (m - 1)).zero := fun _ _ => rfl
      simp only [tateDiff, tateAdd, tateNeg, tateZero]
      rw [hd0, mCast_zero circleMixed, (circleMixed.obj _).zero_add, mCast_trans circleMixed,
        ab_neg_zero, ab_add_zero]
      have hbk : b (-q - 1) = mCast circleMixed hdeg0.symm v0 := by
        simp only [b, dif_pos rfl]
      rw [hbk]
      have hB1 : circleMixed.B (((2 * q + 1) + 1) + 2 * (-q - 1))
          (mCast circleMixed hdeg0.symm v0) =
          mCast circleMixed (congrArg (· + 1) hdeg0.symm) (circleMixed.B 0 v0) :=
        (mCast_B circleMixed hdeg0.symm (congrArg (· + 1) hdeg0.symm) v0).symm
      rw [hB1, mCast_trans circleMixed]
      change mCast circleMixed _ (mCast circleMixed hdeg1 (x.1 (-q))) = x.1 (-q)
      rw [mCast_trans circleMixed]
      rfl
    · exact circle_unit_eq ((2 * q + 1) + 2 * k) (odd_idx_ne_zero q k)
        (by
          intro h1
          have h2 : 2 * q + 2 * k = 0 := by
            have h3 := congrArg (· - 1) h1
            rw [Int.add_right_comm, Int.add_sub_cancel] at h3
            exact h3
          exact even_idx_ne_zero q k hk h2) _ _

end CircleMixedCounterexample

end OMA.P_mo_425985

open OMA.S_mo_425985 OMA.P_mo_425985 in
theorem OMA.solution : type_of% @OMA.S_mo_425985.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tateDiff_sq
  · intro M htriv
    refine ⟨trivial_spec_degen M htriv, ?_⟩
    intro n k
    exact ⟨projHom M htriv n k, inclHom M htriv n k, proj_incl M htriv n k,
      fun j c hne => ⟨projHom M htriv n j, proj_incl_ne M htriv n k j hne c⟩⟩
  · intro A k
    exact ⟨⟨emToA A k, emOfA A k, em_toA_ofA A k, em_ofA_toA A k⟩, em_odd_zero A k⟩
  · exact ⟨circleMixed, circle_nontrivial_action, circle_H0_nontrivial, circle_tate_acyclic⟩
