import OMAStatements.S_mo_387484

/-!
# Complete proof for mo-387484

We prove `OMA.S_mo_387484.main` in six self-contained parts:
1. Elementary algebra on `AbGrp`, `RingObj`, `nsmul`, `zsmul`, `signInt`, `RingIso`,
   and the separation `¬ RingIso (prodRing Fp Fp) (dualNumRing Fp)` for every prime `p`.
2. General `ZDGA` and cohomology lemmas, including `cohom0Ring` and quasi-isomorphism
   invariance of `H^0`.
3. Construction of `koszulEndDGA R pi hpi`, unified cohomology calculation for regular
   parameter rings, and the degree-0 double centralizer `IsCentralizer0Ring E_Z intRing`.
4. Construction of `modPKoszul p A`, functoriality `mapModPKoszul`, direct 5-lemma
   diagram chase proving `IsQuasiIso f → IsQuasiIso (mapModPKoszul p f)`, and
   quasi-isomorphism invariance of `H^0(modPKoszul p ·)`.
5. Computation of `H^0(modPKoszul p ·)` for `E_Z` (`F_p × F_p`), for arbitrary `F_p`-dgas
   with `H^0 ≅ F_p, H^1 ≅ F_p` (`F_p[η]/(η^2)`), and for `End_A(K_A(π))` of any
   `RamifiedExtRing p hp e` with `e ≥ 2` (`F_p[η]/(η^2)`).
6. Concrete witnesses `fpsEqualCharParamRing` (`F_p[[t]]`) and `eisensteinRamifiedExtRing`
   (`Z[π]/(π^e - p)` for all `e ≥ 2`), followed by assembly of `OMA.solution`.
-/

namespace OMA.P_mo_387484

open OMA.S_mo_387484

/-! ## Section 1: Basic algebra on `AbGrp`, `RingObj`, `signInt`, `RingIso` -/

private noncomputable def invBij {α β : Type} (f : α → β)
    (hsurj : ∀ y, ∃ x, f x = y) (y : β) : α :=
  Classical.choose (hsurj y)

private theorem invBij_right {α β : Type} (f : α → β)
    (hsurj : ∀ y, ∃ x, f x = y) (y : β) : f (invBij f hsurj y) = y :=
  Classical.choose_spec (hsurj y)

private theorem invBij_left {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y)
    (hsurj : ∀ y, ∃ x, f x = y) (x : α) : invBij f hsurj (f x) = x :=
  hinj _ _ (invBij_right f hsurj (f x))

private theorem ab_add_zero (G : AbGrp) (a : G.carrier) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

private theorem ab_add_right_neg (G : AbGrp) (a : G.carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private theorem ab_add_left_cancel (G : AbGrp) {a b c : G.carrier}
    (h : G.add a b = G.add a c) : b = c := by
  have h1 := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at h1
  exact h1

private theorem ab_neg_zero (G : AbGrp) : G.neg G.zero = G.zero := by
  apply ab_add_left_cancel G (a := G.zero)
  rw [ab_add_right_neg, G.zero_add]

private theorem ab_neg_neg (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := by
  apply ab_add_left_cancel G (a := G.neg a)
  rw [ab_add_right_neg, G.add_left_neg]

private theorem ab_neg_add (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply ab_add_left_cancel G (a := G.add a b)
  rw [ab_add_right_neg, G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
    G.add_assoc (G.neg a), ab_add_right_neg, ab_add_zero, ab_add_right_neg]

private theorem ab_eq_of_sub_eq_zero (G : AbGrp) {a b : G.carrier}
    (h : G.add a (G.neg b) = G.zero) : a = b := by
  have h1 := congrArg (fun z => G.add z b) h
  rw [G.add_assoc, G.add_left_neg, ab_add_zero, G.zero_add] at h1
  exact h1

private theorem ab_add_sub_cancel (G : AbGrp) (a b : G.carrier) :
    G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, ab_add_right_neg, ab_add_zero]

private theorem ab_sub_add_cancel (G : AbGrp) (a b : G.carrier) :
    G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.add_left_neg, ab_add_zero]

private theorem ab_hom_zero {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) : f G.zero = H.zero := by
  apply ab_add_left_cancel H (a := f G.zero)
  rw [← hf, G.zero_add, ab_add_zero]

private theorem ab_hom_neg {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) (x : G.carrier) :
    f (G.neg x) = H.neg (f x) := by
  apply ab_add_left_cancel H (a := f x)
  rw [← hf, ab_add_right_neg, ab_hom_zero f hf, ab_add_right_neg]

private theorem nsmul_zero_el (G : AbGrp) : ∀ n : Nat, nsmul G n G.zero = G.zero
  | 0 => rfl
  | n + 1 => by simp only [nsmul, nsmul_zero_el G n, G.zero_add]

private theorem nsmul_add (G : AbGrp) : ∀ (n : Nat) (x y : G.carrier),
    nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0, _, _ => (G.zero_add G.zero).symm
  | n + 1, x, y => by
    simp only [nsmul, nsmul_add G n x y]
    rw [G.add_assoc, ← G.add_assoc (nsmul G n y), G.add_comm (nsmul G n y) x,
      G.add_assoc x, ← G.add_assoc]

private theorem nsmul_neg (G : AbGrp) : ∀ (n : Nat) (x : G.carrier),
    nsmul G n (G.neg x) = G.neg (nsmul G n x)
  | 0, _ => (ab_neg_zero G).symm
  | n + 1, x => by
    simp only [nsmul, nsmul_neg G n x, ab_neg_add]

private theorem nsmul_hom {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) :
    ∀ (n : Nat) (x : G.carrier), f (nsmul G n x) = nsmul H n (f x)
  | 0, _ => ab_hom_zero f hf
  | n + 1, x => by simp only [nsmul, hf, nsmul_hom f hf n x]

private theorem zsmul_one (G : AbGrp) (x : G.carrier) : zsmul G 1 x = x := by
  change G.add G.zero x = x
  exact G.zero_add x

private theorem zsmul_neg_one (G : AbGrp) (x : G.carrier) : zsmul G (-1) x = G.neg x := by
  change G.neg (G.add G.zero x) = G.neg x
  rw [G.zero_add]

private theorem zsmul_zero_el (G : AbGrp) (s : Int) : zsmul G s G.zero = G.zero := by
  cases s with
  | ofNat n => exact nsmul_zero_el G n
  | negSucc n => simp only [zsmul, nsmul_zero_el, ab_neg_zero]

private theorem zsmul_add (G : AbGrp) (s : Int) (x y : G.carrier) :
    zsmul G s (G.add x y) = G.add (zsmul G s x) (zsmul G s y) := by
  cases s with
  | ofNat n => exact nsmul_add G n x y
  | negSucc n => simp only [zsmul, nsmul_add, ab_neg_add]

private theorem zsmul_neg (G : AbGrp) (s : Int) (x : G.carrier) :
    zsmul G s (G.neg x) = G.neg (zsmul G s x) := by
  cases s with
  | ofNat n => exact nsmul_neg G n x
  | negSucc n => simp only [zsmul, nsmul_neg]

private theorem zsmul_hom {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) (s : Int) (x : G.carrier) :
    f (zsmul G s x) = zsmul H s (f x) := by
  cases s with
  | ofNat n => exact nsmul_hom f hf n x
  | negSucc n => simp only [zsmul, ab_hom_neg f hf, nsmul_hom f hf]

private theorem signInt_eq_one_or_neg_one (n : Int) : signInt n = 1 ∨ signInt n = -1 := by
  unfold signInt
  by_cases h : n % 2 = 0
  · left; simp [h]
  · right; simp [h]

private theorem signInt_zero : signInt 0 = 1 := by decide

private theorem signInt_one : signInt 1 = -1 := by decide

private theorem signInt_neg_one : signInt (-1) = -1 := by decide

private theorem signInt_succ (n : Int) : signInt (n + 1) = - signInt n := by
  unfold signInt
  have h : (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 = 0 := h.mpr hn
    simp [hn, h1]

private theorem signInt_add (m n : Int) : signInt (m + n) = signInt m * signInt n := by
  unfold signInt
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, h]
  · have h : (m + n) % 2 = 0 := by omega
    simp [hm, hn, h]

private theorem zsmul_sign_mul (G : AbGrp) (m n : Int) (x : G.carrier) :
    zsmul G (signInt m) (zsmul G (signInt n) x) = zsmul G (signInt (m + n)) x := by
  rw [signInt_add]
  rcases signInt_eq_one_or_neg_one m with hm | hm <;>
  rcases signInt_eq_one_or_neg_one n with hn | hn <;>
  rw [hm, hn]
  · rw [zsmul_one, zsmul_one]; exact (zsmul_one G x).symm
  · rw [zsmul_one, zsmul_neg_one]; exact (zsmul_neg_one G x).symm
  · rw [zsmul_one, zsmul_neg_one]; exact (zsmul_neg_one G x).symm
  · rw [zsmul_neg_one, zsmul_neg_one, ab_neg_neg]; exact (zsmul_one G x).symm

private theorem zsmul_sign_succ_add (G : AbGrp) (n : Int) (x : G.carrier) :
    G.add (zsmul G (signInt (n + 1)) x) (zsmul G (signInt n) x) = G.zero := by
  rw [signInt_succ]
  rcases signInt_eq_one_or_neg_one n with hn | hn
  · rw [hn, zsmul_neg_one, zsmul_one, G.add_left_neg]
  · rw [hn, zsmul_neg_one]
    have h1 : (-(-1 : Int)) = 1 := by decide
    rw [h1, zsmul_one, ab_add_right_neg]

private theorem zsmul_sign_neg (G : AbGrp) (n : Int) (x : G.carrier) :
    zsmul G (signInt (n + 1)) x = G.neg (zsmul G (signInt n) x) := by
  apply ab_add_left_cancel G (a := zsmul G (signInt n) x)
  rw [G.add_comm, zsmul_sign_succ_add, ab_add_right_neg]

private theorem zsmul_nsmul_comm (G : AbGrp) (s : Int) (p : Nat) (x : G.carrier) :
    zsmul G s (nsmul G p x) = nsmul G p (zsmul G s x) := by
  cases s with
  | ofNat m =>
    induction p with
    | zero => exact zsmul_zero_el G (Int.ofNat m)
    | succ k ih =>
      simp only [nsmul]
      rw [zsmul_add, ih]
  | negSucc m =>
    induction p with
    | zero => exact zsmul_zero_el G (Int.negSucc m)
    | succ k ih =>
      simp only [nsmul]
      rw [zsmul_add, ih]

private theorem ring_zero_mul (R : RingObj) (a : R.carrier) : R.mul R.zero a = R.zero :=
  ab_hom_zero (fun x => R.mul x a) (fun x y => R.right_distrib x y a)

private theorem ring_mul_zero (R : RingObj) (a : R.carrier) : R.mul a R.zero = R.zero :=
  ab_hom_zero (fun x => R.mul a x) (fun x y => R.left_distrib a x y)

private theorem ring_neg_mul (R : RingObj) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) :=
  ab_hom_neg (fun x => R.mul x b) (fun x y => R.right_distrib x y b) a

private theorem ring_mul_neg (R : RingObj) (a b : R.carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) :=
  ab_hom_neg (fun x => R.mul a x) (fun x y => R.left_distrib a x y) b

private theorem ring_nsmul_mul_left (R : RingObj) (n : Nat) (a b : R.carrier) :
    R.mul (nsmul R.toAbGrp n a) b = nsmul R.toAbGrp n (R.mul a b) :=
  nsmul_hom (fun x => R.mul x b) (fun x y => R.right_distrib x y b) n a

private theorem ring_nsmul_eq_mul_one (R : RingObj) (n : Nat) (a : R.carrier) :
    nsmul R.toAbGrp n a = R.mul (nsmul R.toAbGrp n R.one) a := by
  rw [ring_nsmul_mul_left, R.one_mul]

private theorem ringIso_refl (R : RingObj) : RingIso R R :=
  ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private theorem ringIso_symm {R S : RingObj} (h : RingIso R S) : RingIso S R := by
  rcases h with ⟨f, hone, hadd, hmul, hinj, hsurj⟩
  let g := invBij f hsurj
  have hfg : ∀ y, f (g y) = y := invBij_right f hsurj
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · apply hinj; rw [hfg, hone]
  · intro x y; apply hinj; rw [hfg, hadd, hfg, hfg]
  · intro x y; apply hinj; rw [hfg, hmul, hfg, hfg]
  · intro x y hxy
    have := congrArg f hxy
    rw [hfg, hfg] at this
    exact this
  · intro y; exact ⟨f y, invBij_left f hinj hsurj y⟩

private theorem ringIso_trans {R S T : RingObj} (h1 : RingIso R S) (h2 : RingIso S T) :
    RingIso R T := by
  rcases h1 with ⟨f, hone1, hadd1, hmul1, hinj1, hsurj1⟩
  rcases h2 with ⟨g, hone2, hadd2, hmul2, hinj2, hsurj2⟩
  refine ⟨fun x => g (f x), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hone1, hone2]
  · intro x y; dsimp only; rw [hadd1, hadd2]
  · intro x y; dsimp only; rw [hmul1, hmul2]
  · intro x y hxy; exact hinj1 _ _ (hinj2 _ _ hxy)
  · intro z
    rcases hsurj2 z with ⟨y, hy⟩
    rcases hsurj1 y with ⟨x, hx⟩
    exact ⟨x, by dsimp only; rw [hx, hy]⟩

private theorem fpRing_sq_eq_zero {p : Nat} (hp : IsPrimeNat p) (a : (fpRing p hp.1).carrier)
    (h : (fpRing p hp.1).mul a a = (fpRing p hp.1).zero) : a = (fpRing p hp.1).zero := by
  have hval : (a.val * a.val) % p = 0 := congrArg Fin.val h
  have hdvd : p ∣ a.val * a.val := Nat.dvd_of_mod_eq_zero hval
  have ha : p ∣ a.val := (hp.2 a.val a.val hdvd).elim id id
  rcases ha with ⟨k, hk⟩
  apply Fin.ext
  change a.val = 0
  cases k with
  | zero => omega
  | succ k' =>
    have hge : a.val ≥ p := by
      have : p * (k' + 1) = p * k' + p := Nat.mul_succ p k'
      omega
    have hlt : a.val < p := a.isLt
    omega

private theorem not_ringIso_prod_dual (p : Nat) (hp : IsPrimeNat p) :
    ¬ RingIso (prodRing (fpRing p hp.1) (fpRing p hp.1)) (dualNumRing (fpRing p hp.1)) := by
  intro ⟨f, _, hadd, hmul, hinj, hsurj⟩
  let Fp := fpRing p hp.1
  have hp2 : p ≥ 2 := hp.1
  have hf0 : f (prodRing Fp Fp).zero = (dualNumRing Fp).zero :=
    ab_hom_zero f hadd
  let eta : (dualNumRing Fp).carrier := (Fp.zero, Fp.one)
  have heta_ne : eta ≠ (dualNumRing Fp).zero := by
    intro h
    have h2 : Fp.one = Fp.zero := congrArg Prod.snd h
    have hv : 1 % p = 0 := congrArg Fin.val h2
    have hlt : 1 % p = 1 := Nat.mod_eq_of_lt (by omega : 1 < p)
    omega
  have heta_sq : (dualNumRing Fp).mul eta eta = (dualNumRing Fp).zero := by
    apply Prod.ext
    · exact ring_zero_mul Fp Fp.zero
    · change Fp.add (Fp.mul Fp.zero Fp.one) (Fp.mul Fp.one Fp.zero) = Fp.zero
      rw [ring_zero_mul, ring_mul_zero, Fp.zero_add]
  rcases hsurj eta with ⟨x, hx⟩
  have hfx2 : f ((prodRing Fp Fp).mul x x) = f (prodRing Fp Fp).zero := by
    rw [hmul, hx, heta_sq, hf0]
  have hx2 : (prodRing Fp Fp).mul x x = (prodRing Fp Fp).zero := hinj _ _ hfx2
  have hx1 : x.1 = Fp.zero := fpRing_sq_eq_zero hp x.1 (congrArg Prod.fst hx2)
  have hx2' : x.2 = Fp.zero := fpRing_sq_eq_zero hp x.2 (congrArg Prod.snd hx2)
  have hx0 : x = (prodRing Fp Fp).zero := Prod.ext hx1 hx2'
  rw [hx0, hf0] at hx
  exact heta_ne hx.symm

/-! ## Section 2: `ZDGA`, `Cohom`, `cohom0Ring`, and `IsQuasiIso` lemmas -/

private def prodAb (G H : AbGrp) : AbGrp where
  carrier := G.carrier × H.carrier
  zero := (G.zero, H.zero)
  add := fun x y => (G.add x.1 y.1, H.add x.2 y.2)
  neg := fun x => (G.neg x.1, H.neg x.2)
  add_assoc := fun a b c => Prod.ext (G.add_assoc a.1 b.1 c.1) (H.add_assoc a.2 b.2 c.2)
  zero_add := fun a => Prod.ext (G.zero_add a.1) (H.zero_add a.2)
  add_left_neg := fun a => Prod.ext (G.add_left_neg a.1) (H.add_left_neg a.2)
  add_comm := fun a b => Prod.ext (G.add_comm a.1 b.1) (H.add_comm a.2 b.2)

private theorem cast_zero (A : ZDGA) {m n : Int} (h : m = n) :
    (h ▸ (A.deg m).zero : (A.deg n).carrier) = (A.deg n).zero := by
  cases h; rfl

private theorem cast_add (A : ZDGA) {m n : Int} (h : m = n)
    (x y : (A.deg m).carrier) :
    (h ▸ (A.deg m).add x y : (A.deg n).carrier) =
      (A.deg n).add (h ▸ x) (h ▸ y) := by
  cases h; rfl

private theorem cast_neg (A : ZDGA) {m n : Int} (h : m = n)
    (x : (A.deg m).carrier) :
    (h ▸ (A.deg m).neg x : (A.deg n).carrier) =
      (A.deg n).neg (h ▸ x) := by
  cases h; rfl

private theorem cast_nsmul (A : ZDGA) {m n : Int} (h : m = n)
    (k : Nat) (x : (A.deg m).carrier) :
    (h ▸ nsmul (A.deg m) k x : (A.deg n).carrier) =
      nsmul (A.deg n) k (h ▸ x) := by
  cases h; rfl

private theorem cast_zsmul (A : ZDGA) {m n : Int} (h : m = n)
    (s : Int) (x : (A.deg m).carrier) :
    (h ▸ zsmul (A.deg m) s x : (A.deg n).carrier) =
      zsmul (A.deg n) s (h ▸ x) := by
  cases h; rfl

private theorem cast_trans (A : ZDGA) {m n k : Int} (h1 : m = n) (h2 : n = k)
    (x : (A.deg m).carrier) :
    (h2 ▸ (h1 ▸ x : (A.deg n).carrier) : (A.deg k).carrier) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

private theorem cast_hom {A B : ZDGA} (f : ZDGAHom A B) {m n : Int} (h : m = n)
    (x : (A.deg m).carrier) :
    f.toFun n (h ▸ x) = h ▸ f.toFun m x := by
  cases h; rfl

private theorem dga_d_zero (A : ZDGA) (n : Int) :
    A.d n (A.deg n).zero = (A.deg (n + 1)).zero :=
  ab_hom_zero (A.d n) (A.d_add n)

private theorem dga_d_neg (A : ZDGA) (n : Int) (x : (A.deg n).carrier) :
    A.d n ((A.deg n).neg x) = (A.deg (n + 1)).neg (A.d n x) :=
  ab_hom_neg (A.d n) (A.d_add n) x

private theorem dga_d_nsmul (A : ZDGA) (n : Int) (k : Nat) (x : (A.deg n).carrier) :
    A.d n (nsmul (A.deg n) k x) = nsmul (A.deg (n + 1)) k (A.d n x) :=
  nsmul_hom (A.d n) (A.d_add n) k x

private theorem dga_d_zsmul (A : ZDGA) (n : Int) (s : Int) (x : (A.deg n).carrier) :
    A.d n (zsmul (A.deg n) s x) = zsmul (A.deg (n + 1)) s (A.d n x) :=
  zsmul_hom (A.d n) (A.d_add n) s x

private theorem dga_mul_zero_left (A : ZDGA) (m n : Int) (y : (A.deg n).carrier) :
    A.mul m n (A.deg m).zero y = (A.deg (m + n)).zero :=
  ab_hom_zero (fun x => A.mul m n x y) (fun x1 x2 => A.mul_add_right m n x1 x2 y)

private theorem dga_mul_zero_right (A : ZDGA) (m n : Int) (x : (A.deg m).carrier) :
    A.mul m n x (A.deg n).zero = (A.deg (m + n)).zero :=
  ab_hom_zero (fun y => A.mul m n x y) (fun y1 y2 => A.mul_add_left m n x y1 y2)

private theorem dga_mul_neg_left (A : ZDGA) (m n : Int)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n ((A.deg m).neg x) y = (A.deg (m + n)).neg (A.mul m n x y) :=
  ab_hom_neg (fun u => A.mul m n u y) (fun u1 u2 => A.mul_add_right m n u1 u2 y) x

private theorem dga_mul_neg_right (A : ZDGA) (m n : Int)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x ((A.deg n).neg y) = (A.deg (m + n)).neg (A.mul m n x y) :=
  ab_hom_neg (fun v => A.mul m n x v) (fun v1 v2 => A.mul_add_left m n x v1 v2) y

private theorem dga_mul_nsmul_left (A : ZDGA) (m n : Int) (k : Nat)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n (nsmul (A.deg m) k x) y = nsmul (A.deg (m + n)) k (A.mul m n x y) :=
  nsmul_hom (fun u => A.mul m n u y) (fun u1 u2 => A.mul_add_right m n u1 u2 y) k x

private theorem dga_mul_nsmul_right (A : ZDGA) (m n : Int) (k : Nat)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x (nsmul (A.deg n) k y) = nsmul (A.deg (m + n)) k (A.mul m n x y) :=
  nsmul_hom (fun v => A.mul m n x v) (fun v1 v2 => A.mul_add_left m n x v1 v2) k y

private theorem dga_mul_zsmul_left (A : ZDGA) (m n : Int) (s : Int)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n (zsmul (A.deg m) s x) y = zsmul (A.deg (m + n)) s (A.mul m n x y) :=
  zsmul_hom (fun u => A.mul m n u y) (fun u1 u2 => A.mul_add_right m n u1 u2 y) s x

private theorem dga_mul_zsmul_right (A : ZDGA) (m n : Int) (s : Int)
    (x : (A.deg m).carrier) (y : (A.deg n).carrier) :
    A.mul m n x (zsmul (A.deg n) s y) = zsmul (A.deg (m + n)) s (A.mul m n x y) :=
  zsmul_hom (fun v => A.mul m n x v) (fun v1 v2 => A.mul_add_left m n x v1 v2) s y

private theorem hom_map_zero {A B : ZDGA} (f : ZDGAHom A B) (n : Int) :
    f.toFun n (A.deg n).zero = (B.deg n).zero :=
  ab_hom_zero (f.toFun n) (f.map_add n)

private theorem hom_map_neg {A B : ZDGA} (f : ZDGAHom A B) (n : Int) (x : (A.deg n).carrier) :
    f.toFun n ((A.deg n).neg x) = (B.deg n).neg (f.toFun n x) :=
  ab_hom_neg (f.toFun n) (f.map_add n) x

private theorem hom_map_nsmul {A B : ZDGA} (f : ZDGAHom A B) (n : Int) (k : Nat)
    (x : (A.deg n).carrier) :
    f.toFun n (nsmul (A.deg n) k x) = nsmul (B.deg n) k (f.toFun n x) :=
  nsmul_hom (f.toFun n) (f.map_add n) k x

private theorem hom_map_zsmul {A B : ZDGA} (f : ZDGAHom A B) (n : Int) (s : Int)
    (x : (A.deg n).carrier) :
    f.toFun n (zsmul (A.deg n) s x) = zsmul (B.deg n) s (f.toFun n x) :=
  zsmul_hom (f.toFun n) (f.map_add n) s x

private theorem cohomRel_refl (A : ZDGA) (n : Int) (x : Cocycle A n) :
    CohomRel A n x x :=
  ⟨(A.deg (n - 1)).zero, by
    rw [ab_add_right_neg, dga_d_zero, cast_zero]⟩

private theorem cohomRel_symm (A : ZDGA) (n : Int) {x y : Cocycle A n}
    (h : CohomRel A n x y) : CohomRel A n y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨(A.deg (n - 1)).neg z, ?_⟩
  rw [dga_d_neg, cast_neg, ← hz, ab_neg_add, ab_neg_neg, (A.deg n).add_comm]

private theorem cohomRel_trans (A : ZDGA) (n : Int) {x y z : Cocycle A n}
    (h1 : CohomRel A n x y) (h2 : CohomRel A n y z) : CohomRel A n x z := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨(A.deg (n - 1)).add u v, ?_⟩
  rw [A.d_add, cast_add, ← hu, ← hv]
  rw [(A.deg n).add_assoc, ← (A.deg n).add_assoc ((A.deg n).neg y.val),
    (A.deg n).add_left_neg, (A.deg n).zero_add]

private theorem quot_cohom_eq_iff (A : ZDGA) (n : Int) (x y : Cocycle A n) :
    Quot.mk (CohomRel A n) x = Quot.mk (CohomRel A n) y ↔ CohomRel A n x y := by
  constructor
  · intro h
    let P : Cohom A n → Prop :=
      Quot.lift (fun z => CohomRel A n x z)
        (fun a b hab => propext ⟨fun hxa => cohomRel_trans A n hxa hab,
          fun hxb => cohomRel_trans A n hxb (cohomRel_symm A n hab)⟩)
    have hP : P (Quot.mk (CohomRel A n) x) = P (Quot.mk (CohomRel A n) y) := congrArg P h
    exact hP.mp (cohomRel_refl A n x)
  · exact Quot.sound

private def cocycleZero (A : ZDGA) (n : Int) : Cocycle A n :=
  ⟨(A.deg n).zero, dga_d_zero A n⟩

private def cocycleAdd (A : ZDGA) (n : Int) (a b : Cocycle A n) : Cocycle A n :=
  ⟨(A.deg n).add a.val b.val, by
    rw [A.d_add, a.property, b.property, (A.deg (n + 1)).zero_add]⟩

private def cocycleNeg (A : ZDGA) (n : Int) (a : Cocycle A n) : Cocycle A n :=
  ⟨(A.deg n).neg a.val, by
    rw [dga_d_neg, a.property, ab_neg_zero]⟩

private def cocycleOne (A : ZDGA) : Cocycle A 0 :=
  ⟨A.one, A.d_one⟩

private def cocycleMul0 (A : ZDGA) (a b : Cocycle A 0) : Cocycle A 0 :=
  ⟨(Int.add_zero 0) ▸ A.mul 0 0 a.val b.val, by
    have hdm := A.d_mul 0 0 a.val b.val
    rw [a.property, b.property, dga_mul_zero_left, dga_mul_zero_right,
      cast_zero A (by omega : ((0 : Int) + 1) + 0 = (0 + 0) + 1),
      cast_zero A (Int.add_assoc 0 0 1).symm, zsmul_zero_el, (A.deg ((0 + 0) + 1)).zero_add] at hdm
    have hcastd : ∀ {k : Int} (h : k = 0) (x : (A.deg k).carrier),
        A.d k x = (A.deg (k + 1)).zero → A.d 0 (h ▸ x) = (A.deg (0 + 1)).zero := by
      intro k h x hx; cases h; exact hx
    exact hcastd (Int.add_zero 0) (A.mul 0 0 a.val b.val) hdm⟩

private theorem cocycleMul0_rel_left (A : ZDGA) {a1 a2 : Cocycle A 0} (b : Cocycle A 0)
    (h : CohomRel A 0 a1 a2) : CohomRel A 0 (cocycleMul0 A a1 b) (cocycleMul0 A a2 b) := by
  rcases h with ⟨z, hz⟩
  refine ⟨(by decide : ((0 : Int) - 1) + 0 = 0 - 1) ▸ A.mul (0 - 1) 0 z b.val, ?_⟩
  have hdm := A.d_mul (0 - 1) 0 z b.val
  rw [b.property, dga_mul_zero_right, cast_zero A (Int.add_assoc (0 - 1) 0 1).symm,
    zsmul_zero_el, ab_add_zero] at hdm
  have h1 : (A.deg 0).add (cocycleMul0 A a1 b).val ((A.deg 0).neg (cocycleMul0 A a2 b).val) =
      (Int.add_zero 0) ▸ A.mul 0 0 ((A.deg 0).add a1.val ((A.deg 0).neg a2.val)) b.val := by
    change (A.deg 0).add ((Int.add_zero 0) ▸ A.mul 0 0 a1.val b.val)
      ((A.deg 0).neg ((Int.add_zero 0) ▸ A.mul 0 0 a2.val b.val)) = _
    rw [A.mul_add_right, dga_mul_neg_left,
      cast_add A (Int.add_zero 0), cast_neg A (Int.add_zero 0)]
  rw [h1, hz]
  have hc1 : ∀ {k : Int} (hk : k = 0) (u : (A.deg k).carrier),
      ((Int.add_zero 0) ▸ A.mul 0 0 (hk ▸ u) b.val : (A.deg 0).carrier) =
      (by omega : k + 0 = 0) ▸ A.mul k 0 u b.val := by
    intro k hk u; cases hk; rfl
  rw [hc1 (by omega : ((0 : Int) - 1) + 1 = 0) (A.d (0 - 1) z)]
  have hc2 : ∀ {k : Int} (hk : k = 0 - 1) (u : (A.deg k).carrier),
      ((by omega : ((0 : Int) - 1) + 1 = 0) ▸ A.d (0 - 1) (hk ▸ u) : (A.deg 0).carrier) =
      (by omega : k + 1 = 0) ▸ A.d k u := by
    intro k hk u; cases hk; rfl
  rw [hc2 (by decide : ((0 : Int) - 1) + 0 = 0 - 1) (A.mul (0 - 1) 0 z b.val), hdm]

private theorem cocycleMul0_rel_right (A : ZDGA) (a : Cocycle A 0) {b1 b2 : Cocycle A 0}
    (h : CohomRel A 0 b1 b2) : CohomRel A 0 (cocycleMul0 A a b1) (cocycleMul0 A a b2) := by
  rcases h with ⟨z, hz⟩
  refine ⟨(by decide : (0 : Int) + (0 - 1) = 0 - 1) ▸ A.mul 0 (0 - 1) a.val z, ?_⟩
  have hdm := A.d_mul 0 (0 - 1) a.val z
  rw [a.property, dga_mul_zero_left,
    cast_zero A (by omega : ((0 : Int) + 1) + (0 - 1) = (0 + (0 - 1)) + 1),
    (A.deg ((0 + (0 - 1)) + 1)).zero_add, signInt_zero, zsmul_one] at hdm
  have h1 : (A.deg 0).add (cocycleMul0 A a b1).val ((A.deg 0).neg (cocycleMul0 A a b2).val) =
      (Int.add_zero 0) ▸ A.mul 0 0 a.val ((A.deg 0).add b1.val ((A.deg 0).neg b2.val)) := by
    change (A.deg 0).add ((Int.add_zero 0) ▸ A.mul 0 0 a.val b1.val)
      ((A.deg 0).neg ((Int.add_zero 0) ▸ A.mul 0 0 a.val b2.val)) = _
    rw [A.mul_add_left, dga_mul_neg_right,
      cast_add A (Int.add_zero 0), cast_neg A (Int.add_zero 0)]
  rw [h1, hz]
  have hc1 : ∀ {k : Int} (hk : k = 0) (u : (A.deg k).carrier),
      ((Int.add_zero 0) ▸ A.mul 0 0 a.val (hk ▸ u) : (A.deg 0).carrier) =
      (by omega : 0 + k = 0) ▸ A.mul 0 k a.val u := by
    intro k hk u; cases hk; rfl
  rw [hc1 (by omega : ((0 : Int) - 1) + 1 = 0) (A.d (0 - 1) z)]
  have hc2 : ∀ {k : Int} (hk : k = 0 - 1) (u : (A.deg k).carrier),
      ((by omega : ((0 : Int) - 1) + 1 = 0) ▸ A.d (0 - 1) (hk ▸ u) : (A.deg 0).carrier) =
      (by omega : k + 1 = 0) ▸ A.d k u := by
    intro k hk u; cases hk; rfl
  rw [hc2 (by decide : (0 : Int) + (0 - 1) = 0 - 1) (A.mul 0 (0 - 1) a.val z), hdm]

private def cohom0Add (A : ZDGA) : Cohom A 0 → Cohom A 0 → Cohom A 0 :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk (CohomRel A 0) (cocycleAdd A 0 a b))
      (fun b1 b2 ⟨z, hz⟩ => Quot.sound ⟨z, by
        change (A.deg 0).add ((A.deg 0).add a.val b1.val)
          ((A.deg 0).neg ((A.deg 0).add a.val b2.val)) = _
        rw [ab_neg_add, (A.deg 0).add_assoc, ← (A.deg 0).add_assoc b1.val,
          (A.deg 0).add_comm b1.val ((A.deg 0).neg a.val), ← (A.deg 0).add_assoc a.val,
          ← (A.deg 0).add_assoc a.val ((A.deg 0).neg a.val), ab_add_right_neg,
          (A.deg 0).zero_add, hz]⟩))
    (fun a1 a2 ⟨z, hz⟩ => funext fun y => by
      induction y using Quot.ind with
      | _ b =>
        exact Quot.sound ⟨z, by
          change (A.deg 0).add ((A.deg 0).add a1.val b.val)
            ((A.deg 0).neg ((A.deg 0).add a2.val b.val)) = _
          rw [ab_neg_add, (A.deg 0).add_assoc, ← (A.deg 0).add_assoc b.val,
            (A.deg 0).add_comm b.val ((A.deg 0).neg a2.val), (A.deg 0).add_assoc ((A.deg 0).neg a2.val),
            ab_add_right_neg, ab_add_zero, hz]⟩)

private def cohom0Mul (A : ZDGA) : Cohom A 0 → Cohom A 0 → Cohom A 0 :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk (CohomRel A 0) (cocycleMul0 A a b))
      (fun _ _ h => Quot.sound (cocycleMul0_rel_right A a h)))
    (fun _ _ h => funext fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (cocycleMul0_rel_left A b h))

private def cohom0Ring (A : ZDGA) : RingObj where
  carrier := Cohom A 0
  zero := Quot.mk (CohomRel A 0) (cocycleZero A 0)
  add := cohom0Add A
  neg := Quot.lift
    (fun a => Quot.mk (CohomRel A 0) (cocycleNeg A 0 a))
    (fun a b ⟨z, hz⟩ => Quot.sound ⟨(A.deg (0 - 1)).neg z, by
      change (A.deg 0).add ((A.deg 0).neg a.val) ((A.deg 0).neg ((A.deg 0).neg b.val)) =
        (by omega : ((0 : Int) - 1) + 1 = 0) ▸ A.d (0 - 1) ((A.deg (0 - 1)).neg z)
      rw [dga_d_neg, cast_neg A (by omega : ((0 : Int) - 1) + 1 = 0), ← hz, ab_neg_add]⟩)
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (CohomRel A 0)) (Subtype.ext ((A.deg 0).add_assoc x.val y.val z.val))
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (CohomRel A 0)) (Subtype.ext ((A.deg 0).zero_add x.val))
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (CohomRel A 0)) (Subtype.ext ((A.deg 0).add_left_neg x.val))
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (CohomRel A 0)) (Subtype.ext ((A.deg 0).add_comm x.val y.val))
  one := Quot.mk (CohomRel A 0) (cocycleOne A)
  mul := cohom0Mul A
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply congrArg (Quot.mk (CohomRel A 0))
    apply Subtype.ext
    change (Int.add_zero 0) ▸ A.mul 0 0 ((Int.add_zero 0) ▸ A.mul 0 0 x.val y.val) z.val =
      (Int.add_zero 0) ▸ A.mul 0 0 x.val ((Int.add_zero 0) ▸ A.mul 0 0 y.val z.val)
    have h1 : ∀ {k : Int} (hk : k = 0) (u : (A.deg k).carrier),
        ((Int.add_zero 0) ▸ A.mul 0 0 (hk ▸ u) z.val : (A.deg 0).carrier) =
        (by omega : k + 0 = 0) ▸ A.mul k 0 u z.val := by
      intro k hk u; cases hk; rfl
    have h2 : ∀ {k : Int} (hk : k = 0) (u : (A.deg k).carrier),
        ((Int.add_zero 0) ▸ A.mul 0 0 x.val (hk ▸ u) : (A.deg 0).carrier) =
        (by omega : 0 + k = 0) ▸ A.mul 0 k x.val u := by
      intro k hk u; cases hk; rfl
    rw [h1 (Int.add_zero 0) (A.mul 0 0 x.val y.val),
      h2 (Int.add_zero 0) (A.mul 0 0 y.val z.val), ← A.mul_assoc 0 0 0 x.val y.val z.val]
  one_mul := fun a => by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk (CohomRel A 0))
    apply Subtype.ext
    exact A.one_mul 0 x.val
  mul_one := fun a => by
    induction a using Quot.ind with | _ x =>
    apply congrArg (Quot.mk (CohomRel A 0))
    apply Subtype.ext
    exact A.mul_one 0 x.val
  left_distrib := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply congrArg (Quot.mk (CohomRel A 0))
    apply Subtype.ext
    change (Int.add_zero 0) ▸ A.mul 0 0 x.val ((A.deg 0).add y.val z.val) =
      (A.deg 0).add ((Int.add_zero 0) ▸ A.mul 0 0 x.val y.val)
        ((Int.add_zero 0) ▸ A.mul 0 0 x.val z.val)
    rw [A.mul_add_left, cast_add A (Int.add_zero 0)]
  right_distrib := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply congrArg (Quot.mk (CohomRel A 0))
    apply Subtype.ext
    change (Int.add_zero 0) ▸ A.mul 0 0 ((A.deg 0).add x.val y.val) z.val =
      (A.deg 0).add ((Int.add_zero 0) ▸ A.mul 0 0 x.val z.val)
        ((Int.add_zero 0) ▸ A.mul 0 0 y.val z.val)
    rw [A.mul_add_right, cast_add A (Int.add_zero 0)]

private theorem isCohom0Ring_iff_ringIso (A : ZDGA) (R : RingObj) :
    IsCohom0Ring A R ↔ RingIso (cohom0Ring A) R := by
  constructor
  · intro ⟨e, hinj, hsurj, hone, hadd, hmul⟩
    refine ⟨e, hone, ?_, ?_, hinj, hsurj⟩
    · intro x y
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact hadd a b
    · intro x y
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact hmul a b
  · intro ⟨e, hone, hadd, hmul, hinj, hsurj⟩
    exact ⟨e, hinj, hsurj, hone,
      fun a b => hadd (Quot.mk (CohomRel A 0) a) (Quot.mk (CohomRel A 0) b),
      fun a b => hmul (Quot.mk (CohomRel A 0) a) (Quot.mk (CohomRel A 0) b)⟩

private theorem mapCohom0_ringIso {A B : ZDGA} (f : ZDGAHom A B) (hf : IsQuasiIso f) :
    RingIso (cohom0Ring A) (cohom0Ring B) := by
  refine ⟨mapCohom f 0, ?_, ?_, ?_, (hf 0).1, (hf 0).2⟩
  · apply congrArg (Quot.mk (CohomRel B 0))
    exact Subtype.ext f.map_one
  · intro x y
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply congrArg (Quot.mk (CohomRel B 0))
    exact Subtype.ext (f.map_add 0 a.val b.val)
  · intro x y
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply congrArg (Quot.mk (CohomRel B 0))
    apply Subtype.ext
    change f.toFun 0 ((Int.add_zero 0) ▸ A.mul 0 0 a.val b.val) =
      (Int.add_zero 0) ▸ B.mul 0 0 (f.toFun 0 a.val) (f.toFun 0 b.val)
    rw [cast_hom f (Int.add_zero 0), f.map_mul 0 0 a.val b.val]

private theorem isQuasiIso_of_degBij {A B : ZDGA} (f : ZDGAHom A B)
    (hinj : ∀ n x y, f.toFun n x = f.toFun n y → x = y)
    (hsurj : ∀ n y, ∃ x, f.toFun n x = y) : IsQuasiIso f := by
  intro n
  constructor
  · intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have hrel := (quot_cohom_eq_iff B n ⟨f.toFun n a.val, _⟩ ⟨f.toFun n b.val, _⟩).mp hxy
    apply Quot.sound
    rcases hrel with ⟨w, hw⟩
    rcases hsurj (n - 1) w with ⟨z, rfl⟩
    refine ⟨z, hinj n _ _ ?_⟩
    rw [f.map_add, hom_map_neg, hw, cast_hom f (by omega : (n - 1) + 1 = n), f.map_d]
  · intro y
    induction y using Quot.ind with | _ b =>
    rcases hsurj n b.val with ⟨a, ha⟩
    have hda : A.d n a = (A.deg (n + 1)).zero := by
      apply hinj (n + 1)
      rw [f.map_d, ha, b.property, hom_map_zero]
    refine ⟨Quot.mk (CohomRel A n) ⟨a, hda⟩, ?_⟩
    apply congrArg (Quot.mk (CohomRel B n))
    exact Subtype.ext ha

/-! ## Section 3: `koszulEndDGA`, unified cohomology, and double centralizer -/

private def koszulDeg (R : RingObj) : Int → AbGrp
  | Int.negSucc 0 => R.toAbGrp
  | Int.ofNat 0 => prodAb R.toAbGrp R.toAbGrp
  | Int.ofNat 1 => R.toAbGrp
  | _ => unitAbGrp

private theorem koszulDeg_out_eq_zero (R : RingObj) (n : Int)
    (hm1 : n ≠ -1) (h0 : n ≠ 0) (h1 : n ≠ 1) (x : (koszulDeg R n).carrier) :
    x = (koszulDeg R n).zero := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k' =>
      cases k' with
      | zero => exact absurd rfl h1
      | succ _ => rfl
  | negSucc k =>
    cases k with
    | zero => exact absurd rfl hm1
    | succ _ => rfl

private def koszulD (R : RingObj) (pi : R.carrier) :
    ∀ n : Int, (koszulDeg R n).carrier → (koszulDeg R (n + 1)).carrier
  | Int.negSucc 0, x => (R.mul pi x, R.mul pi x)
  | Int.ofNat 0, ab => R.mul pi (R.add ab.2 (R.neg ab.1))
  | _, _ => (koszulDeg R _).zero

private def koszulMul (R : RingObj) :
    ∀ m n : Int, (koszulDeg R m).carrier → (koszulDeg R n).carrier →
      (koszulDeg R (m + n)).carrier
  | Int.negSucc 0, Int.ofNat 0, x, ab => R.mul x ab.1
  | Int.negSucc 0, Int.ofNat 1, x, y => (R.zero, R.mul x y)
  | Int.ofNat 0, Int.negSucc 0, ab, x => R.mul ab.2 x
  | Int.ofNat 0, Int.ofNat 0, ab, cd => (R.mul ab.1 cd.1, R.mul ab.2 cd.2)
  | Int.ofNat 0, Int.ofNat 1, ab, y => R.mul ab.1 y
  | Int.ofNat 1, Int.negSucc 0, y, x => (R.mul y x, R.zero)
  | Int.ofNat 1, Int.ofNat 0, y, ab => R.mul y ab.2
  | _, _, _, _ => (koszulDeg R _).zero

private theorem koszulD_zero (R : RingObj) (pi : R.carrier) (n : Int) :
    koszulD R pi n (koszulDeg R n).zero = (koszulDeg R (n + 1)).zero := by
  by_cases hn : n = -1 ∨ n = 0
  · rcases hn with rfl | rfl
    · change (R.mul pi R.zero, R.mul pi R.zero) = (R.zero, R.zero)
      rw [ring_mul_zero]
    · change R.mul pi (R.add R.zero (R.neg R.zero)) = R.zero
      rw [ab_neg_zero, R.zero_add, ring_mul_zero]
  · have hm1 : n ≠ -1 := fun h => hn (Or.inl h)
    have h0 : n ≠ 0 := fun h => hn (Or.inr h)
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact absurd rfl h0
      | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => exact absurd rfl hm1
      | succ _ => rfl

private theorem koszulMul_zero_left (R : RingObj) (m n : Int) (v : (koszulDeg R n).carrier) :
    koszulMul R m n (koszulDeg R m).zero v = (koszulDeg R (m + n)).zero := by
  by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
  · rcases hm with rfl | rfl | rfl <;>
    by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
    · rcases hn with rfl | rfl | rfl
      · rfl
      · exact ring_zero_mul R v.1
      · exact Prod.ext rfl (ring_zero_mul R v)
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
    · rcases hn with rfl | rfl | rfl
      · exact ring_zero_mul R v
      · exact Prod.ext (ring_zero_mul R v.1) (ring_zero_mul R v.2)
      · exact ring_zero_mul R v
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
    · rcases hn with rfl | rfl | rfl
      · exact Prod.ext (ring_zero_mul R v) rfl
      · exact ring_zero_mul R v.2
      · rfl
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
  · cases m with
    | ofNat k =>
      cases k with
      | zero => exact absurd (Or.inr (Or.inl rfl)) hm
      | succ k' => cases k' with
        | zero => exact absurd (Or.inr (Or.inr rfl)) hm
        | succ _ => rfl
    | negSucc k => cases k with
      | zero => exact absurd (Or.inl rfl) hm
      | succ _ => rfl

private theorem koszulMul_zero_right (R : RingObj) (m n : Int) (u : (koszulDeg R m).carrier) :
    koszulMul R m n u (koszulDeg R n).zero = (koszulDeg R (m + n)).zero := by
  by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
  · rcases hm with rfl | rfl | rfl <;>
    by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
    · rcases hn with rfl | rfl | rfl
      · rfl
      · exact ring_mul_zero R u
      · exact Prod.ext rfl (ring_mul_zero R u)
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
    · rcases hn with rfl | rfl | rfl
      · exact ring_mul_zero R u.2
      · exact Prod.ext (ring_mul_zero R u.1) (ring_mul_zero R u.2)
      · exact ring_mul_zero R u.1
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
    · rcases hn with rfl | rfl | rfl
      · exact Prod.ext (ring_mul_zero R u) rfl
      · exact ring_mul_zero R u
      · rfl
    · cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd (Or.inr (Or.inl rfl)) hn
        | succ k' => cases k' with
          | zero => exact absurd (Or.inr (Or.inr rfl)) hn
          | succ _ => rfl
      | negSucc k => cases k with
        | zero => exact absurd (Or.inl rfl) hn
        | succ _ => rfl
  · cases m with
    | ofNat k =>
      cases k with
      | zero => exact absurd (Or.inr (Or.inl rfl)) hm
      | succ k' => cases k' with
        | zero => exact absurd (Or.inr (Or.inr rfl)) hm
        | succ _ => rfl
    | negSucc k => cases k with
      | zero => exact absurd (Or.inl rfl) hm
      | succ _ => rfl

private theorem koszulDeg_cast_zero (R : RingObj) {a b : Int} (h : a = b) :
    (h ▸ (koszulDeg R a).zero : (koszulDeg R b).carrier) = (koszulDeg R b).zero := by
  cases h; rfl

private def koszulEndDGA (R : RingObj) (pi : R.carrier)
    (hpi : ∀ x, R.mul pi x = R.mul x pi) : ZDGA where
  deg := koszulDeg R
  d := koszulD R pi
  d_add := fun n x y => by
    by_cases hn : n = -1 ∨ n = 0
    · rcases hn with rfl | rfl
      · exact Prod.ext (R.left_distrib pi x y) (R.left_distrib pi x y)
      · change R.mul pi (R.add (R.add x.2 y.2) (R.neg (R.add x.1 y.1))) =
          R.add (R.mul pi (R.add x.2 (R.neg x.1))) (R.mul pi (R.add y.2 (R.neg y.1)))
        rw [← R.left_distrib, ab_neg_add, R.add_assoc, ← R.add_assoc y.2,
          R.add_comm y.2 (R.neg x.1), R.add_assoc (R.neg x.1), ← R.add_assoc]
    · have hm1 : n ≠ -1 := fun h => hn (Or.inl h)
      have h0 : n ≠ 0 := fun h => hn (Or.inr h)
      cases n with
      | ofNat k =>
        cases k with
        | zero => exact absurd rfl h0
        | succ _ => exact (ab_add_zero (koszulDeg R _) _).symm
      | negSucc k =>
        cases k with
        | zero => exact absurd rfl hm1
        | succ _ => exact (ab_add_zero (koszulDeg R _) _).symm
  d_sq := fun n x => by
    by_cases hn : n = -1 ∨ n = 0
    · rcases hn with rfl | rfl
      · change R.mul pi (R.add (R.mul pi x) (R.neg (R.mul pi x))) = R.zero
        rw [ab_add_right_neg, ring_mul_zero]
      · rfl
    · have hm1 : n ≠ -1 := fun h => hn (Or.inl h)
      have h0 : n ≠ 0 := fun h => hn (Or.inr h)
      have hdz : koszulD R pi n x = (koszulDeg R (n + 1)).zero := by
        cases n with
        | ofNat k => cases k with | zero => exact absurd rfl h0 | succ _ => rfl
        | negSucc k => cases k with | zero => exact absurd rfl hm1 | succ _ => rfl
      rw [hdz, koszulD_zero]
  one := (R.one, R.one)
  mul := koszulMul R
  d_one := by
    change R.mul pi (R.add R.one (R.neg R.one)) = R.zero
    rw [ab_add_right_neg, ring_mul_zero]
  mul_add_left := fun m n x y z => by
    by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
    · by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
      · rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl
        · rfl
        · exact R.left_distrib x y.1 z.1
        · exact Prod.ext (R.zero_add R.zero).symm (R.left_distrib x y z)
        · exact R.left_distrib x.2 y z
        · exact Prod.ext (R.left_distrib x.1 y.1 z.1) (R.left_distrib x.2 y.2 z.2)
        · exact R.left_distrib x.1 y z
        · exact Prod.ext (R.left_distrib x y z) (R.zero_add R.zero).symm
        · exact R.left_distrib x y.2 z.2
        · rfl
      · have hy := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
          (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) y
        have hz := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
          (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) z
        rw [hy, hz, (koszulDeg R n).zero_add, koszulMul_zero_right, ab_add_zero]
    · have hx := koszulDeg_out_eq_zero R m (fun h => hm (Or.inl h))
        (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h))) x
      rw [hx, koszulMul_zero_left, koszulMul_zero_left, koszulMul_zero_left, ab_add_zero]
  mul_add_right := fun m n x y z => by
    by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
    · by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
      · rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl
        · rfl
        · exact R.right_distrib x y z.1
        · exact Prod.ext (R.zero_add R.zero).symm (R.right_distrib x y z)
        · exact R.right_distrib x.2 y.2 z
        · exact Prod.ext (R.right_distrib x.1 y.1 z.1) (R.right_distrib x.2 y.2 z.2)
        · exact R.right_distrib x.1 y.1 z
        · exact Prod.ext (R.right_distrib x y z) (R.zero_add R.zero).symm
        · exact R.right_distrib x y z.2
        · rfl
      · have hz := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
          (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) z
        rw [hz, koszulMul_zero_right, koszulMul_zero_right, koszulMul_zero_right, ab_add_zero]
    · have hx := koszulDeg_out_eq_zero R m (fun h => hm (Or.inl h))
        (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h))) x
      have hy := koszulDeg_out_eq_zero R m (fun h => hm (Or.inl h))
        (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h))) y
      rw [hx, hy, (koszulDeg R m).zero_add, koszulMul_zero_left, ab_add_zero]
  mul_assoc := fun m n k x y z => by
    by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
    · by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
      · by_cases hk : k = -1 ∨ k = 0 ∨ k = 1
        · rcases hm with rfl | rfl | rfl <;>
          rcases hn with rfl | rfl | rfl <;>
          rcases hk with rfl | rfl | rfl
          · rfl
          · rfl
          · exact (ring_mul_zero R x).symm
          · rfl
          · exact R.mul_assoc x y.1 z.1
          · exact Prod.ext rfl (R.mul_assoc x y.1 z)
          · exact R.mul_assoc x y z
          · exact Prod.ext (ring_zero_mul R z.1) (R.mul_assoc x y z.2)
          · exact ring_zero_mul R z
          · rfl
          · exact R.mul_assoc x.2 y z.1
          · exact Prod.ext (ring_mul_zero R x.1).symm (R.mul_assoc x.2 y z)
          · exact R.mul_assoc x.2 y.2 z
          · exact Prod.ext (R.mul_assoc x.1 y.1 z.1) (R.mul_assoc x.2 y.2 z.2)
          · exact R.mul_assoc x.1 y.1 z
          · exact Prod.ext (R.mul_assoc x.1 y z) (ring_mul_zero R x.2).symm
          · exact R.mul_assoc x.1 y z.2
          · rfl
          · exact ring_zero_mul R z
          · exact Prod.ext (R.mul_assoc x y z.1) (ring_zero_mul R z.2)
          · exact R.mul_assoc x y z
          · exact Prod.ext (R.mul_assoc x y.2 z) rfl
          · exact R.mul_assoc x y.2 z.2
          · rfl
          · exact (ring_mul_zero R x).symm
          · rfl
          · rfl
        · have hz := koszulDeg_out_eq_zero R k (fun h => hk (Or.inl h))
            (fun h => hk (Or.inr (Or.inl h))) (fun h => hk (Or.inr (Or.inr h))) z
          rw [hz, koszulMul_zero_right, koszulMul_zero_right, koszulMul_zero_right,
            koszulDeg_cast_zero]
      · have hy := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
          (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) y
        rw [hy, koszulMul_zero_right, koszulMul_zero_left, koszulMul_zero_left,
          koszulMul_zero_right, koszulDeg_cast_zero]
    · have hx := koszulDeg_out_eq_zero R m (fun h => hm (Or.inl h))
        (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h))) x
      rw [hx, koszulMul_zero_left, koszulMul_zero_left, koszulMul_zero_left,
        koszulDeg_cast_zero]
  one_mul := fun n x => by
    by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
    · rcases hn with rfl | rfl | rfl
      · exact R.one_mul x
      · exact Prod.ext (R.one_mul x.1) (R.one_mul x.2)
      · exact R.one_mul x
    · have hx := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
        (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) x
      have hmr := koszulMul_zero_right R 0 n ((R.one, R.one) : (koszulDeg R 0).carrier)
      rw [hx, hmr, koszulDeg_cast_zero]
  mul_one := fun n x => by
    by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
    · rcases hn with rfl | rfl | rfl
      · exact R.mul_one x
      · exact Prod.ext (R.mul_one x.1) (R.mul_one x.2)
      · exact R.mul_one x
    · have hx := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
        (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) x
      have hml := koszulMul_zero_left R n 0 ((R.one, R.one) : (koszulDeg R 0).carrier)
      rw [hx, hml, koszulDeg_cast_zero]
  d_mul := fun m n x y => by
    by_cases hm : m = -1 ∨ m = 0 ∨ m = 1
    · by_cases hn : n = -1 ∨ n = 0 ∨ n = 1
      · rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl
        · rw [signInt_neg_one, zsmul_neg_one]
          let x' : R.carrier := x; let y' : R.carrier := y
          change R.zero = R.add (R.mul (R.mul pi x') y') (R.neg (R.mul x' (R.mul pi y')))
          rw [← R.mul_assoc x' pi, ← hpi x', R.mul_assoc pi x' y', ab_add_right_neg]
        · rw [signInt_neg_one, zsmul_neg_one]
          let x' : R.carrier := x; let y1 : R.carrier := y.1; let y2 : R.carrier := y.2
          change (R.mul pi (R.mul x' y1), R.mul pi (R.mul x' y1)) =
            (R.add (R.mul (R.mul pi x') y1) (R.neg R.zero),
             R.add (R.mul (R.mul pi x') y2) (R.neg (R.mul x' (R.mul pi (R.add y2 (R.neg y1))))))
          apply Prod.ext
          · dsimp only; rw [ab_neg_zero, ab_add_zero, R.mul_assoc]
          · dsimp only
            rw [R.mul_assoc, ← R.mul_assoc x' pi, ← hpi x', R.mul_assoc pi x',
              R.left_distrib x', ring_mul_neg, R.left_distrib pi, ring_mul_neg,
              ab_neg_add, ab_neg_neg, ← R.add_assoc, ab_add_right_neg, R.zero_add]
        · rw [signInt_neg_one, zsmul_neg_one]
          let x' : R.carrier := x; let y' : R.carrier := y
          change R.mul pi (R.add (R.mul x' y') (R.neg R.zero)) =
            R.add (R.mul (R.mul pi x') y') (R.neg R.zero)
          rw [ab_neg_zero, ab_add_zero, ab_add_zero, R.mul_assoc]
        · rw [signInt_zero, zsmul_one]
          let x1 : R.carrier := x.1; let x2 : R.carrier := x.2; let y' : R.carrier := y
          change (R.mul pi (R.mul x2 y'), R.mul pi (R.mul x2 y')) =
            (R.add (R.mul (R.mul pi (R.add x2 (R.neg x1))) y') (R.mul x1 (R.mul pi y')),
             R.add R.zero (R.mul x2 (R.mul pi y')))
          apply Prod.ext
          · dsimp only
            rw [R.mul_assoc, ← R.mul_assoc x1 pi, ← hpi x1, R.mul_assoc pi x1,
              ← R.left_distrib, R.right_distrib, ring_neg_mul, R.add_assoc,
              R.add_left_neg, ab_add_zero]
          · dsimp only; rw [R.zero_add, ← R.mul_assoc x2 pi, ← hpi x2, R.mul_assoc]
        · rw [signInt_zero, zsmul_one]
          let x1 : R.carrier := x.1; let x2 : R.carrier := x.2
          let y1 : R.carrier := y.1; let y2 : R.carrier := y.2
          change R.mul pi (R.add (R.mul x2 y2) (R.neg (R.mul x1 y1))) =
            R.add (R.mul (R.mul pi (R.add x2 (R.neg x1))) y2)
                  (R.mul x1 (R.mul pi (R.add y2 (R.neg y1))))
          rw [R.mul_assoc, ← R.mul_assoc x1 pi, ← hpi x1, R.mul_assoc pi x1,
            ← R.left_distrib, R.right_distrib, ring_neg_mul, R.add_assoc,
            R.left_distrib x1, ring_mul_neg, ← R.add_assoc (R.neg (R.mul x1 y2)),
            R.add_left_neg, R.zero_add]
        · rfl
        · rw [signInt_one, zsmul_neg_one]
          let x' : R.carrier := x; let y' : R.carrier := y
          change R.mul pi (R.add R.zero (R.neg (R.mul x' y'))) =
            R.add R.zero (R.neg (R.mul x' (R.mul pi y')))
          rw [R.zero_add, R.zero_add, ring_mul_neg, ← R.mul_assoc x' pi, ← hpi x', R.mul_assoc]
        · rfl
        · rfl
      · have hy := koszulDeg_out_eq_zero R n (fun h => hn (Or.inl h))
          (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr h))) y
        rw [hy, koszulMul_zero_right, koszulD_zero, koszulMul_zero_right, koszulD_zero,
          koszulMul_zero_right, koszulDeg_cast_zero, koszulDeg_cast_zero, zsmul_zero_el,
          ab_add_zero]
    · have hx := koszulDeg_out_eq_zero R m (fun h => hm (Or.inl h))
        (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h))) x
      rw [hx, koszulMul_zero_left, koszulD_zero, koszulD_zero, koszulMul_zero_left,
        koszulMul_zero_left, koszulDeg_cast_zero, koszulDeg_cast_zero, zsmul_zero_el,
        ab_add_zero]

private theorem koszulEndDGA_isKoszul (R : RingObj) (pi : R.carrier)
    (hpi : ∀ x, R.mul pi x = R.mul x pi) :
    IsKoszulEndDGA R pi (koszulEndDGA R pi hpi) := by
  refine ⟨id, id, id,
    fun _ _ h => h, fun r => ⟨r, rfl⟩,
    fun _ _ h => h, fun ab => ⟨ab, rfl⟩,
    fun _ _ h => h, fun r => ⟨r, rfl⟩,
    ?_, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact fun n hm1 h0 h1 x => koszulDeg_out_eq_zero R n hm1 h0 h1 x

private theorem koszulEndDGA_cohom0 {p : Nat} {hp : p ≥ 2}
    (R : RingObj) (pi : R.carrier) (hpi : ∀ x, R.mul pi x = R.mul x pi)
    (hpi_nzd : ∀ x, R.mul pi x = R.zero → x = R.zero)
    (res : R.carrier → (fpRing p hp).carrier)
    (res_one : res R.one = (fpRing p hp).one)
    (res_add : ∀ a b, res (R.add a b) = (fpRing p hp).add (res a) (res b))
    (res_mul : ∀ a b, res (R.mul a b) = (fpRing p hp).mul (res a) (res b))
    (res_surj : ∀ c, ∃ a, res a = c)
    (ker_res : ∀ a, res a = (fpRing p hp).zero ↔ ∃ b, a = R.mul pi b) :
    IsCohom0Ring (koszulEndDGA R pi hpi) (fpRing p hp) := by
  let E := koszulEndDGA R pi hpi
  let Fp := fpRing p hp
  have hres_neg : ∀ a, res (R.neg a) = Fp.neg (res a) := ab_hom_neg res res_add
  have hcoc_eq : ∀ c : Cocycle E 0, c.val.2 = c.val.1 := by
    intro c
    exact ab_eq_of_sub_eq_zero R.toAbGrp (hpi_nzd _ c.property)
  let e : Cohom E 0 → Fp.carrier :=
    Quot.lift (fun c => res c.val.1) (fun a b ⟨z, hz⟩ => by
      have h1 : R.add a.val.1 (R.neg b.val.1) = R.mul pi z := congrArg Prod.fst hz
      have hr : Fp.add (res a.val.1) (Fp.neg (res b.val.1)) = Fp.zero := by
        rw [← hres_neg, ← res_add, h1]
        exact (ker_res (R.mul pi z)).mpr ⟨z, rfl⟩
      exact ab_eq_of_sub_eq_zero Fp.toAbGrp hr)
  refine ⟨e, ?_, ?_, res_one, fun a b => res_add a.val.1 b.val.1,
    fun a b => res_mul a.val.1 b.val.1⟩
  · intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    let a1 : R.carrier := a.val.1
    let a2 : R.carrier := a.val.2
    let b1 : R.carrier := b.val.1
    let b2 : R.carrier := b.val.2
    have hxy' : res a1 = res b1 := hxy
    have hr : res (R.add a1 (R.neg b1)) = Fp.zero := by
      rw [res_add, hres_neg, hxy', ab_add_right_neg]
    rcases (ker_res _).mp hr with ⟨z, hz⟩
    have ha : a2 = a1 := hcoc_eq a
    have hb : b2 = b1 := hcoc_eq b
    refine ⟨z, Prod.ext hz ?_⟩
    change R.add a2 (R.neg b2) = R.mul pi z
    rw [ha, hb, hz]
  · intro c
    rcases res_surj c with ⟨a, ha⟩
    refine ⟨Quot.mk (CohomRel E 0) ⟨(a, a), ?_⟩, ha⟩
    change R.mul pi (R.add a (R.neg a)) = R.zero
    rw [ab_add_right_neg, ring_mul_zero]

private theorem koszulEndDGA_cohom1 {p : Nat} {hp : p ≥ 2}
    (R : RingObj) (pi : R.carrier) (hpi : ∀ x, R.mul pi x = R.mul x pi)
    (res : R.carrier → (fpRing p hp).carrier)
    (res_add : ∀ a b, res (R.add a b) = (fpRing p hp).add (res a) (res b))
    (res_surj : ∀ c, ∃ a, res a = c)
    (ker_res : ∀ a, res a = (fpRing p hp).zero ↔ ∃ b, a = R.mul pi b) :
    IsCohomAb (koszulEndDGA R pi hpi) 1 (fpRing p hp).toAbGrp := by
  let E := koszulEndDGA R pi hpi
  let Fp := fpRing p hp
  have hres_neg : ∀ a, res (R.neg a) = Fp.neg (res a) := ab_hom_neg res res_add
  let e : Cohom E 1 → Fp.carrier :=
    Quot.lift (fun c => res c.val) (fun a b ⟨z, hz⟩ => by
      let av : R.carrier := a.val
      let bv : R.carrier := b.val
      have h1 : R.add av (R.neg bv) = R.mul pi (R.add z.2 (R.neg z.1)) := hz
      have ha : res (R.add av (R.neg bv)) = Fp.zero :=
        h1 ▸ (ker_res (R.mul pi (R.add z.2 (R.neg z.1)))).mpr ⟨_, rfl⟩
      rw [res_add av (R.neg bv), hres_neg bv] at ha
      exact ab_eq_of_sub_eq_zero Fp.toAbGrp ha)
  refine ⟨e, ?_, ?_, fun a b => res_add a.val b.val⟩
  · intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    let av : R.carrier := a.val
    let bv : R.carrier := b.val
    have hxy' : res av = res bv := hxy
    have hr : res (R.add av (R.neg bv)) = Fp.zero := by
      rw [res_add av (R.neg bv), hres_neg bv, hxy', ab_add_right_neg]
    rcases (ker_res _).mp hr with ⟨w, hw⟩
    refine ⟨(R.zero, w), ?_⟩
    change R.add a.val (R.neg b.val) = R.mul pi (R.add w (R.neg R.zero))
    rw [ab_neg_zero, ab_add_zero, hw]
  · intro c
    rcases res_surj c with ⟨a, ha⟩
    exact ⟨Quot.mk (CohomRel E 1) ⟨a, rfl⟩, ha⟩

private theorem koszulEndDGA_cohom_other
    (R : RingObj) (pi : R.carrier) (hpi : ∀ x, R.mul pi x = R.mul x pi)
    (hpi_nzd : ∀ x, R.mul pi x = R.zero → x = R.zero)
    (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsCohomAb (koszulEndDGA R pi hpi) n unitAbGrp := by
  let E := koszulEndDGA R pi hpi
  refine ⟨fun _ => PUnit.unit, ?_, fun _ => ⟨Quot.mk (CohomRel E n) (cocycleZero E n), rfl⟩,
    fun _ _ => rfl⟩
  intro x y _
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply congrArg (Quot.mk (CohomRel E n))
  apply Subtype.ext
  by_cases hm1 : n = -1
  · subst hm1
    have ha : a.val = R.zero := hpi_nzd a.val (congrArg Prod.fst a.property)
    have hb : b.val = R.zero := hpi_nzd b.val (congrArg Prod.fst b.property)
    exact ha.trans hb.symm
  · exact (koszulDeg_out_eq_zero R n hm1 h0 h1 a.val).trans
      (koszulDeg_out_eq_zero R n hm1 h0 h1 b.val).symm

private theorem int_mul_comm (a b : Int) : intRing.mul a b = intRing.mul b a :=
  Int.mul_comm a b

private theorem koszulEndDGA_int_centralizer (p : Nat) (hp : p ≥ 2) :
    IsCentralizer0Ring (koszulEndDGA intRing (Int.ofNat p) (int_mul_comm (Int.ofNat p))) intRing := by
  refine ⟨fun c => (c, c), fun x y h => congrArg Prod.fst h, rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_⟩
  intro z
  rcases z with ⟨a, b⟩
  let a' : Int := a
  let b' : Int := b
  constructor
  · intro ⟨hd, _, _, _⟩
    have hmul : (Int.ofNat p) * (b' + -a') = 0 := hd
    have hsub : b' + -a' = 0 := by
      rcases Int.mul_eq_zero.mp hmul with hp0 | hsub
      · have : p = 0 := Int.ofNat.inj hp0; omega
      · exact hsub
    have heq : b' = a' := ab_eq_of_sub_eq_zero intRing.toAbGrp hsub
    exact ⟨a', Prod.ext rfl heq.symm⟩
  · intro ⟨c, hc⟩
    rw [← hc]
    let c' : Int := c
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Int.ofNat p) * (c' + -c') = 0
      omega
    · intro y; exact Int.mul_comm c y
    · intro y; exact Prod.ext (Int.mul_comm c y.1) (Int.mul_comm c y.2)
    · intro y; exact Int.mul_comm c y


/-! ## Section 4: `modPKoszul`, functoriality, 5-lemma, and quasi-isomorphism invariance -/

private theorem nsmul_prodAb (G H : AbGrp) : ∀ (n : Nat) (x : (prodAb G H).carrier),
    nsmul (prodAb G H) n x = (nsmul G n x.1, nsmul H n x.2)
  | 0, _ => rfl
  | n + 1, x => by
    simp only [nsmul, nsmul_prodAb G H n x]; rfl

private theorem zsmul_prodAb (G H : AbGrp) (s : Int) (x1 : G.carrier) (x2 : H.carrier) :
    zsmul (prodAb G H) s ((x1, x2) : (prodAb G H).carrier) = (zsmul G s x1, zsmul H s x2) := by
  cases s with
  | ofNat n => exact nsmul_prodAb G H n (x1, x2)
  | negSucc n => exact congrArg (prodAb G H).neg (nsmul_prodAb G H (n + 1) (x1, x2))

private theorem cast_prod_ab (A : ZDGA) {m n : Int} (h : m = n)
    (x1 : (A.deg m).carrier) (x2 : (A.deg (m + 1)).carrier) :
    (h ▸ ((x1, x2) : (prodAb (A.deg m) (A.deg (m + 1))).carrier) :
      (prodAb (A.deg n) (A.deg (n + 1))).carrier) =
      (h ▸ x1, (congrArg (· + 1) h) ▸ x2) := by
  cases h; rfl

private theorem cast_mul_left (A : ZDGA) {m1 m2 : Int} (hm : m1 = m2) (n : Int)
    (x : (A.deg m1).carrier) (y : (A.deg n).carrier) :
    A.mul m2 n (hm ▸ x) y = (congrArg (· + n) hm) ▸ A.mul m1 n x y := by
  cases hm; rfl

private theorem cast_mul_right (A : ZDGA) (m : Int) {n1 n2 : Int} (hn : n1 = n2)
    (x : (A.deg m).carrier) (y : (A.deg n1).carrier) :
    A.mul m n2 x (hn ▸ y) = (congrArg (m + ·) hn) ▸ A.mul m n1 x y := by
  cases hn; rfl

private theorem cast_d (A : ZDGA) {m n : Int} (h : m = n) (x : (A.deg m).carrier) :
    A.d n (h ▸ x) = (congrArg (· + 1) h) ▸ A.d m x := by
  cases h; rfl

private def modPKoszul (p : Nat) (A : ZDGA) : ZDGA where
  deg := fun n => prodAb (A.deg n) (A.deg (n + 1))
  d := fun n x =>
    ((A.deg (n + 1)).add (A.d n x.1)
      (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p x.2)),
     A.d (n + 1) x.2)
  d_add := fun n x y => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    apply Prod.ext
    · dsimp only [prodAb]
      rw [A.d_add, nsmul_add, zsmul_add]
      rw [(A.deg (n + 1)).add_assoc, ← (A.deg (n + 1)).add_assoc (A.d n y1),
        (A.deg (n + 1)).add_comm (A.d n y1), (A.deg (n + 1)).add_assoc (zsmul _ _ _),
        ← (A.deg (n + 1)).add_assoc]
    · exact A.d_add (n + 1) x2 y2
  d_sq := fun n x => by
    rcases x with ⟨x1, x2⟩
    apply Prod.ext
    · dsimp only [prodAb]
      rw [A.d_add, A.d_sq, (A.deg ((n + 1) + 1)).zero_add, dga_d_zsmul, dga_d_nsmul,
        (A.deg ((n + 1) + 1)).add_comm, zsmul_sign_succ_add]
    · exact A.d_sq (n + 1) x2
  one := (A.one, (A.deg (0 + 1)).zero)
  mul := fun m n x y =>
    (A.mul m n x.1 y.1,
     (A.deg ((m + n) + 1)).add
       ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x.1 y.2)
       (zsmul (A.deg ((m + n) + 1)) (signInt n)
         ((by omega : (m + 1) + n = (m + n) + 1) ▸ A.mul (m + 1) n x.2 y.1)))
  d_one := by
    apply Prod.ext
    · dsimp only [prodAb]
      rw [nsmul_zero_el, zsmul_zero_el, ab_add_zero]
      exact A.d_one
    · exact dga_d_zero A (0 + 1)
  mul_add_left := fun m n x y z => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    apply Prod.ext
    · exact A.mul_add_left m n x1 y1 z1
    · dsimp only [prodAb]
      rw [A.mul_add_left, A.mul_add_left, cast_add A (Int.add_assoc m n 1).symm,
        cast_add A (by omega : (m + 1) + n = (m + n) + 1), zsmul_add]
      rw [(A.deg ((m + n) + 1)).add_assoc,
        ← (A.deg ((m + n) + 1)).add_assoc ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x1 z2),
        (A.deg ((m + n) + 1)).add_comm ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x1 z2),
        (A.deg ((m + n) + 1)).add_assoc (zsmul _ _ _), ← (A.deg ((m + n) + 1)).add_assoc]
  mul_add_right := fun m n x y z => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    apply Prod.ext
    · exact A.mul_add_right m n x1 y1 z1
    · dsimp only [prodAb]
      rw [A.mul_add_right, A.mul_add_right, cast_add A (Int.add_assoc m n 1).symm,
        cast_add A (by omega : (m + 1) + n = (m + n) + 1), zsmul_add]
      rw [(A.deg ((m + n) + 1)).add_assoc,
        ← (A.deg ((m + n) + 1)).add_assoc ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) y1 z2),
        (A.deg ((m + n) + 1)).add_comm ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) y1 z2),
        (A.deg ((m + n) + 1)).add_assoc (zsmul _ _ _), ← (A.deg ((m + n) + 1)).add_assoc]
  mul_assoc := fun m n k x y z => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
    dsimp only
    rw [cast_prod_ab A (Int.add_assoc m n k)]
    apply Prod.ext
    · exact A.mul_assoc m n k x1 y1 z1
    · dsimp only [prodAb]
      rw [cast_add A (congrArg (· + 1) (Int.add_assoc m n k)),
        cast_zsmul A (congrArg (· + 1) (Int.add_assoc m n k)),
        cast_trans A (Int.add_assoc (m + n) k 1).symm (congrArg (· + 1) (Int.add_assoc m n k)),
        cast_trans A (by omega : ((m + n) + 1) + k = ((m + n) + k) + 1)
          (congrArg (· + 1) (Int.add_assoc m n k))]
      rw [A.mul_add_right ((m + n) + 1) k,
        cast_add A (by omega : ((m + n) + 1) + k = (m + (n + k)) + 1),
        zsmul_add, dga_mul_zsmul_left,
        cast_zsmul A (by omega : ((m + n) + 1) + k = (m + (n + k)) + 1),
        zsmul_sign_mul]
      rw [A.mul_add_left m ((n + k) + 1),
        cast_add A (Int.add_assoc m (n + k) 1).symm,
        dga_mul_zsmul_right, cast_zsmul A (Int.add_assoc m (n + k) 1).symm]
      rw [← (A.deg ((m + (n + k)) + 1)).add_assoc]
      have h1 : (((Int.add_assoc (m + n) k 1).symm.trans (congrArg (· + 1) (Int.add_assoc m n k))) ▸
          A.mul (m + n) (k + 1) (A.mul m n x1 y1) z2 : (A.deg ((m + (n + k)) + 1)).carrier) =
          (Int.add_assoc m (n + k) 1).symm ▸
            A.mul m ((n + k) + 1) x1 ((Int.add_assoc n k 1).symm ▸ A.mul n (k + 1) y1 z2) := by
        rw [cast_mul_right A m (Int.add_assoc n k 1).symm, cast_trans A, ← A.mul_assoc m n (k + 1),
          cast_trans A]
      have h2 : (by omega : ((m + n) + 1) + k = (m + (n + k)) + 1) ▸
          A.mul ((m + n) + 1) k ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x1 y2) z1 =
          (Int.add_assoc m (n + k) 1).symm ▸
            A.mul m ((n + k) + 1) x1
              ((by omega : (n + 1) + k = (n + k) + 1) ▸ A.mul (n + 1) k y2 z1) := by
        rw [cast_mul_left A (Int.add_assoc m n 1).symm k, cast_mul_right A m (by omega : (n + 1) + k = (n + k) + 1),
          cast_trans A, cast_trans A, ← A.mul_assoc m (n + 1) k, cast_trans A]
      have h3 : (by omega : ((m + n) + 1) + k = (m + (n + k)) + 1) ▸
          A.mul ((m + n) + 1) k ((by omega : (m + 1) + n = (m + n) + 1) ▸ A.mul (m + 1) n x2 y1) z1 =
          (by omega : (m + 1) + (n + k) = (m + (n + k)) + 1) ▸
            A.mul (m + 1) (n + k) x2 (A.mul n k y1 z1) := by
        rw [cast_mul_left A (by omega : (m + 1) + n = (m + n) + 1) k, cast_trans A,
          ← A.mul_assoc (m + 1) n k, cast_trans A]
      have hsign : signInt (k + n) = signInt (n + k) := by rw [Int.add_comm]
      rw [h1, h2, h3, hsign]
  one_mul := fun n x => by
    rcases x with ⟨x1, x2⟩
    dsimp only
    rw [cast_prod_ab A (Int.zero_add n)]
    apply Prod.ext
    · exact A.one_mul n x1
    · dsimp only [prodAb]
      rw [dga_mul_zero_left, cast_zero A (by omega : ((0 : Int) + 1) + n = (0 + n) + 1),
        zsmul_zero_el, ab_add_zero, cast_trans A, A.one_mul (n + 1) x2]
  mul_one := fun n x => by
    rcases x with ⟨x1, x2⟩
    dsimp only
    rw [cast_prod_ab A (Int.add_zero n)]
    apply Prod.ext
    · exact A.mul_one n x1
    · dsimp only [prodAb]
      rw [dga_mul_zero_right, cast_zero A (Int.add_assoc n 0 1).symm,
        (A.deg ((n + 0) + 1)).zero_add, signInt_zero, zsmul_one, cast_trans A,
        A.mul_one (n + 1) x2]
  d_mul := fun m n x y => by
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    dsimp only
    rw [cast_prod_ab A (by omega : (m + 1) + n = (m + n) + 1),
      cast_prod_ab A (Int.add_assoc m n 1).symm, zsmul_prodAb]
    apply Prod.ext
    · dsimp only [prodAb]
      rw [A.d_mul m n x1 y1, nsmul_add, zsmul_add,
        A.mul_add_right (m + 1) n, A.mul_add_left m (n + 1),
        cast_add A (by omega : (m + 1) + n = (m + n) + 1),
        cast_add A (Int.add_assoc m n 1).symm, zsmul_add]
      rw [dga_mul_zsmul_left, dga_mul_nsmul_left,
        cast_zsmul A (by omega : (m + 1) + n = (m + n) + 1),
        cast_nsmul A (by omega : (m + 1) + n = (m + n) + 1)]
      rw [dga_mul_zsmul_right, dga_mul_nsmul_right,
        cast_zsmul A (Int.add_assoc m n 1).symm,
        cast_nsmul A (Int.add_assoc m n 1).symm, zsmul_sign_mul]
      rw [zsmul_nsmul_comm (A.deg ((m + n) + 1)) (signInt ((m + n) + 1)) p (zsmul _ _ _), zsmul_sign_mul, ← zsmul_nsmul_comm (A.deg ((m + n) + 1)) (signInt (((m + n) + 1) + n)) p]
      have hs1 : signInt (((m + n) + 1) + n) = signInt (m + 1) := by
        unfold signInt
        have h : (((m + n) + 1) + n) % 2 = (m + 1) % 2 := by omega
        rw [h]
      have hs2 : signInt (m + (n + 1)) = signInt ((m + n) + 1) := by
        rw [Int.add_assoc]
      rw [hs1, hs2]
      let G := A.deg ((m + n) + 1)
      let t1 : (A.deg ((m + n) + 1)).carrier :=
        (by omega : (m + 1) + n = (m + n) + 1) ▸ A.mul (m + 1) n (A.d m x1) y1
      let t2 : (A.deg ((m + n) + 1)).carrier :=
        zsmul (A.deg ((m + n) + 1)) (signInt m)
          ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x1 (A.d n y1))
      let t3 : (A.deg ((m + n) + 1)).carrier :=
        zsmul (A.deg ((m + n) + 1)) (signInt ((m + n) + 1))
          (nsmul (A.deg ((m + n) + 1)) p ((Int.add_assoc m n 1).symm ▸ A.mul m (n + 1) x1 y2))
      let t4 : (A.deg ((m + n) + 1)).carrier :=
        zsmul (A.deg ((m + n) + 1)) (signInt (m + 1))
          (nsmul (A.deg ((m + n) + 1)) p ((by omega : (m + 1) + n = (m + n) + 1) ▸ A.mul (m + 1) n x2 y1))
      change G.add (G.add t1 t2) (G.add t3 t4) = G.add (G.add t1 t4) (G.add t2 t3)
      rw [G.add_assoc t1, ← G.add_assoc t2 t3 t4, G.add_comm (G.add t2 t3) t4,
        ← G.add_assoc t1 t4]
    · dsimp only [prodAb]
      rw [A.d_add, dga_d_zsmul, cast_d A (Int.add_assoc m n 1).symm,
        cast_d A (by omega : (m + 1) + n = (m + n) + 1),
        A.d_mul m (n + 1) x1 y2, A.d_mul (m + 1) n x2 y1]
      rw [cast_add A (congrArg (· + 1) (Int.add_assoc m n 1).symm),
        cast_zsmul A (congrArg (· + 1) (Int.add_assoc m n 1).symm),
        cast_add A (congrArg (· + 1) (by omega : (m + 1) + n = (m + n) + 1)),
        cast_zsmul A (congrArg (· + 1) (by omega : (m + 1) + n = (m + n) + 1)),
        zsmul_add, zsmul_sign_mul]
      rw [cast_trans A, cast_trans A, cast_trans A, cast_trans A]
      rw [cast_add A (congrArg (· + 1) (by omega : (m + 1) + n = (m + n) + 1)),
        cast_zsmul A (congrArg (· + 1) (by omega : (m + 1) + n = (m + n) + 1)),
        cast_add A (congrArg (· + 1) (Int.add_assoc m n 1).symm),
        cast_zsmul A (congrArg (· + 1) (Int.add_assoc m n 1).symm),
        zsmul_add, zsmul_sign_mul]
      rw [cast_trans A, cast_trans A, cast_trans A, cast_trans A]
      rw [A.mul_add_right (m + 1) (n + 1), A.mul_add_left (m + 1) (n + 1),
        cast_add A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1),
        cast_add A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1), zsmul_add]
      rw [dga_mul_zsmul_left, dga_mul_nsmul_left,
        cast_zsmul A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1),
        cast_nsmul A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1)]
      rw [dga_mul_zsmul_right, dga_mul_nsmul_right,
        cast_zsmul A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1),
        cast_nsmul A (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1),
        zsmul_sign_mul]
      have hsA : signInt (n + (m + 1)) = signInt (m + (n + 1)) := by
        unfold signInt
        have h : (n + (m + 1)) % 2 = (m + (n + 1)) % 2 := by omega
        rw [h]
      have hsB : signInt ((m + (n + 1)) + (n + 1)) = signInt m := by
        unfold signInt
        have h : ((m + (n + 1)) + (n + 1)) % 2 = m % 2 := by omega
        rw [h]
      rw [hsA, hsB]
      let G := A.deg (((m + n) + 1) + 1)
      let a1 : (A.deg (((m + n) + 1) + 1)).carrier :=
        (by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1) ▸ A.mul (m + 1) (n + 1) (A.d m x1) y2
      let a2 : (A.deg (((m + n) + 1) + 1)).carrier :=
        zsmul (A.deg (((m + n) + 1) + 1)) (signInt m)
          ((by omega : m + ((n + 1) + 1) = ((m + n) + 1) + 1) ▸ A.mul m ((n + 1) + 1) x1 (A.d (n + 1) y2))
      let a3 : (A.deg (((m + n) + 1) + 1)).carrier :=
        zsmul (A.deg (((m + n) + 1) + 1)) (signInt n)
          ((by omega : ((m + 1) + 1) + n = ((m + n) + 1) + 1) ▸ A.mul ((m + 1) + 1) n (A.d (m + 1) x2) y1)
      let a4 : (A.deg (((m + n) + 1) + 1)).carrier :=
        zsmul (A.deg (((m + n) + 1) + 1)) (signInt (m + (n + 1)))
          ((by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1) ▸ A.mul (m + 1) (n + 1) x2 (A.d n y1))
      let q : (A.deg (((m + n) + 1) + 1)).carrier :=
        nsmul (A.deg (((m + n) + 1) + 1)) p
          ((by omega : (m + 1) + (n + 1) = ((m + n) + 1) + 1) ▸ A.mul (m + 1) (n + 1) x2 y2)
      let q1 := zsmul G (signInt (m + 1)) q
      let q2 := zsmul G (signInt m) q
      have hq : G.add q1 q2 = G.zero := zsmul_sign_succ_add G m q
      change G.add (G.add a1 a2) (G.add a3 a4) = G.add (G.add (G.add a1 q1) a3) (G.add a2 (G.add a4 q2))
      rw [G.add_assoc (G.add a1 q1) a3, G.add_comm a3 (G.add a2 (G.add a4 q2)),
        ← G.add_assoc (G.add a1 q1), G.add_assoc a1 q1, G.add_comm q1 (G.add a2 (G.add a4 q2)),
        G.add_assoc a2 (G.add a4 q2) q1, G.add_assoc a4 q2 q1, G.add_comm q2 q1, hq,
        ab_add_zero, ← G.add_assoc a1 a2 a4, G.add_assoc (G.add a1 a2) a4 a3,
        G.add_comm a4 a3]

private theorem modPKoszul_isModPKoszul (p : Nat) (A : ZDGA) :
    IsModPKoszul p A (modPKoszul p A) :=
  ⟨fun _ => id, fun _ _ _ h => h, fun _ p0 => ⟨p0, rfl⟩,
    rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem modPKoszul_hom_of_isModPKoszul {p : Nat} {A M : ZDGA}
    (hM : IsModPKoszul p A M) :
    ∃ f : ZDGAHom M (modPKoszul p A), IsQuasiIso f := by
  rcases hM with ⟨e, hinj, hsurj, hone, hadd, hd, hmul⟩
  let f : ZDGAHom M (modPKoszul p A) := {
    toFun := e
    map_add := hadd
    map_d := hd
    map_one := hone
    map_mul := hmul
  }
  exact ⟨f, isQuasiIso_of_degBij f hinj hsurj⟩

private def mapModPKoszul (p : Nat) {A B : ZDGA} (f : ZDGAHom A B) :
    ZDGAHom (modPKoszul p A) (modPKoszul p B) where
  toFun := fun n x => (f.toFun n x.1, f.toFun (n + 1) x.2)
  map_add := fun n x y => Prod.ext (f.map_add n x.1 y.1) (f.map_add (n + 1) x.2 y.2)
  map_d := fun n x => Prod.ext (by
    dsimp only [modPKoszul]
    rw [f.map_add, f.map_d, hom_map_zsmul, hom_map_nsmul]) (f.map_d (n + 1) x.2)
  map_one := Prod.ext f.map_one (hom_map_zero f (0 + 1))
  map_mul := fun m n x y => Prod.ext (f.map_mul m n x.1 y.1) (by
    dsimp only [modPKoszul]
    rw [f.map_add, hom_map_zsmul,
      cast_hom f (Int.add_assoc m n 1).symm,
      cast_hom f (by omega : (m + 1) + n = (m + n) + 1),
      f.map_mul, f.map_mul])

private theorem cast_modP (p : Nat) (A : ZDGA) {m n : Int} (h : m = n)
    (x : ((modPKoszul p A).deg m).carrier) :
    (h ▸ x : ((modPKoszul p A).deg n).carrier) =
      (h ▸ x.1, (congrArg (· + 1) h) ▸ x.2) := by
  cases h; rfl

private theorem mapModPKoszul_isQuasiIso (p : Nat) {A B : ZDGA}
    (f : ZDGAHom A B) (hf : IsQuasiIso f) :
    IsQuasiIso (mapModPKoszul p f) := by
  intro n
  constructor
  · -- Injectivity on H^n
    intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have hrel := (quot_cohom_eq_iff (modPKoszul p B) n
      ⟨(mapModPKoszul p f).toFun n a.val, _⟩ ⟨(mapModPKoszul p f).toFun n b.val, _⟩).mp hxy
    apply Quot.sound
    -- Work with difference c = a - b
    let c1 : (A.deg n).carrier := (A.deg n).add a.val.1 ((A.deg n).neg b.val.1)
    let c2 : (A.deg (n + 1)).carrier := (A.deg (n + 1)).add a.val.2 ((A.deg (n + 1)).neg b.val.2)
    have hc1_d : (A.deg (n + 1)).add (A.d n c1)
        (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p c2)) =
        (A.deg (n + 1)).zero := by
      have ha1 : (A.deg (n + 1)).add (A.d n a.val.1)
          (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p a.val.2)) =
          (A.deg (n + 1)).zero := congrArg Prod.fst a.property
      have hb1 : (A.deg (n + 1)).add (A.d n b.val.1)
          (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p b.val.2)) =
          (A.deg (n + 1)).zero := congrArg Prod.fst b.property
      show (A.deg (n + 1)).add (A.d n ((A.deg n).add a.val.1 ((A.deg n).neg b.val.1)))
        (zsmul (A.deg (n + 1)) (signInt (n + 1))
          (nsmul (A.deg (n + 1)) p ((A.deg (n + 1)).add a.val.2 ((A.deg (n + 1)).neg b.val.2)))) =
        (A.deg (n + 1)).zero
      rw [A.d_add, dga_d_neg, nsmul_add, nsmul_neg, zsmul_add, zsmul_neg]
      let G := A.deg (n + 1)
      have hre : G.add (G.add (A.d n a.val.1) (G.neg (A.d n b.val.1)))
          (G.add (zsmul G (signInt (n + 1)) (nsmul G p a.val.2))
            (G.neg (zsmul G (signInt (n + 1)) (nsmul G p b.val.2)))) =
          G.add (G.add (A.d n a.val.1) (zsmul G (signInt (n + 1)) (nsmul G p a.val.2)))
            (G.neg (G.add (A.d n b.val.1) (zsmul G (signInt (n + 1)) (nsmul G p b.val.2)))) := by
        rw [ab_neg_add, G.add_assoc, ← G.add_assoc (G.neg (A.d n b.val.1)),
          G.add_comm (G.neg (A.d n b.val.1)), G.add_assoc (zsmul _ _ _), ← G.add_assoc]
      rw [hre, ha1, hb1, ab_neg_zero, G.zero_add]
    have hc2_d : A.d (n + 1) c2 = (A.deg ((n + 1) + 1)).zero := by
      have ha2 : A.d (n + 1) a.val.2 = (A.deg ((n + 1) + 1)).zero := congrArg Prod.snd a.property
      have hb2 : A.d (n + 1) b.val.2 = (A.deg ((n + 1) + 1)).zero := congrArg Prod.snd b.property
      show A.d (n + 1) ((A.deg (n + 1)).add a.val.2 ((A.deg (n + 1)).neg b.val.2)) = _
      rw [A.d_add, dga_d_neg, ha2, hb2, ab_neg_zero, (A.deg ((n + 1) + 1)).zero_add]
    rcases hrel with ⟨⟨u, v⟩, huv⟩
    rw [cast_modP p B (by omega : (n - 1) + 1 = n)] at huv
    have huv1 : f.toFun n c1 =
        (B.deg n).add ((by omega : (n - 1) + 1 = n) ▸ B.d (n - 1) u)
          (zsmul (B.deg n) (signInt n) (nsmul (B.deg n) p ((by omega : (n - 1) + 1 = n) ▸ v))) := by
      have h1 := congrArg Prod.fst huv
      dsimp only [mapModPKoszul, modPKoszul, prodAb] at h1
      rw [cast_add B (by omega : (n - 1) + 1 = n),
        cast_zsmul B (by omega : (n - 1) + 1 = n),
        cast_nsmul B (by omega : (n - 1) + 1 = n)] at h1
      have hfn : f.toFun n c1 = (B.deg n).add (f.toFun n a.val.1) ((B.deg n).neg (f.toFun n b.val.1)) := by
        show f.toFun n ((A.deg n).add a.val.1 ((A.deg n).neg b.val.1)) = _
        rw [f.map_add, hom_map_neg]
      rw [hfn, h1]
      have hs : signInt ((n - 1) + 1) = signInt n := by congr 1; omega
      rw [hs]
    let v' : (B.deg n).carrier := (by omega : (n - 1) + 1 = n) ▸ v
    have huv2 : f.toFun (n + 1) c2 = B.d n v' := by
      have h2 := congrArg Prod.snd huv
      dsimp only [mapModPKoszul, modPKoszul, prodAb] at h2
      have hfn : f.toFun (n + 1) c2 =
          (B.deg (n + 1)).add (f.toFun (n + 1) a.val.2) ((B.deg (n + 1)).neg (f.toFun (n + 1) b.val.2)) := by
        show f.toFun (n + 1) ((A.deg (n + 1)).add a.val.2 ((A.deg (n + 1)).neg b.val.2)) = _
        rw [f.map_add, hom_map_neg]
      rw [hfn, h2, cast_d B (by omega : (n - 1) + 1 = n) v]
    -- Step 1: [f c2] = 0 in H^{n+1}(B), so by injectivity of H^{n+1}(f), [c2] = 0 in H^{n+1}(A)
    have hfc2_zero : mapCohom f (n + 1) (Quot.mk (CohomRel A (n + 1)) ⟨c2, hc2_d⟩) =
        mapCohom f (n + 1) (Quot.mk (CohomRel A (n + 1)) (cocycleZero A (n + 1))) := by
      apply Quot.sound
      refine ⟨(by omega : n = (n + 1) - 1) ▸ v', ?_⟩
      change (B.deg (n + 1)).add (f.toFun (n + 1) c2)
        ((B.deg (n + 1)).neg (f.toFun (n + 1) (A.deg (n + 1)).zero)) = _
      rw [hom_map_zero, ab_neg_zero, ab_add_zero, huv2,
        cast_d B (by omega : n = (n + 1) - 1) v', cast_trans B]
    have hc2_rel := (quot_cohom_eq_iff A (n + 1) ⟨c2, hc2_d⟩ (cocycleZero A (n + 1))).mp
      ((hf (n + 1)).1 _ _ hfc2_zero)
    rcases hc2_rel with ⟨w0, hw0⟩
    let w : (A.deg n).carrier := (by omega : (n + 1) - 1 = n) ▸ w0
    have hdw : A.d n w = c2 := by
      have h1 : c2 = (by omega : ((n + 1) - 1) + 1 = n + 1) ▸ A.d ((n + 1) - 1) w0 := by
        have h0 := hw0
        change (A.deg (n + 1)).add c2 ((A.deg (n + 1)).neg (A.deg (n + 1)).zero) = _ at h0
        rw [ab_neg_zero, ab_add_zero] at h0
        exact h0
      rw [h1, cast_d A (by omega : (n + 1) - 1 = n) w0]
    -- Step 2: v' - f w is a cocycle in B^n
    let dv_diff : (B.deg n).carrier := (B.deg n).add v' ((B.deg n).neg (f.toFun n w))
    have hdv_diff : B.d n dv_diff = (B.deg (n + 1)).zero := by
      show B.d n ((B.deg n).add v' ((B.deg n).neg (f.toFun n w))) = _
      rw [B.d_add, dga_d_neg, ← f.map_d, hdw, ← huv2, ab_add_right_neg]
    -- Step 3: By surjectivity of H^n(f), lift dv_diff to a cocycle k ∈ A^n
    rcases (hf n).2 (Quot.mk (CohomRel B n) ⟨dv_diff, hdv_diff⟩) with ⟨k_cls, hk_cls⟩
    induction k_cls using Quot.ind with | _ k =>
    have hk_rel := (quot_cohom_eq_iff B n ⟨f.toFun n k.val, _⟩ ⟨dv_diff, hdv_diff⟩).mp hk_cls
    rcases hk_rel with ⟨r, hr⟩
    -- Step 4: w' = w + k has d w' = c2 and v' - f w' = - d r
    let w' : (A.deg n).carrier := (A.deg n).add w k.val
    have hdw' : A.d n w' = c2 := by
      show A.d n ((A.deg n).add w k.val) = c2
      rw [A.d_add, hdw, k.property, ab_add_zero]
    have hv_sub : (B.deg n).add v' ((B.deg n).neg (f.toFun n w')) =
        (B.deg n).neg ((by omega : (n - 1) + 1 = n) ▸ B.d (n - 1) r) := by
      have hr' : (B.deg n).add (f.toFun n k.val) ((B.deg n).neg dv_diff) =
          (by omega : (n - 1) + 1 = n) ▸ B.d (n - 1) r := hr
      have h1 : (B.deg n).add v' ((B.deg n).neg (f.toFun n w')) =
          (B.deg n).neg ((B.deg n).add (f.toFun n k.val) ((B.deg n).neg dv_diff)) := by
        show (B.deg n).add v' ((B.deg n).neg (f.toFun n ((A.deg n).add w k.val))) = _
        rw [f.map_add, ab_neg_add, ab_neg_add, ab_neg_neg]
        show (B.deg n).add v' ((B.deg n).add ((B.deg n).neg (f.toFun n w)) ((B.deg n).neg (f.toFun n k.val))) =
          (B.deg n).add ((B.deg n).neg (f.toFun n k.val)) ((B.deg n).add v' ((B.deg n).neg (f.toFun n w)))
        rw [← (B.deg n).add_assoc, (B.deg n).add_comm]
      rw [h1, hr']
    -- Step 5: a' = c1 - sign(n) * p * w' is a cocycle in A^n with [f a'] = 0 in H^n(B)
    let a' : (A.deg n).carrier :=
      (A.deg n).add c1 ((A.deg n).neg (zsmul (A.deg n) (signInt n) (nsmul (A.deg n) p w')))
    have ha'_d : A.d n a' = (A.deg (n + 1)).zero := by
      show A.d n ((A.deg n).add c1 ((A.deg n).neg (zsmul (A.deg n) (signInt n) (nsmul (A.deg n) p w')))) = _
      rw [A.d_add, dga_d_neg, dga_d_zsmul, dga_d_nsmul, hdw', ← zsmul_sign_neg]
      exact hc1_d
    have hfa'_zero : mapCohom f n (Quot.mk (CohomRel A n) ⟨a', ha'_d⟩) =
        mapCohom f n (Quot.mk (CohomRel A n) (cocycleZero A n)) := by
      apply Quot.sound
      refine ⟨(B.deg (n - 1)).add u
        ((B.deg (n - 1)).neg (zsmul (B.deg (n - 1)) (signInt n) (nsmul (B.deg (n - 1)) p r))), ?_⟩
      change (B.deg n).add (f.toFun n a') ((B.deg n).neg (f.toFun n (A.deg n).zero)) = _
      rw [hom_map_zero, ab_neg_zero, ab_add_zero]
      show f.toFun n ((A.deg n).add c1 ((A.deg n).neg (zsmul (A.deg n) (signInt n) (nsmul (A.deg n) p w')))) = _
      rw [f.map_add, hom_map_neg, hom_map_zsmul, hom_map_nsmul, huv1]
      rw [(B.deg n).add_assoc, ← zsmul_neg, ← nsmul_neg, ← zsmul_add, ← nsmul_add, hv_sub]
      rw [B.d_add, dga_d_neg, dga_d_zsmul, dga_d_nsmul,
        cast_add B (by omega : (n - 1) + 1 = n), cast_neg B (by omega : (n - 1) + 1 = n),
        cast_zsmul B (by omega : (n - 1) + 1 = n), cast_nsmul B (by omega : (n - 1) + 1 = n),
        nsmul_neg, zsmul_neg]
    -- Step 6: By injectivity of H^n(f), a' = d y for some y ∈ A^{n-1}
    have ha'_rel := (quot_cohom_eq_iff A n ⟨a', ha'_d⟩ (cocycleZero A n)).mp
      ((hf n).1 _ _ hfa'_zero)
    rcases ha'_rel with ⟨y0, hy0⟩
    -- Step 7: d(y0, w') = (c1, c2)
    refine ⟨(y0, (by omega : n = (n - 1) + 1) ▸ w'), ?_⟩
    rw [cast_modP p A (by omega : (n - 1) + 1 = n)]
    apply Prod.ext
    · dsimp only [modPKoszul, prodAb]
      rw [cast_add A (by omega : (n - 1) + 1 = n),
        cast_zsmul A (by omega : (n - 1) + 1 = n),
        cast_nsmul A (by omega : (n - 1) + 1 = n),
        cast_trans A]
      have hs : signInt ((n - 1) + 1) = signInt n := by congr 1; omega
      rw [hs]
      have hy0' : a' = (by omega : (n - 1) + 1 = n) ▸ A.d (n - 1) y0 := by
        have h0 := hy0
        change (A.deg n).add a' ((A.deg n).neg (A.deg n).zero) = _ at h0
        rw [ab_neg_zero, ab_add_zero] at h0
        exact h0
      rw [← hy0']
      exact (ab_sub_add_cancel (A.deg n) c1 _).symm
    · dsimp only [modPKoszul, prodAb]
      rw [cast_d A (by omega : n = (n - 1) + 1) w', cast_trans A, hdw']
  · -- Surjectivity on H^n
    intro y
    induction y using Quot.ind with | _ uv =>
    let u : (B.deg n).carrier := uv.val.1
    let v : (B.deg (n + 1)).carrier := uv.val.2
    have huv1 : (B.deg (n + 1)).add (B.d n u)
        (zsmul (B.deg (n + 1)) (signInt (n + 1)) (nsmul (B.deg (n + 1)) p v)) =
        (B.deg (n + 1)).zero := congrArg Prod.fst uv.property
    have huv2 : B.d (n + 1) v = (B.deg ((n + 1) + 1)).zero := congrArg Prod.snd uv.property
    -- Step 1: Lift v to a cocycle b ∈ A^{n+1}
    rcases (hf (n + 1)).2 (Quot.mk (CohomRel B (n + 1)) ⟨v, huv2⟩) with ⟨b_cls, hb_cls⟩
    induction b_cls using Quot.ind with | _ b =>
    have hb_rel := (quot_cohom_eq_iff B (n + 1) ⟨f.toFun (n + 1) b.val, _⟩ ⟨v, huv2⟩).mp hb_cls
    rcases hb_rel with ⟨w0, hw0⟩
    let w : (B.deg n).carrier := (by omega : (n + 1) - 1 = n) ▸ w0
    have hfb : (B.deg (n + 1)).add (f.toFun (n + 1) b.val) ((B.deg (n + 1)).neg v) = B.d n w := by
      have h0 : (B.deg (n + 1)).add (f.toFun (n + 1) b.val) ((B.deg (n + 1)).neg v) =
          (by omega : ((n + 1) - 1) + 1 = n + 1) ▸ B.d ((n + 1) - 1) w0 := hw0
      rw [h0, cast_d B (by omega : (n + 1) - 1 = n) w0]
    -- Step 2: sign(n+1) * p * b is a cocycle in A^{n+1} whose image under f is a coboundary
    let pb : (A.deg (n + 1)).carrier :=
      zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p b.val)
    have hpb_d : A.d (n + 1) pb = (A.deg ((n + 1) + 1)).zero := by
      show A.d (n + 1) (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p b.val)) = _
      rw [dga_d_zsmul, dga_d_nsmul, b.property, nsmul_zero_el, zsmul_zero_el]
    have hfpb_zero : mapCohom f (n + 1) (Quot.mk (CohomRel A (n + 1)) ⟨pb, hpb_d⟩) =
        mapCohom f (n + 1) (Quot.mk (CohomRel A (n + 1)) (cocycleZero A (n + 1))) := by
      apply Quot.sound
      let z_el : (B.deg n).carrier :=
        (B.deg n).add ((B.deg n).neg u)
          (zsmul (B.deg n) (signInt (n + 1)) (nsmul (B.deg n) p w))
      refine ⟨(by omega : n = (n + 1) - 1) ▸ z_el, ?_⟩
      change (B.deg (n + 1)).add (f.toFun (n + 1) pb)
        ((B.deg (n + 1)).neg (f.toFun (n + 1) (A.deg (n + 1)).zero)) = _
      rw [hom_map_zero, ab_neg_zero, ab_add_zero,
        cast_d B (by omega : n = (n + 1) - 1) z_el, cast_trans B]
      show f.toFun (n + 1) (zsmul (A.deg (n + 1)) (signInt (n + 1)) (nsmul (A.deg (n + 1)) p b.val)) =
        B.d n ((B.deg n).add ((B.deg n).neg u)
          (zsmul (B.deg n) (signInt (n + 1)) (nsmul (B.deg n) p w)))
      rw [hom_map_zsmul, hom_map_nsmul, B.d_add, dga_d_neg, dga_d_zsmul, dga_d_nsmul, ← hfb]
      have hdu : (B.deg (n + 1)).neg (B.d n u) =
          zsmul (B.deg (n + 1)) (signInt (n + 1)) (nsmul (B.deg (n + 1)) p v) := by
        apply ab_add_left_cancel (B.deg (n + 1)) (a := B.d n u)
        rw [ab_add_right_neg, huv1]
      rw [hdu, nsmul_add, nsmul_neg, zsmul_add, zsmul_neg,
        (B.deg (n + 1)).add_comm (zsmul _ _ (nsmul _ _ v)),
        (B.deg (n + 1)).add_assoc, (B.deg (n + 1)).add_left_neg, ab_add_zero]
    have hpb_rel := (quot_cohom_eq_iff A (n + 1) ⟨pb, hpb_d⟩ (cocycleZero A (n + 1))).mp
      ((hf (n + 1)).1 _ _ hfpb_zero)
    rcases hpb_rel with ⟨a0_raw, ha0_raw⟩
    let a0 : (A.deg n).carrier := (A.deg n).neg ((by omega : (n + 1) - 1 = n) ▸ a0_raw)
    have ha0_d : (A.deg (n + 1)).add (A.d n a0) pb = (A.deg (n + 1)).zero := by
      have h0 : pb = (by omega : ((n + 1) - 1) + 1 = n + 1) ▸ A.d ((n + 1) - 1) a0_raw := by
        have h1 := ha0_raw
        change (A.deg (n + 1)).add pb ((A.deg (n + 1)).neg (A.deg (n + 1)).zero) = _ at h1
        rw [ab_neg_zero, ab_add_zero] at h1
        exact h1
      have hd_pos : A.d n ((by omega : (n + 1) - 1 = n) ▸ a0_raw) = pb := by
        rw [h0, cast_d A (by omega : (n + 1) - 1 = n) a0_raw]
      show (A.deg (n + 1)).add (A.d n ((A.deg n).neg ((by omega : (n + 1) - 1 = n) ▸ a0_raw))) pb = _
      rw [dga_d_neg, hd_pos, (A.deg (n + 1)).add_left_neg]
    -- Step 3: x = f a0 - u - sign(n) * p * w is a cocycle in B^n
    let x_el : (B.deg n).carrier :=
      (B.deg n).add ((B.deg n).add (f.toFun n a0) ((B.deg n).neg u))
        ((B.deg n).neg (zsmul (B.deg n) (signInt n) (nsmul (B.deg n) p w)))
    have hx_d : B.d n x_el = (B.deg (n + 1)).zero := by
      show B.d n ((B.deg n).add ((B.deg n).add (f.toFun n a0) ((B.deg n).neg u))
        ((B.deg n).neg (zsmul (B.deg n) (signInt n) (nsmul (B.deg n) p w)))) = _
      rw [B.d_add, B.d_add, dga_d_neg, dga_d_neg, dga_d_zsmul, dga_d_nsmul,
        ← f.map_d, ← zsmul_sign_neg, ← hfb]
      have hfa0 : f.toFun (n + 1) (A.d n a0) =
          (B.deg (n + 1)).neg (zsmul (B.deg (n + 1)) (signInt (n + 1))
            (nsmul (B.deg (n + 1)) p (f.toFun (n + 1) b.val))) := by
        have h1 := congrArg (f.toFun (n + 1)) ha0_d
        rw [f.map_add, hom_map_zero] at h1
        have h2 : f.toFun (n + 1) pb =
            zsmul (B.deg (n + 1)) (signInt (n + 1))
              (nsmul (B.deg (n + 1)) p (f.toFun (n + 1) b.val)) := by
          show f.toFun (n + 1) (zsmul _ _ (nsmul _ _ b.val)) = _
          rw [hom_map_zsmul, hom_map_nsmul]
        rw [h2] at h1
        apply ab_add_left_cancel (B.deg (n + 1)) (a := zsmul (B.deg (n + 1)) (signInt (n + 1))
          (nsmul (B.deg (n + 1)) p (f.toFun (n + 1) b.val)))
        rw [ab_add_right_neg, (B.deg (n + 1)).add_comm, h1]
      have hdu : (B.deg (n + 1)).neg (B.d n u) =
          zsmul (B.deg (n + 1)) (signInt (n + 1)) (nsmul (B.deg (n + 1)) p v) := by
        apply ab_add_left_cancel (B.deg (n + 1)) (a := B.d n u)
        rw [ab_add_right_neg, huv1]
      rw [hfa0, hdu, nsmul_add, nsmul_neg, zsmul_add, zsmul_neg]
      let G := B.deg (n + 1)
      let P := zsmul G (signInt (n + 1)) (nsmul G p (f.toFun (n + 1) b.val))
      let Q := zsmul G (signInt (n + 1)) (nsmul G p v)
      change G.add (G.add (G.neg P) Q) (G.add P (G.neg Q)) = G.zero
      rw [G.add_assoc, ← G.add_assoc Q P, G.add_comm Q P, G.add_assoc P Q,
        ab_add_right_neg, ab_add_zero, G.add_left_neg]
    -- Step 4: Lift x_el to a cocycle c ∈ A^n
    rcases (hf n).2 (Quot.mk (CohomRel B n) ⟨x_el, hx_d⟩) with ⟨c_cls, hc_cls⟩
    induction c_cls using Quot.ind with | _ c =>
    have hc_rel := (quot_cohom_eq_iff B n ⟨f.toFun n c.val, _⟩ ⟨x_el, hx_d⟩).mp hc_cls
    rcases hc_rel with ⟨r, hr⟩
    -- Step 5: Take (a0 - c, b) ∈ Z^n(modPKoszul p A)
    let a : (A.deg n).carrier := (A.deg n).add a0 ((A.deg n).neg c.val)
    have hab_coc : (modPKoszul p A).d n (a, b.val) = ((modPKoszul p A).deg (n + 1)).zero := by
      apply Prod.ext
      · dsimp only [modPKoszul, prodAb]
        show (A.deg (n + 1)).add (A.d n ((A.deg n).add a0 ((A.deg n).neg c.val))) pb = _
        rw [A.d_add, dga_d_neg A n c.val, c.property, ab_neg_zero, ab_add_zero]
        exact ha0_d
      · exact b.property
    refine ⟨Quot.mk (CohomRel (modPKoszul p A) n) ⟨(a, b.val), hab_coc⟩, ?_⟩
    apply Quot.sound
    refine ⟨((B.deg (n - 1)).neg r, (by omega : n = (n - 1) + 1) ▸ w), ?_⟩
    rw [cast_modP p B (by omega : (n - 1) + 1 = n)]
    apply Prod.ext
    · dsimp only [mapModPKoszul, modPKoszul, prodAb]
      rw [cast_add B (by omega : (n - 1) + 1 = n),
        cast_zsmul B (by omega : (n - 1) + 1 = n),
        cast_nsmul B (by omega : (n - 1) + 1 = n),
        cast_trans B, dga_d_neg, cast_neg B (by omega : (n - 1) + 1 = n)]
      have hs : signInt ((n - 1) + 1) = signInt n := by congr 1; omega
      rw [hs]
      have hr' : (B.deg n).add (f.toFun n c.val) ((B.deg n).neg x_el) =
          (by omega : (n - 1) + 1 = n) ▸ B.d (n - 1) r := hr
      rw [← hr']
      show (B.deg n).add (f.toFun n ((A.deg n).add a0 ((A.deg n).neg c.val))) ((B.deg n).neg u) =
        (B.deg n).add ((B.deg n).neg ((B.deg n).add (f.toFun n c.val) ((B.deg n).neg x_el)))
          (zsmul (B.deg n) (signInt n) (nsmul (B.deg n) p w))
      rw [f.map_add, hom_map_neg f n c.val, ab_neg_add, ab_neg_neg]
      let G := B.deg n
      let T := zsmul G (signInt n) (nsmul G p w)
      change G.add (G.add (f.toFun n a0) (G.neg (f.toFun n c.val))) (G.neg u) =
        G.add (G.add (G.neg (f.toFun n c.val)) (G.add (G.add (f.toFun n a0) (G.neg u)) (G.neg T))) T
      rw [G.add_assoc (G.neg (f.toFun n c.val)), ab_sub_add_cancel,
        G.add_comm (G.neg (f.toFun n c.val)), G.add_assoc (f.toFun n a0),
        G.add_comm (G.neg (f.toFun n c.val)) (G.neg u), ← G.add_assoc]
    · dsimp only [mapModPKoszul, modPKoszul, prodAb]
      rw [cast_d B (by omega : n = (n - 1) + 1) w, cast_trans B]
      exact hfb

private theorem modPKoszul_quasiIso_inv (p : Nat) {A B : ZDGA}
    (h : DGAQuasiIsoEquiv A B) :
    RingIso (cohom0Ring (modPKoszul p A)) (cohom0Ring (modPKoszul p B)) := by
  induction h with
  | refl X => exact ringIso_refl (cohom0Ring (modPKoszul p X))
  | fwd f hf => exact mapCohom0_ringIso (mapModPKoszul p f) (mapModPKoszul_isQuasiIso p f hf)
  | bwd f hf =>
    exact ringIso_symm (mapCohom0_ringIso (mapModPKoszul p f) (mapModPKoszul_isQuasiIso p f hf))
  | trans _ _ ih1 ih2 => exact ringIso_trans ih1 ih2

private theorem modPKoszul_invariant_full (p : Nat)
    (A B MA MB : ZDGA) (RA RB : RingObj)
    (hAB : DGAQuasiIsoEquiv A B)
    (hMA : IsModPKoszul p A MA) (hMB : IsModPKoszul p B MB)
    (hRA : IsCohom0Ring MA RA) (hRB : IsCohom0Ring MB RB) :
    RingIso RA RB := by
  rcases modPKoszul_hom_of_isModPKoszul hMA with ⟨fA, hfA⟩
  rcases modPKoszul_hom_of_isModPKoszul hMB with ⟨fB, hfB⟩
  have iso1 : RingIso RA (cohom0Ring MA) := ringIso_symm ((isCohom0Ring_iff_ringIso MA RA).mp hRA)
  have iso2 : RingIso (cohom0Ring MA) (cohom0Ring (modPKoszul p A)) := mapCohom0_ringIso fA hfA
  have iso3 : RingIso (cohom0Ring (modPKoszul p A)) (cohom0Ring (modPKoszul p B)) :=
    modPKoszul_quasiIso_inv p hAB
  have iso4 : RingIso (cohom0Ring (modPKoszul p B)) (cohom0Ring MB) :=
    ringIso_symm (mapCohom0_ringIso fB hfB)
  have iso5 : RingIso (cohom0Ring MB) RB := (isCohom0Ring_iff_ringIso MB RB).mp hRB
  exact ringIso_trans iso1 (ringIso_trans iso2 (ringIso_trans iso3 (ringIso_trans iso4 iso5)))


/-! ## Section 5: Computing `H^0(modPKoszul p ·)` for `E_Z`, `F_p`-dgas, and ramified extensions -/

private def intToFp (p : Nat) (hp : p ≥ 2) (x : Int) : (fpRing p hp).carrier :=
  ⟨(x % (p : Int)).toNat, by
    have h1 : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    have h2 : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (by omega)
    omega⟩

private theorem intToFp_one (p : Nat) (hp : p ≥ 2) :
    intToFp p hp 1 = (fpRing p hp).one := by
  apply Fin.ext
  change ((1 : Int) % (p : Int)).toNat = 1 % p
  have h1 : (1 : Int) % (p : Int) = ((1 % p : Nat) : Int) := rfl
  rw [h1]; rfl

private theorem intToFp_add (p : Nat) (hp : p ≥ 2) (a b : Int) :
    intToFp p hp (a + b) = (fpRing p hp).add (intToFp p hp a) (intToFp p hp b) := by
  apply Fin.ext
  change ((a + b) % (p : Int)).toNat =
    ((a % (p : Int)).toNat + (b % (p : Int)).toNat) % p
  have ha0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  have hmod : (a + b) % (p : Int) = (a % (p : Int) + b % (p : Int)) % (p : Int) :=
    Int.add_emod a b (p : Int)
  have hcast : a % (p : Int) + b % (p : Int) =
      (((a % (p : Int)).toNat + (b % (p : Int)).toNat : Nat) : Int) := by
    omega
  rw [hmod, hcast]
  rfl

private theorem intToFp_mul (p : Nat) (hp : p ≥ 2) (a b : Int) :
    intToFp p hp (a * b) = (fpRing p hp).mul (intToFp p hp a) (intToFp p hp b) := by
  apply Fin.ext
  change ((a * b) % (p : Int)).toNat =
    ((a % (p : Int)).toNat * (b % (p : Int)).toNat) % p
  have ha0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (p : Int) := Int.emod_nonneg b (by omega)
  have hmod : (a * b) % (p : Int) = (a % (p : Int) * (b % (p : Int))) % (p : Int) :=
    Int.mul_emod a b (p : Int)
  have ha_eq : ((a % (p : Int)).toNat : Int) = a % (p : Int) := by omega
  have hb_eq : ((b % (p : Int)).toNat : Int) = b % (p : Int) := by omega
  have hcast : a % (p : Int) * (b % (p : Int)) =
      (((a % (p : Int)).toNat * (b % (p : Int)).toNat : Nat) : Int) := by
    rw [← ha_eq, ← hb_eq]; rfl
  rw [hmod, hcast]
  rfl

private theorem intToFp_surj (p : Nat) (hp : p ≥ 2) (c : (fpRing p hp).carrier) :
    ∃ a : Int, intToFp p hp a = c := by
  refine ⟨(c.val : Int), Fin.ext ?_⟩
  change (((c.val : Int) % (p : Int)).toNat) = c.val
  have h1 : (((c.val : Int) % (p : Int)).toNat) = c.val % p := rfl
  rw [h1, Nat.mod_eq_of_lt c.isLt]

private theorem intToFp_ker (p : Nat) (hp : p ≥ 2) (a : Int) :
    intToFp p hp a = (fpRing p hp).zero ↔ ∃ b : Int, a = (Int.ofNat p) * b := by
  constructor
  · intro h
    have hv : (a % (p : Int)).toNat = 0 := congrArg Fin.val h
    have h0 : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
    have hrem : a % (p : Int) = 0 := by omega
    refine ⟨a / (p : Int), ?_⟩
    have hdiv : (p : Int) * (a / (p : Int)) + a % (p : Int) = a := Int.mul_ediv_add_emod a (p : Int)
    rw [hrem, Int.add_zero] at hdiv
    exact hdiv.symm
  · intro ⟨b, hb⟩
    apply Fin.ext
    change (a % (p : Int)).toNat = 0
    have hb' : a = (p : Int) * b := hb
    rw [hb', Int.mul_emod_right]
    rfl

private theorem int_nsmul_eq : ∀ (n : Nat) (x : Int),
    nsmul intRing.toAbGrp n x = (Int.ofNat n) * x
  | 0, x => by change (0 : Int) = 0 * x; omega
  | n + 1, x => by
    change Int.add (nsmul intRing.toAbGrp n x) x = Int.ofNat (n + 1) * x
    rw [int_nsmul_eq n x]
    have : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    rw [this, Int.add_mul, Int.one_mul]; rfl

private theorem fpRing_nsmul_eq (p : Nat) (hp : p ≥ 2) (n : Nat) (x : (fpRing p hp).carrier) :
    (nsmul (fpRing p hp).toAbGrp n x).val = (n * x.val) % p := by
  induction n with
  | zero =>
    change 0 = (0 * x.val) % p
    simp
  | succ k ih =>
    change ((nsmul (fpRing p hp).toAbGrp k x).val + x.val) % p = ((k + 1) * x.val) % p
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

private theorem fpRing_char_p (p : Nat) (hp : p ≥ 2) (x : (fpRing p hp).carrier) :
    nsmul (fpRing p hp).toAbGrp p x = (fpRing p hp).zero := by
  apply Fin.ext
  rw [fpRing_nsmul_eq p hp p x]
  exact Nat.mul_mod_right p x.val

private theorem int_p_nzd (p : Nat) (hp : p ≥ 2) (x : Int)
    (h : intRing.mul (Int.ofNat p) x = intRing.zero) : x = intRing.zero := by
  rcases Int.mul_eq_zero.mp h with hp0 | hx
  · have : p = 0 := Int.ofNat.inj hp0; omega
  · exact hx

/-- Case A: H^0(modPKoszul p E_Z) ≅ F_p × F_p. -/
private theorem modPKoszul_EZ_cohom0 (p : Nat) (hp : p ≥ 2) :
    IsCohom0Ring
      (modPKoszul p (koszulEndDGA intRing (Int.ofNat p) (int_mul_comm (Int.ofNat p))))
      (prodRing (fpRing p hp) (fpRing p hp)) := by
  let EZ := koszulEndDGA intRing (Int.ofNat p) (int_mul_comm (Int.ofNat p))
  let M := modPKoszul p EZ
  let Fp := fpRing p hp
  have hneg_fp : ∀ x : Int, intToFp p hp (-x) = Fp.neg (intToFp p hp x) := by
    intro x
    exact ab_hom_neg (G := intRing.toAbGrp) (H := Fp.toAbGrp) (intToFp p hp) (intToFp_add p hp) x
  have hcoc_eq : ∀ c : Cocycle M 0, Int.add c.val.1.2 (Int.neg c.val.1.1) = c.val.2 := by
    intro c
    have h1 := congrArg Prod.fst c.property
    let a : Int := c.val.1.1
    let b : Int := c.val.1.2
    let cv : Int := c.val.2
    have h1' : (Int.ofNat p) * (b + -a) + -((Int.ofNat p) * cv) = 0 := by
      change (intRing.add (intRing.mul (Int.ofNat p) (intRing.add b (intRing.neg a)))
        (zsmul intRing.toAbGrp (signInt ((0 : Int) + 1)) (nsmul intRing.toAbGrp p cv))) = intRing.zero at h1
      rw [show signInt ((0 : Int) + 1) = -1 from rfl, zsmul_neg_one, int_nsmul_eq p cv] at h1
      exact h1
    have hfac : (Int.ofNat p) * ((b + -a) + -cv) = 0 := by
      rw [Int.mul_add, Int.mul_neg]; exact h1'
    have hsub := int_p_nzd p hp _ hfac
    exact ab_eq_of_sub_eq_zero intRing.toAbGrp hsub
  let e : Cohom M 0 → (prodRing Fp Fp).carrier :=
    Quot.lift (fun c => (intToFp p hp c.val.1.1, intToFp p hp c.val.1.2))
      (fun a b ⟨z, hz⟩ => by
        rw [cast_modP p EZ (by omega : ((0 : Int) - 1) + 1 = 0)] at hz
        have h1 := congrArg Prod.fst hz
        let a1 : Int := a.val.1.1; let a2 : Int := a.val.1.2
        let b1 : Int := b.val.1.1; let b2 : Int := b.val.1.2
        let z1 : Int := z.1; let z21 : Int := z.2.1; let z22 : Int := z.2.2
        have h1' : (a1 + -b1, a2 + -b2) = ((Int.ofNat p) * z1 + (Int.ofNat p) * z21, (Int.ofNat p) * z1 + (Int.ofNat p) * z22) := by
          change (a1 + -b1, a2 + -b2) = (prodAb intRing.toAbGrp intRing.toAbGrp).add ((Int.ofNat p) * z1, (Int.ofNat p) * z1)
            (zsmul (prodAb intRing.toAbGrp intRing.toAbGrp) (signInt ((0 : Int) - 1 + 1)) (nsmul (prodAb intRing.toAbGrp intRing.toAbGrp) p z.2)) at h1
          rw [show signInt ((0 : Int) - 1 + 1) = 1 from rfl, zsmul_one, nsmul_prodAb intRing.toAbGrp intRing.toAbGrp p z.2] at h1
          apply Prod.ext
          · have h1a := congrArg Prod.fst h1; rw [int_nsmul_eq p z21] at h1a; exact h1a
          · have h1b := congrArg Prod.snd h1; rw [int_nsmul_eq p z22] at h1b; exact h1b
        have hp1 : a1 + -b1 = (Int.ofNat p) * (z1 + z21) := by
          rw [Int.mul_add]; exact congrArg Prod.fst h1'
        have hp2 : a2 + -b2 = (Int.ofNat p) * (z1 + z22) := by
          rw [Int.mul_add]; exact congrArg Prod.snd h1'
        apply Prod.ext
        · have hk := (intToFp_ker p hp (a1 + -b1)).mpr ⟨z1 + z21, hp1⟩
          rw [intToFp_add, hneg_fp] at hk
          exact ab_eq_of_sub_eq_zero Fp.toAbGrp hk
        · have hk := (intToFp_ker p hp (a2 + -b2)).mpr ⟨z1 + z22, hp2⟩
          rw [intToFp_add, hneg_fp] at hk
          exact ab_eq_of_sub_eq_zero Fp.toAbGrp hk)
  refine ⟨e, ?_, ?_, Prod.ext (intToFp_one p hp) (intToFp_one p hp),
    fun a b => Prod.ext (intToFp_add p hp a.val.1.1 b.val.1.1) (intToFp_add p hp a.val.1.2 b.val.1.2),
    fun a b => Prod.ext (intToFp_mul p hp a.val.1.1 b.val.1.1) (intToFp_mul p hp a.val.1.2 b.val.1.2)⟩
  · intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    let a1 : Int := a.val.1.1; let a2 : Int := a.val.1.2; let ac : Int := a.val.2
    let b1 : Int := b.val.1.1; let b2 : Int := b.val.1.2; let bc : Int := b.val.2
    have h1 : intToFp p hp a1 = intToFp p hp b1 := congrArg Prod.fst hxy
    have h2 : intToFp p hp a2 = intToFp p hp b2 := congrArg Prod.snd hxy
    have hk1 : intToFp p hp (a1 + -b1) = Fp.zero := by
      rw [intToFp_add, hneg_fp, h1, ab_add_right_neg]
    have hk2 : intToFp p hp (a2 + -b2) = Fp.zero := by
      rw [intToFp_add, hneg_fp, h2, ab_add_right_neg]
    rcases (intToFp_ker p hp _).mp hk1 with ⟨u, hu⟩
    rcases (intToFp_ker p hp _).mp hk2 with ⟨v, hv⟩
    refine ⟨((0 : Int), (u, v)), ?_⟩
    rw [cast_modP p EZ (by omega : ((0 : Int) - 1) + 1 = 0)]
    apply Prod.ext
    · let uv : (prodAb intRing.toAbGrp intRing.toAbGrp).carrier := (u, v)
      change (a1 + -b1, a2 + -b2) = (prodAb intRing.toAbGrp intRing.toAbGrp).add (intRing.mul (Int.ofNat p) (0 : Int), intRing.mul (Int.ofNat p) (0 : Int))
        (zsmul (prodAb intRing.toAbGrp intRing.toAbGrp) (signInt ((0 : Int) - 1 + 1)) (nsmul (prodAb intRing.toAbGrp intRing.toAbGrp) p uv))
      rw [show signInt ((0 : Int) - 1 + 1) = 1 from rfl, zsmul_one, nsmul_prodAb intRing.toAbGrp intRing.toAbGrp p uv]
      apply Prod.ext
      · change intRing.add a1 (intRing.neg b1) = intRing.add (intRing.mul (Int.ofNat p) (0 : Int)) (nsmul intRing.toAbGrp p u)
        rw [int_nsmul_eq p u]; change a1 + -b1 = (Int.ofNat p) * 0 + (Int.ofNat p) * u
        rw [Int.mul_zero, Int.zero_add]; exact hu
      · change intRing.add a2 (intRing.neg b2) = intRing.add (intRing.mul (Int.ofNat p) (0 : Int)) (nsmul intRing.toAbGrp p v)
        rw [int_nsmul_eq p v]; change a2 + -b2 = (Int.ofNat p) * 0 + (Int.ofNat p) * v
        rw [Int.mul_zero, Int.zero_add]; exact hv
    · dsimp only [M, modPKoszul, prodAb, EZ, koszulEndDGA, koszulD]
      change ac + -bc = (Int.ofNat p) * (v + -u)
      have ha : a2 + -a1 = ac := hcoc_eq a
      have hb : b2 + -b1 = bc := hcoc_eq b
      rw [Int.mul_add, Int.mul_neg, ← hu, ← hv, ← ha, ← hb]
      omega
  · intro ⟨r, s⟩
    rcases intToFp_surj p hp r with ⟨a, ha⟩
    rcases intToFp_surj p hp s with ⟨b, hb⟩
    have hcoc : M.d 0 ((a, b), b + -a) = (M.deg (0 + 1)).zero := by
      apply Prod.ext
      · change intRing.add (intRing.mul (Int.ofNat p) (b + -a)) (zsmul intRing.toAbGrp (signInt ((0 : Int) + 1)) (nsmul intRing.toAbGrp p (b + -a))) = intRing.zero
        rw [show signInt ((0 : Int) + 1) = -1 from rfl, zsmul_neg_one, int_nsmul_eq p (b + -a)]
        change (Int.ofNat p) * (b + -a) + -((Int.ofNat p) * (b + -a)) = 0
        omega
      · rfl
    exact ⟨Quot.mk (CohomRel M 0) ⟨((a, b), b + -a), hcoc⟩, Prod.ext ha hb⟩

private theorem dga_d_nsmul_one (B : ZDGA) (k : Nat) :
    B.d 0 (nsmul (B.deg 0) k B.one) = (B.deg (0 + 1)).zero := by
  rw [dga_d_nsmul, B.d_one]
  exact nsmul_zero_el (B.deg (0 + 1)) k

private theorem cohom0_nsmul_one {p : Nat} {hp : p ≥ 2}
    (B : ZDGA) (e0 : Cohom B 0 → (fpRing p hp).carrier)
    (hone : e0 (Quot.mk (CohomRel B 0) ⟨B.one, B.d_one⟩) = (fpRing p hp).one)
    (hadd : ∀ a b : Cocycle B 0,
      e0 (Quot.mk (CohomRel B 0) (cocycleAdd B 0 a b)) =
      (fpRing p hp).add (e0 (Quot.mk (CohomRel B 0) a)) (e0 (Quot.mk (CohomRel B 0) b)))
    (k : Nat) :
    e0 (Quot.mk (CohomRel B 0) ⟨nsmul (B.deg 0) k B.one, dga_d_nsmul_one B k⟩) =
    nsmul (fpRing p hp).toAbGrp k (fpRing p hp).one := by
  induction k with
  | zero =>
    have h0 := hadd (cocycleZero B 0) (cocycleZero B 0)
    have hadd0 : cocycleAdd B 0 (cocycleZero B 0) (cocycleZero B 0) = cocycleZero B 0 :=
      Subtype.ext ((B.deg 0).zero_add (B.deg 0).zero)
    rw [hadd0] at h0
    apply ab_add_left_cancel (fpRing p hp).toAbGrp (a := e0 (Quot.mk (CohomRel B 0) (cocycleZero B 0)))
    change (fpRing p hp).add (e0 (Quot.mk (CohomRel B 0) (cocycleZero B 0)))
        (e0 (Quot.mk (CohomRel B 0) (cocycleZero B 0))) =
      (fpRing p hp).add (e0 (Quot.mk (CohomRel B 0) (cocycleZero B 0))) (fpRing p hp).zero
    rw [ab_add_zero]
    exact h0.symm
  | succ m ih =>
    have hstep := hadd ⟨nsmul (B.deg 0) m B.one, dga_d_nsmul_one B m⟩ ⟨B.one, B.d_one⟩
    rw [ih, hone] at hstep
    exact hstep

private theorem cohom1_nsmul {p : Nat} {hp : p ≥ 2}
    (B : ZDGA) (e1 : Cohom B 1 → (fpRing p hp).carrier)
    (hadd : ∀ a b : Cocycle B 1,
      e1 (Quot.mk (CohomRel B 1) (cocycleAdd B 1 a b)) =
      (fpRing p hp).add (e1 (Quot.mk (CohomRel B 1) a)) (e1 (Quot.mk (CohomRel B 1) b)))
    (k : Nat) (b : Cocycle B 1) :
    e1 (Quot.mk (CohomRel B 1) ⟨nsmul (B.deg 1) k b.val, by
      rw [dga_d_nsmul, b.property, nsmul_zero_el]⟩) =
    nsmul (fpRing p hp).toAbGrp k (e1 (Quot.mk (CohomRel B 1) b)) := by
  induction k with
  | zero =>
    have h0 := hadd (cocycleZero B 1) (cocycleZero B 1)
    have hadd0 : cocycleAdd B 1 (cocycleZero B 1) (cocycleZero B 1) = cocycleZero B 1 :=
      Subtype.ext ((B.deg 1).zero_add (B.deg 1).zero)
    rw [hadd0] at h0
    apply ab_add_left_cancel (fpRing p hp).toAbGrp (a := e1 (Quot.mk (CohomRel B 1) (cocycleZero B 1)))
    change (fpRing p hp).add (e1 (Quot.mk (CohomRel B 1) (cocycleZero B 1)))
        (e1 (Quot.mk (CohomRel B 1) (cocycleZero B 1))) =
      (fpRing p hp).add (e1 (Quot.mk (CohomRel B 1) (cocycleZero B 1))) (fpRing p hp).zero
    rw [ab_add_zero]
    exact h0.symm
  | succ m ih =>
    have hstep := hadd ⟨nsmul (B.deg 1) m b.val, by rw [dga_d_nsmul, b.property, nsmul_zero_el]⟩ b
    rw [ih] at hstep
    exact hstep

/-- Case B: For any F_p-dga B with H^0(B) ≅ F_p and H^1(B) ≅ F_p,
H^0(modPKoszul p B) ≅ F_p[η]/(η^2). -/
private theorem modPKoszul_fpDGA_cohom0 (p : Nat) (hp : p ≥ 2) (B : ZDGA)
    (hchar : ∀ n x, nsmul (B.deg n) p x = (B.deg n).zero)
    (h0 : IsCohom0Ring B (fpRing p hp))
    (h1 : IsCohomAb B 1 (fpRing p hp).toAbGrp) :
    IsCohom0Ring (modPKoszul p B) (dualNumRing (fpRing p hp)) := by
  let M := modPKoszul p B
  let Fp := fpRing p hp
  rcases h0 with ⟨e0, hinj0, hsurj0, hone0, hadd0, hmul0⟩
  rcases h1 with ⟨e1, hinj1, hsurj1, hadd1⟩
  have hcoc1 : ∀ c : Cocycle M 0, B.d 0 c.val.1 = (B.deg (0 + 1)).zero := by
    intro c
    have h := congrArg Prod.fst c.property
    dsimp only [M, modPKoszul, prodAb] at h
    rw [hchar (0 + 1) c.val.2, zsmul_zero_el, ab_add_zero] at h
    exact h
  have hcoc2 : ∀ c : Cocycle M 0, B.d 1 ((by decide : (0 : Int) + 1 = 1) ▸ c.val.2) = (B.deg (1 + 1)).zero := by
    intro c
    have h := congrArg Prod.snd c.property
    dsimp only [M, modPKoszul, prodAb] at h
    rw [cast_d B (by decide : (0 : Int) + 1 = 1) c.val.2, h]
    exact cast_zero B (by decide : ((0 : Int) + 1) + 1 = 1 + 1)
  let mk0 : Cocycle M 0 → Cocycle B 0 := fun c => ⟨c.val.1, hcoc1 c⟩
  let mk1 : Cocycle M 0 → Cocycle B 1 :=
    fun c => ⟨(by decide : (0 : Int) + 1 = 1) ▸ c.val.2, hcoc2 c⟩
  have he1_zero : e1 (Quot.mk (CohomRel B 1) (cocycleZero B 1)) = Fp.zero := by
    have hz := cohom1_nsmul B e1 hadd1 0 (cocycleZero B 1)
    exact hz
  let e : Cohom M 0 → (dualNumRing Fp).carrier :=
    Quot.lift (fun c => (e0 (Quot.mk (CohomRel B 0) (mk0 c)), e1 (Quot.mk (CohomRel B 1) (mk1 c))))
      (fun a b ⟨⟨u, v⟩, huv⟩ => by
        rw [cast_modP p B (by omega : ((0 : Int) - 1) + 1 = 0)] at huv
        have hu := congrArg Prod.fst huv
        have hv := congrArg Prod.snd huv
        dsimp only [M, modPKoszul, prodAb] at hu hv
        rw [hchar ((0 - 1) + 1) v, zsmul_zero_el, ab_add_zero] at hu
        apply Prod.ext
        · exact congrArg e0 (Quot.sound ⟨u, hu⟩)
        · apply congrArg e1
          apply Quot.sound
          refine ⟨(by decide : ((0 : Int) - 1) + 1 = 1 - 1) ▸ v, ?_⟩
          change (B.deg 1).add ((by decide : (0 : Int) + 1 = 1) ▸ a.val.2)
            ((B.deg 1).neg ((by decide : (0 : Int) + 1 = 1) ▸ b.val.2)) = _
          rw [← cast_neg B (by decide : (0 : Int) + 1 = 1),
            ← cast_add B (by decide : (0 : Int) + 1 = 1), hv,
            cast_d B (by decide : ((0 : Int) - 1) + 1 = 1 - 1) v])
  -- Helper lemmas for the H^0(B)-bimodule action on H^1(B)
  have hactL : ∀ (a : Cocycle B 0) (b : Cocycle B 1) (hdb : B.d 1 ((Int.zero_add 1) ▸ B.mul 0 1 a.val b.val) = (B.deg (1 + 1)).zero),
      e1 (Quot.mk (CohomRel B 1) ⟨(Int.zero_add 1) ▸ B.mul 0 1 a.val b.val, hdb⟩) =
      Fp.mul (e0 (Quot.mk (CohomRel B 0) a)) (e1 (Quot.mk (CohomRel B 1) b)) := by
    intro a b hdb
    let k : Nat := (e0 (Quot.mk (CohomRel B 0) a)).val
    let kOne : Cocycle B 0 := ⟨nsmul (B.deg 0) k B.one, dga_d_nsmul_one B k⟩
    have hek : e0 (Quot.mk (CohomRel B 0) kOne) = e0 (Quot.mk (CohomRel B 0) a) := by
      rw [cohom0_nsmul_one B e0 hone0 hadd0 k]
      apply Fin.ext
      rw [fpRing_nsmul_eq p hp k Fp.one]
      change (k * (1 % p)) % p = k
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one,
        Nat.mod_eq_of_lt (e0 (Quot.mk (CohomRel B 0) a)).isLt]
    have ha_rel := (quot_cohom_eq_iff B 0 a kOne).mp (hinj0 _ _ hek.symm)
    rcases ha_rel with ⟨z, hz⟩
    have hrel1 : CohomRel B 1 ⟨(Int.zero_add 1) ▸ B.mul 0 1 a.val b.val, hdb⟩
        ⟨nsmul (B.deg 1) k b.val, by rw [dga_d_nsmul, b.property, nsmul_zero_el]⟩ := by
      refine ⟨(by decide : ((0 : Int) - 1) + 1 = 1 - 1) ▸ B.mul (0 - 1) 1 z b.val, ?_⟩
      change (B.deg 1).add ((Int.zero_add 1) ▸ B.mul 0 1 a.val b.val)
          ((B.deg 1).neg (nsmul (B.deg 1) k b.val)) = _
      have hkmul : (Int.zero_add 1) ▸ B.mul 0 1 (nsmul (B.deg 0) k B.one) b.val = nsmul (B.deg 1) k b.val := by
        rw [dga_mul_nsmul_left, cast_nsmul B (Int.zero_add 1), B.one_mul 1 b.val]
      rw [← hkmul, ← cast_neg B (Int.zero_add 1), ← cast_add B (Int.zero_add 1),
        ← dga_mul_neg_left, ← B.mul_add_right]
      have hz' : (B.deg 0).add a.val ((B.deg 0).neg (nsmul (B.deg 0) k B.one)) =
          (by omega : ((0 : Int) - 1) + 1 = 0) ▸ B.d (0 - 1) z := hz
      rw [hz', cast_mul_left B (by omega : ((0 : Int) - 1) + 1 = 0) 1]
      have hdm := B.d_mul (0 - 1) 1 z b.val
      rw [b.property, dga_mul_zero_right, cast_zero B (Int.add_assoc (0 - 1) 1 1).symm,
        zsmul_zero_el, ab_add_zero] at hdm
      rw [cast_d B (by decide : ((0 : Int) - 1) + 1 = 1 - 1), hdm,
        cast_trans B (congrArg (· + 1) (by omega : ((0 : Int) - 1) + 1 = 0)) (Int.zero_add 1),
        cast_trans B (by omega : ((0 : Int) - 1 + 1) + 1 = (0 - 1 + 1) + 1) (congrArg (· + 1) (by decide : ((0 : Int) - 1) + 1 = 1 - 1))]
    rw [congrArg e1 (Quot.sound hrel1), cohom1_nsmul B e1 hadd1 k b]
    apply Fin.ext
    rw [fpRing_nsmul_eq p hp k (e1 (Quot.mk (CohomRel B 1) b))]
    rfl
  have hactR : ∀ (b : Cocycle B 1) (a : Cocycle B 0) (hdb : B.d 1 ((Int.add_zero 1) ▸ B.mul 1 0 b.val a.val) = (B.deg (1 + 1)).zero),
      e1 (Quot.mk (CohomRel B 1) ⟨(Int.add_zero 1) ▸ B.mul 1 0 b.val a.val, hdb⟩) =
      Fp.mul (e1 (Quot.mk (CohomRel B 1) b)) (e0 (Quot.mk (CohomRel B 0) a)) := by
    intro b a hdb
    let k : Nat := (e0 (Quot.mk (CohomRel B 0) a)).val
    let kOne : Cocycle B 0 := ⟨nsmul (B.deg 0) k B.one, dga_d_nsmul_one B k⟩
    have hek : e0 (Quot.mk (CohomRel B 0) kOne) = e0 (Quot.mk (CohomRel B 0) a) := by
      rw [cohom0_nsmul_one B e0 hone0 hadd0 k]
      apply Fin.ext
      rw [fpRing_nsmul_eq p hp k Fp.one]
      change (k * (1 % p)) % p = k
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mul_one,
        Nat.mod_eq_of_lt (e0 (Quot.mk (CohomRel B 0) a)).isLt]
    have ha_rel := (quot_cohom_eq_iff B 0 a kOne).mp (hinj0 _ _ hek.symm)
    rcases ha_rel with ⟨z, hz⟩
    have hrel1 : CohomRel B 1 ⟨(Int.add_zero 1) ▸ B.mul 1 0 b.val a.val, hdb⟩
        ⟨nsmul (B.deg 1) k b.val, by rw [dga_d_nsmul, b.property, nsmul_zero_el]⟩ := by
      refine ⟨(B.deg (1 - 1)).neg ((by decide : (1 : Int) + (0 - 1) = 1 - 1) ▸ B.mul 1 (0 - 1) b.val z), ?_⟩
      change (B.deg 1).add ((Int.add_zero 1) ▸ B.mul 1 0 b.val a.val)
          ((B.deg 1).neg (nsmul (B.deg 1) k b.val)) = _
      have hkmul : (Int.add_zero 1) ▸ B.mul 1 0 b.val (nsmul (B.deg 0) k B.one) = nsmul (B.deg 1) k b.val := by
        rw [dga_mul_nsmul_right, cast_nsmul B (Int.add_zero 1), B.mul_one 1 b.val]
      rw [← hkmul, ← cast_neg B (Int.add_zero 1), ← cast_add B (Int.add_zero 1),
        ← dga_mul_neg_right, ← B.mul_add_left]
      have hz' : (B.deg 0).add a.val ((B.deg 0).neg (nsmul (B.deg 0) k B.one)) =
          (by omega : ((0 : Int) - 1) + 1 = 0) ▸ B.d (0 - 1) z := hz
      rw [hz', cast_mul_right B 1 (by omega : ((0 : Int) - 1) + 1 = 0)]
      have hdm := B.d_mul 1 (0 - 1) b.val z
      rw [b.property, dga_mul_zero_left,
        cast_zero B (by omega : ((1 : Int) + 1) + (0 - 1) = (1 + (0 - 1)) + 1),
        (B.deg ((1 + (0 - 1)) + 1)).zero_add, signInt_one, zsmul_neg_one] at hdm
      let t : (B.deg (1 + (0 - 1) + 1)).carrier :=
        (Int.add_assoc 1 (0 - 1) 1).symm ▸ B.mul 1 (0 - 1 + 1) b.val (B.d (0 - 1) z)
      have hdm' : B.d (1 + (0 - 1)) (B.mul 1 (0 - 1) b.val z) = (B.deg (1 + (0 - 1) + 1)).neg t := hdm
      rw [dga_d_neg, cast_neg B (by omega : ((1 : Int) - 1) + 1 = 1),
        cast_d B (by decide : (1 : Int) + (0 - 1) = 1 - 1), hdm']
      have hneg1 : ((by omega : ((1 : Int) - 1) + 1 = 1) ▸
          ((congrArg (· + 1) (by decide : (1 : Int) + (0 - 1) = 1 - 1)) ▸ (B.deg (1 + (0 - 1) + 1)).neg t : (B.deg ((1 - 1) + 1)).carrier) : (B.deg 1).carrier) =
          (B.deg 1).neg ((by omega : ((1 : Int) - 1) + 1 = 1) ▸
            ((congrArg (· + 1) (by decide : (1 : Int) + (0 - 1) = 1 - 1)) ▸ t : (B.deg ((1 - 1) + 1)).carrier)) :=
        (congrArg (fun w : (B.deg ((1 - 1) + 1)).carrier =>
            ((by omega : ((1 : Int) - 1) + 1 = 1) ▸ w : (B.deg 1).carrier))
          (cast_neg B (congrArg (· + 1) (by decide : (1 : Int) + (0 - 1) = 1 - 1)) t)).trans
          (cast_neg B (by omega : ((1 : Int) - 1) + 1 = 1) _)
      rw [hneg1, ab_neg_neg]
    rw [congrArg e1 (Quot.sound hrel1), cohom1_nsmul B e1 hadd1 k b]
    apply Fin.ext
    rw [fpRing_nsmul_eq p hp k (e1 (Quot.mk (CohomRel B 1) b))]
    change (k * (e1 (Quot.mk (CohomRel B 1) b)).val) % p =
      ((e1 (Quot.mk (CohomRel B 1) b)).val * k) % p
    rw [Nat.mul_comm]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity
    intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    have hrel0 := (quot_cohom_eq_iff B 0 (mk0 a) (mk0 b)).mp (hinj0 _ _ (congrArg Prod.fst hxy))
    have hrel1 := (quot_cohom_eq_iff B 1 (mk1 a) (mk1 b)).mp (hinj1 _ _ (congrArg Prod.snd hxy))
    rcases hrel0 with ⟨u, hu⟩
    rcases hrel1 with ⟨v, hv⟩
    apply Quot.sound
    refine ⟨(u, (by decide : (1 : Int) - 1 = (0 - 1) + 1) ▸ v), ?_⟩
    rw [cast_modP p B (by omega : ((0 : Int) - 1) + 1 = 0)]
    apply Prod.ext
    · dsimp only [M, modPKoszul, prodAb]
      rw [hchar ((0 - 1) + 1), zsmul_zero_el, ab_add_zero]
      exact hu
    · dsimp only [M, modPKoszul, prodAb]
      rw [cast_d B (by decide : (1 : Int) - 1 = (0 - 1) + 1) v]
      have hv' : (B.deg 1).add ((by decide : (0 : Int) + 1 = 1) ▸ a.val.2)
          ((B.deg 1).neg ((by decide : (0 : Int) + 1 = 1) ▸ b.val.2)) =
          (by omega : ((1 : Int) - 1) + 1 = 1) ▸ B.d (1 - 1) v := hv
      rw [← cast_neg B (by decide : (0 : Int) + 1 = 1),
        ← cast_add B (by decide : (0 : Int) + 1 = 1)] at hv'
      have hback := congrArg (fun w : (B.deg 1).carrier =>
        ((by decide : (1 : Int) = 0 + 1) ▸ w : (B.deg (0 + 1)).carrier)) hv'
      rw [cast_trans B (by decide : (0 : Int) + 1 = 1) (by decide : (1 : Int) = 0 + 1),
        cast_trans B (by omega : ((1 : Int) - 1) + 1 = 1) (by decide : (1 : Int) = 0 + 1)] at hback
      exact hback
  · -- Surjectivity
    intro ⟨r, s⟩
    rcases hsurj0 r with ⟨x0, hx0⟩
    rcases hsurj1 s with ⟨x1, hx1⟩
    induction x0 using Quot.ind with | _ a =>
    induction x1 using Quot.ind with | _ b =>
    have hcoc : M.d 0 (a.val, (by decide : (1 : Int) = 0 + 1) ▸ b.val) = (M.deg (0 + 1)).zero := by
      apply Prod.ext
      · dsimp only [M, modPKoszul, prodAb]
        rw [a.property, hchar (0 + 1), zsmul_zero_el, (B.deg (0 + 1)).zero_add]
      · dsimp only [M, modPKoszul, prodAb]
        rw [cast_d B (by decide : (1 : Int) = 0 + 1) b.val, b.property]
        exact cast_zero B (by decide : ((1 : Int) + 1) = (0 + 1) + 1)
    refine ⟨Quot.mk (CohomRel M 0) ⟨(a.val, (by decide : (1 : Int) = 0 + 1) ▸ b.val), hcoc⟩, ?_⟩
    apply Prod.ext
    · exact hx0
    · let c : Cocycle M 0 := ⟨(a.val, (by decide : (1 : Int) = 0 + 1) ▸ b.val), hcoc⟩
      change e1 (Quot.mk (CohomRel B 1) (mk1 c)) = s
      have hsub : mk1 c = b := by
        apply Subtype.ext
        exact cast_trans B (by decide : (1 : Int) = 0 + 1) (by decide : (0 : Int) + 1 = 1) b.val
      rw [hsub, hx1]
  · -- One
    apply Prod.ext
    · exact hone0
    · change e1 (Quot.mk (CohomRel B 1) (mk1 (cocycleOne M))) = Fp.zero
      have hsub : mk1 (cocycleOne M) = cocycleZero B 1 := by
        apply Subtype.ext; exact cast_zero B (by decide : (0 : Int) + 1 = 1)
      rw [hsub, he1_zero]
  · -- Add
    intro a b
    apply Prod.ext
    · exact hadd0 (mk0 a) (mk0 b)
    · have hsub : mk1 (cocycleAdd M 0 a b) = cocycleAdd B 1 (mk1 a) (mk1 b) := by
        apply Subtype.ext
        exact cast_add B (by decide : (0 : Int) + 1 = 1) a.val.2 b.val.2
      change e1 (Quot.mk (CohomRel B 1) (mk1 (cocycleAdd M 0 a b))) = _
      rw [hsub]
      exact hadd1 (mk1 a) (mk1 b)
  · -- Mul
    intro a b
    apply Prod.ext
    · exact hmul0 (mk0 a) (mk0 b)
    · have hdb1 : B.d 1 ((Int.zero_add 1) ▸ B.mul 0 1 (mk0 a).val (mk1 b).val) = (B.deg (1 + 1)).zero := by
        rw [cast_d B (Int.zero_add 1), B.d_mul 0 1 (mk0 a).val (mk1 b).val,
          (mk0 a).property, (mk1 b).property, dga_mul_zero_left, dga_mul_zero_right,
          cast_zero B (by omega : ((0 : Int) + 1) + 1 = (0 + 1) + 1),
          cast_zero B (Int.add_assoc 0 1 1).symm,
          zsmul_zero_el, (B.deg ((0 + 1) + 1)).zero_add]
        exact cast_zero B (by decide : ((0 : Int) + 1) + 1 = 1 + 1)
      have hdb2 : B.d 1 ((Int.add_zero 1) ▸ B.mul 1 0 (mk1 a).val (mk0 b).val) = (B.deg (1 + 1)).zero := by
        rw [cast_d B (Int.add_zero 1), B.d_mul 1 0 (mk1 a).val (mk0 b).val,
          (mk1 a).property, (mk0 b).property, dga_mul_zero_left, dga_mul_zero_right,
          cast_zero B (by omega : ((1 : Int) + 1) + 0 = (1 + 0) + 1),
          cast_zero B (Int.add_assoc 1 0 1).symm,
          zsmul_zero_el, (B.deg ((1 + 0) + 1)).zero_add]
        exact cast_zero B (by decide : ((1 : Int) + 0) + 1 = 1 + 1)
      let c1 : Cocycle B 1 := ⟨(Int.zero_add 1) ▸ B.mul 0 1 (mk0 a).val (mk1 b).val, hdb1⟩
      let c2 : Cocycle B 1 := ⟨(Int.add_zero 1) ▸ B.mul 1 0 (mk1 a).val (mk0 b).val, hdb2⟩
      have hsub : mk1 (cocycleMul0 M a b) = cocycleAdd B 1 c1 c2 := by
        apply Subtype.ext
        change (by decide : (0 : Int) + 1 = 1) ▸
            (((Int.add_zero 0) ▸ M.mul 0 0 a.val b.val : (M.deg 0).carrier).2) =
          (B.deg 1).add ((Int.zero_add 1) ▸ B.mul 0 1 a.val.1 ((by decide : (0 : Int) + 1 = 1) ▸ b.val.2))
            ((Int.add_zero 1) ▸ B.mul 1 0 ((by decide : (0 : Int) + 1 = 1) ▸ a.val.2) b.val.1)
        rw [cast_modP p B (Int.add_zero 0)]
        dsimp only [M, modPKoszul, prodAb]
        rw [signInt_zero, zsmul_one]; rfl
      change e1 (Quot.mk (CohomRel B 1) (mk1 (cocycleMul0 M a b))) = _
      rw [hsub]
      have hadd1' : e1 (Quot.mk (CohomRel B 1) (cocycleAdd B 1 c1 c2)) =
          Fp.add (e1 (Quot.mk (CohomRel B 1) c1)) (e1 (Quot.mk (CohomRel B 1) c2)) := hadd1 c1 c2
      rw [hadd1', hactL (mk0 a) (mk1 b) hdb1, hactR (mk1 a) (mk0 b) hdb2]
      rfl

private theorem ringPow_succ_comm (R : RingObj) (pi : R.carrier)
    (hcomm : ∀ a b, R.mul a b = R.mul b a) (n : Nat) :
    ringPow R pi (n + 1) = R.mul pi (ringPow R pi n) := by
  change R.mul (ringPow R pi n) pi = R.mul pi (ringPow R pi n)
  exact hcomm _ _

/-- Case C: For any RamifiedExtRing A of ramification index e ≥ 2,
H^0(modPKoszul p End_A(K_A(π))) ≅ F_p[η]/(η^2). -/
private theorem modPKoszul_ramified_cohom0 (p : Nat) (hp : p ≥ 2) (e : Nat) (he : e ≥ 2)
    (A : RamifiedExtRing p hp e) :
    IsCohom0Ring
      (modPKoszul p (koszulEndDGA A.A A.pi (A.mul_comm A.pi)))
      (dualNumRing (fpRing p hp)) := by
  let E := koszulEndDGA A.A A.pi (A.mul_comm A.pi)
  let M := modPKoszul p E
  let Fp := fpRing p hp
  have hres_neg : ∀ x, A.res (A.A.neg x) = Fp.neg (A.res x) := ab_hom_neg A.res A.res_add
  have hres_zero : A.res A.A.zero = Fp.zero := ab_hom_zero A.res A.res_add
  have hres_pi : A.res A.pi = Fp.zero := (A.ker_res A.pi).mpr ⟨A.A.one, (A.A.mul_one A.pi).symm⟩
  have hpow_e : ringPow A.A A.pi e = A.A.mul A.pi (ringPow A.A A.pi (e - 1)) := by
    have he1 : e = (e - 1) + 1 := by omega
    rw [congrArg (ringPow A.A A.pi) he1]
    exact ringPow_succ_comm A.A A.pi A.mul_comm (e - 1)
  have hpow_em1 : ringPow A.A A.pi (e - 1) = A.A.mul A.pi (ringPow A.A A.pi (e - 2)) := by
    have he2 : e - 1 = (e - 2) + 1 := by omega
    rw [congrArg (ringPow A.A A.pi) he2]
    exact ringPow_succ_comm A.A A.pi A.mul_comm (e - 2)
  have hres_pow_em1 : A.res (ringPow A.A A.pi (e - 1)) = Fp.zero := by
    rw [hpow_em1, A.res_mul, hres_pi, ring_zero_mul]
  have hp_eq : ∀ x : A.A.carrier,
      nsmul A.A.toAbGrp p x = A.A.mul A.pi (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) x)) := by
    intro x
    rw [ring_nsmul_eq_mul_one A.A p x, A.eisenstein, hpow_e,
      A.A.mul_assoc, A.A.mul_assoc, ← A.A.mul_assoc A.u A.pi, A.mul_comm A.u A.pi, A.A.mul_assoc]
  have hcoc_eq : ∀ c : Cocycle M 0,
      A.A.add c.val.1.2 (A.A.neg c.val.1.1) =
        A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) c.val.2) := by
    intro c
    have h1 := congrArg Prod.fst c.property
    let a : A.A.carrier := c.val.1.1
    let b : A.A.carrier := c.val.1.2
    let cv : A.A.carrier := c.val.2
    have h1' : A.A.add (A.A.mul A.pi (A.A.add b (A.A.neg a))) (A.A.neg (nsmul A.A.toAbGrp p cv)) = A.A.zero := by
      change A.A.add (A.A.mul A.pi (A.A.add b (A.A.neg a)))
        (zsmul A.A.toAbGrp (signInt ((0 : Int) + 1)) (nsmul A.A.toAbGrp p cv)) = A.A.zero at h1
      rw [show signInt ((0 : Int) + 1) = -1 from rfl, zsmul_neg_one] at h1
      exact h1
    rw [hp_eq cv, ← ring_mul_neg, ← A.A.left_distrib] at h1'
    exact ab_eq_of_sub_eq_zero A.A.toAbGrp (A.pi_nzd _ h1')
  have hcoc_b : ∀ c : Cocycle M 0,
      c.val.1.2 = A.A.add c.val.1.1 (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) c.val.2)) := by
    intro c
    have h := hcoc_eq c
    have h2 := congrArg (fun z => A.A.add z c.val.1.1) h
    rw [ab_sub_add_cancel, A.A.add_comm] at h2
    exact h2
  let ev : Cohom M 0 → (dualNumRing Fp).carrier :=
    Quot.lift (fun c => (A.res c.val.1.1, A.res c.val.2))
      (fun a b ⟨z, hz⟩ => by
        rw [cast_modP p E (by omega : ((0 : Int) - 1) + 1 = 0)] at hz
        have h1 := congrArg Prod.fst hz
        have h2 := congrArg Prod.snd hz
        let a1 : A.A.carrier := a.val.1.1; let a2 : A.A.carrier := a.val.1.2
        let b1 : A.A.carrier := b.val.1.1; let b2 : A.A.carrier := b.val.1.2
        let ac : A.A.carrier := a.val.2; let bc : A.A.carrier := b.val.2
        let z1 : A.A.carrier := z.1; let z21 : A.A.carrier := z.2.1; let z22 : A.A.carrier := z.2.2
        have h1p : (A.A.add a1 (A.A.neg b1), A.A.add a2 (A.A.neg b2)) =
            (A.A.add (A.A.mul A.pi z1) (nsmul A.A.toAbGrp p z21), A.A.add (A.A.mul A.pi z1) (nsmul A.A.toAbGrp p z22)) := by
          change (A.A.add a1 (A.A.neg b1), A.A.add a2 (A.A.neg b2)) =
            (prodAb A.A.toAbGrp A.A.toAbGrp).add (A.A.mul A.pi z1, A.A.mul A.pi z1)
              (zsmul (prodAb A.A.toAbGrp A.A.toAbGrp) (signInt ((0 : Int) - 1 + 1)) (nsmul (prodAb A.A.toAbGrp A.A.toAbGrp) p z.2)) at h1
          rw [show signInt ((0 : Int) - 1 + 1) = 1 from rfl, zsmul_one, nsmul_prodAb A.A.toAbGrp A.A.toAbGrp p z.2] at h1
          exact h1
        have h1' : A.A.add a1 (A.A.neg b1) = A.A.add (A.A.mul A.pi z1) (nsmul A.A.toAbGrp p z21) :=
          congrArg Prod.fst h1p
        have h2' : A.A.add ac (A.A.neg bc) = A.A.mul A.pi (A.A.add z22 (A.A.neg z21)) := h2
        apply Prod.ext
        · rw [hp_eq z21, ← A.A.left_distrib] at h1'
          have hk := (A.ker_res _).mpr ⟨_, h1'⟩
          rw [A.res_add, hres_neg] at hk
          exact ab_eq_of_sub_eq_zero Fp.toAbGrp hk
        · have hk := (A.ker_res _).mpr ⟨_, h2'⟩
          rw [A.res_add, hres_neg] at hk
          exact ab_eq_of_sub_eq_zero Fp.toAbGrp hk)
  refine ⟨ev, ?_, ?_, Prod.ext A.res_one hres_zero,
    fun a b => Prod.ext (A.res_add a.val.1.1 b.val.1.1) (A.res_add a.val.2 b.val.2), ?_⟩
  · -- Injectivity
    intro x y hxy
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    let a1 : A.A.carrier := a.val.1.1; let a2 : A.A.carrier := a.val.1.2; let ac : A.A.carrier := a.val.2
    let b1 : A.A.carrier := b.val.1.1; let b2 : A.A.carrier := b.val.1.2; let bc : A.A.carrier := b.val.2
    have hxy1 : A.res a1 = A.res b1 := congrArg Prod.fst hxy
    have hxy2 : A.res ac = A.res bc := congrArg Prod.snd hxy
    have hr1 : A.res (A.A.add a1 (A.A.neg b1)) = Fp.zero := by
      rw [A.res_add, hres_neg, hxy1, ab_add_right_neg]
    have hr2 : A.res (A.A.add ac (A.A.neg bc)) = Fp.zero := by
      rw [A.res_add, hres_neg, hxy2, ab_add_right_neg]
    rcases (A.ker_res _).mp hr1 with ⟨z, hz⟩
    rcases (A.ker_res _).mp hr2 with ⟨w, hw⟩
    refine ⟨(z, (A.A.zero, w)), ?_⟩
    rw [cast_modP p E (by omega : ((0 : Int) - 1) + 1 = 0)]
    apply Prod.ext
    · let zw : (prodAb A.A.toAbGrp A.A.toAbGrp).carrier := (A.A.zero, w)
      change (A.A.add a1 (A.A.neg b1), A.A.add a2 (A.A.neg b2)) =
        (prodAb A.A.toAbGrp A.A.toAbGrp).add (A.A.mul A.pi z, A.A.mul A.pi z)
          (zsmul (prodAb A.A.toAbGrp A.A.toAbGrp) (signInt ((0 : Int) - 1 + 1)) (nsmul (prodAb A.A.toAbGrp A.A.toAbGrp) p zw))
      rw [show signInt ((0 : Int) - 1 + 1) = 1 from rfl, zsmul_one, nsmul_prodAb A.A.toAbGrp A.A.toAbGrp p zw]
      apply Prod.ext
      · change A.A.add a1 (A.A.neg b1) = A.A.add (A.A.mul A.pi z) (nsmul A.A.toAbGrp p A.A.zero)
        rw [nsmul_zero_el, ab_add_zero]; exact hz
      · change A.A.add a2 (A.A.neg b2) = A.A.add (A.A.mul A.pi z) (nsmul A.A.toAbGrp p w)
        have ha2 : a2 = A.A.add a1 (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) ac)) := hcoc_b a
        have hb2 : b2 = A.A.add b1 (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) bc)) := hcoc_b b
        rw [ha2, hb2, ab_neg_add, hp_eq w]
        rw [A.A.add_assoc a1, ← A.A.add_assoc (A.A.mul A.u _),
          A.A.add_comm (A.A.mul A.u _) (A.A.neg b1), A.A.add_assoc (A.A.neg b1),
          ← A.A.add_assoc a1 (A.A.neg b1), hz]
        apply congrArg (A.A.add (A.A.mul A.pi z))
        rw [← ring_mul_neg, ← ring_mul_neg, ← A.A.left_distrib, ← A.A.left_distrib, hw]
        rw [← A.A.mul_assoc A.pi A.u, A.mul_comm A.pi A.u, A.A.mul_assoc A.u A.pi,
          ← A.A.mul_assoc A.pi (ringPow A.A A.pi (e - 1)), A.mul_comm A.pi (ringPow A.A A.pi (e - 1)),
          A.A.mul_assoc (ringPow A.A A.pi (e - 1)) A.pi]
    · dsimp only [M, modPKoszul, prodAb, E, koszulEndDGA, koszulD]
      change A.A.add ac (A.A.neg bc) = A.A.mul A.pi (A.A.add w (A.A.neg A.A.zero))
      rw [ab_neg_zero, ab_add_zero]; exact hw
  · -- Surjectivity
    intro ⟨r, s⟩
    rcases A.res_surj r with ⟨a, ha⟩
    rcases A.res_surj s with ⟨c, hc⟩
    let b : A.A.carrier := A.A.add a (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) c))
    have hcoc : M.d 0 ((a, b), c) = (M.deg (0 + 1)).zero := by
      apply Prod.ext
      · change A.A.add (A.A.mul A.pi (A.A.add b (A.A.neg a)))
          (zsmul A.A.toAbGrp (signInt ((0 : Int) + 1)) (nsmul A.A.toAbGrp p c)) = A.A.zero
        rw [show signInt ((0 : Int) + 1) = -1 from rfl, zsmul_neg_one]
        have hba : A.A.add b (A.A.neg a) = A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) c) := by
          show A.A.add (A.A.add a (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) c))) (A.A.neg a) = _
          rw [A.A.add_comm a, ab_add_sub_cancel]
        rw [hba, hp_eq c, ab_add_right_neg]
      · rfl
    exact ⟨Quot.mk (CohomRel M 0) ⟨((a, b), c), hcoc⟩, Prod.ext ha hc⟩
  · -- Mul
    intro a b
    apply Prod.ext
    · exact A.res_mul a.val.1.1 b.val.1.1
    · let a1 : A.A.carrier := a.val.1.1; let ac : A.A.carrier := a.val.2
      let b1 : A.A.carrier := b.val.1.1; let b2 : A.A.carrier := b.val.1.2; let bc : A.A.carrier := b.val.2
      change A.res (A.A.add (A.A.mul a1 bc) (zsmul A.A.toAbGrp (signInt 0) (A.A.mul ac b2))) =
        Fp.add (Fp.mul (A.res a1) (A.res bc)) (Fp.mul (A.res ac) (A.res b1))
      have hb2 : b2 = A.A.add b1 (A.A.mul A.u (A.A.mul (ringPow A.A A.pi (e - 1)) bc)) := hcoc_b b
      rw [signInt_zero, zsmul_one, hb2, A.res_add, A.res_mul, A.res_mul,
        A.res_add, A.res_mul, A.res_mul, hres_pow_em1, ring_zero_mul, ring_mul_zero,
        ab_add_zero]



/-! ## Section 6: Finite sums, `F_p[[t]]`, `Z[π]/(π^e - p)`, and `OMA.solution` -/

private def finSum (G : AbGrp) : (n : Nat) → (Fin n → G.carrier) → G.carrier
  | 0, _ => G.zero
  | n + 1, f => G.add (finSum G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem finSum_eq (G : AbGrp) : ∀ {n : Nat} {f g : Fin n → G.carrier},
    (∀ i, f i = g i) → finSum G n f = finSum G n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_eq G (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero (G : AbGrp) : ∀ (n : Nat),
    finSum G n (fun _ => G.zero) = G.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero G n, G.zero_add]

private theorem finSum_add (G : AbGrp) : ∀ (n : Nat) (f g : Fin n → G.carrier),
    finSum G n (fun i => G.add (f i) (g i)) = G.add (finSum G n f) (finSum G n g)
  | 0, _, _ => (G.zero_add G.zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    let A := finSum G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let B := finSum G n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let C := f ⟨n, Nat.lt_succ_self n⟩
    let D := g ⟨n, Nat.lt_succ_self n⟩
    change G.add (G.add A B) (G.add C D) = G.add (G.add A C) (G.add B D)
    rw [G.add_assoc A B (G.add C D), ← G.add_assoc B C D, G.add_comm B C,
      G.add_assoc C B D, ← G.add_assoc A C (G.add B D)]

private theorem finSum_swap (G : AbGrp) : ∀ (m n : Nat) (f : Fin m → Fin n → G.carrier),
    finSum G m (fun i => finSum G n (fun j => f i j)) =
    finSum G n (fun j => finSum G m (fun i => f i j))
  | 0, n, _ => (finSum_zero G n).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_swap G m n (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← finSum_add G n]

private theorem finSum_single (G : AbGrp) : ∀ {n : Nat} (k : Fin n) (f : Fin n → G.carrier),
    (∀ i : Fin n, i ≠ k → f i = G.zero) → finSum G n f = f k
  | 0, k, _, _ => absurd k.isLt (Nat.not_lt_zero k.val)
  | n + 1, k, f, h => by
    simp only [finSum]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have h0 : finSum G n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = G.zero := by
        rw [finSum_eq G (g := fun _ => G.zero) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => by
          have hv : i.val = n := congrArg Fin.val heq
          omega)), finSum_zero]
      rw [h0, G.zero_add]
    · have hklt : k.val < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = G.zero := h ⟨n, Nat.lt_succ_self n⟩ (fun heq => by
        have hv : n = k.val := congrArg Fin.val heq
        omega)
      rw [hlast, ab_add_zero]
      exact finSum_single G ⟨k.val, hklt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi =>
        h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun heq => hi (Fin.ext (show i.val = k.val from congrArg Fin.val heq))))

private theorem finSum_mul_left (R : RingObj) (c : R.carrier) : ∀ (n : Nat) (f : Fin n → R.carrier),
    R.mul c (finSum R.toAbGrp n f) = finSum R.toAbGrp n (fun i => R.mul c (f i))
  | 0, _ => ring_mul_zero R c
  | n + 1, f => by
    simp only [finSum]
    rw [R.left_distrib, finSum_mul_left R c n]

private theorem finSum_mul_right (R : RingObj) (c : R.carrier) : ∀ (n : Nat) (f : Fin n → R.carrier),
    R.mul (finSum R.toAbGrp n f) c = finSum R.toAbGrp n (fun i => R.mul (f i) c)
  | 0, _ => ring_zero_mul R c
  | n + 1, f => by
    simp only [finSum]
    rw [R.right_distrib, finSum_mul_right R c n]

private theorem finSum_hom (G H : AbGrp) (φ : G.carrier → H.carrier)
    (hadd : ∀ a b, φ (G.add a b) = H.add (φ a) (φ b)) :
    ∀ (n : Nat) (f : Fin n → G.carrier),
    φ (finSum G n f) = finSum H n (fun i => φ (f i))
  | 0, _ => ab_hom_zero φ hadd
  | n + 1, f => by
    simp only [finSum]
    rw [hadd, finSum_hom G H φ hadd n]

private theorem finSum_extend (G : AbGrp) (m : Nat) : ∀ (r : Nat), m ≤ r →
    ∀ (φ : Nat → G.carrier), (∀ x, m ≤ x → φ x = G.zero) →
    finSum G m (fun i => φ i.val) = finSum G r (fun i => φ i.val)
  | 0, hm, _, _ => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | r + 1, hm, φ, hφ => by
    by_cases hmr : m = r + 1
    · subst hmr; rfl
    · simp only [finSum]
      rw [hφ r (by omega), ab_add_zero]
      exact finSum_extend G m r (by omega) φ hφ

/-! ### Construction 1: Formal power series `F_p[[t]]` as an `EqualCharParamRing` -/

private theorem fp_mul_comm (p : Nat) (hp : p ≥ 2) (a b : (fpRing p hp).carrier) :
    (fpRing p hp).mul a b = (fpRing p hp).mul b a := by
  apply Fin.ext
  change (a.val * b.val) % p = (b.val * a.val) % p
  rw [Nat.mul_comm]

private def fpsMul (p : Nat) (hp : p ≥ 2) (f g : Nat → (fpRing p hp).carrier) :
    Nat → (fpRing p hp).carrier :=
  fun n =>
    finSum (fpRing p hp).toAbGrp (n + 1) (fun i =>
      finSum (fpRing p hp).toAbGrp (n + 1) (fun j =>
        if i.val + j.val = n then (fpRing p hp).mul (f i.val) (g j.val) else (fpRing p hp).zero))

private theorem fpsMul_comm (p : Nat) (hp : p ≥ 2) (f g : Nat → (fpRing p hp).carrier) :
    fpsMul p hp f g = fpsMul p hp g f := by
  funext n
  dsimp only [fpsMul]
  rw [finSum_swap]
  apply finSum_eq; intro j
  apply finSum_eq; intro i
  rw [Nat.add_comm i.val j.val]
  by_cases h : j.val + i.val = n
  · rw [if_pos h, if_pos h, fp_mul_comm]
  · rw [if_neg h, if_neg h]

private theorem fpsMul_assoc (p : Nat) (hp : p ≥ 2) (f g h : Nat → (fpRing p hp).carrier) :
    fpsMul p hp (fpsMul p hp f g) h = fpsMul p hp f (fpsMul p hp g h) := by
  let Fp := fpRing p hp
  funext n
  dsimp only [fpsMul]
  have hLHS :
      finSum Fp.toAbGrp (n + 1) (fun k =>
        finSum Fp.toAbGrp (n + 1) (fun l =>
          if k.val + l.val = n then
            Fp.mul (finSum Fp.toAbGrp (k.val + 1) (fun i =>
              finSum Fp.toAbGrp (k.val + 1) (fun j =>
                if i.val + j.val = k.val then Fp.mul (f i.val) (g j.val) else Fp.zero))) (h l.val)
          else Fp.zero)) =
      finSum Fp.toAbGrp (n + 1) (fun i =>
        finSum Fp.toAbGrp (n + 1) (fun j =>
          finSum Fp.toAbGrp (n + 1) (fun l =>
            if i.val + j.val + l.val = n then Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val) else Fp.zero))) := by
    have hstep1 : ∀ (k l : Fin (n + 1)),
        (if k.val + l.val = n then
          Fp.mul (finSum Fp.toAbGrp (k.val + 1) (fun i =>
            finSum Fp.toAbGrp (k.val + 1) (fun j =>
              if i.val + j.val = k.val then Fp.mul (f i.val) (g j.val) else Fp.zero))) (h l.val)
        else Fp.zero) =
        finSum Fp.toAbGrp (n + 1) (fun i =>
          finSum Fp.toAbGrp (n + 1) (fun j =>
            if k.val + l.val = n ∧ i.val + j.val = k.val then
              Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val)
            else Fp.zero)) := by
      intro k l
      by_cases hkl : k.val + l.val = n
      · rw [if_pos hkl, finSum_mul_right]
        rw [finSum_extend Fp.toAbGrp (k.val + 1) (n + 1) (by omega)
          (fun iv => Fp.mul (finSum Fp.toAbGrp (k.val + 1) (fun j =>
            if iv + j.val = k.val then Fp.mul (f iv) (g j.val) else Fp.zero)) (h l.val))
          (fun iv hiv => by
            rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun j => if_neg (by omega)),
              finSum_zero, ring_zero_mul])]
        apply finSum_eq; intro i
        rw [finSum_mul_right]
        rw [finSum_extend Fp.toAbGrp (k.val + 1) (n + 1) (by omega)
          (fun jv => Fp.mul (if i.val + jv = k.val then Fp.mul (f i.val) (g jv) else Fp.zero) (h l.val))
          (fun jv hjv => by rw [if_neg (by omega), ring_zero_mul])]
        apply finSum_eq; intro j
        by_cases hij : i.val + j.val = k.val
        · rw [if_pos hij, if_pos ⟨hkl, hij⟩]
        · rw [if_neg hij, ring_zero_mul, if_neg (fun hc => hij hc.2)]
      · rw [if_neg hkl]
        symm
        rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun i => by
          rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun j => if_neg (fun hc => hkl hc.1)),
            finSum_zero]), finSum_zero]
    rw [finSum_eq Fp.toAbGrp (fun k => finSum_eq Fp.toAbGrp (fun l => hstep1 k l))]
    rw [finSum_eq Fp.toAbGrp (fun k => finSum_swap Fp.toAbGrp (n + 1) (n + 1) _)]
    rw [finSum_swap Fp.toAbGrp (n + 1) (n + 1)]
    apply finSum_eq; intro i
    rw [finSum_eq Fp.toAbGrp (fun k => finSum_swap Fp.toAbGrp (n + 1) (n + 1) _)]
    rw [finSum_swap Fp.toAbGrp (n + 1) (n + 1)]
    apply finSum_eq; intro j
    rw [finSum_swap Fp.toAbGrp (n + 1) (n + 1)]
    apply finSum_eq; intro l
    by_cases hsum : i.val + j.val + l.val = n
    · rw [if_pos hsum]
      have hklt : i.val + j.val < n + 1 := by omega
      have hsing := finSum_single Fp.toAbGrp ⟨i.val + j.val, hklt⟩
        (fun k => if k.val + l.val = n ∧ i.val + j.val = k.val then Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val) else Fp.zero)
        (fun k hk => if_neg (fun hc => hk (Fin.ext hc.2.symm)))
      rw [hsing, if_pos ⟨hsum, rfl⟩]
    · rw [if_neg hsum]
      rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun k => if_neg (fun hc => hsum (by omega))),
        finSum_zero]
  have hRHS :
      finSum Fp.toAbGrp (n + 1) (fun i =>
        finSum Fp.toAbGrp (n + 1) (fun k =>
          if i.val + k.val = n then
            Fp.mul (f i.val) (finSum Fp.toAbGrp (k.val + 1) (fun j =>
              finSum Fp.toAbGrp (k.val + 1) (fun l =>
                if j.val + l.val = k.val then Fp.mul (g j.val) (h l.val) else Fp.zero)))
          else Fp.zero)) =
      finSum Fp.toAbGrp (n + 1) (fun i =>
        finSum Fp.toAbGrp (n + 1) (fun j =>
          finSum Fp.toAbGrp (n + 1) (fun l =>
            if i.val + j.val + l.val = n then Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val) else Fp.zero))) := by
    apply finSum_eq; intro i
    have hstep1 : ∀ (k : Fin (n + 1)),
        (if i.val + k.val = n then
          Fp.mul (f i.val) (finSum Fp.toAbGrp (k.val + 1) (fun j =>
            finSum Fp.toAbGrp (k.val + 1) (fun l =>
              if j.val + l.val = k.val then Fp.mul (g j.val) (h l.val) else Fp.zero)))
        else Fp.zero) =
        finSum Fp.toAbGrp (n + 1) (fun j =>
          finSum Fp.toAbGrp (n + 1) (fun l =>
            if i.val + k.val = n ∧ j.val + l.val = k.val then
              Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val)
            else Fp.zero)) := by
      intro k
      by_cases hik : i.val + k.val = n
      · rw [if_pos hik, finSum_mul_left]
        rw [finSum_extend Fp.toAbGrp (k.val + 1) (n + 1) (by omega)
          (fun jv => Fp.mul (f i.val) (finSum Fp.toAbGrp (k.val + 1) (fun l =>
            if jv + l.val = k.val then Fp.mul (g jv) (h l.val) else Fp.zero)))
          (fun jv hjv => by
            rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun l => if_neg (by omega)),
              finSum_zero, ring_mul_zero])]
        apply finSum_eq; intro j
        rw [finSum_mul_left]
        rw [finSum_extend Fp.toAbGrp (k.val + 1) (n + 1) (by omega)
          (fun lv => Fp.mul (f i.val) (if j.val + lv = k.val then Fp.mul (g j.val) (h lv) else Fp.zero))
          (fun lv hlv => by rw [if_neg (by omega), ring_mul_zero])]
        apply finSum_eq; intro l
        by_cases hjl : j.val + l.val = k.val
        · rw [if_pos hjl, if_pos ⟨hik, hjl⟩, Fp.mul_assoc]
        · rw [if_neg hjl, ring_mul_zero, if_neg (fun hc => hjl hc.2)]
      · rw [if_neg hik]
        symm
        rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun j => by
          rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun l => if_neg (fun hc => hik hc.1)),
            finSum_zero]), finSum_zero]
    rw [finSum_eq Fp.toAbGrp hstep1, finSum_swap Fp.toAbGrp (n + 1) (n + 1)]
    apply finSum_eq; intro j
    rw [finSum_swap Fp.toAbGrp (n + 1) (n + 1)]
    apply finSum_eq; intro l
    by_cases hsum : i.val + j.val + l.val = n
    · rw [if_pos hsum]
      have hklt : j.val + l.val < n + 1 := by omega
      have hsing := finSum_single Fp.toAbGrp ⟨j.val + l.val, hklt⟩
        (fun k => if i.val + k.val = n ∧ j.val + l.val = k.val then Fp.mul (Fp.mul (f i.val) (g j.val)) (h l.val) else Fp.zero)
        (fun k hk => if_neg (fun hc => hk (Fin.ext hc.2.symm)))
      rw [hsing]
      have hcond : i.val + (j.val + l.val) = n ∧ j.val + l.val = j.val + l.val := ⟨by omega, rfl⟩
      rw [if_pos hcond]
    · rw [if_neg hsum]
      rw [finSum_eq Fp.toAbGrp (g := fun _ => Fp.zero) (fun k => if_neg (fun hc => hsum (by omega))),
        finSum_zero]
  exact hLHS.trans hRHS.symm

private theorem fps_one_mul (p : Nat) (hp : p ≥ 2) (f : Nat → (fpRing p hp).carrier) :
    fpsMul p hp (fun n => if n = 0 then (fpRing p hp).one else (fpRing p hp).zero) f = f := by
  funext n
  dsimp only [fpsMul]
  have hsing := finSum_single (fpRing p hp).toAbGrp ⟨0, Nat.zero_lt_succ n⟩
    (fun i => finSum (fpRing p hp).toAbGrp (n + 1) (fun j =>
      if i.val + j.val = n then (fpRing p hp).mul (if i.val = 0 then (fpRing p hp).one else (fpRing p hp).zero) (f j.val)
      else (fpRing p hp).zero))
    (fun i hi => by
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [finSum_eq (fpRing p hp).toAbGrp (g := fun _ => (fpRing p hp).zero) (fun j => by
        rw [if_neg hne, ring_zero_mul]; split <;> rfl), finSum_zero])
  rw [hsing]
  have hsing2 := finSum_single (fpRing p hp).toAbGrp ⟨n, Nat.lt_succ_self n⟩
    (fun j => if 0 + j.val = n then (fpRing p hp).mul (if (0 : Nat) = 0 then (fpRing p hp).one else (fpRing p hp).zero) (f j.val)
      else (fpRing p hp).zero)
    (fun j hj => by
      have hne : 0 + j.val ≠ n := fun h => hj (Fin.ext (show j.val = n by omega))
      rw [if_neg hne])
  rw [hsing2, if_pos (Nat.zero_add n), if_pos rfl, (fpRing p hp).one_mul]

private def fpsRing (p : Nat) (hp : p ≥ 2) : RingObj where
  carrier := Nat → (fpRing p hp).carrier
  zero := fun _ => (fpRing p hp).zero
  add f g := fun n => (fpRing p hp).add (f n) (g n)
  neg f := fun n => (fpRing p hp).neg (f n)
  add_assoc f g h := funext fun n => (fpRing p hp).add_assoc (f n) (g n) (h n)
  add_comm f g := funext fun n => (fpRing p hp).add_comm (f n) (g n)
  zero_add f := funext fun n => (fpRing p hp).zero_add (f n)
  add_left_neg f := funext fun n => (fpRing p hp).add_left_neg (f n)
  one := fun n => if n = 0 then (fpRing p hp).one else (fpRing p hp).zero
  mul := fpsMul p hp
  mul_assoc := fpsMul_assoc p hp
  one_mul := fps_one_mul p hp
  mul_one f := by rw [fpsMul_comm]; exact fps_one_mul p hp f
  left_distrib f g h := by
    funext n
    dsimp only [fpsMul]
    rw [← finSum_add]
    apply finSum_eq; intro i
    rw [← finSum_add]
    apply finSum_eq; intro j
    by_cases hij : i.val + j.val = n
    · rw [if_pos hij, if_pos hij, if_pos hij, (fpRing p hp).left_distrib]
    · rw [if_neg hij, if_neg hij, if_neg hij, (fpRing p hp).zero_add]
  right_distrib f g h := by
    funext n
    dsimp only [fpsMul]
    rw [← finSum_add]
    apply finSum_eq; intro i
    rw [← finSum_add]
    apply finSum_eq; intro j
    by_cases hij : i.val + j.val = n
    · rw [if_pos hij, if_pos hij, if_pos hij, (fpRing p hp).right_distrib]
    · rw [if_neg hij, if_neg hij, if_neg hij, (fpRing p hp).zero_add]

private theorem fps_nsmul_apply (p : Nat) (hp : p ≥ 2) (k : Nat) (f : (fpsRing p hp).carrier) (n : Nat) :
    (nsmul (fpsRing p hp).toAbGrp k f) n = nsmul (fpRing p hp).toAbGrp k (f n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (fpRing p hp).add ((nsmul (fpsRing p hp).toAbGrp m f) n) (f n) = _
    rw [ih]; rfl

private theorem fps_mul_t (p : Nat) (hp : p ≥ 2) (f : (fpsRing p hp).carrier) :
    let t : (fpsRing p hp).carrier := fun n => if n = 1 then (fpRing p hp).one else (fpRing p hp).zero
    (fpsRing p hp).mul t f = fun n => if n = 0 then (fpRing p hp).zero else f (n - 1) := by
  intro t
  funext n
  dsimp only [fpsRing, fpsMul, t]
  cases n with
  | zero =>
    rw [if_pos rfl]
    rw [finSum_eq (fpRing p hp).toAbGrp (g := fun _ => (fpRing p hp).zero) (fun i => by
      have hi0 : i.val = 0 := by omega
      rw [finSum_eq (fpRing p hp).toAbGrp (g := fun _ => (fpRing p hp).zero) (fun j => by
        rw [hi0, if_neg (by decide : (0 : Nat) ≠ 1), ring_zero_mul]; split <;> rfl), finSum_zero]), finSum_zero]
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m)]
    have hsing := finSum_single (fpRing p hp).toAbGrp (n := m + 2) ⟨1, by omega⟩
      (fun i => finSum (fpRing p hp).toAbGrp (m + 2) (fun j =>
        if i.val + j.val = m + 1 then (fpRing p hp).mul (if i.val = 1 then (fpRing p hp).one else (fpRing p hp).zero) (f j.val)
        else (fpRing p hp).zero))
      (fun i hi => by
        have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
        rw [finSum_eq (fpRing p hp).toAbGrp (g := fun _ => (fpRing p hp).zero) (fun j => by
          rw [if_neg hne, ring_zero_mul]; split <;> rfl), finSum_zero])
    rw [hsing]
    have hsing2 := finSum_single (fpRing p hp).toAbGrp (n := m + 2) ⟨m, by omega⟩
      (fun j => if 1 + j.val = m + 1 then (fpRing p hp).mul (if (1 : Nat) = 1 then (fpRing p hp).one else (fpRing p hp).zero) (f j.val)
        else (fpRing p hp).zero)
      (fun j hj => by
        have hne : 1 + j.val ≠ m + 1 := fun h => hj (Fin.ext (show j.val = m by omega))
        rw [if_neg hne])
    rw [hsing2, if_pos (by omega : 1 + m = m + 1), if_pos rfl, (fpRing p hp).one_mul]
    rfl

private def fpsEqualCharParamRing (p : Nat) (hp : p ≥ 2) : EqualCharParamRing p hp where
  R := fpsRing p hp
  mul_comm := fpsMul_comm p hp
  char_p f := by
    funext n
    rw [fps_nsmul_apply p hp p f n, fpRing_char_p p hp (f n)]
    rfl
  t := fun n => if n = 1 then (fpRing p hp).one else (fpRing p hp).zero
  t_nzd f hf := by
    rw [fps_mul_t p hp f] at hf
    funext n
    have hn := congrFun hf (n + 1)
    rw [if_neg (Nat.succ_ne_zero n)] at hn
    exact hn
  res f := f 0
  res_one := rfl
  res_add _ _ := rfl
  res_mul f g := by
    dsimp only [fpsRing, fpsMul]
    have h1 := finSum_single (fpRing p hp).toAbGrp (n := 1) ⟨0, Nat.zero_lt_one⟩
      (fun i => finSum (fpRing p hp).toAbGrp 1 (fun j =>
        if i.val + j.val = 0 then (fpRing p hp).mul (f i.val) (g j.val) else (fpRing p hp).zero))
      (fun i hi => absurd (Fin.ext (show i.val = 0 by omega)) hi)
    rw [h1]
    have h2 := finSum_single (fpRing p hp).toAbGrp (n := 1) ⟨0, Nat.zero_lt_one⟩
      (fun j => if 0 + j.val = 0 then (fpRing p hp).mul (f 0) (g j.val) else (fpRing p hp).zero)
      (fun j hj => absurd (Fin.ext (show j.val = 0 by omega)) hj)
    exact h2
  res_surj c := ⟨fun n => if n = 0 then c else (fpRing p hp).zero, rfl⟩
  ker_res f := by
    constructor
    · intro hf0
      refine ⟨fun n => f (n + 1), ?_⟩
      rw [fps_mul_t p hp (fun n => f (n + 1))]
      funext n
      cases n with
      | zero => exact hf0
      | succ m => rfl
    · intro ⟨b, hb⟩
      rw [fps_mul_t p hp b] at hb
      exact congrFun hb 0

/-! ### Construction 2: Eisenstein ring `Z[π]/(π^e - p)` as a `RamifiedExtRing` -/

private def eisMul (p e : Nat) (f g : Fin e → Int) : Fin e → Int :=
  fun k =>
    finSum intRing.toAbGrp e (fun i =>
      finSum intRing.toAbGrp e (fun j =>
        if i.val + j.val = k.val then intRing.mul (f i) (g j)
        else if i.val + j.val = k.val + e then intRing.mul (Int.ofNat p) (intRing.mul (f i) (g j))
        else intRing.zero))

private theorem eisMul_comm (p e : Nat) (f g : Fin e → Int) :
    eisMul p e f g = eisMul p e g f := by
  funext k
  dsimp only [eisMul]
  rw [finSum_swap]
  apply finSum_eq; intro j
  apply finSum_eq; intro i
  rw [Nat.add_comm i.val j.val]
  by_cases h1 : j.val + i.val = k.val
  · rw [if_pos h1, if_pos h1]; exact Int.mul_comm (f i) (g j)
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : j.val + i.val = k.val + e
    · rw [if_pos h2, if_pos h2]; exact congrArg (intRing.mul (Int.ofNat p)) (Int.mul_comm (f i) (g j))
    · rw [if_neg h2, if_neg h2]

private theorem eisMul_assoc (p e : Nat) (f g h : Fin e → Int) :
    eisMul p e (eisMul p e f g) h = eisMul p e f (eisMul p e g h) := by
  funext m
  dsimp only [eisMul]
  let P : intRing.carrier := Int.ofNat p
  let Z : intRing.carrier := intRing.zero
  have hLHS :
      finSum intRing.toAbGrp e (fun k =>
        finSum intRing.toAbGrp e (fun l =>
          if k.val + l.val = m.val then intRing.mul (eisMul p e f g k) (h l)
          else if k.val + l.val = m.val + e then intRing.mul P (intRing.mul (eisMul p e f g k) (h l))
          else Z)) =
      finSum intRing.toAbGrp e (fun i =>
        finSum intRing.toAbGrp e (fun j =>
          finSum intRing.toAbGrp e (fun l =>
            if i.val + j.val + l.val = m.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
            else if i.val + j.val + l.val = m.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
            else if i.val + j.val + l.val = m.val + 2 * e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l))
            else Z))) := by
    have hstep : ∀ (k l : Fin e),
        (if k.val + l.val = m.val then intRing.mul (eisMul p e f g k) (h l)
         else if k.val + l.val = m.val + e then intRing.mul P (intRing.mul (eisMul p e f g k) (h l))
         else Z) =
        finSum intRing.toAbGrp e (fun i =>
          finSum intRing.toAbGrp e (fun j =>
            if k.val + l.val = m.val then
              (if i.val + j.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
               else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else Z)
            else if k.val + l.val = m.val + e then
              (if i.val + j.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else if i.val + j.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else Z)
            else Z)) := by
      intro k l
      by_cases h1 : k.val + l.val = m.val
      · rw [if_pos h1]
        dsimp only [eisMul]
        rw [finSum_mul_right intRing (h l)]
        apply finSum_eq; intro i
        rw [finSum_mul_right intRing (h l)]
        apply finSum_eq; intro j
        rw [if_pos h1]
        by_cases hij1 : i.val + j.val = k.val
        · rw [if_pos hij1, if_pos hij1]
        · rw [if_neg hij1, if_neg hij1]
          by_cases hij2 : i.val + j.val = k.val + e
          · rw [if_pos hij2, if_pos hij2]; exact Int.mul_assoc P (intRing.mul (f i) (g j)) (h l)
          · rw [if_neg hij2, if_neg hij2]; exact ring_zero_mul intRing (h l)
      · rw [if_neg h1]
        by_cases h2 : k.val + l.val = m.val + e
        · rw [if_pos h2]
          dsimp only [eisMul]
          rw [finSum_mul_right intRing (h l), finSum_mul_left intRing P]
          apply finSum_eq; intro i
          rw [finSum_mul_right intRing (h l), finSum_mul_left intRing P]
          apply finSum_eq; intro j
          rw [if_neg h1, if_pos h2]
          by_cases hij1 : i.val + j.val = k.val
          · rw [if_pos hij1, if_pos hij1]
          · rw [if_neg hij1, if_neg hij1]
            by_cases hij2 : i.val + j.val = k.val + e
            · rw [if_pos hij2, if_pos hij2]
              change Int.ofNat p * ((Int.ofNat p * (f i * g j)) * h l) = (Int.ofNat p * Int.ofNat p) * ((f i * g j) * h l)
              rw [Int.mul_assoc (Int.ofNat p) (f i * g j) (h l), ← Int.mul_assoc (Int.ofNat p) (Int.ofNat p)]
            · rw [if_neg hij2, if_neg hij2]
              rw [ring_zero_mul intRing (h l), ring_mul_zero intRing P]
        · rw [if_neg h2]
          symm
          rw [finSum_eq intRing.toAbGrp (g := fun _ => Z) (fun i => by
            rw [finSum_eq intRing.toAbGrp (g := fun _ => Z) (fun j => by
              rw [if_neg h1, if_neg h2]), finSum_zero]), finSum_zero]
    rw [finSum_eq intRing.toAbGrp (fun k => finSum_eq intRing.toAbGrp (fun l => hstep k l))]
    rw [finSum_eq intRing.toAbGrp (fun k => finSum_swap intRing.toAbGrp e e _)]
    rw [finSum_swap intRing.toAbGrp e e]
    apply finSum_eq; intro i
    rw [finSum_eq intRing.toAbGrp (fun k => finSum_swap intRing.toAbGrp e e _)]
    rw [finSum_swap intRing.toAbGrp e e]
    apply finSum_eq; intro j
    rw [finSum_swap intRing.toAbGrp e e]
    apply finSum_eq; intro l
    by_cases hij : i.val + j.val < e
    · have hsing := finSum_single intRing.toAbGrp (n := e) ⟨i.val + j.val, hij⟩
        (fun k =>
          if k.val + l.val = m.val then
            (if i.val + j.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
             else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else if k.val + l.val = m.val + e then
            (if i.val + j.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
             else if i.val + j.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else Z)
        (fun k hk => by
          have hne1 : i.val + j.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
          have hne2 : i.val + j.val ≠ k.val + e := by omega
          simp only [if_neg hne1, if_neg hne2]
          split
          · rfl
          · split <;> rfl)
      rw [hsing]
      by_cases hm1 : i.val + j.val + l.val = m.val
      · rw [if_pos hm1, if_pos rfl, if_pos hm1]
      · rw [if_neg hm1, if_neg hm1]
        by_cases hm2 : i.val + j.val + l.val = m.val + e
        · rw [if_pos hm2, if_pos rfl, if_pos hm2]
        · rw [if_neg hm2, if_neg hm2, if_neg (by omega : i.val + j.val + l.val ≠ m.val + 2 * e)]
    · have hij2 : i.val + j.val - e < e := by omega
      have hsing := finSum_single intRing.toAbGrp (n := e) ⟨i.val + j.val - e, hij2⟩
        (fun k =>
          if k.val + l.val = m.val then
            (if i.val + j.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
             else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else if k.val + l.val = m.val + e then
            (if i.val + j.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
             else if i.val + j.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else Z)
        (fun k hk => by
          have hne1 : i.val + j.val ≠ k.val := by omega
          have hne2 : i.val + j.val ≠ k.val + e := fun heq => hk (Fin.ext (show k.val = i.val + j.val - e by omega))
          simp only [if_neg hne1, if_neg hne2]
          split
          · rfl
          · split <;> rfl)
      rw [hsing]
      have hne0 : i.val + j.val ≠ i.val + j.val - e := by omega
      have heq1 : i.val + j.val = (i.val + j.val - e) + e := by omega
      rw [if_neg (by omega : i.val + j.val + l.val ≠ m.val)]
      by_cases hm2 : i.val + j.val + l.val = m.val + e
      · rw [if_pos (by omega : (i.val + j.val - e) + l.val = m.val), if_neg hne0, if_pos heq1, if_pos hm2]
      · rw [if_neg (by omega : (i.val + j.val - e) + l.val ≠ m.val), if_neg hm2]
        by_cases hm3 : i.val + j.val + l.val = m.val + 2 * e
        · rw [if_pos (by omega : (i.val + j.val - e) + l.val = m.val + e), if_neg hne0, if_pos heq1, if_pos hm3]
        · rw [if_neg (by omega : (i.val + j.val - e) + l.val ≠ m.val + e), if_neg hm3]
  have hRHS :
      finSum intRing.toAbGrp e (fun i =>
        finSum intRing.toAbGrp e (fun k =>
          if i.val + k.val = m.val then intRing.mul (f i) (eisMul p e g h k)
          else if i.val + k.val = m.val + e then intRing.mul P (intRing.mul (f i) (eisMul p e g h k))
          else Z)) =
      finSum intRing.toAbGrp e (fun i =>
        finSum intRing.toAbGrp e (fun j =>
          finSum intRing.toAbGrp e (fun l =>
            if i.val + j.val + l.val = m.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
            else if i.val + j.val + l.val = m.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
            else if i.val + j.val + l.val = m.val + 2 * e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l))
            else Z))) := by
    apply finSum_eq; intro i
    have hstep : ∀ (k : Fin e),
        (if i.val + k.val = m.val then intRing.mul (f i) (eisMul p e g h k)
         else if i.val + k.val = m.val + e then intRing.mul P (intRing.mul (f i) (eisMul p e g h k))
         else Z) =
        finSum intRing.toAbGrp e (fun j =>
          finSum intRing.toAbGrp e (fun l =>
            if i.val + k.val = m.val then
              (if j.val + l.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
               else if j.val + l.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else Z)
            else if i.val + k.val = m.val + e then
              (if j.val + l.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else if j.val + l.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l))
               else Z)
            else Z)) := by
      intro k
      by_cases h1 : i.val + k.val = m.val
      · rw [if_pos h1]
        dsimp only [eisMul]
        rw [finSum_mul_left intRing (f i)]
        apply finSum_eq; intro j
        rw [finSum_mul_left intRing (f i)]
        apply finSum_eq; intro l
        rw [if_pos h1]
        by_cases hjl1 : j.val + l.val = k.val
        · rw [if_pos hjl1, if_pos hjl1]; exact (Int.mul_assoc (f i) (g j) (h l)).symm
        · rw [if_neg hjl1, if_neg hjl1]
          by_cases hjl2 : j.val + l.val = k.val + e
          · rw [if_pos hjl2, if_pos hjl2]
            change f i * (Int.ofNat p * (g j * h l)) = Int.ofNat p * ((f i * g j) * h l)
            rw [← Int.mul_assoc (f i) (Int.ofNat p), Int.mul_comm (f i) (Int.ofNat p), Int.mul_assoc (Int.ofNat p), Int.mul_assoc (f i)]
          · rw [if_neg hjl2, if_neg hjl2]; exact ring_mul_zero intRing (f i)
      · rw [if_neg h1]
        by_cases h2 : i.val + k.val = m.val + e
        · rw [if_pos h2]
          dsimp only [eisMul]
          rw [finSum_mul_left intRing (f i), finSum_mul_left intRing P]
          apply finSum_eq; intro j
          rw [finSum_mul_left intRing (f i), finSum_mul_left intRing P]
          apply finSum_eq; intro l
          rw [if_neg h1, if_pos h2]
          by_cases hjl1 : j.val + l.val = k.val
          · rw [if_pos hjl1, if_pos hjl1]
            change Int.ofNat p * (f i * (g j * h l)) = Int.ofNat p * ((f i * g j) * h l)
            rw [Int.mul_assoc (f i)]
          · rw [if_neg hjl1, if_neg hjl1]
            by_cases hjl2 : j.val + l.val = k.val + e
            · rw [if_pos hjl2, if_pos hjl2]
              change Int.ofNat p * (f i * (Int.ofNat p * (g j * h l))) = (Int.ofNat p * Int.ofNat p) * ((f i * g j) * h l)
              rw [← Int.mul_assoc (f i) (Int.ofNat p), Int.mul_comm (f i) (Int.ofNat p), Int.mul_assoc (Int.ofNat p) (f i),
                ← Int.mul_assoc (Int.ofNat p) (Int.ofNat p), Int.mul_assoc (f i)]
            · rw [if_neg hjl2, if_neg hjl2]
              rw [ring_mul_zero intRing (f i), ring_mul_zero intRing P]
        · rw [if_neg h2]
          symm
          rw [finSum_eq intRing.toAbGrp (g := fun _ => Z) (fun j => by
            rw [finSum_eq intRing.toAbGrp (g := fun _ => Z) (fun l => by
              rw [if_neg h1, if_neg h2]), finSum_zero]), finSum_zero]
    rw [finSum_eq intRing.toAbGrp hstep, finSum_swap intRing.toAbGrp e e]
    apply finSum_eq; intro j
    rw [finSum_swap intRing.toAbGrp e e]
    apply finSum_eq; intro l
    by_cases hjl : j.val + l.val < e
    · have hsing := finSum_single intRing.toAbGrp (n := e) ⟨j.val + l.val, hjl⟩
        (fun k =>
          if i.val + k.val = m.val then
            (if j.val + l.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
             else if j.val + l.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else if i.val + k.val = m.val + e then
            (if j.val + l.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
             else if j.val + l.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else Z)
        (fun k hk => by
          have hne1 : j.val + l.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
          have hne2 : j.val + l.val ≠ k.val + e := by omega
          simp only [if_neg hne1, if_neg hne2]
          split
          · rfl
          · split <;> rfl)
      rw [hsing]
      by_cases hm1 : i.val + j.val + l.val = m.val
      · rw [if_pos (by omega : i.val + (j.val + l.val) = m.val), if_pos rfl, if_pos hm1]
      · rw [if_neg (by omega : i.val + (j.val + l.val) ≠ m.val), if_neg hm1]
        by_cases hm2 : i.val + j.val + l.val = m.val + e
        · rw [if_pos (by omega : i.val + (j.val + l.val) = m.val + e), if_pos rfl, if_pos hm2]
        · rw [if_neg (by omega : i.val + (j.val + l.val) ≠ m.val + e), if_neg hm2,
            if_neg (by omega : i.val + j.val + l.val ≠ m.val + 2 * e)]
    · have hjl2 : j.val + l.val - e < e := by omega
      have hsing := finSum_single intRing.toAbGrp (n := e) ⟨j.val + l.val - e, hjl2⟩
        (fun k =>
          if i.val + k.val = m.val then
            (if j.val + l.val = k.val then intRing.mul (intRing.mul (f i) (g j)) (h l)
             else if j.val + l.val = k.val + e then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else if i.val + k.val = m.val + e then
            (if j.val + l.val = k.val then intRing.mul P (intRing.mul (intRing.mul (f i) (g j)) (h l))
             else if j.val + l.val = k.val + e then intRing.mul (intRing.mul P P) (intRing.mul (intRing.mul (f i) (g j)) (h l)) else Z)
          else Z)
        (fun k hk => by
          have hne1 : j.val + l.val ≠ k.val := by omega
          have hne2 : j.val + l.val ≠ k.val + e := fun heq => hk (Fin.ext (show k.val = j.val + l.val - e by omega))
          simp only [if_neg hne1, if_neg hne2]
          split
          · rfl
          · split <;> rfl)
      rw [hsing]
      have hne0 : j.val + l.val ≠ j.val + l.val - e := by omega
      have heq1 : j.val + l.val = (j.val + l.val - e) + e := by omega
      rw [if_neg (by omega : i.val + j.val + l.val ≠ m.val)]
      by_cases hm2 : i.val + j.val + l.val = m.val + e
      · rw [if_pos (by omega : i.val + (j.val + l.val - e) = m.val), if_neg hne0, if_pos heq1, if_pos hm2]
      · rw [if_neg (by omega : i.val + (j.val + l.val - e) ≠ m.val), if_neg hm2]
        by_cases hm3 : i.val + j.val + l.val = m.val + 2 * e
        · rw [if_pos (by omega : i.val + (j.val + l.val - e) = m.val + e), if_neg hne0, if_pos heq1, if_pos hm3]
        · rw [if_neg (by omega : i.val + (j.val + l.val - e) ≠ m.val + e), if_neg hm3]
  exact hLHS.trans hRHS.symm

private theorem eis_one_mul (p e : Nat) (he : e ≥ 2) (f : Fin e → Int) :
    eisMul p e (fun k => if k.val = 0 then 1 else 0) f = f := by
  funext k
  let f' : Fin e → intRing.carrier := f
  let P : intRing.carrier := Int.ofNat p
  change finSum intRing.toAbGrp e (fun i => finSum intRing.toAbGrp e (fun j =>
    if i.val + j.val = k.val then intRing.mul (if i.val = 0 then intRing.one else intRing.zero) (f' j)
    else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (if i.val = 0 then intRing.one else intRing.zero) (f' j))
    else intRing.zero)) = f' k
  have hsing := finSum_single intRing.toAbGrp (n := e) ⟨0, by omega⟩
    (fun i => finSum intRing.toAbGrp e (fun j =>
      if i.val + j.val = k.val then intRing.mul (if i.val = 0 then intRing.one else intRing.zero) (f' j)
      else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (if i.val = 0 then intRing.one else intRing.zero) (f' j))
      else intRing.zero))
    (fun i hi => by
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [finSum_eq intRing.toAbGrp (g := fun _ => intRing.zero) (fun j => by
        rw [if_neg hne, ring_zero_mul intRing (f' j), ring_mul_zero intRing P]
        split <;> (try split) <;> rfl), finSum_zero])
  rw [hsing]
  dsimp only
  have hsing2 := finSum_single intRing.toAbGrp (n := e) k
    (fun j =>
      if 0 + j.val = k.val then intRing.mul (if (0 : Nat) = 0 then intRing.one else intRing.zero) (f' j)
      else if 0 + j.val = k.val + e then intRing.mul P (intRing.mul (if (0 : Nat) = 0 then intRing.one else intRing.zero) (f' j))
      else intRing.zero)
    (fun j hj => by
      have hne1 : 0 + j.val ≠ k.val := fun h => hj (Fin.ext (show j.val = k.val by omega))
      have hne2 : 0 + j.val ≠ k.val + e := by omega
      rw [if_neg hne1, if_neg hne2])
  rw [hsing2, if_pos (Nat.zero_add k.val), if_pos rfl]
  exact intRing.one_mul (f' k)

private def eisRing (p e : Nat) (he : e ≥ 2) : RingObj where
  carrier := Fin e → Int
  zero := fun _ => 0
  add f g := fun k => f k + g k
  neg f := fun k => - f k
  add_assoc f g h := funext fun k => Int.add_assoc (f k) (g k) (h k)
  add_comm f g := funext fun k => Int.add_comm (f k) (g k)
  zero_add f := funext fun k => Int.zero_add (f k)
  add_left_neg f := funext fun k => Int.add_left_neg (f k)
  one := fun k => if k.val = 0 then 1 else 0
  mul := eisMul p e
  mul_assoc := eisMul_assoc p e
  one_mul := eis_one_mul p e he
  mul_one f := by rw [eisMul_comm]; exact eis_one_mul p e he f
  left_distrib f g h := by
    funext k
    dsimp only [eisMul]
    change finSum intRing.toAbGrp e _ = intRing.add (finSum intRing.toAbGrp e _) (finSum intRing.toAbGrp e _)
    rw [← finSum_add]
    apply finSum_eq; intro i
    rw [← finSum_add]
    apply finSum_eq; intro j
    by_cases h1 : i.val + j.val = k.val
    · rw [if_pos h1, if_pos h1, if_pos h1]; exact Int.mul_add (f i) (g j) (h j)
    · rw [if_neg h1, if_neg h1, if_neg h1]
      by_cases h2 : i.val + j.val = k.val + e
      · rw [if_pos h2, if_pos h2, if_pos h2]
        change Int.ofNat p * (f i * (g j + h j)) = Int.ofNat p * (f i * g j) + Int.ofNat p * (f i * h j)
        rw [Int.mul_add (f i), Int.mul_add (Int.ofNat p)]
      · rw [if_neg h2, if_neg h2, if_neg h2]; rfl
  right_distrib f g h := by
    funext k
    dsimp only [eisMul]
    change finSum intRing.toAbGrp e _ = intRing.add (finSum intRing.toAbGrp e _) (finSum intRing.toAbGrp e _)
    rw [← finSum_add]
    apply finSum_eq; intro i
    rw [← finSum_add]
    apply finSum_eq; intro j
    by_cases h1 : i.val + j.val = k.val
    · rw [if_pos h1, if_pos h1, if_pos h1]; exact Int.add_mul (f i) (g i) (h j)
    · rw [if_neg h1, if_neg h1, if_neg h1]
      by_cases h2 : i.val + j.val = k.val + e
      · rw [if_pos h2, if_pos h2, if_pos h2]
        change Int.ofNat p * ((f i + g i) * h j) = Int.ofNat p * (f i * h j) + Int.ofNat p * (g i * h j)
        rw [Int.add_mul (f i), Int.mul_add (Int.ofNat p)]
      · rw [if_neg h2, if_neg h2, if_neg h2]; rfl

private def eisPi (p e : Nat) (he : e ≥ 2) : (eisRing p e he).carrier :=
  fun i => if i.val = 1 then 1 else 0

private theorem eis_nsmul_apply (p e : Nat) (he : e ≥ 2) (k : Nat) (f : (eisRing p e he).carrier) (i : Fin e) :
    (nsmul (eisRing p e he).toAbGrp k f) i = (Int.ofNat k) * f i := by
  induction k with
  | zero =>
    change (0 : Int) = 0 * f i
    omega
  | succ m ih =>
    change (nsmul (eisRing p e he).toAbGrp m f) i + f i = Int.ofNat (m + 1) * f i
    rw [ih]
    have : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [this, Int.add_mul, Int.one_mul]

private theorem eis_mul_pi (p e : Nat) (he : e ≥ 2) (f : (eisRing p e he).carrier) :
    (eisRing p e he).mul (eisPi p e he) f = fun k =>
      if _ : k.val = 0 then (Int.ofNat p) * f ⟨e - 1, by omega⟩
      else f ⟨k.val - 1, by omega⟩ := by
  funext k
  let f' : Fin e → intRing.carrier := f
  let P : intRing.carrier := Int.ofNat p
  change finSum intRing.toAbGrp e (fun i => finSum intRing.toAbGrp e (fun j =>
    if i.val + j.val = k.val then intRing.mul (if i.val = 1 then intRing.one else intRing.zero) (f' j)
    else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (if i.val = 1 then intRing.one else intRing.zero) (f' j))
    else intRing.zero)) =
    if _ : k.val = 0 then intRing.mul P (f' ⟨e - 1, by omega⟩) else f' ⟨k.val - 1, by omega⟩
  have hsing := finSum_single intRing.toAbGrp (n := e) ⟨1, by omega⟩
    (fun i => finSum intRing.toAbGrp e (fun j =>
      if i.val + j.val = k.val then intRing.mul (if i.val = 1 then intRing.one else intRing.zero) (f' j)
      else if i.val + j.val = k.val + e then intRing.mul P (intRing.mul (if i.val = 1 then intRing.one else intRing.zero) (f' j))
      else intRing.zero))
    (fun i hi => by
      have hne : i.val ≠ 1 := fun h => hi (Fin.ext h)
      rw [finSum_eq intRing.toAbGrp (g := fun _ => intRing.zero) (fun j => by
        rw [if_neg hne, ring_zero_mul intRing (f' j), ring_mul_zero intRing P]
        split <;> (try split) <;> rfl), finSum_zero])
  rw [hsing]
  dsimp only
  by_cases hk : k.val = 0
  · rw [dif_pos hk]
    have hsing2 := finSum_single intRing.toAbGrp (n := e) ⟨e - 1, by omega⟩
      (fun j =>
        if 1 + j.val = k.val then intRing.mul (if (1 : Nat) = 1 then intRing.one else intRing.zero) (f' j)
        else if 1 + j.val = k.val + e then intRing.mul P (intRing.mul (if (1 : Nat) = 1 then intRing.one else intRing.zero) (f' j))
        else intRing.zero)
      (fun j hj => by
        have hne1 : 1 + j.val ≠ k.val := by omega
        have hne2 : 1 + j.val ≠ k.val + e := fun h => hj (Fin.ext (show j.val = e - 1 by omega))
        rw [if_neg hne1, if_neg hne2])
    rw [hsing2, if_neg (by omega : 1 + (e - 1) ≠ k.val), if_pos (by omega : 1 + (e - 1) = k.val + e),
      if_pos rfl, intRing.one_mul]
  · rw [dif_neg hk]
    have hsing2 := finSum_single intRing.toAbGrp (n := e) ⟨k.val - 1, by omega⟩
      (fun j =>
        if 1 + j.val = k.val then intRing.mul (if (1 : Nat) = 1 then intRing.one else intRing.zero) (f' j)
        else if 1 + j.val = k.val + e then intRing.mul P (intRing.mul (if (1 : Nat) = 1 then intRing.one else intRing.zero) (f' j))
        else intRing.zero)
      (fun j hj => by
        have hne1 : 1 + j.val ≠ k.val := fun h => hj (Fin.ext (show j.val = k.val - 1 by omega))
        have hne2 : 1 + j.val ≠ k.val + e := by omega
        rw [if_neg hne1, if_neg hne2])
    rw [hsing2, if_pos (by omega : 1 + (k.val - 1) = k.val), if_pos rfl, intRing.one_mul]

private def eisBasis (p e : Nat) (he : e ≥ 2) (m : Nat) : (eisRing p e he).carrier :=
  fun k => if k.val = m then 1 else 0

private theorem eis_pi_pow_lt (p e : Nat) (he : e ≥ 2) :
    ∀ (m : Nat), m < e →
      ringPow (eisRing p e he) (eisPi p e he) m = eisBasis p e he m
  | 0, _ => rfl
  | m + 1, hm => by
    have ih := eis_pi_pow_lt p e he m (by omega)
    rw [ringPow_succ_comm (eisRing p e he) (eisPi p e he) (eisMul_comm p e) m, ih, eis_mul_pi p e he]
    funext k
    dsimp only [eisBasis]
    by_cases hk : k.val = 0
    · rw [dif_pos hk, if_neg (by omega : k.val ≠ m + 1), if_neg (by omega : e - 1 ≠ m), Int.mul_zero]
    · rw [dif_neg hk]
      by_cases hkm : k.val = m + 1
      · rw [if_pos hkm, if_pos (by omega : k.val - 1 = m)]
      · rw [if_neg hkm, if_neg (by omega : k.val - 1 ≠ m)]

private def eisensteinRamifiedExtRing (p : Nat) (hp : p ≥ 2) (e : Nat) (he : e ≥ 2) :
    RamifiedExtRing p hp e where
  A := eisRing p e he
  mul_comm := eisMul_comm p e
  pi := eisPi p e he
  pi_nzd f hf := by
    rw [eis_mul_pi p e he f] at hf
    funext k
    by_cases hkl : k.val + 1 < e
    · have h1 := congrFun hf ⟨k.val + 1, hkl⟩
      rw [dif_neg (by omega : k.val + 1 ≠ 0)] at h1
      have hkeq : (⟨k.val + 1 - 1, by omega⟩ : Fin e) = k := Fin.ext (show k.val + 1 - 1 = k.val by omega)
      rw [hkeq] at h1
      exact h1
    · have h0 := congrFun hf ⟨0, by omega⟩
      rw [dif_pos rfl] at h0
      have hkeq : (⟨e - 1, by omega⟩ : Fin e) = k := Fin.ext (show e - 1 = k.val by omega)
      rw [hkeq] at h0
      exact int_p_nzd p hp (f k) h0
  res f := intToFp p hp (f ⟨0, by omega⟩)
  res_one := intToFp_one p hp
  res_add f g := intToFp_add p hp (f ⟨0, by omega⟩) (g ⟨0, by omega⟩)
  res_mul f g := by
    let f' : Fin e → intRing.carrier := f
    let g' : Fin e → intRing.carrier := g
    let P : intRing.carrier := Int.ofNat p
    let r : intRing.carrier → (fpRing p hp).carrier := intToFp p hp
    have hr_add : ∀ a b : intRing.carrier, r (intRing.add a b) = (fpRing p hp).add (r a) (r b) :=
      intToFp_add p hp
    change r (finSum intRing.toAbGrp e (fun i =>
      finSum intRing.toAbGrp e (fun j =>
        if i.val + j.val = 0 then intRing.mul (f' i) (g' j)
        else if i.val + j.val = 0 + e then intRing.mul P (intRing.mul (f' i) (g' j))
        else intRing.zero))) =
      (fpRing p hp).mul (r (f' ⟨0, by omega⟩)) (r (g' ⟨0, by omega⟩))
    rw [finSum_hom intRing.toAbGrp (fpRing p hp).toAbGrp r hr_add]
    have hsing := finSum_single (fpRing p hp).toAbGrp (n := e) ⟨0, by omega⟩
      (fun i => r (finSum intRing.toAbGrp e (fun j =>
        if i.val + j.val = 0 then intRing.mul (f' i) (g' j)
        else if i.val + j.val = 0 + e then intRing.mul P (intRing.mul (f' i) (g' j))
        else intRing.zero)))
      (fun i hi => by
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [finSum_hom intRing.toAbGrp (fpRing p hp).toAbGrp r hr_add]
        rw [finSum_eq (fpRing p hp).toAbGrp (g := fun _ => (fpRing p hp).zero) (fun j => by
          rw [if_neg (by omega : i.val + j.val ≠ 0)]
          by_cases h2 : i.val + j.val = 0 + e
          · rw [if_pos h2]
            exact (intToFp_ker p hp _).mpr ⟨intRing.mul (f' i) (g' j), rfl⟩
          · rw [if_neg h2]
            exact ab_hom_zero (G := intRing.toAbGrp) (H := (fpRing p hp).toAbGrp) r hr_add),
          finSum_zero])
    rw [hsing, finSum_hom intRing.toAbGrp (fpRing p hp).toAbGrp r hr_add]
    dsimp only
    have hsing2 := finSum_single (fpRing p hp).toAbGrp (n := e) ⟨0, by omega⟩
      (fun j => r (if 0 + j.val = 0 then intRing.mul (f' ⟨0, by omega⟩) (g' j)
        else if 0 + j.val = 0 + e then intRing.mul P (intRing.mul (f' ⟨0, by omega⟩) (g' j))
        else intRing.zero))
      (fun j hj => by
        have hne1 : 0 + j.val ≠ 0 := fun h => hj (Fin.ext (show j.val = 0 by omega))
        have hne2 : 0 + j.val ≠ 0 + e := by omega
        rw [if_neg hne1, if_neg hne2]
        exact ab_hom_zero (G := intRing.toAbGrp) (H := (fpRing p hp).toAbGrp) r hr_add)
    rw [hsing2]
    dsimp only
    rw [if_pos rfl]
    exact intToFp_mul p hp (f' ⟨0, by omega⟩) (g' ⟨0, by omega⟩)
  res_surj c := by
    rcases intToFp_surj p hp c with ⟨a, ha⟩
    exact ⟨fun k => if k.val = 0 then a else 0, ha⟩
  ker_res f := by
    constructor
    · intro h
      rcases (intToFp_ker p hp (f ⟨0, by omega⟩)).mp h with ⟨b0, hb0⟩
      let g : (eisRing p e he).carrier := fun k =>
        if hk : k.val + 1 < e then f ⟨k.val + 1, hk⟩ else b0
      refine ⟨g, ?_⟩
      rw [eis_mul_pi p e he g]
      funext k
      by_cases hk : k.val = 0
      · rw [dif_pos hk]
        have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk
        rw [hkeq, hb0]
        dsimp only [g]
        rw [dif_neg (by omega : ¬ (e - 1) + 1 < e)]
      · rw [dif_neg hk]
        dsimp only [g]
        rw [dif_pos (by omega : (k.val - 1) + 1 < e)]
        have hkeq : (⟨(k.val - 1) + 1, by omega⟩ : Fin e) = k := Fin.ext (show (k.val - 1) + 1 = k.val by omega)
        rw [hkeq]
    · intro ⟨b, hb⟩
      rw [eis_mul_pi p e he b] at hb
      have h0 := congrFun hb ⟨0, by omega⟩
      rw [dif_pos rfl] at h0
      exact (intToFp_ker p hp (f ⟨0, by omega⟩)).mpr ⟨b ⟨e - 1, by omega⟩, h0⟩
  u := (eisRing p e he).one
  u_inv := (eisRing p e he).one
  u_mul_inv := (eisRing p e he).one_mul _
  eisenstein := by
    rw [(eisRing p e he).one_mul]
    have he1 : e = (e - 1) + 1 := by omega
    rw [congrArg (ringPow (eisRing p e he) (eisPi p e he)) he1,
      ringPow_succ_comm (eisRing p e he) (eisPi p e he) (eisMul_comm p e) (e - 1),
      eis_pi_pow_lt p e he (e - 1) (by omega), eis_mul_pi p e he]
    funext k
    dsimp only [eisBasis]
    rw [eis_nsmul_apply p e he p (eisRing p e he).one k]
    by_cases hk : k.val = 0
    · rw [dif_pos hk, if_pos rfl]
      change Int.ofNat p * (if k.val = 0 then (1 : Int) else (0 : Int)) = Int.ofNat p * 1
      rw [if_pos hk]
    · rw [dif_neg hk, if_neg (by omega : k.val - 1 ≠ e - 1)]
      change Int.ofNat p * (if k.val = 0 then (1 : Int) else (0 : Int)) = 0
      rw [if_neg hk, Int.mul_zero]

/-! ### Main Theorem Assembly -/

private theorem not_quasiIso_of_modP_sep (p : Nat) (hp : IsPrimeNat p) (A B : ZDGA)
    (hA : IsCohom0Ring (modPKoszul p A) (prodRing (fpRing p hp.1) (fpRing p hp.1)))
    (hB : IsCohom0Ring (modPKoszul p B) (dualNumRing (fpRing p hp.1))) :
    ¬ DGAQuasiIsoEquiv A B := by
  intro hAB
  exact not_ringIso_prod_dual p hp
    (modPKoszul_invariant_full p A B (modPKoszul p A) (modPKoszul p B)
      (prodRing (fpRing p hp.1) (fpRing p hp.1)) (dualNumRing (fpRing p hp.1))
      hAB (modPKoszul_isModPKoszul p A) (modPKoszul_isModPKoszul p B) hA hB)

end OMA.P_mo_387484

open OMA.S_mo_387484 in
/-- Proof of `OMA.S_mo_387484.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_387484.main := by
  intro p hp
  have hp2 : p ≥ 2 := hp.1
  let Fp := fpRing p hp2
  let E_Z := OMA.P_mo_387484.koszulEndDGA intRing (Int.ofNat p) (OMA.P_mo_387484.int_mul_comm (Int.ofNat p))
  have hEZ_modP : IsCohom0Ring (OMA.P_mo_387484.modPKoszul p E_Z) (prodRing Fp Fp) :=
    OMA.P_mo_387484.modPKoszul_EZ_cohom0 p hp2
  refine ⟨E_Z,
    OMA.P_mo_387484.koszulEndDGA_isKoszul intRing (Int.ofNat p) (OMA.P_mo_387484.int_mul_comm (Int.ofNat p)),
    OMA.P_mo_387484.koszulEndDGA_cohom0 intRing (Int.ofNat p) (OMA.P_mo_387484.int_mul_comm (Int.ofNat p))
      (OMA.P_mo_387484.int_p_nzd p hp2) (OMA.P_mo_387484.intToFp p hp2)
      (OMA.P_mo_387484.intToFp_one p hp2) (OMA.P_mo_387484.intToFp_add p hp2)
      (OMA.P_mo_387484.intToFp_mul p hp2) (OMA.P_mo_387484.intToFp_surj p hp2)
      (OMA.P_mo_387484.intToFp_ker p hp2),
    OMA.P_mo_387484.koszulEndDGA_cohom1 intRing (Int.ofNat p) (OMA.P_mo_387484.int_mul_comm (Int.ofNat p))
      (OMA.P_mo_387484.intToFp p hp2) (OMA.P_mo_387484.intToFp_add p hp2)
      (OMA.P_mo_387484.intToFp_surj p hp2) (OMA.P_mo_387484.intToFp_ker p hp2),
    fun n hn0 hn1 =>
      OMA.P_mo_387484.koszulEndDGA_cohom_other intRing (Int.ofNat p) (OMA.P_mo_387484.int_mul_comm (Int.ofNat p))
        (OMA.P_mo_387484.int_p_nzd p hp2) n hn0 hn1,
    OMA.P_mo_387484.koszulEndDGA_int_centralizer p hp2,
    fun A => ⟨OMA.P_mo_387484.modPKoszul p A, OMA.P_mo_387484.modPKoszul_isModPKoszul p A⟩,
    fun A B MA MB RA RB hAB hMA hMB hRA hRB =>
      OMA.P_mo_387484.modPKoszul_invariant_full p A B MA MB RA RB hAB hMA hMB hRA hRB,
    ?_, ?_, ?_, ?_⟩
  · -- (3a) Mod-p invariant of E_Z is F_p × F_p for any model MZ
    intro MZ hMZ
    have hiso : RingIso (OMA.P_mo_387484.cohom0Ring MZ) (prodRing Fp Fp) :=
      OMA.P_mo_387484.modPKoszul_invariant_full p E_Z E_Z MZ (OMA.P_mo_387484.modPKoszul p E_Z)
        (OMA.P_mo_387484.cohom0Ring MZ) (prodRing Fp Fp)
        (DGAQuasiIsoEquiv.refl E_Z) hMZ (OMA.P_mo_387484.modPKoszul_isModPKoszul p E_Z)
        ((OMA.P_mo_387484.isCohom0Ring_iff_ringIso MZ (OMA.P_mo_387484.cohom0Ring MZ)).mpr
          (OMA.P_mo_387484.ringIso_refl _))
        hEZ_modP
    exact (OMA.P_mo_387484.isCohom0Ring_iff_ringIso MZ (prodRing Fp Fp)).mpr hiso
  · -- (3b) Separation from all F_p-dgas B with H^0 ≅ F_p and H^1 ≅ F_p
    intro B hchar hB0 hB1
    have hB_modP : IsCohom0Ring (OMA.P_mo_387484.modPKoszul p B) (dualNumRing Fp) :=
      OMA.P_mo_387484.modPKoszul_fpDGA_cohom0 p hp2 B hchar hB0 hB1
    refine ⟨?_, OMA.P_mo_387484.not_quasiIso_of_modP_sep p hp E_Z B hEZ_modP hB_modP⟩
    intro MB hMB
    have hiso : RingIso (OMA.P_mo_387484.cohom0Ring MB) (dualNumRing Fp) :=
      OMA.P_mo_387484.modPKoszul_invariant_full p B B MB (OMA.P_mo_387484.modPKoszul p B)
        (OMA.P_mo_387484.cohom0Ring MB) (dualNumRing Fp)
        (DGAQuasiIsoEquiv.refl B) hMB (OMA.P_mo_387484.modPKoszul_isModPKoszul p B)
        ((OMA.P_mo_387484.isCohom0Ring_iff_ringIso MB (OMA.P_mo_387484.cohom0Ring MB)).mpr
          (OMA.P_mo_387484.ringIso_refl _))
        hB_modP
    exact (OMA.P_mo_387484.isCohom0Ring_iff_ringIso MB (dualNumRing Fp)).mpr hiso
  · -- (3c) Existence of EqualCharParamRing (F_p[[t]]) and separation of End_R(K_R(t)) from E_Z
    let R := OMA.P_mo_387484.fpsEqualCharParamRing p hp2
    let E_R := OMA.P_mo_387484.koszulEndDGA R.R R.t (R.mul_comm R.t)
    have hER0 : IsCohom0Ring E_R Fp :=
      OMA.P_mo_387484.koszulEndDGA_cohom0 R.R R.t (R.mul_comm R.t)
        R.t_nzd R.res R.res_one R.res_add R.res_mul R.res_surj R.ker_res
    have hER1 : IsCohomAb E_R 1 Fp.toAbGrp :=
      OMA.P_mo_387484.koszulEndDGA_cohom1 R.R R.t (R.mul_comm R.t)
        R.res R.res_add R.res_surj R.ker_res
    have hER_char : ∀ (n : Int) (x : (E_R.deg n).carrier), nsmul (E_R.deg n) p x = (E_R.deg n).zero := by
      intro n x
      cases n with
      | ofNat k =>
        cases k with
        | zero =>
          let x' : (OMA.P_mo_387484.prodAb R.R.toAbGrp R.R.toAbGrp).carrier := x
          change nsmul (OMA.P_mo_387484.prodAb R.R.toAbGrp R.R.toAbGrp) p x' = (R.R.zero, R.R.zero)
          rw [OMA.P_mo_387484.nsmul_prodAb, R.char_p, R.char_p]
        | succ k' =>
          cases k' with
          | zero => exact R.char_p x
          | succ _ => rfl
      | negSucc k =>
        cases k with
        | zero => exact R.char_p x
        | succ _ => rfl
    have hER_modP : IsCohom0Ring (OMA.P_mo_387484.modPKoszul p E_R) (dualNumRing Fp) :=
      OMA.P_mo_387484.modPKoszul_fpDGA_cohom0 p hp2 E_R hER_char hER0 hER1
    exact ⟨R, E_R,
      OMA.P_mo_387484.koszulEndDGA_isKoszul R.R R.t (R.mul_comm R.t),
      hER0, hER1,
      fun n hn0 hn1 =>
        OMA.P_mo_387484.koszulEndDGA_cohom_other R.R R.t (R.mul_comm R.t) R.t_nzd n hn0 hn1,
      OMA.P_mo_387484.not_quasiIso_of_modP_sep p hp E_Z E_R hEZ_modP hER_modP⟩
  · -- (4) Totally ramified extensions of ramification index e ≥ 2
    intro e he
    refine ⟨⟨OMA.P_mo_387484.eisensteinRamifiedExtRing p hp2 e he⟩, ?_⟩
    intro A
    let E_A := OMA.P_mo_387484.koszulEndDGA A.A A.pi (A.mul_comm A.pi)
    have hEA_modP : IsCohom0Ring (OMA.P_mo_387484.modPKoszul p E_A) (dualNumRing Fp) :=
      OMA.P_mo_387484.modPKoszul_ramified_cohom0 p hp2 e he A
    refine ⟨E_A,
      OMA.P_mo_387484.koszulEndDGA_isKoszul A.A A.pi (A.mul_comm A.pi),
      OMA.P_mo_387484.koszulEndDGA_cohom0 A.A A.pi (A.mul_comm A.pi)
        A.pi_nzd A.res A.res_one A.res_add A.res_mul A.res_surj A.ker_res,
      OMA.P_mo_387484.koszulEndDGA_cohom1 A.A A.pi (A.mul_comm A.pi)
        A.res A.res_add A.res_surj A.ker_res,
      fun n hn0 hn1 =>
        OMA.P_mo_387484.koszulEndDGA_cohom_other A.A A.pi (A.mul_comm A.pi) A.pi_nzd n hn0 hn1,
      ?_,
      OMA.P_mo_387484.not_quasiIso_of_modP_sep p hp E_Z E_A hEZ_modP hEA_modP⟩
    intro MA hMA
    have hiso : RingIso (OMA.P_mo_387484.cohom0Ring MA) (dualNumRing Fp) :=
      OMA.P_mo_387484.modPKoszul_invariant_full p E_A E_A MA (OMA.P_mo_387484.modPKoszul p E_A)
        (OMA.P_mo_387484.cohom0Ring MA) (dualNumRing Fp)
        (DGAQuasiIsoEquiv.refl E_A) hMA (OMA.P_mo_387484.modPKoszul_isModPKoszul p E_A)
        ((OMA.P_mo_387484.isCohom0Ring_iff_ringIso MA (OMA.P_mo_387484.cohom0Ring MA)).mpr
          (OMA.P_mo_387484.ringIso_refl _))
        hEA_modP
    exact (OMA.P_mo_387484.isCohom0Ring_iff_ringIso MA (dualNumRing Fp)).mpr hiso
