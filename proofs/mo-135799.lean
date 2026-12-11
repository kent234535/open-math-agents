import OMAStatements.S_mo_135799

/-!
# Proof of MathOverflow 135799

Proves all three parts of `OMA.S_mo_135799.main`:
1. Noetherian rings make every finitely generated module pseudo-coherent (by induction on
   resolution length `m`), so every ring map with a finite-type Noetherian presentation is
   pseudo-coherent.
2. Positive equivalence `HasFiniteTorDim φ ↔ IsPerfectMap φ` for any morphism admitting a
   finite-type Noetherian presentation (Quillen's proper / quasi-projective setting).
3. Concrete Noetherian counterexample `ℤ → ℚ` (`intToRat`): both `ℤ` and `ℚ` are Noetherian,
   `ℚ` is flat over `ℤ` via the equational criterion (hence finite tor dimension `0`), yet `ℚ`
   is not a finitely generated `ℤ`-algebra, so `ℤ → ℚ` is neither pseudo-coherent nor perfect.
-/

namespace OMA.P_mo_135799

open OMA.S_mo_135799

/-! ## Section 1: Basic Ring & Module Arithmetic Lemmas -/

private theorem ring_add_zero {R : CommRingData} (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg {R : CommRingData} (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_add_left_cancel {R : CommRingData} {a b c : R.carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_mul_zero {R : CommRingData} (a : R.carrier) : R.mul a R.zero = R.zero := by
  apply ring_add_left_cancel (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul {R : CommRingData} (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_one {R : CommRingData} (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib {R : CommRingData} (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem mod_add_zero {R : CommRingData} {M : ModData R} (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_right_neg {R : CommRingData} {M : ModData R} (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem mod_add_left_cancel {R : CommRingData} {M : ModData R} {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem mod_neg_eq {R : CommRingData} {M : ModData R} {x y : M.carrier}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply mod_add_left_cancel (x := x)
  rw [h, mod_add_right_neg]

private theorem mod_zero_smul {R : CommRingData} {M : ModData R} (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private theorem mod_smul_zero {R : CommRingData} {M : ModData R} (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  apply mod_add_left_cancel (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem mod_neg_smul {R : CommRingData} {M : ModData R} (r : R.carrier) (x : M.carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply mod_neg_eq
  rw [← M.add_smul, ring_add_right_neg, mod_zero_smul]

private theorem mod_neg_eq_neg_one_smul {R : CommRingData} {M : ModData R} (x : M.carrier) :
    M.neg x = M.smul (R.neg R.one) x := by
  rw [mod_neg_smul, M.one_smul]

private theorem modHom_map_zero {R : CommRingData} {M N : ModData R} (f : ModHomData M N) :
    f.toFun M.zero = N.zero := by
  apply mod_add_left_cancel (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

/-! ## Section 2: Part 1 & Part 2 — Noetherian Pseudo-Coherence and Equivalence -/

private def kerSubmod {R : CommRingData} {M N : ModData R} (f : ModHomData M N) :
    SubmodData M where
  mem := fun x => f.toFun x = N.zero
  zero_mem := modHom_map_zero f
  add_mem := fun {_ _} hx hy => by rw [f.map_add, hx, hy, N.zero_add]
  smul_mem := fun r {_} hx => by rw [f.map_smul, hx, mod_smul_zero]

private def submodToMod {R : CommRingData} {M : ModData R} (K : SubmodData M) : ModData R where
  carrier := { x : M.carrier // K.mem x }
  zero := ⟨M.zero, K.zero_mem⟩
  add := fun a b => ⟨M.add a.1 b.1, K.add_mem a.2 b.2⟩
  neg := fun a => ⟨M.neg a.1, by rw [mod_neg_eq_neg_one_smul]; exact K.smul_mem (R.neg R.one) a.2⟩
  smul := fun r a => ⟨M.smul r a.1, K.smul_mem r a.2⟩
  add_assoc := fun a b c => Subtype.ext (M.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (M.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (M.zero_add a.1)
  add_left_neg := fun a => Subtype.ext (M.add_left_neg a.1)
  one_smul := fun a => Subtype.ext (M.one_smul a.1)
  mul_smul := fun r s a => Subtype.ext (M.mul_smul r s a.1)
  smul_add := fun r a b => Subtype.ext (M.smul_add r a.1 b.1)
  add_smul := fun r s a => Subtype.ext (M.add_smul r s a.1)

private def submodIncl {R : CommRingData} {M : ModData R} (K : SubmodData M) :
    ModHomData (submodToMod K) M where
  toFun := fun a => a.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private theorem noetherian_fg_freeRes (P : CommRingData) (hnoeth : IsNoetherianRing P) :
    ∀ (m : Nat) (M : ModData P), IsFinitelyGeneratedMod M → HasFreeResOfLength m M := by
  intro m
  induction m with
  | zero =>
    intro M hfg
    rcases hfg with ⟨n, ε, hsurj⟩
    exact HasFreeResOfLength.zero n ε hsurj
  | succ m ih =>
    intro M hfg
    rcases hfg with ⟨n, ε, hsurj⟩
    let Ksub := kerSubmod ε
    rcases hnoeth n Ksub with ⟨n', d, hd⟩
    have hex : IsExactAt d ε := by
      refine ⟨fun u => (hd (d.toFun u)).mpr ⟨u, rfl⟩, fun v hv => (hd v).mp hv⟩
    let K := submodToMod Ksub
    let ι := submodIncl Ksub
    have hK_fg : IsFinitelyGeneratedMod K := by
      refine ⟨n', {
        toFun := fun u => ⟨d.toFun u, (hd (d.toFun u)).mpr ⟨u, rfl⟩⟩
        map_add := fun u₁ u₂ => Subtype.ext (d.map_add u₁ u₂)
        map_smul := fun r u => Subtype.ext (d.map_smul r u)
      }, fun k => ?_⟩
      rcases (hd k.1).mp k.2 with ⟨u, hu⟩
      exact ⟨u, Subtype.ext hu⟩
    have hres : HasFreeResOfLength m K := ih K hK_fg
    refine HasFreeResOfLength.succ n ε hsurj n' d hex K ι ?_ ?_ hres
    · intro v
      exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩
    · intro k₁ k₂ h
      exact Subtype.ext h

theorem noetherian_fg_pseudoCoherent (P : CommRingData) (M : ModData P)
    (hnoeth : IsNoetherianRing P) (hfg : IsFinitelyGeneratedMod M) :
    IsPseudoCoherentMod M :=
  fun m => noetherian_fg_freeRes P hnoeth m M hfg

theorem finiteTypeNoetherianPres_imp_pseudoCoherent
    (A B : CommRingData) (φ : RingHomData A B)
    (hpres : HasFiniteTypeNoetherianPres φ) : IsPseudoCoherentMap φ := by
  rcases hpres with ⟨P, ι, π, hcomp, hnoeth, hft, hsurj⟩
  have hfg : IsFinitelyGeneratedMod (restrictMod π) := by
    refine ⟨1, {
      toFun := fun v => π.toFun (v ⟨0, Nat.zero_lt_one⟩)
      map_add := fun u v => π.map_add _ _
      map_smul := fun r v => π.map_mul _ _
    }, fun b => ?_⟩
    rcases hsurj b with ⟨p, hp⟩
    exact ⟨fun _ => p, hp⟩
  exact ⟨P, ι, π, hcomp, hft, hsurj, noetherian_fg_pseudoCoherent P (restrictMod π) hnoeth hfg⟩

theorem perfect_imp_finiteTorDim (A B : CommRingData) (φ : RingHomData A B) :
    IsPerfectMap φ → HasFiniteTorDim φ :=
  fun h => h.2

theorem finiteTypeNoetherianPres_tor_iff_perfect
    (A B : CommRingData) (φ : RingHomData A B)
    (hpres : HasFiniteTypeNoetherianPres φ) :
    HasFiniteTorDim φ ↔ IsPerfectMap φ :=
  ⟨fun htor => ⟨finiteTypeNoetherianPres_imp_pseudoCoherent A B φ hpres, htor⟩,
   fun h => h.2⟩

/-! ## Section 3: Helper Operations on `Fin n` Vectors for Noetherianity of `ℤ` and `ℚ` -/

private def finCons {α : Type} {n : Nat} (a : α) (v : Fin n → α) : Fin (n + 1) → α :=
  fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, hk⟩ => v ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private def finTail {α : Type} {n : Nat} (v : Fin (n + 1) → α) : Fin n → α :=
  fun i => v i.succ

private theorem finCons_zero {α : Type} {n : Nat} (a : α) (v : Fin n → α) :
    finCons a v ⟨0, Nat.zero_lt_succ n⟩ = a := rfl

private theorem finCons_succ {α : Type} {n : Nat} (a : α) (v : Fin n → α) (i : Fin n) :
    finCons a v i.succ = v i := rfl

private theorem finCons_eta {α : Type} {n : Nat} (v : Fin (n + 1) → α) :
    finCons (v ⟨0, Nat.zero_lt_succ n⟩) (finTail v) = v := by
  funext i
  cases i with
  | mk k hk =>
    cases k with
    | zero => rfl
    | succ k' => rfl

private def tailSubmod {R : CommRingData} {n : Nat} (P : SubmodData (freeMod R (n + 1))) :
    SubmodData (freeMod R n) where
  mem := fun w => P.mem (finCons R.zero w)
  zero_mem := by
    have hz : finCons R.zero (freeMod R n).zero = (freeMod R (n + 1)).zero := by
      funext i
      cases i with
      | mk k hk => cases k <;> rfl
    rw [hz]
    exact P.zero_mem
  add_mem := fun {w₁ w₂} h₁ h₂ => by
    have hadd : finCons R.zero ((freeMod R n).add w₁ w₂) =
                (freeMod R (n + 1)).add (finCons R.zero w₁) (finCons R.zero w₂) := by
      funext i
      cases i with
      | mk k hk =>
        cases k with
        | zero => exact (R.zero_add R.zero).symm
        | succ k' => rfl
    rw [hadd]
    exact P.add_mem h₁ h₂
  smul_mem := fun r {w} hw => by
    have hsm : finCons R.zero ((freeMod R n).smul r w) =
               (freeMod R (n + 1)).smul r (finCons R.zero w) := by
      funext i
      cases i with
      | mk k hk =>
        cases k with
        | zero => exact (ring_mul_zero r).symm
        | succ k' => rfl
    rw [hsm]
    exact P.smul_mem r hw

private def liftZeroHom {R : CommRingData} {m n : Nat}
    (π' : ModHomData (freeMod R m) (freeMod R n)) :
    ModHomData (freeMod R m) (freeMod R (n + 1)) where
  toFun := fun u => finCons R.zero (π'.toFun u)
  map_add := fun u₁ u₂ => by
    funext i
    cases i with
    | mk k hk =>
      cases k with
      | zero => exact (R.zero_add R.zero).symm
      | succ k' =>
        change π'.toFun ((freeMod R m).add u₁ u₂) ⟨k', _⟩ =
               R.add (π'.toFun u₁ ⟨k', _⟩) (π'.toFun u₂ ⟨k', _⟩)
        rw [π'.map_add]
        rfl
  map_smul := fun r u => by
    funext i
    cases i with
    | mk k hk =>
      cases k with
      | zero => exact (ring_mul_zero r).symm
      | succ k' =>
        change π'.toFun ((freeMod R m).smul r u) ⟨k', _⟩ = R.mul r (π'.toFun u ⟨k', _⟩)
        rw [π'.map_smul]
        rfl

private def extendGenHom {R : CommRingData} {m n : Nat}
    (v₀ : (freeMod R (n + 1)).carrier)
    (π' : ModHomData (freeMod R m) (freeMod R n)) :
    ModHomData (freeMod R (m + 1)) (freeMod R (n + 1)) where
  toFun := fun u =>
    (freeMod R (n + 1)).add
      ((freeMod R (n + 1)).smul (u ⟨0, Nat.zero_lt_succ m⟩) v₀)
      ((liftZeroHom π').toFun (finTail u))
  map_add := fun u₁ u₂ => by
    have htail : finTail ((freeMod R (m + 1)).add u₁ u₂) =
                 (freeMod R m).add (finTail u₁) (finTail u₂) := rfl
    have hadd_lift : (liftZeroHom π').toFun (finTail ((freeMod R (m + 1)).add u₁ u₂)) =
                     (freeMod R (n + 1)).add ((liftZeroHom π').toFun (finTail u₁)) ((liftZeroHom π').toFun (finTail u₂)) :=
      (congrArg (liftZeroHom π').toFun htail).trans ((liftZeroHom π').map_add (finTail u₁) (finTail u₂))
    rw [hadd_lift]
    change (freeMod R (n + 1)).add
      ((freeMod R (n + 1)).smul (R.add (u₁ ⟨0, Nat.zero_lt_succ m⟩) (u₂ ⟨0, Nat.zero_lt_succ m⟩)) v₀)
      ((freeMod R (n + 1)).add ((liftZeroHom π').toFun (finTail u₁)) ((liftZeroHom π').toFun (finTail u₂))) = _
    rw [(freeMod R (n + 1)).add_smul]
    let M := freeMod R (n + 1)
    let a := M.smul (u₁ ⟨0, Nat.zero_lt_succ m⟩) v₀
    let b := M.smul (u₂ ⟨0, Nat.zero_lt_succ m⟩) v₀
    let c := (liftZeroHom π').toFun (finTail u₁)
    let d := (liftZeroHom π').toFun (finTail u₂)
    change M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d)
    rw [M.add_assoc a b (M.add c d), ← M.add_assoc b c d, M.add_comm b c,
        M.add_assoc c b d, ← M.add_assoc a c (M.add b d)]
  map_smul := fun r u => by
    have htail : finTail ((freeMod R (m + 1)).smul r u) =
                 (freeMod R m).smul r (finTail u) := rfl
    have hsm_lift : (liftZeroHom π').toFun (finTail ((freeMod R (m + 1)).smul r u)) =
                    (freeMod R (n + 1)).smul r ((liftZeroHom π').toFun (finTail u)) :=
      (congrArg (liftZeroHom π').toFun htail).trans ((liftZeroHom π').map_smul r (finTail u))
    rw [hsm_lift]
    change (freeMod R (n + 1)).add
      ((freeMod R (n + 1)).smul (R.mul r (u ⟨0, Nat.zero_lt_succ m⟩)) v₀)
      ((freeMod R (n + 1)).smul r ((liftZeroHom π').toFun (finTail u))) = _
    rw [(freeMod R (n + 1)).mul_smul, ← (freeMod R (n + 1)).smul_add]

/-! ## Section 4: Part 3a — `ℤ` (`intRing`) is Noetherian -/

private theorem int_zero_submod_step {n : Nat} (P : SubmodData (freeMod intRing (n + 1)))
    (hz : ∀ v, P.mem v → v ⟨0, Nat.zero_lt_succ n⟩ = (0 : Int))
    (m : Nat) (π' : ModHomData (freeMod intRing m) (freeMod intRing n))
    (hπ' : ∀ w, (tailSubmod P).mem w ↔ ∃ u, π'.toFun u = w) :
    ∃ (m' : Nat) (π : ModHomData (freeMod intRing m') (freeMod intRing (n + 1))),
      ∀ v, P.mem v ↔ ∃ u, π.toFun u = v := by
  refine ⟨m, liftZeroHom π', fun v => ⟨fun hv => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
  · have hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = (0 : Int) := hz v hv
    have hmem : (tailSubmod P).mem (finTail v) := by
      change P.mem (finCons (0 : Int) (finTail v))
      rw [← hv0, finCons_eta v]
      exact hv
    rcases (hπ' (finTail v)).mp hmem with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change finCons (0 : Int) (π'.toFun u) = v
    rw [hu, ← hv0]
    exact finCons_eta v
  · rw [← hu]
    exact (hπ' (π'.toFun u)).mpr ⟨u, rfl⟩

private theorem nat_exists_min (P : Nat → Prop) : (∃ k, P k) → ∃ d, P d ∧ ∀ k < d, ¬ P k := by
  intro ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m < n, P m
    · rcases hlt with ⟨m, hmn, hm⟩
      exact ih m hmn hm
    · exact ⟨n, hk, fun m hmn hm => hlt ⟨m, hmn, hm⟩⟩

theorem isNoetherian_int : IsNoetherianRing intRing := by
  intro n
  induction n with
  | zero =>
    intro P
    refine ⟨0, {
      toFun := fun u => u
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }, fun v => ⟨fun _ => ⟨v, rfl⟩, fun _ => ?_⟩⟩
    have hv : v = (freeMod intRing 0).zero := funext fun i => i.elim0
    rw [hv]
    exact P.zero_mem
  | succ n ih =>
    intro P
    rcases ih (tailSubmod P) with ⟨m, π', hπ'⟩
    by_cases hzero : ∀ v, P.mem v → v ⟨0, Nat.zero_lt_succ n⟩ = (0 : Int)
    · exact int_zero_submod_step P hzero m π' hπ'
    · have hex_pos : ∃ k : Nat, 0 < k ∧ ∃ v, P.mem v ∧ v ⟨0, Nat.zero_lt_succ n⟩ = Int.ofNat k := by
        have hne : ∃ v, P.mem v ∧ v ⟨0, Nat.zero_lt_succ n⟩ ≠ (0 : Int) := by
          apply Classical.byContradiction
          intro hnot
          apply hzero
          intro v hv
          apply Classical.byContradiction
          intro hvne
          exact hnot ⟨v, hv, hvne⟩
        rcases hne with ⟨v, hv, hvne⟩
        have hpos : 0 < (v ⟨0, Nat.zero_lt_succ n⟩).natAbs := by
          have h0 : (v ⟨0, Nat.zero_lt_succ n⟩).natAbs ≠ 0 := fun h => hvne (Int.natAbs_eq_zero.mp h)
          omega
        rcases Int.natAbs_eq (v ⟨0, Nat.zero_lt_succ n⟩) with hpos_eq | hneg_eq
        · exact ⟨(v ⟨0, Nat.zero_lt_succ n⟩).natAbs, hpos, v, hv, hpos_eq⟩
        · refine ⟨(v ⟨0, Nat.zero_lt_succ n⟩).natAbs, hpos,
            (freeMod intRing (n + 1)).smul (-1 : Int) v, P.smul_mem (-1 : Int) hv, ?_⟩
          let x : Int := v ⟨0, Nat.zero_lt_succ n⟩
          change (-1 : Int) * x = Int.ofNat x.natAbs
          change x = -Int.ofNat x.natAbs at hneg_eq
          omega
      rcases nat_exists_min (fun k => 0 < k ∧ ∃ v, P.mem v ∧ v ⟨0, Nat.zero_lt_succ n⟩ = Int.ofNat k) hex_pos with
        ⟨d, hd_spec, hd_min⟩
      have hd_pos : 0 < d := hd_spec.1
      rcases hd_spec.2 with ⟨v₀, hv₀_mem, hv₀_0⟩
      refine ⟨m + 1, extendGenHom v₀ π', fun v => ⟨fun hv => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
      · -- Divide `v 0` by `d`; remainder must be 0 by minimality of `d`
        let a : Int := v ⟨0, Nat.zero_lt_succ n⟩
        let q : Int := a / Int.ofNat d
        let r : Int := a % Int.ofNat d
        let remVec := (freeMod intRing (n + 1)).add v ((freeMod intRing (n + 1)).smul (-q) v₀)
        have hrem_mem : P.mem remVec := P.add_mem hv (P.smul_mem (-q) hv₀_mem)
        have hrem_0 : remVec ⟨0, Nat.zero_lt_succ n⟩ = r := by
          let v0_0 : Int := v₀ ⟨0, Nat.zero_lt_succ n⟩
          have hv0_0' : v0_0 = Int.ofNat d := hv₀_0
          change a + (-q) * v0_0 = a % Int.ofNat d
          rw [hv0_0']
          have hdiv : Int.ofNat d * (a / Int.ofNat d) + a % Int.ofNat d = a :=
            Int.mul_ediv_add_emod a (Int.ofNat d)
          have hq_def : q = a / Int.ofNat d := rfl
          rw [← hq_def] at hdiv
          rw [Int.neg_mul, Int.mul_comm q (Int.ofNat d)]
          have h2 : a + -(Int.ofNat d * q) = Int.ofNat d * q + a % Int.ofNat d + -(Int.ofNat d * q) := by
            rw [hdiv]
          rw [h2, Int.add_comm (Int.ofNat d * q) (a % Int.ofNat d), Int.add_assoc,
              Int.add_right_neg, Int.add_zero]
        have hd_int_pos : (0 : Int) < Int.ofNat d := Int.ofNat_lt.mpr hd_pos
        have hd_int_ne : Int.ofNat d ≠ (0 : Int) := fun h => Nat.ne_of_gt hd_pos (Int.ofNat.inj h)
        have hr_nonneg : (0 : Int) ≤ r := Int.emod_nonneg a hd_int_ne
        have hr_lt : r < Int.ofNat d := Int.emod_lt_of_pos a hd_int_pos
        have hr_zero : r = 0 := by
          apply Classical.byContradiction
          intro hr_ne
          have hnat_pos : 0 < r.natAbs := by
            have : r.natAbs ≠ 0 := fun h => hr_ne (Int.natAbs_eq_zero.mp h)
            omega
          have hnat_eq : r = Int.ofNat r.natAbs := (Int.natAbs_of_nonneg hr_nonneg).symm
          have hnat_lt : r.natAbs < d := Int.ofNat_lt.mp (hnat_eq ▸ hr_lt)
          exact hd_min r.natAbs hnat_lt ⟨hnat_pos, remVec, hrem_mem, hrem_0.trans hnat_eq⟩
        have hrem_0_zero : remVec ⟨0, Nat.zero_lt_succ n⟩ = (0 : Int) := hrem_0.trans hr_zero
        have htail_mem : (tailSubmod P).mem (finTail remVec) := by
          change P.mem (finCons (0 : Int) (finTail remVec))
          rw [← hrem_0_zero, finCons_eta remVec]
          exact hrem_mem
        rcases (hπ' (finTail remVec)).mp htail_mem with ⟨u', hu'⟩
        refine ⟨finCons q u', ?_⟩
        change (freeMod intRing (n + 1)).add
          ((freeMod intRing (n + 1)).smul q v₀)
          ((liftZeroHom π').toFun u') = v
        have hlift : (liftZeroHom π').toFun u' = remVec := by
          change finCons (0 : Int) (π'.toFun u') = remVec
          rw [hu', ← hrem_0_zero]
          exact finCons_eta remVec
        rw [hlift]
        funext i
        let x0 : Int := v₀ i
        let xi : Int := v i
        change q * x0 + (xi + (-q) * x0) = xi
        rw [Int.add_comm xi, ← Int.add_assoc, Int.neg_mul, Int.add_right_neg, Int.zero_add]
      · rw [← hu]
        have h1 : P.mem ((freeMod intRing (n + 1)).smul (u ⟨0, Nat.zero_lt_succ m⟩) v₀) :=
          P.smul_mem _ hv₀_mem
        have h2 : P.mem ((liftZeroHom π').toFun (finTail u)) :=
          (hπ' (π'.toFun (finTail u))).mpr ⟨finTail u, rfl⟩
        exact P.add_mem h1 h2

/-! ## Section 5: Part 3b — `ℚ` (`ratRing`) is Noetherian -/

private theorem ratPre_inv_exists (x : RatPre) (hx : Quotient.mk ratSetoid x ≠ ratRing.zero) :
    ∃ y : RatQ, ratRing.mul y (Quotient.mk ratSetoid x) = ratRing.one := by
  have hx_ne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change x.num * Int.ofNat 1 = 0 * Int.ofNat x.den
    rw [h0, Int.zero_mul, Int.zero_mul]
  have hpos : 0 < x.num.natAbs := by
    have : x.num.natAbs ≠ 0 := fun h => hx_ne (Int.natAbs_eq_zero.mp h)
    omega
  rcases Int.natAbs_eq x.num with hpos_eq | hneg_eq
  · refine ⟨Quotient.mk ratSetoid ⟨Int.ofNat x.den, x.num.natAbs, hpos⟩, ?_⟩
    apply Quotient.sound
    change (Int.ofNat x.den * x.num) * Int.ofNat 1 = 1 * Int.ofNat (x.num.natAbs * x.den)
    have hmul : Int.ofNat (x.num.natAbs * x.den) = Int.ofNat x.num.natAbs * Int.ofNat x.den := rfl
    change x.num = Int.ofNat x.num.natAbs at hpos_eq
    rw [hmul, ← hpos_eq]
    change (Int.ofNat x.den * x.num) * 1 = 1 * (x.num * Int.ofNat x.den)
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  · refine ⟨Quotient.mk ratSetoid ⟨-Int.ofNat x.den, x.num.natAbs, hpos⟩, ?_⟩
    apply Quotient.sound
    change ((-Int.ofNat x.den) * x.num) * Int.ofNat 1 = 1 * Int.ofNat (x.num.natAbs * x.den)
    have hmul : Int.ofNat (x.num.natAbs * x.den) = Int.ofNat x.num.natAbs * Int.ofNat x.den := rfl
    rw [hmul]
    change ((-Int.ofNat x.den) * x.num) * 1 = 1 * (Int.ofNat x.num.natAbs * Int.ofNat x.den)
    change x.num = -Int.ofNat x.num.natAbs at hneg_eq
    have hmul_neg : (-Int.ofNat x.den) * x.num = Int.ofNat x.num.natAbs * Int.ofNat x.den := by
      calc (-Int.ofNat x.den) * x.num
          = (-Int.ofNat x.den) * (-Int.ofNat x.num.natAbs) := congrArg ((-Int.ofNat x.den) * ·) hneg_eq
        _ = Int.ofNat x.num.natAbs * Int.ofNat x.den := by
              rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
    rw [Int.mul_one, Int.one_mul, hmul_neg]

private theorem rat_inv_exists (q : RatQ) (hq : q ≠ ratRing.zero) :
    ∃ r : RatQ, ratRing.mul r q = ratRing.one :=
  Quotient.inductionOn q (fun x hx => ratPre_inv_exists x hx) hq

theorem isNoetherian_rat : IsNoetherianRing ratRing := by
  intro n
  induction n with
  | zero =>
    intro P
    refine ⟨0, {
      toFun := fun u => u
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }, fun v => ⟨fun _ => ⟨v, rfl⟩, fun _ => ?_⟩⟩
    have hv : v = (freeMod ratRing 0).zero := funext fun i => i.elim0
    rw [hv]
    exact P.zero_mem
  | succ n ih =>
    intro P
    rcases ih (tailSubmod P) with ⟨m, π', hπ'⟩
    by_cases hzero : ∀ v, P.mem v → v ⟨0, Nat.zero_lt_succ n⟩ = ratRing.zero
    · refine ⟨m, liftZeroHom π', fun v => ⟨fun hv => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
      · have hv0 : v ⟨0, Nat.zero_lt_succ n⟩ = ratRing.zero := hzero v hv
        have hmem : (tailSubmod P).mem (finTail v) := by
          change P.mem (finCons ratRing.zero (finTail v))
          rw [← hv0, finCons_eta v]
          exact hv
        rcases (hπ' (finTail v)).mp hmem with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        change finCons ratRing.zero (π'.toFun u) = v
        rw [hu, ← hv0, finCons_eta v]
      · rw [← hu]
        exact (hπ' (π'.toFun u)).mpr ⟨u, rfl⟩
    · have hne : ∃ v, P.mem v ∧ v ⟨0, Nat.zero_lt_succ n⟩ ≠ ratRing.zero := by
        apply Classical.byContradiction
        intro hnot
        apply hzero
        intro v hv
        apply Classical.byContradiction
        intro hvne
        exact hnot ⟨v, hv, hvne⟩
      rcases hne with ⟨v₀, hv₀_mem, hv₀_ne⟩
      rcases rat_inv_exists (v₀ ⟨0, Nat.zero_lt_succ n⟩) hv₀_ne with ⟨inv0, hinv0⟩
      let v₁ := (freeMod ratRing (n + 1)).smul inv0 v₀
      have hv₁_mem : P.mem v₁ := P.smul_mem inv0 hv₀_mem
      have hv₁_0 : v₁ ⟨0, Nat.zero_lt_succ n⟩ = ratRing.one := hinv0
      refine ⟨m + 1, extendGenHom v₁ π', fun v => ⟨fun hv => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
      · let c := v ⟨0, Nat.zero_lt_succ n⟩
        let remVec := (freeMod ratRing (n + 1)).add v
          ((freeMod ratRing (n + 1)).smul (ratRing.neg c) v₁)
        have hrem_mem : P.mem remVec := P.add_mem hv (P.smul_mem (ratRing.neg c) hv₁_mem)
        have hrem_0 : remVec ⟨0, Nat.zero_lt_succ n⟩ = ratRing.zero := by
          change ratRing.add c (ratRing.mul (ratRing.neg c) (v₁ ⟨0, Nat.zero_lt_succ n⟩)) = ratRing.zero
          rw [hv₁_0, ring_mul_one, ring_add_right_neg]
        have htail_mem : (tailSubmod P).mem (finTail remVec) := by
          change P.mem (finCons ratRing.zero (finTail remVec))
          rw [← hrem_0, finCons_eta remVec]
          exact hrem_mem
        rcases (hπ' (finTail remVec)).mp htail_mem with ⟨u', hu'⟩
        refine ⟨finCons c u', ?_⟩
        change (freeMod ratRing (n + 1)).add
          ((freeMod ratRing (n + 1)).smul c v₁)
          ((liftZeroHom π').toFun u') = v
        have hlift : (liftZeroHom π').toFun u' = remVec := by
          change finCons ratRing.zero (π'.toFun u') = remVec
          rw [hu', ← hrem_0, finCons_eta remVec]
        rw [hlift]
        funext i
        change ratRing.add (ratRing.mul c (v₁ i))
          (ratRing.add (v i) (ratRing.mul (ratRing.neg c) (v₁ i))) = v i
        rw [ratRing.add_comm (v i), ← ratRing.add_assoc, ← ring_right_distrib,
            ring_add_right_neg, ring_zero_mul, ratRing.zero_add]
      · rw [← hu]
        have h1 : P.mem ((freeMod ratRing (n + 1)).smul (u ⟨0, Nat.zero_lt_succ m⟩) v₁) :=
          P.smul_mem _ hv₁_mem
        have h2 : P.mem ((liftZeroHom π').toFun (finTail u)) :=
          (hπ' (π'.toFun (finTail u))).mpr ⟨finTail u, rfl⟩
        exact P.add_mem h1 h2

/-! ## Section 6: Part 3c — Flatness of `ℚ` over `ℤ` via Equational Criterion (Tag 00HK) -/

private def finProdNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 1
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ * finProdNat (fun i => f i.succ)

private theorem finProdNat_pos : ∀ {n : Nat} (f : Fin n → Nat),
    (∀ i, 0 < f i) → 0 < finProdNat f
  | 0, _, _ => Nat.zero_lt_one
  | _ + 1, _, hf => Nat.mul_pos (hf ⟨0, Nat.zero_lt_succ _⟩) (finProdNat_pos _ (fun i => hf i.succ))

private theorem dvd_finProdNat : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n),
    f i ∣ finProdNat f
  | 0, _, i => i.elim0
  | _ + 1, f, ⟨0, _⟩ => ⟨finProdNat (fun j => f j.succ), rfl⟩
  | _ + 1, f, ⟨k + 1, hk⟩ => by
    rcases dvd_finProdNat (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with ⟨q, hq⟩
    refine ⟨f ⟨0, Nat.zero_lt_succ _⟩ * q, ?_⟩
    change f ⟨0, Nat.zero_lt_succ _⟩ * finProdNat (fun j => f j.succ) = f ⟨k + 1, hk⟩ * (f ⟨0, Nat.zero_lt_succ _⟩ * q)
    rw [hq]
    have hs : (⟨k, Nat.lt_of_succ_lt_succ hk⟩ : Fin _).succ = ⟨k + 1, hk⟩ := rfl
    rw [hs]
    ac_rfl

private theorem exists_rep_tuple : ∀ {n : Nat} (m : Fin n → RatQ),
    ∃ rep : Fin n → RatPre, ∀ i, Quotient.mk ratSetoid (rep i) = m i
  | 0, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | _ + 1, m => by
    rcases Quotient.exists_rep (m ⟨0, Nat.zero_lt_succ _⟩) with ⟨r0, hr0⟩
    rcases exists_rep_tuple (fun i => m i.succ) with ⟨rest, hrest⟩
    refine ⟨finCons r0 rest, fun i => ?_⟩
    cases i with
    | mk k hk =>
      cases k with
      | zero => exact hr0
      | succ k' => exact hrest ⟨k', Nat.lt_of_succ_lt_succ hk⟩

private theorem rat_smul_mk (c : Int) (x : RatPre) :
    (restrictMod intToRat).smul c (Quotient.mk ratSetoid x) =
      Quotient.mk ratSetoid ⟨c * x.num, x.den, x.den_pos⟩ := by
  apply Quotient.sound
  change (c * x.num) * Int.ofNat x.den = (c * x.num) * Int.ofNat (1 * x.den)
  rw [Nat.one_mul]

private theorem rat_add_same_den (a b : Int) (D : Nat) (hD : 0 < D) :
    ratRing.add (Quotient.mk ratSetoid ⟨a, D, hD⟩) (Quotient.mk ratSetoid ⟨b, D, hD⟩) =
      Quotient.mk ratSetoid ⟨a + b, D, hD⟩ := by
  apply Quotient.sound
  change (a * Int.ofNat D + b * Int.ofNat D) * Int.ofNat D = (a + b) * Int.ofNat (D * D)
  have hmul : Int.ofNat (D * D) = Int.ofNat D * Int.ofNat D := rfl
  rw [hmul, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

private theorem finSum_rat_same_den :
    ∀ {n : Nat} (D : Nat) (hD : 0 < D) (f : Fin n → Int),
      finSumMod (restrictMod intToRat) (fun i => Quotient.mk ratSetoid ⟨f i, D, hD⟩) =
        Quotient.mk ratSetoid ⟨finSumRing intRing f, D, hD⟩
  | 0, D, hD, _ => by
    apply Quotient.sound
    change (0 : Int) * Int.ofNat D = (0 : Int) * Int.ofNat 1
    rw [Int.zero_mul, Int.zero_mul]
  | _ + 1, D, hD, f => by
    change ratRing.add (Quotient.mk ratSetoid ⟨f ⟨0, Nat.zero_lt_succ _⟩, D, hD⟩)
      (finSumMod (restrictMod intToRat) (fun i => Quotient.mk ratSetoid ⟨f i.succ, D, hD⟩)) = _
    rw [finSum_rat_same_den D hD (fun i => f i.succ)]
    exact rat_add_same_den (f ⟨0, Nat.zero_lt_succ _⟩) (finSumRing intRing (fun i => f i.succ)) D hD

theorem isFlat_rat_over_int : IsFlatMod (restrictMod intToRat) := by
  intro n r m hsum
  rcases exists_rep_tuple m with ⟨rep, hrep⟩
  let D : Nat := finProdNat (fun i => (rep i).den)
  have hD_pos : 0 < D := finProdNat_pos _ (fun i => (rep i).den_pos)
  let a : Fin n → Fin 1 → Int := fun i _ => (rep i).num * Int.ofNat (D / (rep i).den)
  let y : Fin 1 → RatQ := fun _ => Quotient.mk ratSetoid ⟨1, D, hD_pos⟩
  have hfactor : ∀ i, m i = Quotient.mk ratSetoid ⟨a i ⟨0, Nat.zero_lt_one⟩, D, hD_pos⟩ := by
    intro i
    rw [← hrep i]
    apply Quotient.sound
    change (rep i).num * Int.ofNat D =
           ((rep i).num * Int.ofNat (D / (rep i).den)) * Int.ofNat (rep i).den
    have hdvd : (rep i).den ∣ D := dvd_finProdNat (fun j => (rep j).den) i
    have hmul_eq : (D / (rep i).den) * (rep i).den = D := Nat.div_mul_cancel hdvd
    have hint : Int.ofNat (D / (rep i).den) * Int.ofNat (rep i).den = Int.ofNat D := by
      have : Int.ofNat ((D / (rep i).den) * (rep i).den) = Int.ofNat D := congrArg Int.ofNat hmul_eq
      exact this
    rw [Int.mul_assoc, hint]
  refine ⟨1, a, y, fun i => ?_, fun j => ?_⟩
  · -- m i = ∑_{j : Fin 1} a i j • y j
    have h1 : (restrictMod intToRat).smul (a i ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩) =
              Quotient.mk ratSetoid ⟨a i ⟨0, Nat.zero_lt_one⟩ * 1, D, hD_pos⟩ :=
      rat_smul_mk (a i ⟨0, Nat.zero_lt_one⟩) ⟨1, D, hD_pos⟩
    have h2 : ratRing.add ((restrictMod intToRat).smul (a i ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩)) ratRing.zero =
              (restrictMod intToRat).smul (a i ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩) :=
      ring_add_zero (R := ratRing) _
    change m i = ratRing.add ((restrictMod intToRat).smul (a i ⟨0, Nat.zero_lt_one⟩) (y ⟨0, Nat.zero_lt_one⟩)) ratRing.zero
    rw [h2, h1, Int.mul_one]
    exact hfactor i
  · -- ∑_i r i * a i j = 0
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
      cases j with
      | mk k hk =>
        have : k = 0 := by omega
        subst this
        rfl
    subst hj
    let r' : Fin n → Int := r
    have hsum' : finSumMod (restrictMod intToRat)
        (fun i => Quotient.mk ratSetoid ⟨r' i * a i ⟨0, Nat.zero_lt_one⟩, D, hD_pos⟩) = ratRing.zero := by
      have heq : (fun i => (restrictMod intToRat).smul (r i) (m i)) =
                 (fun i => Quotient.mk ratSetoid ⟨r' i * a i ⟨0, Nat.zero_lt_one⟩, D, hD_pos⟩) := by
        funext i
        rw [hfactor i]
        exact rat_smul_mk (r' i) ⟨a i ⟨0, Nat.zero_lt_one⟩, D, hD_pos⟩
      rw [← heq]
      exact hsum
    rw [finSum_rat_same_den D hD_pos (fun i => r' i * a i ⟨0, Nat.zero_lt_one⟩)] at hsum'
    have hrel : ratEquiv ⟨finSumRing intRing (fun i => r' i * a i ⟨0, Nat.zero_lt_one⟩), D, hD_pos⟩
                         ⟨0, 1, Nat.zero_lt_one⟩ := Quotient.exact hsum'
    let s : Int := finSumRing intRing (fun i => r' i * a i ⟨0, Nat.zero_lt_one⟩)
    change s * 1 = (0 : Int) * Int.ofNat D at hrel
    rw [Int.mul_one, Int.zero_mul] at hrel
    exact hrel

theorem hasFiniteTorDim_intToRat : HasFiniteTorDim intToRat :=
  ⟨0, HasFlatResOfLength.zero isFlat_rat_over_int⟩

/-! ## Section 7: Part 3d & 3e — `ℚ` is Not a Finitely Generated `ℤ`-Algebra -/

private theorem subalg_denom_pow {r : Nat} (g : Fin r → RatQ)
    (rep : Fin r → RatPre) (hrep : ∀ i, Quotient.mk ratSetoid (rep i) = g i)
    (D : Nat) (hD_pos : 0 < D) (hD_dvd : ∀ i, (rep i).den ∣ D) :
    ∀ x, IsInSubalg intToRat g x →
      ∃ (m : Int) (k : Nat), x = Quotient.mk ratSetoid ⟨m, D ^ k, Nat.pow_pos hD_pos⟩ := by
  intro x hx
  induction hx with
  | ofBase a =>
    refine ⟨a, 0, ?_⟩
    rfl
  | ofGen i =>
    refine ⟨(rep i).num * Int.ofNat (D / (rep i).den), 1, ?_⟩
    rw [← hrep i]
    apply Quotient.sound
    change (rep i).num * Int.ofNat (D ^ 1) =
           ((rep i).num * Int.ofNat (D / (rep i).den)) * Int.ofNat (rep i).den
    rw [Nat.pow_one]
    have hmul_eq : (D / (rep i).den) * (rep i).den = D := Nat.div_mul_cancel (hD_dvd i)
    have hint : Int.ofNat (D / (rep i).den) * Int.ofNat (rep i).den = Int.ofNat D :=
      congrArg Int.ofNat hmul_eq
    rw [Int.mul_assoc, hint]
  | add _ _ ihx ihy =>
    rcases ihx with ⟨m₁, k₁, rfl⟩
    rcases ihy with ⟨m₂, k₂, rfl⟩
    refine ⟨m₁ * Int.ofNat (D ^ k₂) + m₂ * Int.ofNat (D ^ k₁), k₁ + k₂, ?_⟩
    apply Quotient.sound
    change (m₁ * Int.ofNat (D ^ k₂) + m₂ * Int.ofNat (D ^ k₁)) * Int.ofNat (D ^ (k₁ + k₂)) =
           (m₁ * Int.ofNat (D ^ k₂) + m₂ * Int.ofNat (D ^ k₁)) * Int.ofNat (D ^ k₁ * D ^ k₂)
    rw [Nat.pow_add]
  | mul _ _ ihx ihy =>
    rcases ihx with ⟨m₁, k₁, rfl⟩
    rcases ihy with ⟨m₂, k₂, rfl⟩
    refine ⟨m₁ * m₂, k₁ + k₂, ?_⟩
    apply Quotient.sound
    change (m₁ * m₂) * Int.ofNat (D ^ (k₁ + k₂)) = (m₁ * m₂) * Int.ofNat (D ^ k₁ * D ^ k₂)
    rw [Nat.pow_add]

private theorem coprime_succ_self (D : Nat) : Nat.Coprime (D + 1) D := by
  rw [Nat.Coprime]
  have h : Nat.gcd (D + 1) D = Nat.gcd 1 D := by
    rw [Nat.gcd_comm (D + 1) D, Nat.gcd_rec D (D + 1)]
    have hmod : (D + 1) % D = if D = 1 then 0 else 1 := by
      by_cases h1 : D = 1
      · subst h1; rfl
      · have hgt : 1 < D ∨ D = 0 := by omega
        rcases hgt with hgt | rfl
        · rw [if_neg h1, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hgt]
        · rw [if_neg h1]
    by_cases h1 : D = 1
    · subst h1; rfl
    · rw [hmod, if_neg h1, Nat.gcd_comm]
  rw [h, Nat.gcd_one_left]

theorem not_finiteType_intToRat : ¬ IsFiniteTypeAlg intToRat := by
  rintro ⟨r, g, hall⟩
  rcases exists_rep_tuple g with ⟨rep, hrep⟩
  let D : Nat := finProdNat (fun i => (rep i).den)
  have hD_pos : 0 < D := finProdNat_pos _ (fun i => (rep i).den_pos)
  have hD_dvd : ∀ i, (rep i).den ∣ D := fun i => dvd_finProdNat (fun j => (rep j).den) i
  let target : RatQ := Quotient.mk ratSetoid ⟨1, D + 1, Nat.succ_pos D⟩
  rcases subalg_denom_pow g rep hrep D hD_pos hD_dvd target (hall target) with ⟨m, k, hEq⟩
  have hrel : ratEquiv ⟨1, D + 1, Nat.succ_pos D⟩ ⟨m, D ^ k, Nat.pow_pos hD_pos⟩ :=
    Quotient.exact hEq
  change (1 : Int) * Int.ofNat (D ^ k) = m * Int.ofNat (D + 1) at hrel
  rw [Int.one_mul] at hrel
  have habs : D ^ k = m.natAbs * (D + 1) := by
    have h := congrArg Int.natAbs hrel
    rw [Int.natAbs_mul] at h
    exact h
  have hdvd : (D + 1) ∣ D ^ k := ⟨m.natAbs, by rw [habs, Nat.mul_comm]⟩
  have hcop : Nat.Coprime (D + 1) (D ^ k) := (coprime_succ_self D).pow_right k
  have hdvd1 : (D + 1) ∣ 1 := by
    have hg : Nat.gcd (D + 1) (D ^ k) = D + 1 := Nat.gcd_eq_left hdvd
    rw [hcop.gcd_eq_one] at hg
    omega
  have hle : D + 1 ≤ 1 := Nat.le_of_dvd Nat.zero_lt_one hdvd1
  omega

private theorem pseudoCoherentMap_imp_finiteTypeAlg {A B : CommRingData} (φ : RingHomData A B) :
    IsPseudoCoherentMap φ → IsFiniteTypeAlg φ := by
  rintro ⟨P, ι, π, hcomp, ⟨r, g, hgen⟩, hsurj, _⟩
  refine ⟨r, fun i => π.toFun (g i), fun b => ?_⟩
  rcases hsurj b with ⟨p, rfl⟩
  have hmap : ∀ q, IsInSubalg ι g q → IsInSubalg φ (fun i => π.toFun (g i)) (π.toFun q) := by
    intro q hq
    induction hq with
    | ofBase a =>
      rw [hcomp a]
      exact IsInSubalg.ofBase a
    | ofGen i =>
      exact IsInSubalg.ofGen i
    | add _ _ ih₁ ih₂ =>
      rw [π.map_add]
      exact IsInSubalg.add ih₁ ih₂
    | mul _ _ ih₁ ih₂ =>
      rw [π.map_mul]
      exact IsInSubalg.mul ih₁ ih₂
  exact hmap p (hgen p)

theorem not_pseudoCoherentMap_intToRat : ¬ IsPseudoCoherentMap intToRat :=
  fun h => not_finiteType_intToRat (pseudoCoherentMap_imp_finiteTypeAlg intToRat h)

theorem not_perfectMap_intToRat : ¬ IsPerfectMap intToRat :=
  fun h => not_pseudoCoherentMap_intToRat h.1

end OMA.P_mo_135799

theorem OMA.solution : type_of% @OMA.S_mo_135799.main :=
  ⟨⟨OMA.P_mo_135799.noetherian_fg_pseudoCoherent,
    OMA.P_mo_135799.finiteTypeNoetherianPres_imp_pseudoCoherent⟩,
   ⟨OMA.P_mo_135799.perfect_imp_finiteTorDim,
    OMA.P_mo_135799.finiteTypeNoetherianPres_tor_iff_perfect⟩,
   ⟨OMA.P_mo_135799.isNoetherian_int,
    OMA.P_mo_135799.isNoetherian_rat,
    OMA.P_mo_135799.isFlat_rat_over_int,
    OMA.P_mo_135799.hasFiniteTorDim_intToRat,
    OMA.P_mo_135799.not_finiteType_intToRat,
    OMA.P_mo_135799.not_pseudoCoherentMap_intToRat,
    OMA.P_mo_135799.not_perfectMap_intToRat⟩⟩
