import OMAStatements.S_mo_432288

open OMA.S_mo_432288

namespace OMA.P_mo_432288

/-! ## Helper lemmas for `ModObj` and `AlgAction` -/

private theorem mod_add_zero {R : CommRingObj} (M : ModObj R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_left_cancel {R : CommRingObj} (M : ModObj R) {c x y : M.carrier}
    (h : M.add c x = M.add c y) : x = y := by
  have h1 := congrArg (M.add (M.neg c)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem modHom_map_zero {R : CommRingObj} {M N : ModObj R} (f : ModHom M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, mod_add_zero N]
  exact mod_add_left_cancel N h

private theorem mod_smul_zero {R : CommRingObj} (M : ModObj R) (r : R.carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, mod_add_zero M]
  exact mod_add_left_cancel M h

private theorem act_left_cancel {k A : CommRingObj} {ι : AlgHom k A} (act : AlgAction k A ι)
    {c g1 g2 : act.G} (h : act.mul c g1 = act.mul c g2) : g1 = g2 := by
  have h1 := congrArg (act.mul (act.inv c)) h
  rw [← act.mul_assoc, ← act.mul_assoc, act.inv_mul_cancel, act.one_mul, act.one_mul] at h1
  exact h1

private theorem act_inv_mul {k A : CommRingObj} {ι : AlgHom k A} (act : AlgAction k A ι)
    (g1 g2 : act.G) : act.inv (act.mul g1 g2) = act.mul (act.inv g2) (act.inv g1) := by
  apply act_left_cancel act (c := act.mul g1 g2)
  rw [act.mul_inv_cancel, act.mul_assoc, ← act.mul_assoc g2 (act.inv g2), act.mul_inv_cancel,
    act.one_mul, act.mul_inv_cancel]

private theorem pull_inv_cancel1 {k A : CommRingObj} {ι : AlgHom k A} (act : AlgAction k A ι)
    (g : act.G) (a : A.carrier) :
    (act.pull g).toFun ((act.pull (act.inv g)).toFun a) = a := by
  rw [← act.pull_mul (act.inv g) g a, act.inv_mul_cancel, act.pull_one]

private theorem pull_inv_cancel2 {k A : CommRingObj} {ι : AlgHom k A} (act : AlgAction k A ι)
    (g : act.G) (a : A.carrier) :
    (act.pull (act.inv g)).toFun ((act.pull g).toFun a) = a := by
  rw [← act.pull_mul g (act.inv g) a, act.mul_inv_cancel, act.pull_one]

/-! ## Part 1: Canonical `G`-linearization on Kähler differentials `Ω^1_{A/k}` -/

private theorem part1_linearization (k A : CommRingObj) (ι : AlgHom k A)
    (Ω : KahlerDiff k A ι) (act : AlgAction k A ι)
    (pb : ∀ g : act.G, BaseChange (act.pull g) Ω.mod) :
    ∃ (φ : ∀ g : act.G, ModHom Ω.mod (pb g).mod)
      (ψ : ∀ g : act.G, ModHom (pb g).mod Ω.mod),
      (∀ g ω, (ψ g).toFun ((φ g).toFun ω) = ω) ∧
      (∀ g z, (φ g).toFun ((ψ g).toFun z) = z) ∧
      (∀ g a, (ψ g).toFun ((pb g).unit.toFun (Ω.d.toFun a)) =
        Ω.d.toFun ((act.pull g).toFun a)) ∧
      (∀ g a, (φ g).toFun (Ω.d.toFun a) =
        (pb g).unit.toFun (Ω.d.toFun ((act.pull (act.inv g)).toFun a))) ∧
      (∀ ω, (ψ act.one).toFun ((pb act.one).unit.toFun ω) = ω) ∧
      (∀ ω, (φ act.one).toFun ω = (pb act.one).unit.toFun ω) ∧
      (∀ g1 g2 ω,
        (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.toFun ω) =
          (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun ((pb g1).unit.toFun ω)))) ∧
      (∀ g1 g2 ω,
        (φ (act.mul g1 g2)).toFun ω =
          (cocyclePullback act pb g1 g2 (φ g1)).toFun ((φ g2).toFun ω)) ∧
      (∀ g (ψ' : ModHom (pb g).mod Ω.mod),
        (∀ a, ψ'.toFun ((pb g).unit.toFun (Ω.d.toFun a)) = Ω.d.toFun ((act.pull g).toFun a)) →
        ∀ z, ψ'.toFun z = (ψ g).toFun z) ∧
      (∀ g (φ' : ModHom Ω.mod (pb g).mod),
        (∀ ω, (ψ g).toFun (φ'.toFun ω) = ω) →
        ∀ ω, φ'.toFun ω = (φ g).toFun ω) := by
  let derivPull : ∀ g : act.G, KDeriv k A ι (restrictMod (act.pull g) Ω.mod) := fun g => {
    toFun := fun a => Ω.d.toFun ((act.pull g).toFun a)
    map_add := fun a b => by rw [(act.pull g).map_add, Ω.d.map_add]; rfl
    map_mul := fun a b => by rw [(act.pull g).map_mul, Ω.d.map_mul]; rfl
    map_base := fun c => by rw [act.pull_base, Ω.d.map_base]; rfl
  }
  let ψ : ∀ g : act.G, ModHom (pb g).mod Ω.mod := fun g =>
    (pb g).lift Ω.mod (Ω.lift (restrictMod (act.pull g) Ω.mod) (derivPull g))
  let derivInv : ∀ g : act.G, KDeriv k A ι (pb g).mod := fun g => {
    toFun := fun a => (pb g).unit.toFun (Ω.d.toFun ((act.pull (act.inv g)).toFun a))
    map_add := fun a b => by
      rw [(act.pull (act.inv g)).map_add, Ω.d.map_add, (pb g).unit.map_add]; rfl
    map_mul := fun a b => by
      rw [(act.pull (act.inv g)).map_mul, Ω.d.map_mul, (pb g).unit.map_add,
        (pb g).unit.map_smul, (pb g).unit.map_smul]
      change (pb g).mod.add
        ((pb g).mod.smul ((act.pull g).toFun ((act.pull (act.inv g)).toFun a)) _)
        ((pb g).mod.smul ((act.pull g).toFun ((act.pull (act.inv g)).toFun b)) _) = _
      rw [pull_inv_cancel1 act g a, pull_inv_cancel1 act g b]
    map_base := fun c => by
      rw [act.pull_base, Ω.d.map_base]
      exact modHom_map_zero (pb g).unit
  }
  let φ : ∀ g : act.G, ModHom Ω.mod (pb g).mod := fun g =>
    Ω.lift (pb g).mod (derivInv g)
  have hψ_d : ∀ g a, (ψ g).toFun ((pb g).unit.toFun (Ω.d.toFun a)) =
      Ω.d.toFun ((act.pull g).toFun a) := fun g a => by
    simp only [ψ, derivPull]
    rw [(pb g).lift_comp, Ω.lift_comp]
  have hφ_d : ∀ g a, (φ g).toFun (Ω.d.toFun a) =
      (pb g).unit.toFun (Ω.d.toFun ((act.pull (act.inv g)).toFun a)) := fun g a => by
    simp only [φ, derivInv]
    rw [Ω.lift_comp]
  have hψφ : ∀ g ω, (ψ g).toFun ((φ g).toFun ω) = ω := by
    intro g ω
    let comp : ModHom Ω.mod Ω.mod := {
      toFun := fun x => (ψ g).toFun ((φ g).toFun x)
      map_add := fun x y => by rw [(φ g).map_add, (ψ g).map_add]
      map_smul := fun r x => by rw [(φ g).map_smul, (ψ g).map_smul]
    }
    let idM : ModHom Ω.mod Ω.mod := {
      toFun := fun x => x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have h1 := Ω.lift_uniq Ω.mod Ω.d comp (fun a => by
      change (ψ g).toFun ((φ g).toFun (Ω.d.toFun a)) = Ω.d.toFun a
      rw [hφ_d, hψ_d, pull_inv_cancel1 act g a]) ω
    have h2 := Ω.lift_uniq Ω.mod Ω.d idM (fun _ => rfl) ω
    exact h1.trans h2.symm
  have hφψ : ∀ g z, (φ g).toFun ((ψ g).toFun z) = z := by
    intro g z
    let comp : ModHom (pb g).mod (pb g).mod := {
      toFun := fun x => (φ g).toFun ((ψ g).toFun x)
      map_add := fun x y => by rw [(ψ g).map_add, (φ g).map_add]
      map_smul := fun r x => by rw [(ψ g).map_smul, (φ g).map_smul]
    }
    let idP : ModHom (pb g).mod (pb g).mod := {
      toFun := fun x => x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have honUnit : ∀ ω, (φ g).toFun ((ψ g).toFun ((pb g).unit.toFun ω)) = (pb g).unit.toFun ω := by
      intro ω
      let lhs : ModHom Ω.mod (restrictMod (act.pull g) (pb g).mod) := {
        toFun := fun x => (φ g).toFun ((ψ g).toFun ((pb g).unit.toFun x))
        map_add := fun x y =>
          (congrArg (fun z => (φ g).toFun ((ψ g).toFun z)) ((pb g).unit.map_add x y)).trans
            ((congrArg (φ g).toFun ((ψ g).map_add _ _)).trans ((φ g).map_add _ _))
        map_smul := fun r x =>
          (congrArg (fun z => (φ g).toFun ((ψ g).toFun z)) ((pb g).unit.map_smul r x)).trans
            ((congrArg (φ g).toFun ((ψ g).map_smul _ _)).trans ((φ g).map_smul _ _))
      }
      let D : KDeriv k A ι (restrictMod (act.pull g) (pb g).mod) := {
        toFun := fun a => (pb g).unit.toFun (Ω.d.toFun a)
        map_add := fun a b => by rw [Ω.d.map_add, (pb g).unit.map_add]
        map_mul := fun a b => by
          rw [Ω.d.map_mul, (pb g).unit.map_add, (pb g).unit.map_smul, (pb g).unit.map_smul]
        map_base := fun c => by rw [Ω.d.map_base]; exact modHom_map_zero (pb g).unit
      }
      have h1 := Ω.lift_uniq (restrictMod (act.pull g) (pb g).mod) D lhs (fun a => by
        change (φ g).toFun ((ψ g).toFun ((pb g).unit.toFun (Ω.d.toFun a))) =
          (pb g).unit.toFun (Ω.d.toFun a)
        rw [hψ_d, hφ_d, pull_inv_cancel2 act g a]) ω
      have h2 := Ω.lift_uniq (restrictMod (act.pull g) (pb g).mod) D (pb g).unit (fun _ => rfl) ω
      exact h1.trans h2.symm
    have h1 := (pb g).lift_uniq (pb g).mod (pb g).unit comp honUnit z
    have h2 := (pb g).lift_uniq (pb g).mod (pb g).unit idP (fun _ => rfl) z
    exact h1.trans h2.symm
  have hunit_ψ : ∀ ω, (ψ act.one).toFun ((pb act.one).unit.toFun ω) = ω := by
    intro ω
    let lhs : ModHom Ω.mod Ω.mod := {
      toFun := fun x => (ψ act.one).toFun ((pb act.one).unit.toFun x)
      map_add := fun x y =>
        (congrArg (ψ act.one).toFun ((pb act.one).unit.map_add x y)).trans ((ψ act.one).map_add _ _)
      map_smul := fun r x =>
        (congrArg (ψ act.one).toFun ((pb act.one).unit.map_smul r x)).trans
          ((congrArg (fun a => (ψ act.one).toFun ((pb act.one).mod.smul a ((pb act.one).unit.toFun x)))
              (act.pull_one r)).trans
            ((ψ act.one).map_smul r ((pb act.one).unit.toFun x)))
    }
    let idM : ModHom Ω.mod Ω.mod := {
      toFun := fun x => x
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have h1 := Ω.lift_uniq Ω.mod Ω.d lhs (fun a => by
      change (ψ act.one).toFun ((pb act.one).unit.toFun (Ω.d.toFun a)) = Ω.d.toFun a
      rw [hψ_d, act.pull_one]) ω
    have h2 := Ω.lift_uniq Ω.mod Ω.d idM (fun _ => rfl) ω
    exact h1.trans h2.symm
  have hunit_φ : ∀ ω, (φ act.one).toFun ω = (pb act.one).unit.toFun ω := fun ω =>
    (congrArg (φ act.one).toFun (hunit_ψ ω).symm).trans (hφψ act.one ((pb act.one).unit.toFun ω))
  have hcoc_ψ : ∀ g1 g2 ω,
      (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.toFun ω) =
        (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun ((pb g1).unit.toFun ω))) := by
    intro g1 g2 ω
    let M := restrictMod (act.pull (act.mul g1 g2)) Ω.mod
    let lhs : ModHom Ω.mod M := {
      toFun := fun x => (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.toFun x)
      map_add := fun x y =>
        (congrArg (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.map_add x y)).trans
          ((ψ (act.mul g1 g2)).map_add _ _)
      map_smul := fun r x =>
        (congrArg (ψ (act.mul g1 g2)).toFun ((pb (act.mul g1 g2)).unit.map_smul r x)).trans
          ((ψ (act.mul g1 g2)).map_smul _ _)
    }
    let rhs : ModHom Ω.mod M := {
      toFun := fun x => (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun ((pb g1).unit.toFun x)))
      map_add := fun x y =>
        (congrArg (fun z => (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun z)))
            ((pb g1).unit.map_add x y)).trans
          ((congrArg (fun z => (ψ g2).toFun ((pb g2).unit.toFun z)) ((ψ g1).map_add _ _)).trans
            ((congrArg (ψ g2).toFun ((pb g2).unit.map_add _ _)).trans ((ψ g2).map_add _ _)))
      map_smul := fun r x =>
        (congrArg (fun z => (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun z)))
            ((pb g1).unit.map_smul r x)).trans
          ((congrArg (fun z => (ψ g2).toFun ((pb g2).unit.toFun z))
              ((ψ g1).map_smul ((act.pull g1).toFun r) ((pb g1).unit.toFun x))).trans
            ((congrArg (ψ g2).toFun ((pb g2).unit.map_smul ((act.pull g1).toFun r) _)).trans
              (((ψ g2).map_smul ((act.pull g2).toFun ((act.pull g1).toFun r)) _).trans
                (congrArg (fun a => Ω.mod.smul a _) (act.pull_mul g1 g2 r).symm))))
    }
    have h1 := Ω.lift_uniq M (derivPull (act.mul g1 g2)) lhs (fun a => hψ_d (act.mul g1 g2) a) ω
    have h2 := Ω.lift_uniq M (derivPull (act.mul g1 g2)) rhs (fun a => by
      change (ψ g2).toFun ((pb g2).unit.toFun ((ψ g1).toFun ((pb g1).unit.toFun (Ω.d.toFun a)))) =
        Ω.d.toFun ((act.pull (act.mul g1 g2)).toFun a)
      rw [hψ_d g1 a, hψ_d g2, ← act.pull_mul g1 g2 a]) ω
    exact h1.trans h2.symm
  have hcoc_φ : ∀ g1 g2 ω,
      (φ (act.mul g1 g2)).toFun ω =
        (cocyclePullback act pb g1 g2 (φ g1)).toFun ((φ g2).toFun ω) := by
    intro g1 g2 ω
    let rhs : ModHom Ω.mod (pb (act.mul g1 g2)).mod := {
      toFun := fun x => (cocyclePullback act pb g1 g2 (φ g1)).toFun ((φ g2).toFun x)
      map_add := fun x y => by rw [(φ g2).map_add, (cocyclePullback act pb g1 g2 (φ g1)).map_add]
      map_smul := fun r x => by rw [(φ g2).map_smul, (cocyclePullback act pb g1 g2 (φ g1)).map_smul]
    }
    have h1 := Ω.lift_uniq (pb (act.mul g1 g2)).mod (derivInv (act.mul g1 g2)) (φ (act.mul g1 g2))
      (fun a => hφ_d (act.mul g1 g2) a) ω
    have h2 := Ω.lift_uniq (pb (act.mul g1 g2)).mod (derivInv (act.mul g1 g2)) rhs (fun a => by
      change (cocyclePullback act pb g1 g2 (φ g1)).toFun ((φ g2).toFun (Ω.d.toFun a)) =
        (pb (act.mul g1 g2)).unit.toFun (Ω.d.toFun ((act.pull (act.inv (act.mul g1 g2))).toFun a))
      rw [hφ_d g2 a]
      simp only [cocyclePullback]
      rw [(pb g2).lift_comp]
      change ((pb g1).lift (restrictMod (act.pull g2) (pb (act.mul g1 g2)).mod) _).toFun
          ((φ g1).toFun (Ω.d.toFun ((act.pull (act.inv g2)).toFun a))) = _
      rw [hφ_d g1, (pb g1).lift_comp]
      exact congrArg (fun b => (pb (act.mul g1 g2)).unit.toFun (Ω.d.toFun b))
        ((act.pull_mul (act.inv g2) (act.inv g1) a).symm.trans
          (congrArg (fun g => (act.pull g).toFun a) (act_inv_mul act g1 g2).symm))) ω
    exact h1.trans h2.symm
  refine ⟨φ, ψ, hψφ, hφψ, hψ_d, hφ_d, hunit_ψ, hunit_φ, hcoc_ψ, hcoc_φ, ?_, ?_⟩
  · intro g ψ' hψ' z
    let comp' : ModHom Ω.mod (restrictMod (act.pull g) Ω.mod) := {
      toFun := fun x => ψ'.toFun ((pb g).unit.toFun x)
      map_add := fun x y =>
        (congrArg ψ'.toFun ((pb g).unit.map_add x y)).trans (ψ'.map_add _ _)
      map_smul := fun r x =>
        (congrArg ψ'.toFun ((pb g).unit.map_smul r x)).trans (ψ'.map_smul _ _)
    }
    have honUnit : ∀ ω, ψ'.toFun ((pb g).unit.toFun ω) =
        (Ω.lift (restrictMod (act.pull g) Ω.mod) (derivPull g)).toFun ω := fun ω =>
      Ω.lift_uniq (restrictMod (act.pull g) Ω.mod) (derivPull g) comp' hψ' ω
    exact (pb g).lift_uniq Ω.mod (Ω.lift (restrictMod (act.pull g) Ω.mod) (derivPull g)) ψ' honUnit z
  · intro g φ' hφ' ω
    calc φ'.toFun ω = (φ g).toFun ((ψ g).toFun (φ'.toFun ω)) := (hφψ g (φ'.toFun ω)).symm
      _ = (φ g).toFun ω := by rw [hφ' ω]

/-! ## Part 2: Shearing-automorphism / relative-differentials construction on `G × X` -/

private theorem part2_shearing (k H A B : CommRingObj) (ιA : AlgHom k A) (ιH : AlgHom H B)
    (pr σ : AlgHom A B) (Ψ Ψinv : AlgHom B B)
    (hΨ_inv1 : ∀ b, Ψ.toFun (Ψinv.toFun b) = b)
    (hΨ_inv2 : ∀ b, Ψinv.toFun (Ψ.toFun b) = b)
    (hΨ_H : ∀ h, Ψ.toFun (ιH.toFun h) = ιH.toFun h)
    (hΨ_pr : ∀ a, Ψ.toFun (pr.toFun a) = σ.toFun a)
    (hpr_k : ∀ c, ∃ h, pr.toFun (ιA.toFun c) = ιH.toFun h)
    (ΩA : KahlerDiff k A ιA) (ΩBH : KahlerDiff H B ιH)
    (pbPr : BaseChange pr ΩA.mod) (pbSig : BaseChange σ ΩA.mod)
    (bcInv : ModHom ΩBH.mod pbPr.mod)
    (hbc1 : ∀ a, bcInv.toFun (ΩBH.d.toFun (pr.toFun a)) = pbPr.unit.toFun (ΩA.d.toFun a))
    (hbc2 : ∀ w, (pbPr.lift ΩBH.mod (ΩA.lift (restrictMod pr ΩBH.mod) {
        toFun := fun a => ΩBH.d.toFun (pr.toFun a)
        map_add := fun a b => by rw [pr.map_add, ΩBH.d.map_add]; rfl
        map_mul := fun a b => by rw [pr.map_mul, ΩBH.d.map_mul]; rfl
        map_base := fun c => by rcases hpr_k c with ⟨h, hh⟩; rw [hh, ΩBH.d.map_base]; rfl
      })).toFun (bcInv.toFun w) = w) :
    ∃ (φ : ModHom pbPr.mod pbSig.mod) (φInv : ModHom pbSig.mod pbPr.mod),
      (∀ x, φInv.toFun (φ.toFun x) = x) ∧
      (∀ y, φ.toFun (φInv.toFun y) = y) ∧
      (∀ a, φInv.toFun (pbSig.unit.toFun (ΩA.d.toFun a)) =
        bcInv.toFun (ΩBH.d.toFun (σ.toFun a))) := by
  have hΨinv_H : ∀ h, Ψinv.toFun (ιH.toFun h) = ιH.toFun h := fun h =>
    (congrArg Ψinv.toFun (hΨ_H h).symm).trans (hΨ_inv2 (ιH.toFun h))
  have hΨinv_sig : ∀ a, Ψinv.toFun (σ.toFun a) = pr.toFun a := fun a => by
    rw [← hΨ_pr a, hΨ_inv2]
  have hsig_k : ∀ c, ∃ h, σ.toFun (ιA.toFun c) = ιH.toFun h := fun c => by
    rcases hpr_k c with ⟨h, hh⟩
    exact ⟨h, by rw [← hΨ_pr, hh, hΨ_H]⟩
  let D_pr : KDeriv k A ιA (restrictMod pr ΩBH.mod) := {
    toFun := fun a => ΩBH.d.toFun (pr.toFun a)
    map_add := fun a b => by rw [pr.map_add, ΩBH.d.map_add]; rfl
    map_mul := fun a b => by rw [pr.map_mul, ΩBH.d.map_mul]; rfl
    map_base := fun c => by rcases hpr_k c with ⟨h, hh⟩; rw [hh, ΩBH.d.map_base]; rfl
  }
  let bc : ModHom pbPr.mod ΩBH.mod :=
    pbPr.lift ΩBH.mod (ΩA.lift (restrictMod pr ΩBH.mod) D_pr)
  have hbc_bcInv : ∀ w, bc.toFun (bcInv.toFun w) = w := hbc2
  have hbcInv_bc : ∀ x, bcInv.toFun (bc.toFun x) = x := by
    intro x
    let comp : ModHom pbPr.mod pbPr.mod := {
      toFun := fun z => bcInv.toFun (bc.toFun z)
      map_add := fun z1 z2 => by rw [bc.map_add, bcInv.map_add]
      map_smul := fun r z => by rw [bc.map_smul, bcInv.map_smul]
    }
    let idP : ModHom pbPr.mod pbPr.mod := {
      toFun := fun z => z
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have honUnit : ∀ ω, bcInv.toFun (bc.toFun (pbPr.unit.toFun ω)) = pbPr.unit.toFun ω := by
      intro ω
      let lhs : ModHom ΩA.mod (restrictMod pr pbPr.mod) := {
        toFun := fun u => bcInv.toFun (bc.toFun (pbPr.unit.toFun u))
        map_add := fun u1 u2 =>
          (congrArg (fun z => bcInv.toFun (bc.toFun z)) (pbPr.unit.map_add u1 u2)).trans
            ((congrArg bcInv.toFun (bc.map_add _ _)).trans (bcInv.map_add _ _))
        map_smul := fun r u =>
          (congrArg (fun z => bcInv.toFun (bc.toFun z)) (pbPr.unit.map_smul r u)).trans
            ((congrArg bcInv.toFun (bc.map_smul _ _)).trans (bcInv.map_smul _ _))
      }
      let D : KDeriv k A ιA (restrictMod pr pbPr.mod) := {
        toFun := fun a => pbPr.unit.toFun (ΩA.d.toFun a)
        map_add := fun a b => by rw [ΩA.d.map_add, pbPr.unit.map_add]
        map_mul := fun a b => by
          rw [ΩA.d.map_mul, pbPr.unit.map_add, pbPr.unit.map_smul, pbPr.unit.map_smul]
        map_base := fun c => by rw [ΩA.d.map_base]; exact modHom_map_zero pbPr.unit
      }
      have h1 := ΩA.lift_uniq (restrictMod pr pbPr.mod) D lhs (fun a => by
        change bcInv.toFun (bc.toFun (pbPr.unit.toFun (ΩA.d.toFun a))) =
          pbPr.unit.toFun (ΩA.d.toFun a)
        simp only [bc, D_pr]
        rw [pbPr.lift_comp, ΩA.lift_comp, hbc1]) ω
      have h2 := ΩA.lift_uniq (restrictMod pr pbPr.mod) D pbPr.unit (fun _ => rfl) ω
      exact h1.trans h2.symm
    exact (pbPr.lift_uniq pbPr.mod pbPr.unit comp honUnit x).trans
      (pbPr.lift_uniq pbPr.mod pbPr.unit idP (fun _ => rfl) x).symm
  -- Relative differential map η : σ* ΩA → ΩBH
  let D_sig : KDeriv k A ιA (restrictMod σ ΩBH.mod) := {
    toFun := fun a => ΩBH.d.toFun (σ.toFun a)
    map_add := fun a b => by rw [σ.map_add, ΩBH.d.map_add]; rfl
    map_mul := fun a b => by rw [σ.map_mul, ΩBH.d.map_mul]; rfl
    map_base := fun c => by rcases hsig_k c with ⟨h, hh⟩; rw [hh, ΩBH.d.map_base]; rfl
  }
  let η : ModHom pbSig.mod ΩBH.mod :=
    pbSig.lift ΩBH.mod (ΩA.lift (restrictMod σ ΩBH.mod) D_sig)
  -- Canonical shearing map uΨ : pr* ΩA → Ψ_*(σ* ΩA)
  let uΨ : ModHom pbPr.mod (restrictMod Ψ pbSig.mod) :=
    pbPr.lift (restrictMod Ψ pbSig.mod) {
      toFun := pbSig.unit.toFun
      map_add := pbSig.unit.map_add
      map_smul := fun r ω => by
        change pbSig.unit.toFun (ΩA.mod.smul r ω) =
          pbSig.mod.smul (Ψ.toFun (pr.toFun r)) (pbSig.unit.toFun ω)
        rw [hΨ_pr r]
        exact pbSig.unit.map_smul r ω
    }
  -- Inverse ηInv : ΩBH → σ* ΩA lifting b ↦ uΨ (bcInv (d_{B/H}(Ψ⁻¹ b)))
  let D_shear : KDeriv H B ιH pbSig.mod := {
    toFun := fun b => uΨ.toFun (bcInv.toFun (ΩBH.d.toFun (Ψinv.toFun b)))
    map_add := fun b1 b2 => by
      rw [Ψinv.map_add, ΩBH.d.map_add, bcInv.map_add, uΨ.map_add]; rfl
    map_mul := fun b1 b2 => by
      rw [Ψinv.map_mul, ΩBH.d.map_mul, bcInv.map_add, bcInv.map_smul, bcInv.map_smul,
        uΨ.map_add, uΨ.map_smul, uΨ.map_smul]
      change pbSig.mod.add
        (pbSig.mod.smul (Ψ.toFun (Ψinv.toFun b1)) _)
        (pbSig.mod.smul (Ψ.toFun (Ψinv.toFun b2)) _) = _
      rw [hΨ_inv1 b1, hΨ_inv1 b2]
    map_base := fun h => by
      rw [hΨinv_H h, ΩBH.d.map_base, modHom_map_zero bcInv, modHom_map_zero uΨ]; rfl
  }
  let ηInv : ModHom ΩBH.mod pbSig.mod := ΩBH.lift pbSig.mod D_shear
  have hηInv_η : ∀ y, ηInv.toFun (η.toFun y) = y := by
    intro y
    let comp : ModHom pbSig.mod pbSig.mod := {
      toFun := fun z => ηInv.toFun (η.toFun z)
      map_add := fun z1 z2 => by rw [η.map_add, ηInv.map_add]
      map_smul := fun r z => by rw [η.map_smul, ηInv.map_smul]
    }
    let idS : ModHom pbSig.mod pbSig.mod := {
      toFun := fun z => z
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have honUnit : ∀ ω, ηInv.toFun (η.toFun (pbSig.unit.toFun ω)) = pbSig.unit.toFun ω := by
      intro ω
      let lhs : ModHom ΩA.mod (restrictMod σ pbSig.mod) := {
        toFun := fun u => ηInv.toFun (η.toFun (pbSig.unit.toFun u))
        map_add := fun u1 u2 =>
          (congrArg (fun z => ηInv.toFun (η.toFun z)) (pbSig.unit.map_add u1 u2)).trans
            ((congrArg ηInv.toFun (η.map_add _ _)).trans (ηInv.map_add _ _))
        map_smul := fun r u =>
          (congrArg (fun z => ηInv.toFun (η.toFun z)) (pbSig.unit.map_smul r u)).trans
            ((congrArg ηInv.toFun (η.map_smul _ _)).trans (ηInv.map_smul _ _))
      }
      let D : KDeriv k A ιA (restrictMod σ pbSig.mod) := {
        toFun := fun a => pbSig.unit.toFun (ΩA.d.toFun a)
        map_add := fun a b => by rw [ΩA.d.map_add, pbSig.unit.map_add]
        map_mul := fun a b => by
          rw [ΩA.d.map_mul, pbSig.unit.map_add, pbSig.unit.map_smul, pbSig.unit.map_smul]
        map_base := fun c => by rw [ΩA.d.map_base]; exact modHom_map_zero pbSig.unit
      }
      have h1 := ΩA.lift_uniq (restrictMod σ pbSig.mod) D lhs (fun a => by
        change ηInv.toFun (η.toFun (pbSig.unit.toFun (ΩA.d.toFun a))) =
          pbSig.unit.toFun (ΩA.d.toFun a)
        simp only [η, D_sig, ηInv, D_shear]
        rw [pbSig.lift_comp, ΩA.lift_comp, ΩBH.lift_comp]
        change uΨ.toFun (bcInv.toFun (ΩBH.d.toFun (Ψinv.toFun (σ.toFun a)))) =
          pbSig.unit.toFun (ΩA.d.toFun a)
        rw [hΨinv_sig a, hbc1 a]
        exact pbPr.lift_comp (restrictMod Ψ pbSig.mod) _ (ΩA.d.toFun a)) ω
      have h2 := ΩA.lift_uniq (restrictMod σ pbSig.mod) D pbSig.unit (fun _ => rfl) ω
      exact h1.trans h2.symm
    exact (pbSig.lift_uniq pbSig.mod pbSig.unit comp honUnit y).trans
      (pbSig.lift_uniq pbSig.mod pbSig.unit idS (fun _ => rfl) y).symm
  -- Differential of Ψ : ΩBH → Ψ_* ΩBH
  let dΨ : ModHom ΩBH.mod (restrictMod Ψ ΩBH.mod) :=
    ΩBH.lift (restrictMod Ψ ΩBH.mod) {
      toFun := fun b => ΩBH.d.toFun (Ψ.toFun b)
      map_add := fun b1 b2 => by rw [Ψ.map_add, ΩBH.d.map_add]; rfl
      map_mul := fun b1 b2 => by rw [Ψ.map_mul, ΩBH.d.map_mul]; rfl
      map_base := fun h => by rw [hΨ_H h, ΩBH.d.map_base]; rfl
    }
  have hη_uΨ_bc : ∀ x, η.toFun (uΨ.toFun x) = dΨ.toFun (bc.toFun x) := by
    intro x
    let lhs : ModHom pbPr.mod (restrictMod Ψ ΩBH.mod) := {
      toFun := fun z => η.toFun (uΨ.toFun z)
      map_add := fun z1 z2 => (congrArg η.toFun (uΨ.map_add z1 z2)).trans (η.map_add _ _)
      map_smul := fun r z => by rw [uΨ.map_smul]; exact η.map_smul (Ψ.toFun r) (uΨ.toFun z)
    }
    let rhs : ModHom pbPr.mod (restrictMod Ψ ΩBH.mod) := {
      toFun := fun z => dΨ.toFun (bc.toFun z)
      map_add := fun z1 z2 => by rw [bc.map_add, dΨ.map_add]
      map_smul := fun r z => by rw [bc.map_smul, dΨ.map_smul]
    }
    let g : ModHom ΩA.mod (restrictMod pr (restrictMod Ψ ΩBH.mod)) := {
      toFun := fun ω => η.toFun (pbSig.unit.toFun ω)
      map_add := fun u1 u2 =>
        (congrArg η.toFun (pbSig.unit.map_add u1 u2)).trans (η.map_add _ _)
      map_smul := fun r u => by
        change η.toFun (pbSig.unit.toFun (ΩA.mod.smul r u)) =
          ΩBH.mod.smul (Ψ.toFun (pr.toFun r)) (η.toFun (pbSig.unit.toFun u))
        rw [hΨ_pr r, pbSig.unit.map_smul]; exact η.map_smul (σ.toFun r) (pbSig.unit.toFun u)
    }
    have h1 := pbPr.lift_uniq (restrictMod Ψ ΩBH.mod) g lhs (fun ω => by
      change η.toFun (uΨ.toFun (pbPr.unit.toFun ω)) = η.toFun (pbSig.unit.toFun ω)
      simp only [uΨ]; rw [pbPr.lift_comp]) x
    have h2 := pbPr.lift_uniq (restrictMod Ψ ΩBH.mod) g rhs (fun ω => by
      let lhs2 : ModHom ΩA.mod (restrictMod pr (restrictMod Ψ ΩBH.mod)) := {
        toFun := fun u => dΨ.toFun (bc.toFun (pbPr.unit.toFun u))
        map_add := fun u1 u2 =>
          (congrArg (fun z => dΨ.toFun (bc.toFun z)) (pbPr.unit.map_add u1 u2)).trans
            ((congrArg dΨ.toFun (bc.map_add _ _)).trans (dΨ.map_add _ _))
        map_smul := fun r u =>
          (congrArg (fun z => dΨ.toFun (bc.toFun z)) (pbPr.unit.map_smul r u)).trans
            ((congrArg dΨ.toFun (bc.map_smul (pr.toFun r) (pbPr.unit.toFun u))).trans
              (dΨ.map_smul (pr.toFun r) (bc.toFun (pbPr.unit.toFun u))))
      }
      let D2 : KDeriv k A ιA (restrictMod pr (restrictMod Ψ ΩBH.mod)) := {
        toFun := fun a => ΩBH.d.toFun (σ.toFun a)
        map_add := fun a b => by rw [σ.map_add, ΩBH.d.map_add]; rfl
        map_mul := fun a b => by
          rw [σ.map_mul, ΩBH.d.map_mul]
          change ΩBH.mod.add (ΩBH.mod.smul (σ.toFun a) _) (ΩBH.mod.smul (σ.toFun b) _) =
            ΩBH.mod.add (ΩBH.mod.smul (Ψ.toFun (pr.toFun a)) _)
              (ΩBH.mod.smul (Ψ.toFun (pr.toFun b)) _)
          rw [hΨ_pr a, hΨ_pr b]
        map_base := fun c => by rcases hsig_k c with ⟨h, hh⟩; rw [hh, ΩBH.d.map_base]; rfl
      }
      have ha := ΩA.lift_uniq (restrictMod pr (restrictMod Ψ ΩBH.mod)) D2 lhs2 (fun a => by
        change dΨ.toFun (bc.toFun (pbPr.unit.toFun (ΩA.d.toFun a))) = ΩBH.d.toFun (σ.toFun a)
        simp only [bc, D_pr, dΨ]
        rw [pbPr.lift_comp, ΩA.lift_comp, ΩBH.lift_comp]
        exact congrArg ΩBH.d.toFun (hΨ_pr a)) ω
      have hb := ΩA.lift_uniq (restrictMod pr (restrictMod Ψ ΩBH.mod)) D2 g (fun a => by
        change η.toFun (pbSig.unit.toFun (ΩA.d.toFun a)) = ΩBH.d.toFun (σ.toFun a)
        simp only [η, D_sig]; rw [pbSig.lift_comp, ΩA.lift_comp]) ω
      exact ha.trans hb.symm) x
    exact h1.trans h2.symm
  have hη_ηInv : ∀ w, η.toFun (ηInv.toFun w) = w := by
    intro w
    let comp : ModHom ΩBH.mod ΩBH.mod := {
      toFun := fun z => η.toFun (ηInv.toFun z)
      map_add := fun z1 z2 => by rw [ηInv.map_add, η.map_add]
      map_smul := fun r z => by rw [ηInv.map_smul, η.map_smul]
    }
    let idW : ModHom ΩBH.mod ΩBH.mod := {
      toFun := fun z => z
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    have h1 := ΩBH.lift_uniq ΩBH.mod ΩBH.d comp (fun b => by
      change η.toFun (ηInv.toFun (ΩBH.d.toFun b)) = ΩBH.d.toFun b
      simp only [ηInv, D_shear]
      rw [ΩBH.lift_comp, hη_uΨ_bc (bcInv.toFun (ΩBH.d.toFun (Ψinv.toFun b))),
        hbc_bcInv, ΩBH.lift_comp]
      exact congrArg ΩBH.d.toFun (hΨ_inv1 b)) w
    have h2 := ΩBH.lift_uniq ΩBH.mod ΩBH.d idW (fun _ => rfl) w
    exact h1.trans h2.symm
  let φ : ModHom pbPr.mod pbSig.mod := {
    toFun := fun x => ηInv.toFun (bc.toFun x)
    map_add := fun x1 x2 => by rw [bc.map_add, ηInv.map_add]
    map_smul := fun r x => by rw [bc.map_smul, ηInv.map_smul]
  }
  let φInv : ModHom pbSig.mod pbPr.mod := {
    toFun := fun y => bcInv.toFun (η.toFun y)
    map_add := fun y1 y2 => by rw [η.map_add, bcInv.map_add]
    map_smul := fun r y => by rw [η.map_smul, bcInv.map_smul]
  }
  refine ⟨φ, φInv, ?_, ?_, ?_⟩
  · intro x
    change bcInv.toFun (η.toFun (ηInv.toFun (bc.toFun x))) = x
    rw [hη_ηInv, hbcInv_bc]
  · intro y
    change ηInv.toFun (bc.toFun (bcInv.toFun (η.toFun y))) = y
    rw [hbc_bcInv, hηInv_η]
  · intro a
    change bcInv.toFun (η.toFun (pbSig.unit.toFun (ΩA.d.toFun a))) =
      bcInv.toFun (ΩBH.d.toFun (σ.toFun a))
    simp only [η, D_sig]
    rw [pbSig.lift_comp, ΩA.lift_comp]

/-! ## Part 3: Concrete `G_m`-scaling realization on `A^1_K = Spec K[x]` -/

section PolyExample

private theorem bf_add_zero (K : BaseField) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem bf_add_left_cancel (K : BaseField) {c a b : K.carrier}
    (h : K.add c a = K.add c b) : a = b := by
  have h1 := congrArg (K.add (K.neg c)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem bf_mul_one (K : BaseField) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem bf_right_distrib (K : BaseField) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem bf_mul_zero (K : BaseField) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, bf_add_zero K]
  exact bf_add_left_cancel K h

private theorem bf_zero_mul (K : BaseField) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, bf_mul_zero K]

private theorem bf_inv_mul_cancel (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem bf_mul_ne_zero (K : BaseField) {a b : K.carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, bf_inv_mul_cancel K ha, K.one_mul, bf_mul_zero K] at h1
  exact hb h1

private theorem bf_inv_ne_zero (K : BaseField) {a : K.carrier} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, bf_mul_zero K] at h1
  exact K.zero_ne_one h1

private def bfNatCast (K : BaseField) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (bfNatCast K n) K.one

private def bfPow (K : BaseField) (t : K.carrier) : Nat → K.carrier
  | 0 => K.one
  | n + 1 => K.mul t (bfPow K t n)

private theorem bfPow_one (K : BaseField) : ∀ n, bfPow K K.one n = K.one
  | 0 => rfl
  | n + 1 => by simp only [bfPow, K.one_mul, bfPow_one K n]

private theorem bfPow_mul (K : BaseField) (s t : K.carrier) :
    ∀ n, bfPow K (K.mul s t) n = K.mul (bfPow K s n) (bfPow K t n)
  | 0 => by simp only [bfPow, K.one_mul]
  | n + 1 => by
    simp only [bfPow, bfPow_mul K s t n]
    rw [K.mul_assoc s t, ← K.mul_assoc t (bfPow K s n), K.mul_comm t (bfPow K s n),
      K.mul_assoc (bfPow K s n) t, ← K.mul_assoc s (bfPow K s n)]

private theorem bfPow_add (K : BaseField) (t : K.carrier) :
    ∀ m n, bfPow K t (m + n) = K.mul (bfPow K t m) (bfPow K t n)
  | 0, n => by simp only [Nat.zero_add, bfPow, K.one_mul]
  | m + 1, n => by
    rw [Nat.succ_add]
    simp only [bfPow, bfPow_add K t m n, K.mul_assoc]

/-- Finite sum `∑_{i=0}^{n-1} f i` in `K`. -/
private def bfSum (K : BaseField) (f : Nat → K.carrier) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (bfSum K f n) (f n)

private theorem bfSum_zero (K : BaseField) (f : Nat → K.carrier) :
    ∀ n, (∀ i, i < n → f i = K.zero) → bfSum K f n = K.zero
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bfSum]
    rw [bfSum_zero K f n (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n), K.zero_add]

private theorem bfSum_congr (K : BaseField) {f g : Nat → K.carrier} :
    ∀ n, (∀ i, i < n → f i = g i) → bfSum K f n = bfSum K g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [bfSum]
    rw [bfSum_congr K n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem bfSum_add (K : BaseField) (f g : Nat → K.carrier) :
    ∀ n, bfSum K (fun i => K.add (f i) (g i)) n = K.add (bfSum K f n) (bfSum K g n)
  | 0 => (K.zero_add K.zero).symm
  | n + 1 => by
    simp only [bfSum, bfSum_add K f g n]
    rw [K.add_assoc (bfSum K f n), ← K.add_assoc (bfSum K g n) (f n) (g n),
      K.add_comm (bfSum K g n) (f n), K.add_assoc (f n) (bfSum K g n) (g n),
      ← K.add_assoc (bfSum K f n) (f n)]

private theorem bfSum_mul_left (K : BaseField) (c : K.carrier) (f : Nat → K.carrier) :
    ∀ n, K.mul c (bfSum K f n) = bfSum K (fun i => K.mul c (f i)) n
  | 0 => bf_mul_zero K c
  | n + 1 => by simp only [bfSum, K.left_distrib, bfSum_mul_left K c f n]

private theorem bfSum_mul_right (K : BaseField) (f : Nat → K.carrier) (c : K.carrier) :
    ∀ n, K.mul (bfSum K f n) c = bfSum K (fun i => K.mul (f i) c) n
  | 0 => bf_zero_mul K c
  | n + 1 => by simp only [bfSum, bf_right_distrib K, bfSum_mul_right K f c n]

private theorem bfSum_reverse (K : BaseField) (f : Nat → K.carrier) :
    ∀ n, bfSum K (fun i => f (n - i)) (n + 1) = bfSum K f (n + 1)
  | 0 => rfl
  | n + 1 => by
    have hshift : ∀ m (g : Nat → K.carrier),
        bfSum K g (m + 1) = K.add (g 0) (bfSum K (fun i => g (i + 1)) m) := by
      intro m g
      induction m with
      | zero => simp only [bfSum, K.zero_add, bf_add_zero K]
      | succ m ih =>
        change K.add (bfSum K g (m + 1)) (g (m + 1)) =
          K.add (g 0) (K.add (bfSum K (fun i => g (i + 1)) m) (g (m + 1)))
        rw [ih, K.add_assoc]
    rw [hshift (n + 1)]
    have hsub : ∀ i, i < n + 1 → n + 1 - (i + 1) = n - i := fun i _ => Nat.succ_sub_succ n i
    rw [bfSum_congr K (n + 1) (fun i hi => by rw [hsub i hi])]
    rw [bfSum_reverse K f n]
    simp only [Nat.sub_zero, bfSum, K.add_comm]

private theorem bfSum_swap_tri (K : BaseField) (f : Nat → Nat → K.carrier) :
    ∀ n, bfSum K (fun i => bfSum K (fun j => f i j) (n - i + 1)) (n + 1) =
         bfSum K (fun k => bfSum K (fun i => f i (k - i)) (k + 1)) (n + 1)
  | 0 => by simp only [bfSum, Nat.sub_zero, K.zero_add]
  | n + 1 => by
    have hsplit : bfSum K (fun i => bfSum K (fun j => f i j) (n + 1 - i + 1)) (n + 2) =
        K.add (bfSum K (fun i => bfSum K (fun j => f i j) (n - i + 1)) (n + 1))
              (bfSum K (fun i => f i (n + 1 - i)) (n + 2)) := by
      have hlast : bfSum K (fun i => bfSum K (fun j => f i j) (n + 1 - i + 1)) (n + 2) =
          K.add (bfSum K (fun i => bfSum K (fun j => f i j) (n + 1 - i + 1)) (n + 1))
                (bfSum K (fun j => f (n + 1) j) (n + 1 - (n + 1) + 1)) := rfl
      rw [hlast]
      have hstep : bfSum K (fun i => bfSum K (fun j => f i j) (n + 1 - i + 1)) (n + 1) =
          K.add (bfSum K (fun i => bfSum K (fun j => f i j) (n - i + 1)) (n + 1))
                (bfSum K (fun i => f i (n + 1 - i)) (n + 1)) := by
        rw [← bfSum_add K]
        apply bfSum_congr K (n + 1)
        intro i hi
        have hle : i ≤ n := Nat.lt_succ_iff.mp hi
        have hsub : n + 1 - i = (n - i) + 1 := Nat.succ_sub hle
        rw [hsub]
        rfl
      rw [hstep, K.add_assoc]
      have hz : bfSum K (fun j => f (n + 1) j) (n + 1 - (n + 1) + 1) = f (n + 1) 0 := by
        rw [Nat.sub_self]; simp only [bfSum, K.zero_add]
      rw [hz]
      have htail : bfSum K (fun i => f i (n + 1 - i)) (n + 2) =
          K.add (bfSum K (fun i => f i (n + 1 - i)) (n + 1)) (f (n + 1) 0) := by
        simp only [bfSum, Nat.sub_self]
      rw [htail]
    rw [hsplit, bfSum_swap_tri K f n]
    rfl

/-- Polynomial over `K` represented as a finitely supported sequence of coefficients. -/
private structure Poly (K : BaseField) where
  coeff : Nat → K.carrier
  bound : ∃ N, ∀ n, N ≤ n → coeff n = K.zero

private theorem poly_ext (K : BaseField) {p q : Poly K}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q
  simp only at h
  have hf : _ = _ := funext h
  subst hf
  rfl

private def polyZero (K : BaseField) : Poly K :=
  ⟨fun _ => K.zero, ⟨0, fun _ _ => rfl⟩⟩

private def polyC (K : BaseField) (c : K.carrier) : Poly K :=
  ⟨fun n => match n with | 0 => c | _ + 1 => K.zero,
   ⟨1, fun n hn => by cases n with | zero => exact False.elim (Nat.not_succ_le_zero 0 hn) | succ _ => rfl⟩⟩

private def polyX (K : BaseField) : Poly K :=
  ⟨fun n => match n with | 1 => K.one | _ => K.zero,
   ⟨2, fun n hn => by
     cases n with
     | zero => rfl
     | succ m =>
       cases m with
       | zero => exact False.elim (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ hn))
       | succ _ => rfl⟩⟩

private def polyAdd (K : BaseField) (p q : Poly K) : Poly K :=
  ⟨fun n => K.add (p.coeff n) (q.coeff n), by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    rw [hp n (Nat.le_trans (Nat.le_add_right Np Nq) hn),
        hq n (Nat.le_trans (Nat.le_add_left Nq Np) hn), K.zero_add]⟩

private def polyNeg (K : BaseField) (p : Poly K) : Poly K :=
  ⟨fun n => K.neg (p.coeff n), by
    rcases p.bound with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    rw [hp n hn]
    have h0 : K.neg K.zero = K.zero := by
      have h1 := K.add_left_neg K.zero
      rw [bf_add_zero K] at h1
      exact h1
    exact h0⟩

private def polyMul (K : BaseField) (p q : Poly K) : Poly K :=
  ⟨fun n => bfSum K (fun i => K.mul (p.coeff i) (q.coeff (n - i))) (n + 1), by
    rcases p.bound with ⟨Np, hp⟩
    rcases q.bound with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply bfSum_zero K
    intro i _
    cases Nat.lt_or_ge i Np with
    | inl hilt =>
      have hge : Nq ≤ n - i := by
        have h1 : Nq + i ≤ Nq + Np := Nat.add_le_add_left (Nat.le_of_lt hilt) Nq
        have h2 : Nq + Np ≤ n := by rw [Nat.add_comm]; exact hn
        exact Nat.le_sub_of_add_le (Nat.le_trans h1 h2)
      rw [hq (n - i) hge, bf_mul_zero K]
    | inr hige =>
      rw [hp i hige, bf_zero_mul K]⟩

private def polyRing (K : BaseField) : CommRingObj where
  carrier := Poly K
  zero := polyZero K
  one := polyC K K.one
  add := polyAdd K
  neg := polyNeg K
  mul := polyMul K
  add_assoc p q r := poly_ext K (fun n => K.add_assoc (p.coeff n) (q.coeff n) (r.coeff n))
  add_comm p q := poly_ext K (fun n => K.add_comm (p.coeff n) (q.coeff n))
  zero_add p := poly_ext K (fun n => K.zero_add (p.coeff n))
  add_left_neg p := poly_ext K (fun n => K.add_left_neg (p.coeff n))
  mul_assoc p q r := by
    apply poly_ext K
    intro n
    simp only [polyMul]
    have hL : bfSum K (fun i => K.mul (bfSum K (fun j => K.mul (p.coeff j) (q.coeff (i - j))) (i + 1)) (r.coeff (n - i))) (n + 1) =
        bfSum K (fun i => bfSum K (fun j => K.mul (K.mul (p.coeff j) (q.coeff (i - j))) (r.coeff (n - i))) (i + 1)) (n + 1) :=
      bfSum_congr K (n + 1) (fun i _ => bfSum_mul_right K _ _ (i + 1))
    have hR : bfSum K (fun j => K.mul (p.coeff j) (bfSum K (fun k => K.mul (q.coeff k) (r.coeff (n - j - k))) (n - j + 1))) (n + 1) =
        bfSum K (fun j => bfSum K (fun k => K.mul (p.coeff j) (K.mul (q.coeff k) (r.coeff (n - j - k)))) (n - j + 1)) (n + 1) :=
      bfSum_congr K (n + 1) (fun j _ => bfSum_mul_left K _ _ (n - j + 1))
    rw [hL, hR, bfSum_swap_tri K (fun j k => K.mul (p.coeff j) (K.mul (q.coeff k) (r.coeff (n - j - k)))) n]
    apply bfSum_congr K (n + 1)
    intro i hi
    apply bfSum_congr K (i + 1)
    intro j hj
    have hji : j ≤ i := Nat.lt_succ_iff.mp hj
    have hin : i ≤ n := Nat.lt_succ_iff.mp hi
    have hsub : n - j - (i - j) = n - i := by
      rw [Nat.sub_sub, Nat.add_sub_cancel' hji]
    rw [hsub, K.mul_assoc]
  mul_comm p q := by
    apply poly_ext K
    intro n
    simp only [polyMul]
    rw [← bfSum_reverse K (fun i => K.mul (p.coeff i) (q.coeff (n - i))) n]
    apply bfSum_congr K (n + 1)
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [Nat.sub_sub_self hin, K.mul_comm]
  one_mul p := by
    apply poly_ext K
    intro n
    simp only [polyMul, polyC]
    have hshift : bfSum K (fun i => K.mul (match i with | 0 => K.one | _ + 1 => K.zero) (p.coeff (n - i))) (n + 1) =
        K.add (K.mul K.one (p.coeff (n - 0)))
              (bfSum K (fun i => K.mul K.zero (p.coeff (n - (i + 1)))) n) := by
      have hgen : ∀ m (g : Nat → K.carrier),
          bfSum K g (m + 1) = K.add (g 0) (bfSum K (fun i => g (i + 1)) m) := by
        intro m g
        induction m with
        | zero => simp only [bfSum, K.zero_add, bf_add_zero K]
        | succ m ih =>
            change K.add (bfSum K g (m + 1)) (g (m + 1)) =
              K.add (g 0) (K.add (bfSum K (fun i => g (i + 1)) m) (g (m + 1)))
            rw [ih, K.add_assoc]
      exact hgen n _
    rw [hshift, Nat.sub_zero, K.one_mul,
      bfSum_zero K _ n (fun _ _ => bf_zero_mul K _), bf_add_zero K]
  left_distrib p q r := by
    apply poly_ext K
    intro n
    simp only [polyMul, polyAdd]
    rw [← bfSum_add K]
    apply bfSum_congr K (n + 1)
    intro i _
    exact K.left_distrib _ _ _

private def polyIncl (K : BaseField) : AlgHom K.toCommRingObj (polyRing K) where
  toFun := polyC K
  map_one := rfl
  map_add a b := poly_ext K (fun n => by cases n with | zero => rfl | succ _ => exact (K.zero_add K.zero).symm)
  map_mul a b := poly_ext K (fun n => by
    cases n with
    | zero => simp only [polyRing, polyMul, polyC, bfSum, K.zero_add, Nat.sub_zero]
    | succ m =>
      simp only [polyRing, polyMul, polyC]
      symm
      apply bfSum_zero K
      intro i hi
      cases i with
      | zero => simp only [Nat.sub_zero]; exact bf_mul_zero K a
      | succ _ => exact bf_zero_mul K _)

private def polySelfMod (K : BaseField) : ModObj (polyRing K) where
  carrier := Poly K
  zero := polyZero K
  add := polyAdd K
  neg := polyNeg K
  smul := polyMul K
  add_assoc := (polyRing K).add_assoc
  add_comm := (polyRing K).add_comm
  zero_add := (polyRing K).zero_add
  add_left_neg := (polyRing K).add_left_neg
  one_smul := (polyRing K).one_mul
  mul_smul := (polyRing K).mul_assoc
  smul_add := (polyRing K).left_distrib
  add_smul p q r :=
    ((polyRing K).mul_comm ((polyRing K).add p q) r).trans
      (((polyRing K).left_distrib r p q).trans
        ((congrArg (fun u => (polyRing K).add u ((polyRing K).mul r q))
            ((polyRing K).mul_comm r p)).trans
          (congrArg (fun u => (polyRing K).add ((polyRing K).mul p r) u)
            ((polyRing K).mul_comm r q))))

private theorem polyMul_X (K : BaseField) (q : Poly K) :
    ∀ n, (polyMul K (polyX K) q).coeff n =
      match n with | 0 => K.zero | m + 1 => q.coeff m := by
  intro n
  simp only [polyMul, polyX]
  cases n with
  | zero => simp only [bfSum, K.zero_add, bf_zero_mul K]
  | succ m =>
    have hsplit : ∀ k (g : Nat → K.carrier),
        bfSum K g (k + 2) = K.add (K.add (g 0) (g 1)) (bfSum K (fun i => g (i + 2)) k) := by
      intro k g
      induction k with
      | zero => simp only [bfSum, K.zero_add, bf_add_zero K]
      | succ k ih =>
          change K.add (bfSum K g (k + 2)) (g (k + 2)) =
            K.add (K.add (g 0) (g 1)) (K.add (bfSum K (fun i => g (i + 2)) k) (g (k + 2)))
          rw [ih, K.add_assoc]
    rw [hsplit m]
    change K.add
        (K.add (K.mul K.zero (q.coeff (m + 1 - 0))) (K.mul K.one (q.coeff (m + 1 - 1))))
        (bfSum K (fun i => K.mul K.zero (q.coeff (m + 1 - (i + 2)))) m) = q.coeff m
    rw [bf_zero_mul K, Nat.succ_sub_one, K.one_mul, K.zero_add,
      bfSum_zero K _ m (fun _ _ => bf_zero_mul K _), bf_add_zero K]

private def polyShift (K : BaseField) (p : Poly K) : Poly K :=
  ⟨fun n => p.coeff (n + 1), by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + 1) (Nat.le_succ_of_le hn)⟩⟩

private theorem poly_decomp (K : BaseField) (p : Poly K) :
    p = polyAdd K (polyC K (p.coeff 0)) (polyMul K (polyX K) (polyShift K p)) := by
  apply poly_ext K
  intro n
  simp only [polyAdd, polyC, polyMul_X K]
  cases n with
  | zero => exact (bf_add_zero K _).symm
  | succ m => simp only [polyShift, K.zero_add]

private def polyDeriv (K : BaseField) (p : Poly K) : Poly K :=
  ⟨fun n => K.mul (bfNatCast K (n + 1)) (p.coeff (n + 1)), by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [hN (n + 1) (Nat.le_succ_of_le hn), bf_mul_zero K]⟩⟩

private theorem polyDeriv_X (K : BaseField) : polyDeriv K (polyX K) = polyC K K.one := by
  apply poly_ext K
  intro n
  cases n with
  | zero => simp only [polyDeriv, polyX, polyC, bfNatCast, K.zero_add, K.one_mul]
  | succ _ => simp only [polyDeriv, polyX, polyC, bf_mul_zero K]

private theorem polyDeriv_add (K : BaseField) (p q : Poly K) :
    polyDeriv K (polyAdd K p q) = polyAdd K (polyDeriv K p) (polyDeriv K q) :=
  poly_ext K (fun _ => K.left_distrib _ _ _)

private theorem polyDeriv_C (K : BaseField) (c : K.carrier) :
    polyDeriv K (polyC K c) = polyZero K :=
  poly_ext K (fun _ => by simp only [polyDeriv, polyC, polyZero, bf_mul_zero K])

private theorem polyDeriv_mul_X (K : BaseField) (q : Poly K) :
    polyDeriv K (polyMul K (polyX K) q) =
      polyAdd K (polyMul K (polyX K) (polyDeriv K q)) q := by
  apply poly_ext K
  intro n
  simp only [polyDeriv, polyAdd, polyMul_X K]
  cases n with
  | zero => simp only [bfNatCast, K.zero_add, K.one_mul]
  | succ m =>
    simp only [bfNatCast, bf_right_distrib K, K.one_mul]

private theorem polyDeriv_mul (K : BaseField) (p q : Poly K) :
    polyDeriv K (polyMul K p q) =
      polyAdd K (polyMul K p (polyDeriv K q)) (polyMul K q (polyDeriv K p)) := by
  rcases p.bound with ⟨N, hN⟩
  revert p
  induction N with
  | zero =>
    intro p hN
    have hp0 : p = polyZero K := poly_ext K (fun n => hN n (Nat.zero_le n))
    subst hp0
    have hmul0 : ∀ r : Poly K, polyMul K (polyZero K) r = polyZero K := fun r =>
      poly_ext K (fun n => bfSum_zero K _ (n + 1) (fun _ _ => bf_zero_mul K _))
    have hmul0r : ∀ r : Poly K, polyMul K r (polyZero K) = polyZero K := fun r =>
      poly_ext K (fun n => bfSum_zero K _ (n + 1) (fun _ _ => bf_mul_zero K _))
    have hd0 : polyDeriv K (polyZero K) = polyZero K :=
      poly_ext K (fun _ => bf_mul_zero K _)
    rw [hmul0, hd0, hmul0, hmul0r]
    exact ((polyRing K).zero_add (polyZero K)).symm
  | succ N ih =>
    intro p hN
    have hshiftN : ∀ n, N ≤ n → (polyShift K p).coeff n = K.zero := fun n hn =>
      hN (n + 1) (Nat.succ_le_succ hn)
    have hdec := poly_decomp K p
    let c0 := polyC K (p.coeff 0)
    let x := polyX K
    let s := polyShift K p
    have hmulC : ∀ a (r : Poly K), polyDeriv K (polyMul K (polyC K a) r) =
        polyMul K (polyC K a) (polyDeriv K r) := fun a r => by
      apply poly_ext K
      intro n
      have hcm : ∀ (u : Poly K) m, (polyMul K (polyC K a) u).coeff m = K.mul a (u.coeff m) := by
        intro u m
        simp only [polyMul, polyC]
        have hgen : ∀ k (g : Nat → K.carrier),
            bfSum K g (k + 1) = K.add (g 0) (bfSum K (fun i => g (i + 1)) k) := by
          intro k g
          induction k with
          | zero => simp only [bfSum, K.zero_add, bf_add_zero K]
          | succ k ihk =>
              change K.add (bfSum K g (k + 1)) (g (k + 1)) =
                K.add (g 0) (K.add (bfSum K (fun i => g (i + 1)) k) (g (k + 1)))
              rw [ihk, K.add_assoc]
        rw [hgen m, Nat.sub_zero, bfSum_zero K _ m (fun _ _ => bf_zero_mul K _), bf_add_zero K]
      simp only [polyDeriv, hcm]
      rw [← K.mul_assoc, K.mul_comm (bfNatCast K (n + 1)) a, K.mul_assoc]
    have hA_assoc : ∀ a b c : Poly K,
        polyAdd K (polyAdd K a b) c = polyAdd K a (polyAdd K b c) := (polyRing K).add_assoc
    have hM_assoc : ∀ a b c : Poly K,
        polyMul K (polyMul K a b) c = polyMul K a (polyMul K b c) := (polyRing K).mul_assoc
    have hM_comm : ∀ a b : Poly K, polyMul K a b = polyMul K b a := (polyRing K).mul_comm
    have hM_ldist : ∀ a b c : Poly K,
        polyMul K a (polyAdd K b c) = polyAdd K (polyMul K a b) (polyMul K a c) :=
      (polyRing K).left_distrib
    have hmul_add_r : ∀ a b c : Poly K,
        polyMul K (polyAdd K a b) c = polyAdd K (polyMul K a c) (polyMul K b c) :=
      fun a b c => (polySelfMod K).add_smul a b c
    calc polyDeriv K (polyMul K p q)
        = polyDeriv K (polyMul K (polyAdd K c0 (polyMul K x s)) q) := by rw [← hdec]
      _ = polyAdd K (polyDeriv K (polyMul K c0 q))
            (polyDeriv K (polyMul K x (polyMul K s q))) := by
          rw [hmul_add_r, polyDeriv_add K, hM_assoc x s q]
      _ = polyAdd K (polyMul K c0 (polyDeriv K q))
            (polyAdd K (polyMul K x (polyDeriv K (polyMul K s q))) (polyMul K s q)) := by
          rw [hmulC, polyDeriv_mul_X K]
      _ = polyAdd K (polyMul K c0 (polyDeriv K q))
            (polyAdd K (polyMul K x (polyAdd K (polyMul K s (polyDeriv K q))
              (polyMul K q (polyDeriv K s)))) (polyMul K s q)) := by
          rw [ih s hshiftN]
      _ = polyAdd K (polyMul K (polyAdd K c0 (polyMul K x s)) (polyDeriv K q))
            (polyMul K q (polyAdd K (polyMul K x (polyDeriv K s)) s)) := by
          rw [hM_ldist x, ← hM_assoc x s (polyDeriv K q),
            hA_assoc (polyMul K (polyMul K x s) (polyDeriv K q)),
            ← hA_assoc (polyMul K c0 (polyDeriv K q)),
            ← hmul_add_r c0 (polyMul K x s) (polyDeriv K q),
            hM_ldist q, hM_comm s q,
            ← hM_assoc x q (polyDeriv K s), hM_comm x q, hM_assoc q x (polyDeriv K s)]
      _ = polyAdd K (polyMul K p (polyDeriv K q)) (polyMul K q (polyDeriv K p)) := by
          have hdp : polyDeriv K p = polyAdd K (polyMul K x (polyDeriv K s)) s := by
            calc polyDeriv K p = polyDeriv K (polyAdd K c0 (polyMul K x s)) :=
                  congrArg (polyDeriv K) hdec
              _ = polyAdd K (polyDeriv K c0) (polyDeriv K (polyMul K x s)) :=
                  polyDeriv_add K c0 _
              _ = polyAdd K (polyZero K) (polyAdd K (polyMul K x (polyDeriv K s)) s) := by
                  rw [polyDeriv_C K, polyDeriv_mul_X K]
              _ = polyAdd K (polyMul K x (polyDeriv K s)) s := (polyRing K).zero_add _
          rw [← hdec, ← hdp]

private theorem kderiv_poly_formula (K : BaseField) (M : ModObj (polyRing K))
    (D : KDeriv K.toCommRingObj (polyRing K) (polyIncl K) M) (p : Poly K) :
    D.toFun p = M.smul (polyDeriv K p) (D.toFun (polyX K)) := by
  rcases p.bound with ⟨N, hN⟩
  revert p
  induction N with
  | zero =>
    intro p hN
    have hp0 : p = polyZero K := poly_ext K (fun n => hN n (Nat.zero_le n))
    subst hp0
    have hz : polyZero K = (polyIncl K).toFun K.zero :=
      poly_ext K (fun n => by cases n <;> rfl)
    have hd0 : polyDeriv K (polyZero K) = polyZero K :=
      poly_ext K (fun _ => bf_mul_zero K _)
    have hsmul0 : ∀ m : M.carrier, M.smul (polyRing K).zero m = M.zero := fun m => by
      have h : M.add (M.smul (polyRing K).zero m) (M.smul (polyRing K).zero m) =
          M.add (M.smul (polyRing K).zero m) M.zero :=
        (M.add_smul (polyRing K).zero (polyRing K).zero m).symm.trans
          ((congrArg (fun r => M.smul r m) ((polyRing K).zero_add (polyRing K).zero)).trans
            (mod_add_zero M _).symm)
      exact mod_add_left_cancel M h
    calc D.toFun (polyZero K)
        = D.toFun ((polyIncl K).toFun K.zero) := congrArg D.toFun hz
      _ = M.zero := D.map_base K.zero
      _ = M.smul (polyRing K).zero (D.toFun (polyX K)) := (hsmul0 _).symm
      _ = M.smul (polyDeriv K (polyZero K)) (D.toFun (polyX K)) :=
          congrArg (fun r => M.smul r (D.toFun (polyX K))) hd0.symm
  | succ N ih =>
    intro p hN
    have hshiftN : ∀ n, N ≤ n → (polyShift K p).coeff n = K.zero := fun n hn =>
      hN (n + 1) (Nat.succ_le_succ hn)
    have hdec := poly_decomp K p
    have hdp : polyDeriv K p =
        polyAdd K (polyMul K (polyX K) (polyDeriv K (polyShift K p))) (polyShift K p) := by
      calc polyDeriv K p
          = polyDeriv K (polyAdd K (polyC K (p.coeff 0)) (polyMul K (polyX K) (polyShift K p))) :=
            congrArg (polyDeriv K) hdec
        _ = polyAdd K (polyDeriv K (polyC K (p.coeff 0)))
              (polyDeriv K (polyMul K (polyX K) (polyShift K p))) :=
            polyDeriv_add K _ _
        _ = polyAdd K (polyZero K)
              (polyAdd K (polyMul K (polyX K) (polyDeriv K (polyShift K p))) (polyShift K p)) := by
            rw [polyDeriv_C K, polyDeriv_mul_X K]
        _ = polyAdd K (polyMul K (polyX K) (polyDeriv K (polyShift K p))) (polyShift K p) :=
            (polyRing K).zero_add _
    calc D.toFun p
        = D.toFun ((polyRing K).add ((polyIncl K).toFun (p.coeff 0))
            ((polyRing K).mul (polyX K) (polyShift K p))) := congrArg D.toFun hdec
      _ = M.add (D.toFun ((polyIncl K).toFun (p.coeff 0)))
            (D.toFun ((polyRing K).mul (polyX K) (polyShift K p))) := D.map_add _ _
      _ = M.add M.zero (D.toFun ((polyRing K).mul (polyX K) (polyShift K p))) := by
            rw [D.map_base (p.coeff 0)]
      _ = D.toFun ((polyRing K).mul (polyX K) (polyShift K p)) := M.zero_add _
      _ = M.add (M.smul (polyX K) (D.toFun (polyShift K p)))
            (M.smul (polyShift K p) (D.toFun (polyX K))) := D.map_mul _ _
      _ = M.add (M.smul (polyX K) (M.smul (polyDeriv K (polyShift K p)) (D.toFun (polyX K))))
            (M.smul (polyShift K p) (D.toFun (polyX K))) := by
            rw [ih (polyShift K p) hshiftN]
      _ = M.add (M.smul ((polyRing K).mul (polyX K) (polyDeriv K (polyShift K p))) (D.toFun (polyX K)))
            (M.smul (polyShift K p) (D.toFun (polyX K))) :=
            congrArg (fun u => M.add u (M.smul (polyShift K p) (D.toFun (polyX K))))
              (M.mul_smul (polyX K) (polyDeriv K (polyShift K p)) (D.toFun (polyX K))).symm
      _ = M.smul ((polyRing K).add ((polyRing K).mul (polyX K) (polyDeriv K (polyShift K p)))
            (polyShift K p)) (D.toFun (polyX K)) := (M.add_smul _ _ _).symm
      _ = M.smul (polyDeriv K p) (D.toFun (polyX K)) :=
            congrArg (fun r => M.smul r (D.toFun (polyX K))) hdp.symm

private def polyKahler (K : BaseField) :
    KahlerDiff K.toCommRingObj (polyRing K) (polyIncl K) where
  mod := polySelfMod K
  d := {
    toFun := polyDeriv K
    map_add := polyDeriv_add K
    map_mul := polyDeriv_mul K
    map_base := polyDeriv_C K
  }
  lift M D := {
    toFun := fun p => M.smul p (D.toFun (polyX K))
    map_add := fun p q => M.add_smul p q _
    map_smul := fun r p => M.mul_smul r p _
  }
  lift_comp M D p := (kderiv_poly_formula K M D p).symm
  lift_uniq M D f hf ω := by
    have h1 : f.toFun (polyC K K.one) = D.toFun (polyX K) := by
      rw [← polyDeriv_X K]
      exact hf (polyX K)
    have hω1 : (polySelfMod K).smul ω (polyC K K.one) = ω :=
      ((polyRing K).mul_comm ω (polyRing K).one).trans ((polyRing K).one_mul ω)
    calc f.toFun ω = f.toFun ((polySelfMod K).smul ω (polyC K K.one)) := congrArg f.toFun hω1.symm
      _ = M.smul ω (f.toFun (polyC K K.one)) := f.map_smul ω (polyC K K.one)
      _ = M.smul ω (D.toFun (polyX K)) := by rw [h1]

private def polyScale (K : BaseField) (t : K.carrier) : AlgHom (polyRing K) (polyRing K) where
  toFun p := ⟨fun n => K.mul (bfPow K t n) (p.coeff n), by
    rcases p.bound with ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [hN n hn, bf_mul_zero K]⟩⟩
  map_one := poly_ext K (fun n => by
    cases n with
    | zero => simp only [polyRing, polyC, bfPow, K.one_mul]
    | succ _ => simp only [polyRing, polyC, bf_mul_zero K])
  map_add p q := poly_ext K (fun n => K.left_distrib _ _ _)
  map_mul p q := by
    apply poly_ext K
    intro n
    simp only [polyRing, polyMul]
    rw [bfSum_mul_left K]
    apply bfSum_congr K (n + 1)
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp hi
    have hpow : bfPow K t n = K.mul (bfPow K t i) (bfPow K t (n - i)) := by
      rw [← bfPow_add K t i (n - i), Nat.add_sub_cancel' hin]
    rw [hpow, K.mul_assoc (bfPow K t i), ← K.mul_assoc (bfPow K t (n - i)) (p.coeff i),
      K.mul_comm (bfPow K t (n - i)) (p.coeff i), K.mul_assoc (p.coeff i) (bfPow K t (n - i)),
      ← K.mul_assoc (bfPow K t i)]

private def gmAction (K : BaseField) : AlgAction K.toCommRingObj (polyRing K) (polyIncl K) where
  G := { t : K.carrier // t ≠ K.zero }
  one := ⟨K.one, K.zero_ne_one.symm⟩
  mul s t := ⟨K.mul s.val t.val, bf_mul_ne_zero K s.property t.property⟩
  inv t := ⟨K.inv t.val, bf_inv_ne_zero K t.property⟩
  mul_assoc s t u := Subtype.ext (K.mul_assoc s.val t.val u.val)
  one_mul t := Subtype.ext (K.one_mul t.val)
  inv_mul_cancel t := Subtype.ext (bf_inv_mul_cancel K t.property)
  mul_inv_cancel t := Subtype.ext (K.mul_inv_cancel t.val t.property)
  pull t := polyScale K t.val
  pull_one p := poly_ext K (fun n => by simp only [polyScale, bfPow_one K, K.one_mul])
  pull_mul s t p := poly_ext K (fun n => by
    simp only [polyScale, bfPow_mul K, K.mul_comm (bfPow K s.val n), K.mul_assoc])
  pull_base t c := poly_ext K (fun n => by
    cases n with
    | zero => simp only [polyScale, polyIncl, polyC, bfPow, K.one_mul]
    | succ _ => simp only [polyScale, polyIncl, polyC, bf_mul_zero K])

private def polyBaseChange (K : BaseField) (t : (gmAction K).G) :
    BaseChange ((gmAction K).pull t) (polyKahler K).mod where
  mod := polySelfMod K
  unit := {
    toFun := (polyScale K t.val).toFun
    map_add := (polyScale K t.val).map_add
    map_smul := (polyScale K t.val).map_mul
  }
  lift N g := {
    toFun := fun p => N.smul p (g.toFun (polyC K K.one))
    map_add := fun p q => N.add_smul p q _
    map_smul := fun r p => N.mul_smul r p _
  }
  lift_comp N g p := by
    have hp1 : (polySelfMod K).smul p (polyC K K.one) = p :=
      ((polyRing K).mul_comm p (polyRing K).one).trans ((polyRing K).one_mul p)
    have h1 := g.map_smul p (polyC K K.one)
    exact h1.symm.trans (congrArg g.toFun hp1)
  lift_uniq N g h hh p := by
    have h1 : h.toFun (polyC K K.one) = g.toFun (polyC K K.one) :=
      (congrArg h.toFun (polyScale K t.val).map_one.symm).trans (hh (polyC K K.one))
    have hp1 : (polySelfMod K).smul p (polyC K K.one) = p := by
      have hc := (polyRing K).mul_comm p (polyRing K).one
      have ho := (polyRing K).one_mul p
      exact hc.trans ho
    calc h.toFun p = h.toFun ((polySelfMod K).smul p (polyC K K.one)) := congrArg h.toFun hp1.symm
      _ = N.smul p (h.toFun (polyC K K.one)) := h.map_smul p (polyC K K.one)
      _ = N.smul p (g.toFun (polyC K K.one)) := by rw [h1]

private theorem part3_gm_a1 (K : BaseField) :
    ∃ (A : CommRingObj) (ι : AlgHom K.toCommRingObj A)
      (x : A.carrier) (Ω : KahlerDiff K.toCommRingObj A ι)
      (act : AlgAction K.toCommRingObj A ι)
      (pb : ∀ g : act.G, BaseChange (act.pull g) Ω.mod)
      (eG : { t : K.carrier // t ≠ K.zero } → act.G)
      (φ : ∀ g : act.G, ModHom Ω.mod (pb g).mod)
      (ψ : ∀ g : act.G, ModHom (pb g).mod Ω.mod),
      (∀ t : { t : K.carrier // t ≠ K.zero },
        (act.pull (eG t)).toFun x = A.mul (ι.toFun t.val) x) ∧
      (∀ g ω, (ψ g).toFun ((φ g).toFun ω) = ω) ∧
      (∀ g z, (φ g).toFun ((ψ g).toFun z) = z) ∧
      (∀ t : { t : K.carrier // t ≠ K.zero },
        (ψ (eG t)).toFun ((pb (eG t)).unit.toFun (Ω.d.toFun x)) =
          Ω.mod.smul (ι.toFun t.val) (Ω.d.toFun x)) ∧
      (∀ t : { t : K.carrier // t ≠ K.zero },
        (φ (eG t)).toFun (Ω.d.toFun x) =
          (pb (eG t)).mod.smul (ι.toFun (K.inv t.val))
            ((pb (eG t)).unit.toFun (Ω.d.toFun x))) := by
  rcases part1_linearization K.toCommRingObj (polyRing K) (polyIncl K) (polyKahler K)
      (gmAction K) (polyBaseChange K) with
    ⟨φ, ψ, hψφ, hφψ, hψ_d, hφ_d, _, _, _, _, _, _⟩
  have hscale_x : ∀ t : { t : K.carrier // t ≠ K.zero },
      ((gmAction K).pull t).toFun (polyX K) =
        (polyRing K).mul ((polyIncl K).toFun t.val) (polyX K) := by
    intro t
    apply poly_ext K
    intro n
    have hcomm : polyMul K (polyC K t.val) (polyX K) = polyMul K (polyX K) (polyC K t.val) :=
      (polyRing K).mul_comm (polyC K t.val) (polyX K)
    change K.mul (bfPow K t.val n) ((polyX K).coeff n) = (polyMul K (polyC K t.val) (polyX K)).coeff n
    rw [hcomm, polyMul_X K]
    cases n with
    | zero => simp only [polyX, bf_mul_zero K]
    | succ m =>
      cases m with
      | zero => simp only [polyX, polyC, bfPow, bf_mul_one K]
      | succ _ => simp only [polyX, polyC, bf_mul_zero K]
  have hd_scale : ∀ c : K.carrier,
      (polyKahler K).d.toFun ((polyRing K).mul ((polyIncl K).toFun c) (polyX K)) =
        (polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)) := by
    intro c
    have hm := (polyKahler K).d.map_mul ((polyIncl K).toFun c) (polyX K)
    have hb := (polyKahler K).d.map_base c
    have hz := mod_smul_zero (polyKahler K).mod (polyX K)
    have ha := mod_add_zero (polyKahler K).mod
      ((polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)))
    calc (polyKahler K).d.toFun ((polyRing K).mul ((polyIncl K).toFun c) (polyX K))
        = (polyKahler K).mod.add
            ((polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)))
            ((polyKahler K).mod.smul (polyX K) ((polyKahler K).d.toFun ((polyIncl K).toFun c))) := hm
      _ = (polyKahler K).mod.add
            ((polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)))
            ((polyKahler K).mod.smul (polyX K) (polyKahler K).mod.zero) := by rw [hb]
      _ = (polyKahler K).mod.add
            ((polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)))
            (polyKahler K).mod.zero := by rw [hz]
      _ = (polyKahler K).mod.smul ((polyIncl K).toFun c) ((polyKahler K).d.toFun (polyX K)) := ha
  refine ⟨polyRing K, polyIncl K, polyX K, polyKahler K, gmAction K, polyBaseChange K,
    (fun t => t), φ, ψ, hscale_x, hψφ, hφψ, ?_, ?_⟩
  · intro t
    exact (hψ_d t (polyX K)).trans
      ((congrArg (polyKahler K).d.toFun (hscale_x t)).trans (hd_scale t.val))
  · intro t
    have h1 : (φ t).toFun ((polyKahler K).d.toFun (polyX K)) =
        (polyBaseChange K t).unit.toFun
          ((polyKahler K).mod.smul ((polyIncl K).toFun (K.inv t.val))
            ((polyKahler K).d.toFun (polyX K))) :=
      (hφ_d t (polyX K)).trans
        (congrArg (polyBaseChange K t).unit.toFun
          ((congrArg (polyKahler K).d.toFun (hscale_x ((gmAction K).inv t))).trans
            (hd_scale (K.inv t.val))))
    have h2 := (polyBaseChange K t).unit.map_smul ((polyIncl K).toFun (K.inv t.val))
      ((polyKahler K).d.toFun (polyX K))
    have h3 := (gmAction K).pull_base t (K.inv t.val)
    exact h1.trans (h2.trans (congrArg
      (fun a => (polyBaseChange K t).mod.smul a
        ((polyBaseChange K t).unit.toFun ((polyKahler K).d.toFun (polyX K)))) h3))

end PolyExample

end OMA.P_mo_432288

theorem OMA.solution : type_of% @OMA.S_mo_432288.main :=
  ⟨OMA.P_mo_432288.part1_linearization, OMA.P_mo_432288.part2_shearing,
    OMA.P_mo_432288.part3_gm_a1⟩
