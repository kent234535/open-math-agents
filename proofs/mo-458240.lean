import OMAStatements.S_mo_458240

/-!
# Contractibility of symmetric powers of contractible spaces (Proof)

We prove `OMA.S_mo_458240.main`.
For any contractible space `X`, a contracting homotopy `H : I x X -> X` induces a
permutation-equivariant homotopy on `Fin n -> X`. Because `Equiv.Perm (Fin n)` acts on
`Fin n -> X` by homeomorphisms, the quotient map `q : (Fin n -> X) -> Q` is open, hence
`Prod.map id q : I x (Fin n -> X) -> I x Q` is a quotient map (`IsOpenMap.isQuotientMap`),
so the induced homotopy descends continuously to `I x Q -> Q`, making `Q` contractible.
For `X = R x R`, contractibility of `Q` yields a trivial fundamental group at every point.
-/

namespace OMA.P_mo_458240

private lemma isOpenMap_permQuot (X : Type*) [TopologicalSpace X] (n : ℕ) :
    IsOpenMap (Quotient.mk (OMA.S_mo_458240.permutationSetoid X n)) := by
  intro U hU
  let q : (Fin n → X) → Quotient (OMA.S_mo_458240.permutationSetoid X n) :=
    Quotient.mk (OMA.S_mo_458240.permutationSetoid X n)
  change IsOpen (q '' U)
  rw [isOpen_coinduced]
  have hpre : q ⁻¹' (q '' U) =
      ⋃ σ : Equiv.Perm (Fin n), (fun f : Fin n → X => fun i => f (σ i)) ⁻¹' U := by
    ext f
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨g, hg, hqg⟩
      have hrel : OMA.S_mo_458240.permutationSetoid X n g f := Quotient.exact hqg
      obtain ⟨σ, hσ⟩ := hrel
      refine ⟨σ, ?_⟩
      have heq : (fun i => f (σ i)) = g := funext fun i => (hσ i).symm
      rwa [heq]
    · rintro ⟨σ, hσ⟩
      refine ⟨fun i => f (σ i), hσ, Quotient.sound ⟨σ, fun _ => rfl⟩⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [hpre]
  refine isOpen_iUnion fun σ => hU.preimage ?_
  exact continuous_pi fun i => continuous_apply (σ i)

private lemma contractible_permQuot (X : Type*) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) :
    ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid X n)) := by
  let Q := Quotient (OMA.S_mo_458240.permutationSetoid X n)
  let q : (Fin n → X) → Q := Quotient.mk (OMA.S_mo_458240.permutationSetoid X n)
  obtain ⟨heq⟩ := ContractibleSpace.hequiv_unit X
  obtain ⟨H⟩ := heq.left_inv
  let x₀ : X := heq.invFun ()
  have hH0 : ∀ x : X, H (0, x) = x₀ := by
    intro x
    calc
      H (0, x) = (heq.invFun.comp heq.toFun) x := H.apply_zero x
      _ = heq.invFun (heq.toFun x) := rfl
      _ = x₀ := by simp [x₀]
  have hH_pow_cont : Continuous
      (fun p : unitInterval × (Fin n → X) => q (fun i => H (p.1, p.2 i))) :=
    continuous_quot_mk.comp
      (continuous_pi fun i => H.continuous.comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have hq_prod : Topology.IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) :=
    (IsOpenMap.id.prodMap (isOpenMap_permQuot X n)).isQuotientMap
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap fun y => Quotient.inductionOn y fun f => ⟨f, rfl⟩)
  let G_fun : unitInterval × Q → Q := fun p =>
    Quotient.liftOn p.2 (fun f => q (fun i => H (p.1, f i))) (by
      intro f₁ f₂ ⟨σ, hσ⟩
      exact Quotient.sound ⟨σ, fun i => congr_arg (fun z => H (p.1, z)) (hσ i)⟩)
  have hG_cont : Continuous G_fun := by
    rw [hq_prod.continuous_iff]
    exact hH_pow_cont
  let toFun : C(Q, Unit) := ContinuousMap.const Q ()
  let invFun : C(Unit, Q) := ContinuousMap.const Unit (q (fun _ => x₀))
  let G : ContinuousMap.Homotopy (invFun.comp toFun) (ContinuousMap.id Q) :=
    { toFun := G_fun
      continuous_toFun := hG_cont
      map_zero_left := fun y => Quotient.inductionOn y fun f => by
        change q (fun i => H (0, f i)) = q (fun _ => x₀)
        simp only [hH0]
      map_one_left := fun y => Quotient.inductionOn y fun f => by
        change q (fun i => H (1, f i)) = q f
        simp only [H.apply_one, ContinuousMap.id_apply] }
  have hright : (toFun.comp invFun).Homotopic (ContinuousMap.id Unit) := by
    have heq_id : toFun.comp invFun = ContinuousMap.id Unit := by ext x
    rw [heq_id]
  exact ⟨⟨toFun, invFun, ⟨G⟩, hright⟩⟩

end OMA.P_mo_458240

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  constructor
  · intro X _ _
    exact OMA.P_mo_458240.contractible_permQuot X n
  · intro x
    have : ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid (ℝ × ℝ) n)) :=
      OMA.P_mo_458240.contractible_permQuot (ℝ × ℝ) n
    exact inferInstance
