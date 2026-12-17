import OMAStatements.S_mo_162415

open OMA.S_mo_162415

namespace OMA.P_mo_162415

private lemma isUnit_one (M : CommMonoid) : IsUnit M M.one :=
  ⟨M.one, M.one_mul M.one⟩

private lemma isUnit_mul (M : CommMonoid) (a b : M.M) (ha : IsUnit M a) (hb : IsUnit M b) :
    IsUnit M (M.mul a b) := by
  rcases ha with ⟨a', ha'⟩
  rcases hb with ⟨b', hb'⟩
  refine ⟨M.mul a' b', ?_⟩
  calc
    M.mul (M.mul a b) (M.mul a' b')
        = M.mul a (M.mul b (M.mul a' b')) := M.mul_assoc a b (M.mul a' b')
    _ = M.mul a (M.mul (M.mul b a') b') := by rw [← M.mul_assoc b a' b']
    _ = M.mul a (M.mul (M.mul a' b) b') := by rw [M.mul_comm b a']
    _ = M.mul a (M.mul a' (M.mul b b')) := by rw [M.mul_assoc a' b b']
    _ = M.mul (M.mul a a') (M.mul b b') := (M.mul_assoc a a' (M.mul b b')).symm
    _ = M.mul M.one M.one := by rw [ha', hb']
    _ = M.one := M.one_mul M.one

private lemma eq_of_cast_eq {α : Type} {P : α → Type} {a b : α} (h : a = b)
    (x y : P a) (hxy : (h ▸ x) = (h ▸ y)) : x = y := by
  cases h
  exact hxy

private def intMulMonoid : CommMonoid where
  M := Int
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul

/-- Periodic K-theory style non-connective ring spectrum witness:
    \Omega^\infty R = \pi_0(R) = \mathbb{Z} (multiplicative), \pi_{-2}(R) = \mathbb{Z}. -/
private def periodicWitness : RingSpectrumData where
  OmegaInf := intMulMonoid
  Pi0 := intMulMonoid
  pi0Map := fun x => x
  pi0Map_one := rfl
  pi0Map_mul := fun _ _ => rfl
  NegPi := fun _ => Int

end OMA.P_mo_162415

theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [R.pi0Map_one]
      exact OMA.P_mo_162415.isUnit_one R.Pi0
    · intro x y
      rw [R.pi0Map_mul]
      exact OMA.P_mo_162415.isUnit_mul R.Pi0 (R.pi0Map x.1) (R.pi0Map y.1) x.2 y.2
    · exact ⟨fun x => ⟨R.pi0Map x.1, x.2⟩, fun _ => rfl⟩
    · exact ⟨fun x => x, ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩⟩
  · intro Adj R k hk
    have hF : Adj.F (Adj.sphere k) = Adj.S0 := Adj.F_neg_initial k hk
    rcases Adj.S0_initial R with ⟨⟨f0, _⟩, huniq⟩
    constructor
    · exact ⟨Adj.adjFwd (Adj.sphere k) R (hF.symm ▸ f0), trivial⟩
    · intro g₁ g₂
      let hb₁ : Adj.CAlgHom (Adj.F (Adj.sphere k)) R := Adj.adjBwd (Adj.sphere k) R g₁
      let hb₂ : Adj.CAlgHom (Adj.F (Adj.sphere k)) R := Adj.adjBwd (Adj.sphere k) R g₂
      have heq_cast : (hF ▸ hb₁) = (hF ▸ hb₂) := huniq (hF ▸ hb₁) (hF ▸ hb₂)
      have heq : hb₁ = hb₂ :=
        OMA.P_mo_162415.eq_of_cast_eq (P := fun X => Adj.CAlgHom X R) hF hb₁ hb₂ heq_cast
      calc
        g₁ = Adj.adjFwd (Adj.sphere k) R hb₁ := (Adj.adj_right (Adj.sphere k) R g₁).symm
        _ = Adj.adjFwd (Adj.sphere k) R hb₂ := by rw [heq]
        _ = g₂ := Adj.adj_right (Adj.sphere k) R g₂
  · refine ⟨OMA.P_mo_162415.periodicWitness, ?_, ?_, ?_⟩
    · refine ⟨(0 : Int), (1 : Int), ?_⟩
      intro h
      cases h
    · refine ⟨⟨(1 : Int), ⟨(1 : Int), rfl⟩⟩, ⟨(-1 : Int), ⟨(-1 : Int), rfl⟩⟩, ?_⟩
      intro h
      have hval : (1 : Int) = -1 := congrArg Subtype.val h
      cases hval
    · refine ⟨(0 : Int), ?_⟩
      rintro ⟨y, hy⟩
      have hy' : Int.mul (0 : Int) y = (1 : Int) := hy
      have hz : Int.mul (0 : Int) y = (0 : Int) := Int.zero_mul y
      rw [hz] at hy'
      cases hy'
