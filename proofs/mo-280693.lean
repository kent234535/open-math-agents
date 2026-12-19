import OMAStatements.S_mo_280693

open OMA.S_mo_280693

namespace OMA.P_mo_280693

private theorem formula (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) :
    Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
  rw [Y.projection n, Y.purity, C.commute, C.twist_add, Int.sub_eq_add_neg]

private theorem sufficient (C : Calculus) (d : Nat) (Y : SmoothPiece C d)
    (n : Int) (h : (d : Int) ≤ n) : C.eff (Y.shriek n) := by
  rw [formula]
  exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)

private theorem necessary (C : Calculus) (r : Row C) (n : Int)
    (h : C.eff (r.whole.shriek n)) : (r.dim : Int) ≤ n := by
  by_contra hn
  rw [formula] at h
  have e := C.shift_eff (2 * (r.dim : Int)) _ h
  rw [C.shift_add, show 2 * (r.dim : Int) + -2 * (r.dim : Int) = 0 by omega,
    C.shift_zero] at e
  have vanish := C.negative ((r.dim : Int) - n) _ (by omega) e
  rw [C.twist_add, show (r.dim : Int) - n + (n - (r.dim : Int)) = 0 by omega,
    C.twist_zero] at vanish
  have heq := @Subsingleton.elim _ vanish (r.degree_zero.symm 0) (r.degree_zero.symm 1)
  have : (0 : Int) = 1 := r.degree_zero.symm.injective heq
  omega

private theorem split_sum (C : Calculus) (f : Row C → C.Obj) (rows : List (Row C)) :
    C.eff (total C f rows) ↔ ∀ r ∈ rows, C.eff (f r) := by
  induction rows with
  | nil => exact ⟨fun _ r h => False.elim (List.not_mem_nil h), fun _ => C.zero_eff⟩
  | cons r rs ih =>
    rw [total, C.sum_eff, ih]
    constructor
    · intro h x hx
      rcases List.mem_cons.mp hx with hxr | hxs
      · exact hxr.symm ▸ h.1
      · exact h.2 x hxs
    · intro h
      exact ⟨h r (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

-- A split bigraded model witnesses consistency of the listed identities.
-- It plays no role in the argument for arbitrary motives.
private abbrev Graded := List (Int × Int)
private def sh (a : Int) (L : Graded) := L.map fun x => (x.1, a + x.2)
private def tw (a : Int) (L : Graded) := L.map fun x => (a + x.1, x.2)
private def positive (L : Graded) := ∀ p ∈ L, 0 ≤ p.1
private def hom00 (L : Graded) : Type := if (0, 0) ∈ L then Int else Unit

private def exampleCalc : Calculus where
  Obj := Graded
  shift := sh
  twist := tw
  zero := []
  direct := List.append
  eff := positive
  H00 := hom00
  shift_zero L := by simp [sh]
  shift_add a b L := by simp [sh, Function.comp_def, Int.add_assoc]
  twist_zero L := by simp [tw]
  twist_add a b L := by simp [tw, Function.comp_def, Int.add_assoc]
  commute a b L := by simp [sh, tw, Function.comp_def]
  zero_eff := by simp [positive]
  sum_eff L M := by
    change positive (L ++ M) ↔ _
    constructor
    · intro h
      exact ⟨fun p hp => h p (List.mem_append.mpr (.inl hp)),
        fun p hp => h p (List.mem_append.mpr (.inr hp))⟩
    · intro h p hp
      exact (List.mem_append.mp hp).elim (h.1 p) (h.2 p)
  shift_eff a L h := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h q hq
  twist_eff m L hm h := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Int.add_nonneg hm (h q hq)
  negative m L hm h := by
    have absent : ((0, 0) : Int × Int) ∉ tw m L := by
      intro ha
      obtain ⟨q, hq, he⟩ := List.mem_map.mp ha
      have hq0 := h q hq
      have h0 : m + q.1 = 0 := congrArg Prod.fst he
      omega
    rw [hom00, if_neg absent]
    infer_instance

private def affine (d : Nat) : SmoothPiece exampleCalc d where
  motive := [(0, 0)]
  shriek n := [(n + -(d : Int), -2 * (d : Int))]
  effective := by change positive [(0, 0)]; simp [positive]
  purity := by
    change [(0 + -(d : Int), -2 * (d : Int))] =
      sh (-2 * (d : Int)) (tw (-(d : Int)) [(0, 0)])
    simp [sh, tw]
  projection n := by
    change [(n + -(d : Int), -2 * (d : Int))] =
      tw n [(0 + -(d : Int), -2 * (d : Int))]
    simp [tw]

end OMA.P_mo_280693

open OMA.P_mo_280693

theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  refine ⟨formula, ?_, exampleCalc, ?_⟩
  · intro C rows n
    rw [split_sum, split_sum]
    exact ⟨⟨fun h r hr => necessary C r n (h r hr),
      fun h r hr => sufficient C _ r.whole n (h r hr)⟩,
      fun h r hr => sufficient C _ r.inside n (necessary C r n (h r hr))⟩
  · intro d
    have iso : exampleCalc.H00 (affine d).motive ≃ Int := by
      change hom00 [(0, 0)] ≃ Int
      rw [hom00, if_pos (List.mem_singleton.mpr rfl)]
    exact ⟨⟨d, affine d, affine d, iso⟩, rfl⟩
