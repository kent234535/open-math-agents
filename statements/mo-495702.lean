import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
Source: https://mathoverflow.net/questions/495702

Anderson-Fuller Exercise 22.4: For any two (possibly noncommutative) unital
rings R and S, the categories of all left modules ModuleCat R and ModuleCat S
are equivalent if and only if the full subcategories of finitely generated
left modules FGModuleCat R and FGModuleCat S are equivalent.
-/

namespace OMA.S_mo_495702

universe u

theorem main :
    ∀ (R S : Type u) [Ring R] [Ring S],
      Nonempty (CategoryTheory.Equivalence (ModuleCat.{u} R) (ModuleCat.{u} S)) ↔
        Nonempty (CategoryTheory.Equivalence (FGModuleCat.{u} R) (FGModuleCat.{u} S)) := by
  sorry

end OMA.S_mo_495702
