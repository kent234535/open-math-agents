import OMAStatements.S_mo_377302
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_377302

theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  have formula (u v w t : ℂ) (h : u + v + w + t = 0) (x : Chart) :
      ∃ p : Numerator, HasResidues x p u v w t := by
    refine ⟨⟨-u, w * (1 - x.val) + u - v * x.val, v * x.val⟩, ?_⟩
    unfold HasResidues eval
    have ht : t = -(u + v + w) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, h]
    subst t
    exact ⟨neg_neg _, rfl, by ring, by ring⟩
  have all (u v w t : ℂ) (h : u + v + w + t = 0) :
      Function.Bijective (forget u v w t) := by
    constructor
    · rintro ⟨⟨x, ⟨a,b,c⟩⟩, hp⟩ ⟨⟨y, ⟨e,f,g⟩⟩, hq⟩ he
      change x = y at he
      subst y
      obtain ⟨ha, hc, hb, _⟩ := hp
      obtain ⟨he, hg, hf, _⟩ := hq
      have hae : a = e := neg_injective (ha.trans he.symm)
      have hcg : c = g := hc.trans hg.symm
      subst e
      subst g
      have hbf := hb.trans hf.symm
      simp only [eval, one_pow, mul_one, add_left_cancel_iff, add_right_cancel_iff] at hbf
      have heq : b = f := hbf
      subst f
      rfl
    · intro x
      obtain ⟨p,hp⟩ := formula u v w t h x
      exact ⟨⟨⟨x,p⟩, hp⟩, rfl⟩
  refine ⟨all, all _ _ _ _ (by ring), all _ _ _ _ (by ring), ?_⟩
  intro x
  obtain ⟨p,hp⟩ := formula 3 (-1) (-1) (-1) (by ring) x
  obtain ⟨q,hq⟩ := formula 1 1 (-1) (-1) (by ring) x
  refine ⟨p, q, hp, hq, ?_⟩
  intro he
  subst q
  have h31 : (3 : ℂ) = 1 := hp.1.symm.trans hq.1
  norm_num at h31
