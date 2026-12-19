import OMAStatements.S_mo_117369
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Action.End

theorem OMA.solution : type_of% @OMA.S_mo_117369.main := by
  classical
  intro X G J H F S inf gg gx jj hh hj faithful a i z deg value fiber
    ha gen hi lift nz inv act card mem sums abel deck
  have central (h : H) : z * h = h * z := by
    apply eq_of_smul_eq_smul (α := J)
    intro x
    simp only [mul_smul,inv,smul_neg]
  have zz : z * z = 1 := by
    apply eq_of_smul_eq_smul (α := J)
    intro x
    simp only [mul_smul,inv,neg_neg,one_smul]
  have criterion : (∃ g, i g = z) ↔ ∃ f, deg f = 2 := by
    constructor
    · rintro ⟨g,hg⟩
      let p : X := Classical.arbitrary _
      obtain ⟨q,hq⟩ := (Set.toFinite ({p, g • p, g⁻¹ • p} : Set X)).exists_notMem
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hq
      have diff := act g p q
      rw [hg,inv] at diff
      have eq : a p + a (g • p) = a q + a (g • q) := by
        calc
          _ = a p + (a (g • p) - a (g • q)) + a (g • q) := by abel
          _ = _ := by rw [← diff]; abel
      have n : p ≠ g • q := by
        intro e
        apply hq.2.2
        rw [e,inv_smul_smul]
      obtain ⟨f,u,_,hu,_⟩ := abel p (g • p) q (g • q) (Ne.symm hq.1) n (Ne.symm hq.2.1)
        (fun e => hq.1 (smul_left_cancel g e).symm) eq
      exact ⟨f,by rw [← card f u,hu];simp⟩
    · rintro ⟨f,hf⟩
      obtain ⟨g,hg⟩ := deck f hf
      have pair (p : X) : fiber f (value f p) = {p,g • p} := by
        obtain ⟨m,hm⟩ := Multiset.exists_cons_of_mem ((mem f p (value f p)).mpr rfl)
        have hc := card f (value f p)
        rw [hm,hf,Multiset.card_cons] at hc
        obtain ⟨r,rfl⟩ := Multiset.card_eq_one.mp (Nat.succ.inj hc)
        have he (q : X) : q = p ∨ q = r ↔ q = p ∨ q = g • p := by
          rw [← hg p q,← mem,hm,Multiset.mem_cons,Multiset.mem_singleton]
        have er : r = g • p := by
          rcases (he r).mp (.inr rfl) with h|h
          · rcases (he (g • p)).mpr (.inr rfl) with e|e
            · exact h.trans e.symm
            exact e.symm
          exact h
        rw [hm,er]
        rfl
      refine ⟨g,?_⟩
      apply eq_of_smul_eq_smul (α := J)
      intro x
      have hx : x ∈ AddSubgroup.closure {t | ∃ p q, t = a p - a q} := by rw [gen];trivial
      induction hx using AddSubgroup.closure_induction with
      | mem x h =>
        obtain ⟨p,q,rfl⟩ := h
        have e := sums f (value f p) (value f q)
        rw [pair,pair] at e
        simp at e
        rw [act,inv]
        calc
          _ = (a p + a (g • p)) - a p - a (g • q) := by abel
          _ = _ := by rw [e]; abel
      | zero => simp
      | add x y _ _ ix iy => rw [smul_add,smul_add,ix,iy]
      | neg x _ ix => rw [smul_neg,smul_neg,ix]
  refine ⟨criterion,?_,?_,?_⟩
  · intro h
    obtain ⟨s,hs⟩ := criterion.mpr h
    have sur : Function.Surjective i := by
      intro y
      obtain ⟨g,rfl|rfl⟩ := lift y
      · exact ⟨g,rfl⟩
      exact ⟨g*s,by rw [map_mul,hs]⟩
    exact ⟨MulEquiv.ofBijective i ⟨hi,sur⟩,fun _ => rfl⟩
  · intro h
    have dis (g k : G) : i g ≠ i k * z := by
      intro e
      apply h
      exact criterion.mp ⟨k⁻¹*g,by rw [map_mul,map_inv,e,inv_mul_cancel_left]⟩
    have ne : (-1 : ℤˣ) ≠ 1 := by decide
    let f : G × ℤˣ →* H := {
      toFun := fun p => if p.2 = 1 then i p.1 else i p.1 * z
      map_one' := by simp
      map_mul' := by
        rintro ⟨b,s⟩ ⟨c,t⟩
        rcases Int.units_eq_one_or s with rfl|rfl <;>
          rcases Int.units_eq_one_or t with rfl|rfl <;>
            simp [ne,map_mul,mul_assoc,← mul_assoc z (i c),central,zz]
    }
    have inj : Function.Injective f := by
      rintro ⟨b,s⟩ ⟨c,t⟩
      rcases Int.units_eq_one_or s with rfl|rfl <;>
        rcases Int.units_eq_one_or t with rfl|rfl <;>
          simp [f,ne,hi.eq_iff,dis,Ne.symm (dis c b)]
    have sur : Function.Surjective f := by
      intro y
      obtain ⟨g,rfl|rfl⟩ := lift y
      · exact ⟨(g,1),by simp [f]⟩
      exact ⟨(g,-1),by simp [f,ne]⟩
    refine ⟨MulEquiv.ofBijective f ⟨inj,sur⟩,?_,?_⟩
    · intro g
      change f (g,1) = _
      simp [f]
    change f (1,-1) = _
    simp [f,ne]
  intro B gb bj translations
  have : Infinite J := Infinite.of_injective a ha
  apply Infinite.of_surjective (fun b : B => b • (0 : J))
  intro t
  obtain ⟨b,hb⟩ := translations t
  exact ⟨b,by simp [hb]⟩
