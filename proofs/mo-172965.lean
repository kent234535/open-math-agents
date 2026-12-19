import OMAStatements.S_mo_172965
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_172965 Set Filter

private def escapes (h : ℝ → ℝ) : Prop :=
  ∀ t, 2 < h t → (∀ d : ℝ, 0 ≤ d → d ≤ h (t+d)) ∨
    (∀ d : ℝ, 0 ≤ d → d ≤ h (t-d))

private theorem boundAbove {h : ℝ → ℝ} (e : escapes h) (b : ℝ) :
    ∃ r, ∀ t, 2 < h t → h t < b → t ≤ r := by
  by_cases k : ∃ a : ℝ, ∀ d : ℝ, 0 ≤ d → d ≤ h (a+d)
  · obtain ⟨a,ha⟩ := k
    refine ⟨max a (a+b),fun t _ ht => ?_⟩
    rcases le_total t a with lt|lt
    · exact le_max_of_le_left lt
    have l := ha (t-a) (by linarith)
    rw [add_sub_cancel] at l
    exact le_max_of_le_right (by linarith)
  refine ⟨max 0 (h 0),fun t ht _ => ?_⟩
  rcases le_total t 0 with lt|lt
  · exact le_max_of_le_left lt
  have l := (e t ht).resolve_left (fun a => k ⟨t,a⟩)
  exact le_max_of_le_right (by simpa using l t lt)

private theorem tailDense {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    [CompactSpace X] (F : Flow ℝ X) (p : X → M) (hp : Continuous p)
    (dense : ∀ x y, p y ∈ closure (range (fun t => p (F t x))))
    (f : Filter ℝ) [NeBot f] (hf : ∀ t, Tendsto (t + ·) f f)
    (x y : X) (S : Set ℝ) (hS : S ∈ f) :
    p y ∈ closure ((fun t => p (F t x)) '' S) := by
  obtain ⟨z,hz⟩ := nonempty_omegaLimit f F {x} (singleton_nonempty _)
  refine closure_minimal ?_ isClosed_closure (dense z y)
  rintro _ ⟨t,rfl⟩
  have ht := F.isInvariant_omegaLimit f {x} hf t hz
  have lim := omegaLimit_subset_closure_image2 f F {x} hS ht
  change F t z ∈ p ⁻¹' closure ((fun t => p (F t x)) '' S)
  refine closure_minimal ?_ (isClosed_closure.preimage hp) lim
  rintro _ ⟨u,hu,a,ha,rfl⟩
  obtain rfl := mem_singleton_iff.mp ha
  exact subset_closure ⟨u,hu,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_172965.main := by
  intro M X I _ _ _ F p H C w hp hH hc hw chart simple geo dense other
  have esc (x : X) : escapes (fun t => H (p (F t x))) := by
    intro t ht
    have grow (i : I) (a d : ℝ) (hd : 0 ≤ d) :
        d ≤ H (C i a (H (p (F t x)) * Real.exp d)) := by
      have le := Real.add_one_le_exp d
      have pos := Real.exp_pos d
      change 2 < H (p (F t x)) at ht
      have b : d+1 < H (p (F t x)) * Real.exp d := by nlinarith
      rw [(chart i a _ (by linarith : 1 < H (p (F t x)) * Real.exp d)).2]
      linarith
    rcases geo x t ht with ⟨i,a,h|h⟩ | ⟨i,c,R,τ,hR,hinj,arc⟩
    · left
      intro d hd
      dsimp only at h ⊢
      rw [h d hd]
      exact grow i a d hd
    · right
      intro d hd
      dsimp only at h ⊢
      rw [h d hd]
      exact grow i a d hd
    · exfalso
      obtain ⟨hw0,hw1⟩ := hw i
      have rr : 2 < R := lt_of_lt_of_le ht hR
      have bound : 1 + (w i / 2)^2 < R^2 := by nlinarith
      have sy : 1 < Real.sqrt (R^2 - (w i / 2)^2) := by
        exact (Real.lt_sqrt (show (0:ℝ) ≤ 1 by norm_num)).mpr (by linarith)
      have eq : p (F (τ (w i / 2)) x) = p (F (τ (-(w i / 2))) x) := by
        dsimp only at arc
        rw [arc _ bound,arc _ (by rw [neg_sq]; exact bound),neg_sq,
          show c + w i / 2 = c + -(w i / 2) + w i by ring]
        exact (chart i _ _ sy).1
      have no := hinj (simple x eq)
      linarith
  have core (x : X) : H (p x) ≤ 2 := by
    by_contra! high
    obtain ⟨y,hy⟩ := other x
    let g := fun t => p (F t y)
    let b := H (p x) + 1
    have rev : escapes (fun t => H (g (-t))) := by
      intro t ht
      rcases esc y (-t) ht with f|f
      · right
        intro d hd
        dsimp only
        rw [show -(t - d) = -t + d by ring]
        exact f d hd
      · left
        intro d hd
        dsimp only
        rw [show -(t + d) = -t - d by ring]
        exact f d hd
    obtain ⟨r,hr⟩ := boundAbove (esc y) b
    obtain ⟨l,hl⟩ := boundAbove rev b
    have cg : Continuous g := hp.comp (F.continuous continuous_id continuous_const)
    have cl := (isCompact_Icc (a := -l) (b := r)).image cg
    have hole : p x ∉ g '' Icc (-l) r := fun h => hy (image_subset_range _ _ h)
    obtain ⟨_,⟨hh,out⟩,t,rfl⟩ := mem_closure_iff.mp (dense y x)
      ((H ⁻¹' Ioo 2 b) ∩ (g '' Icc (-l) r)ᶜ)
      ((isOpen_Ioo.preimage hH).inter cl.isClosed.isOpen_compl)
      ⟨⟨high, by dsimp [b]; linarith⟩,hole⟩
    change 2 < H (g t) ∧ H (g t) < b at hh
    have lo := hl (-t) (by simpa only [neg_neg] using hh.1) (by simpa only [neg_neg] using hh.2)
    exact out ⟨t,⟨by linarith,hr t hh.1 hh.2⟩,rfl⟩
  have all : {x | H (p x) ≤ 2} = Set.univ := Set.eq_univ_of_forall core
  have : CompactSpace X := ⟨all ▸ hc⟩
  refine ⟨core,fun x y b => ⟨?_,?_⟩⟩
  · refine tailDense F p hp dense atTop ?_ x y _ (Ici_mem_atTop b)
    intro t
    exact tendsto_atTop.2 fun c => (eventually_ge_atTop (c-t)).mono fun z hz => by
      linarith
  · refine tailDense F p hp dense atBot ?_ x y _ (Iic_mem_atBot b)
    intro t
    exact tendsto_atBot.2 fun c => (eventually_le_atBot (c-t)).mono fun z hz => by
      linarith
