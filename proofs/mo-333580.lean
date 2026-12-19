import OMAStatements.S_mo_333580

open OMA.S_mo_333580
open scoped TensorProduct

section
variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]

private theorem incl (r : R) (A : Submodule R V) : A ≤ sat r A :=
  fun _ hx => ⟨0,by simpa using hx⟩

private theorem enlarge {r : R} {A B : Submodule R V} (h : A ≤ sat r B) :
    sat r A ≤ sat r B := by
  rintro x ⟨n,hn⟩
  obtain ⟨m,hm⟩ := h hn
  exact ⟨m+n,by rwa [pow_add,mul_smul]⟩

private theorem descend {f : I → R} (hf : Ideal.span (Set.range f) = ⊤)
    {P : Submodule R V} {x : V} (hx : ∀ i, x ∈ sat (f i) P) : x ∈ P := by
  apply P.mem_of_span_eq_top_of_smul_pow_mem _ hf
  rintro ⟨_,i,rfl⟩
  exact hx i

private theorem patching [Fintype I] {f : I → R} {L : I → Submodule R V}
    (ov : ∀ i j, L i ≤ sat (f i) (L j))
    (gen : ∀ i, ∃ s : Finset V, sat (f i) (Submodule.span R (s : Set V)) = L i)
    (i : I) : sat (f i) (⨅ j, L j) = L i := by
  apply le_antisymm
  · have satL : sat (f i) (L i) ≤ L i := by
      obtain ⟨s,hs⟩ := gen i
      rw [← hs]
      exact enlarge le_rfl
    exact le_trans (enlarge ((iInf_le L i).trans (incl (f i) _))) satL
  intro x hx
  choose n hn using (fun j => show ∃ n : ℕ, f i ^ n • x ∈ L j from ov i j hx)
  refine ⟨Finset.univ.sup n,(Submodule.mem_iInf L).mpr ?_⟩
  intro j
  have le : n j ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ j)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
  rw [hk,add_comm,pow_add,mul_smul]
  exact (L j).smul_mem _ (hn j)

private theorem finiteOrder [Fintype I] {f : I → R} (hf : Ideal.span (Set.range f) = ⊤)
    (A : Submodule R V)
    (gen : ∀ i, ∃ s : Finset V, sat (f i) (Submodule.span R (s : Set V)) = sat (f i) A) :
    A.FG := by
  classical
  choose s hs using gen
  have clear (i : I) (v : s i) : ∃ n : ℕ, (f i)^n • v.val ∈ A := by
    change v.val ∈ sat (f i) A
    rw [← hs]
    exact incl _ _ (Submodule.subset_span v.property)
  choose n hn using clear
  let g := fun v : (Σ i, ↥(s i)) => (f v.1)^(n v.1 v.2) • v.2.val
  let P := Submodule.span R (Set.range g)
  refine Submodule.fg_def.mpr ⟨Set.range g,Set.finite_range g,le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v,rfl⟩
    exact hn _ _
  intro x hx
  apply descend hf
  intro i
  have le : Submodule.span R (s i : Set V) ≤ sat (f i) P := by
    apply Submodule.span_le.mpr
    intro v hv
    let w : s i := ⟨v,hv⟩
    exact ⟨n i w, Submodule.subset_span (Set.mem_range_self (f := g) ⟨i,w⟩)⟩
  have m := incl (f i) A hx
  rw [← hs] at m
  exact enlarge le m
end

section
variable {R K H : Type} [CommRing R] [Field K] [Algebra R K] [CommRing H] [Algebra R H]
    [HopfAlgebra K H] [IsScalarTower R K H]

private theorem clearSquare (A : Submodule R H) (r : R) :
    square K (sat r A) ≤ sat r (square K A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,⟨m,hm⟩,y,⟨n,hn⟩,rfl⟩
  refine ⟨m+n,?_⟩
  rw [pow_add,mul_smul,← TensorProduct.tmul_smul,TensorProduct.smul_tmul']
  exact Submodule.subset_span ⟨_,hm,_,hn,rfl⟩

private theorem localize {A : Submodule R H} (o : OrderData K A) (r : R) :
    Patch K r (sat r A) := by
  obtain ⟨⟨s,hs⟩,_,full,unit,mul,inv,eps,delta⟩ := o
  refine ⟨⟨s,by rw [hs]⟩,?_,incl r _ unit,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨c,hc,h⟩ := full x
    exact ⟨c,hc,incl r _ h⟩
  · rintro x ⟨m,hm⟩ y ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact mul _ hm _ hn
  · rintro x ⟨n,hn⟩
    exact ⟨n,by rw [← LinearMap.map_smul_of_tower]; exact inv _ hn⟩
  · rintro x ⟨n,hn⟩
    exact ⟨n,by rw [← LinearMap.map_smul_of_tower]; exact eps _ hn⟩
  · rintro x ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [← LinearMap.map_smul_of_tower]
    have le : square K A ≤ square K (sat r A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact Submodule.subset_span ⟨a,incl r _ ha,b,incl r _ hb,rfl⟩
    exact le (delta _ hn)
end

theorem OMA.solution : type_of% @OMA.S_mo_333580.main := by
  intro R K H _ _ _ _ _ _ _ _ _ _ I _ _ f nz cover L
  constructor
  · rintro ⟨h,ov⟩
    let A := ⨅ i, L i
    have eq (i) : sat (f i) A = L i := patching ov (fun j => (h j).1) i
    have sub (i) : A ≤ L i := iInf_le L i
    have tf : Module.IsTorsionFree R H := .trans_faithfulSMul R K H
    refine ⟨A,⟨⟨?_,inferInstance,?_,?_,?_,?_,?_,?_⟩,eq⟩,?_⟩
    · apply finiteOrder cover
      intro i
      rw [eq]
      exact (h i).1
    · intro x
      let i := Classical.arbitrary I
      obtain ⟨c,hc,hm⟩ := (h i).2.1 x
      rw [← eq i] at hm
      obtain ⟨n,hn⟩ := hm
      exact ⟨f i ^ n * c,mul_ne_zero (pow_ne_zero _ (nz i)) hc, by rwa [mul_smul]⟩
    · exact (Submodule.mem_iInf L).mpr (fun i => (h i).2.2.1)
    · intro x hx y hy
      exact (Submodule.mem_iInf L).mpr (fun i => (h i).2.2.2.1 x (sub i hx) y (sub i hy))
    · intro x hx
      exact (Submodule.mem_iInf L).mpr (fun i => (h i).2.2.2.2.1 _ (sub i hx))
    · intro x hx
      exact descend cover (fun i => (h i).2.2.2.2.2.1 _ (sub i hx))
    · intro x hx
      apply descend cover
      intro i
      have hm := (h i).2.2.2.2.2.2 _ (sub i hx)
      rw [← eq i] at hm
      exact enlarge (clearSquare A (f i)) hm
    · rintro B ⟨_,hb⟩
      apply le_antisymm
      · intro x hx
        exact (Submodule.mem_iInf L).mpr (fun i => hb i ▸ incl (f i) B hx)
      · intro x hx
        exact descend cover (fun i => by rw [hb]; exact sub i hx)
  · rintro ⟨A,⟨ha,he⟩,_⟩
    refine ⟨fun i => by rw [← he i]; exact localize ha _,?_⟩
    intro i j
    rw [← he i,← he j]
    exact enlarge ((incl _ _).trans (incl _ _))
