import OMAStatements.S_mo_83554

-- Problem: pi_1 of algebraic varieties and long exact sequence of a fibration (mo-83554)
-- First-principles proof of OMA.S_mo_83554.main.

open OMA.S_mo_83554

/-! ## Section 1: Simplicial Degenerate-Basepoint and Kan Fibration Lemmas -/

private theorem degPt_face (X : SSet) (x0 : X.obj 0) :
    ∀ (n : Nat) (i : Fin (n + 2)), X.face n i (degPt X x0 (n + 1)) = degPt X x0 n
  | 0, ⟨0, _⟩ => X.face_degen_eq 0 ⟨0, by decide⟩ x0
  | 0, ⟨1, _⟩ => X.face_degen_succ 0 ⟨0, by decide⟩ x0
  | k + 1, ⟨0, _⟩ => X.face_degen_eq (k + 1) ⟨0, by omega⟩ (degPt X x0 (k + 1))
  | k + 1, ⟨1, _⟩ => X.face_degen_succ (k + 1) ⟨0, by omega⟩ (degPt X x0 (k + 1))
  | k + 1, ⟨m + 2, hm⟩ => by
    have h := X.face_degen_gt k ⟨m + 2, hm⟩ ⟨0, by omega⟩ (show 0 + 1 < m + 2 by omega)
      (degPt X x0 (k + 1))
    change X.face (k + 1) ⟨m + 2, hm⟩ (X.degen (k + 1) ⟨0, by omega⟩ (degPt X x0 (k + 1))) =
      degPt X x0 (k + 1)
    rw [h]
    exact congrArg (X.degen k ⟨0, by omega⟩) (degPt_face X x0 k ⟨m + 1, by omega⟩)

private theorem degPt_degen (X : SSet) (x0 : X.obj 0) :
    ∀ (n : Nat) (i : Fin (n + 1)), X.degen n i (degPt X x0 n) = degPt X x0 (n + 1)
  | 0, ⟨0, _⟩ => rfl
  | k + 1, ⟨0, _⟩ => rfl
  | k + 1, ⟨v + 1, hv⟩ => by
    have h := X.degen_degen k ⟨0, by omega⟩ ⟨v, by omega⟩ (Nat.zero_le _) (degPt X x0 k)
    rw [degPt_degen X x0 k ⟨v, by omega⟩] at h
    exact h.symm

private theorem map_degPt {X Y : SSet} (f : SSetMap X Y) (x0 : X.obj 0) :
    ∀ n : Nat, f.map n (degPt X x0 n) = degPt Y (f.map 0 x0) n
  | 0 => rfl
  | n + 1 => by
    dsimp only [degPt]
    rw [f.map_degen, map_degPt f x0 n]

private theorem ptMap_degPt {X Y : PointedSSet} (f : PointedSSetMap X Y) (n : Nat) :
    f.map n (degPt X.sset X.pt n) = degPt Y.sset Y.pt n := by
  rw [map_degPt f.toSSetMap X.pt n, f.map_pt]

private theorem fiber_isKan {E B : SSet} (p : SSetMap E B) (b0 : B.obj 0)
    (hp : IsKanFibration p) : IsKanComplex (FiberSSet p b0) where
  fill1 k e _ _ := by
    have h0 : p.map 0 e.val = B.face 0 ⟨1 - k.val, by omega⟩ (degPt B b0 1) := by
      rw [e.property, degPt_face B b0 0 ⟨1 - k.val, by omega⟩]
    rcases hp.fill1 k e.val (degPt B b0 1) h0 with ⟨x, hpx, hfx⟩
    exact ⟨⟨x, hpx⟩, rfl, Subtype.ext hfx⟩
  fill2 k f _ _ hcompat := by
    have hproj : ∀ (i : Fin 3) (hi : i ≠ k),
        p.map 1 (f i hi).val = B.face 1 i (degPt B b0 2) := fun i hi => by
      rw [(f i hi).property, degPt_face B b0 1 i]
    have hc : ∀ (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
        E.face 0 ⟨i.val, by omega⟩ (f j hj).val =
        E.face 0 ⟨j.val - 1, by omega⟩ (f i hi).val := fun i j hi hj hij =>
      congrArg Subtype.val (hcompat i j hi hj hij)
    rcases hp.fill2 k (fun i hi => (f i hi).val) (degPt B b0 2) hproj hc with ⟨x, hpx, hfx⟩
    exact ⟨⟨x, hpx⟩, rfl, fun i hi => Subtype.ext (hfx i hi)⟩
  fill3 k f _ _ hcompat := by
    have hproj : ∀ (i : Fin 4) (hi : i ≠ k),
        p.map 2 (f i hi).val = B.face 2 i (degPt B b0 3) := fun i hi => by
      rw [(f i hi).property, degPt_face B b0 2 i]
    have hc : ∀ (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
        E.face 1 ⟨i.val, by omega⟩ (f j hj).val =
        E.face 1 ⟨j.val - 1, by omega⟩ (f i hi).val := fun i j hi hj hij =>
      congrArg Subtype.val (hcompat i j hi hj hij)
    rcases hp.fill3 k (fun i hi => (f i hi).val) (degPt B b0 3) hproj hc with ⟨x, hpx, hfx⟩
    exact ⟨⟨x, hpx⟩, rfl, fun i hi => Subtype.ext (hfx i hi)⟩

private theorem total_isKan {E B : SSet} (p : SSetMap E B)
    (hp : IsKanFibration p) (hB : IsKanComplex B) : IsKanComplex E where
  fill1 k e _ _ := by
    rcases hB.fill1 k (p.map 0 e) () rfl with ⟨b, _, hb⟩
    rcases hp.fill1 k e b hb.symm with ⟨x, _, hfx⟩
    exact ⟨x, rfl, hfx⟩
  fill2 k f _ _ hcompat := by
    have hcB : ∀ (i j : Fin 3) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
        B.face 0 ⟨i.val, by omega⟩ (p.map 1 (f j hj)) =
        B.face 0 ⟨j.val - 1, by omega⟩ (p.map 1 (f i hi)) := fun i j hi hj hij => by
      rw [← p.map_face, ← p.map_face, hcompat i j hi hj hij]
    rcases hB.fill2 k (fun i hi => p.map 1 (f i hi)) () (fun _ _ => rfl) hcB with ⟨b, _, hb⟩
    rcases hp.fill2 k f b (fun i hi => (hb i hi).symm) hcompat with ⟨x, _, hfx⟩
    exact ⟨x, rfl, hfx⟩
  fill3 k f _ _ hcompat := by
    have hcB : ∀ (i j : Fin 4) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
        B.face 1 ⟨i.val, by omega⟩ (p.map 2 (f j hj)) =
        B.face 1 ⟨j.val - 1, by omega⟩ (p.map 2 (f i hi)) := fun i j hi hj hij => by
      rw [← p.map_face, ← p.map_face, hcompat i j hi hj hij]
    rcases hB.fill3 k (fun i hi => p.map 2 (f i hi)) () (fun _ _ => rfl) hcB with ⟨b, _, hb⟩
    rcases hp.fill3 k f b (fun i hi => (hb i hi).symm) hcompat with ⟨x, _, hfx⟩
    exact ⟨x, rfl, hfx⟩

/-! ## Section 2: Equivalence Relations on `Pi0` and `Pi1` for Kan Complexes -/

private theorem quot_exact_of_equiv {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (hsymm : ∀ {x y}, R x y → R y x)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {x y : α} (h : Quot.mk R x = Quot.mk R y) : R x y := by
  let P : Quot R → Prop := Quot.lift (R x) (fun _ _ hab =>
    propext ⟨fun hxa => htrans hxa hab, fun hxb => htrans hxb (hsymm hab)⟩)
  have hx : P (Quot.mk R x) := hrefl x
  rw [h] at hx
  exact hx

private theorem pi0Rel_refl (X : SSet) (x : X.obj 0) : Pi0Rel X x x :=
  ⟨X.degen 0 ⟨0, by decide⟩ x,
   X.face_degen_succ 0 ⟨0, by decide⟩ x,
   X.face_degen_eq 0 ⟨0, by decide⟩ x⟩

private theorem pi0Rel_symm {X : SSet} (hX : IsKanComplex X) {x y : X.obj 0}
    (h : Pi0Rel X x y) : Pi0Rel X y x := by
  rcases h with ⟨e, he1, he0⟩
  let f : (i : Fin 3) → i ≠ ⟨0, by decide⟩ → X.obj 1 := fun i hi =>
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => X.degen 0 ⟨0, by decide⟩ x
    | ⟨2, _⟩ => e
  have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨0, by decide⟩) (hj : j ≠ ⟨0, by decide⟩)
      (hij : i.val < j.val),
      X.face 0 ⟨i.val, by omega⟩ (f j hj) = X.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 0, _ => exact absurd (Fin.ext rfl) hi
    | _, 0 => exact absurd (Fin.ext rfl) hj
    | 1, 2 =>
      dsimp only [f]
      rw [he1, X.face_degen_succ 0 ⟨0, by decide⟩ x]
    | 1, 1 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
  rcases hX.fill2 ⟨0, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨σ, _, hσ⟩
  refine ⟨X.face 1 ⟨0, by decide⟩ σ, ?_, ?_⟩
  · have hff := X.face_face 0 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) σ
    rw [hσ ⟨2, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [he0] at hff
    exact hff.symm
  · have hff := X.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) σ
    rw [hσ ⟨1, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [X.face_degen_eq 0 ⟨0, by decide⟩ x] at hff
    exact hff.symm

private theorem pi0Rel_trans {X : SSet} (hX : IsKanComplex X) {x y z : X.obj 0}
    (h1 : Pi0Rel X x y) (h2 : Pi0Rel X y z) : Pi0Rel X x z := by
  rcases h1 with ⟨e1, he1_1, he1_0⟩
  rcases h2 with ⟨e2, he2_1, he2_0⟩
  let f : (i : Fin 3) → i ≠ ⟨1, by decide⟩ → X.obj 1 := fun i hi =>
    match i with
    | ⟨0, _⟩ => e2
    | ⟨1, _⟩ => absurd rfl hi
    | ⟨2, _⟩ => e1
  have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨1, by decide⟩) (hj : j ≠ ⟨1, by decide⟩)
      (hij : i.val < j.val),
      X.face 0 ⟨i.val, by omega⟩ (f j hj) = X.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 1, _ => exact absurd (Fin.ext rfl) hi
    | _, 1 => exact absurd (Fin.ext rfl) hj
    | 0, 2 =>
      dsimp only [f]
      rw [he1_0, he2_1]
    | 0, 0 | 2, 0 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
  rcases hX.fill2 ⟨1, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨σ, _, hσ⟩
  refine ⟨X.face 1 ⟨1, by decide⟩ σ, ?_, ?_⟩
  · have hff := X.face_face 0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) σ
    rw [hσ ⟨2, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [he1_1] at hff
    exact hff.symm
  · have hff := X.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) σ
    rw [hσ ⟨0, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [he2_0] at hff
    exact hff

private theorem pi0_exact {X : SSet} (hX : IsKanComplex X) {x y : X.obj 0}
    (h : pi0Mk x = pi0Mk y) : Pi0Rel X x y :=
  quot_exact_of_equiv (pi0Rel_refl X) (pi0Rel_symm hX) (pi0Rel_trans hX) h

private theorem pi1Rel_refl (X : PointedSSet) (e : Loop1 X) : Pi1Rel X e e :=
  ⟨X.sset.degen 1 ⟨1, by decide⟩ e.val,
   X.sset.face_degen_succ 1 ⟨1, by decide⟩ e.val,
   X.sset.face_degen_eq 1 ⟨1, by decide⟩ e.val,
   by
     have h := X.sset.face_degen_lt 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) e.val
     rw [h, e.property.1]
     rfl⟩

private theorem pi1Rel_symm {X : PointedSSet} (hX : IsKanComplex X.sset) {e1 e2 : Loop1 X}
    (h : Pi1Rel X e1 e2) : Pi1Rel X e2 e1 := by
  rcases h with ⟨σ, hσ2, hσ1, hσ0⟩
  let f : (i : Fin 4) → i ≠ ⟨1, by decide⟩ → X.sset.obj 2 := fun i hi =>
    match i with
    | ⟨0, _⟩ => degPt X.sset X.pt 2
    | ⟨1, _⟩ => absurd rfl hi
    | ⟨2, _⟩ => X.sset.degen 1 ⟨1, by decide⟩ e1.val
    | ⟨3, _⟩ => σ
  have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨1, by decide⟩) (hj : j ≠ ⟨1, by decide⟩)
      (hij : i.val < j.val),
      X.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      X.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 1, _ => exact absurd (Fin.ext rfl) hi
    | _, 1 => exact absurd (Fin.ext rfl) hj
    | 0, 2 =>
      dsimp only [f]
      rw [X.sset.face_degen_lt 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) e1.val,
        e1.property.1, degPt_face X.sset X.pt 1 ⟨1, by decide⟩]
      rfl
    | 0, 3 =>
      dsimp only [f]
      rw [hσ0, degPt_face X.sset X.pt 1 ⟨2, by decide⟩]
    | 2, 3 =>
      dsimp only [f]
      rw [hσ2, X.sset.face_degen_succ 1 ⟨1, by decide⟩ e1.val]
    | 0, 0 | 2, 0 | 2, 2 | 3, 0 | 3, 2 | 3, 3 | _ + 4, _ | _, _ + 4 => omega
  rcases hX.fill3 ⟨1, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨τ, _, hτ⟩
  refine ⟨X.sset.face 2 ⟨1, by decide⟩ τ, ?_, ?_, ?_⟩
  · have hff := X.sset.face_face 1 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hτ ⟨3, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [hσ1] at hff
    exact hff.symm
  · have hff := X.sset.face_face 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) τ
    rw [hτ ⟨2, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [X.sset.face_degen_eq 1 ⟨1, by decide⟩ e1.val] at hff
    exact hff.symm
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) τ
    rw [hτ ⟨0, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [degPt_face X.sset X.pt 1 ⟨0, by decide⟩] at hff
    exact hff

private theorem pi1Rel_trans {X : PointedSSet} (hX : IsKanComplex X.sset) {e1 e2 e3 : Loop1 X}
    (h1 : Pi1Rel X e1 e2) (h2 : Pi1Rel X e2 e3) : Pi1Rel X e1 e3 := by
  rcases h1 with ⟨σ1, h1_2, h1_1, h1_0⟩
  rcases h2 with ⟨σ2, h2_2, h2_1, h2_0⟩
  let f : (i : Fin 4) → i ≠ ⟨2, by decide⟩ → X.sset.obj 2 := fun i hi =>
    match i with
    | ⟨0, _⟩ => degPt X.sset X.pt 2
    | ⟨1, _⟩ => σ2
    | ⟨2, _⟩ => absurd rfl hi
    | ⟨3, _⟩ => σ1
  have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨2, by decide⟩) (hj : j ≠ ⟨2, by decide⟩)
      (hij : i.val < j.val),
      X.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      X.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 2, _ => exact absurd (Fin.ext rfl) hi
    | _, 2 => exact absurd (Fin.ext rfl) hj
    | 0, 1 =>
      dsimp only [f]
      rw [h2_0, degPt_face X.sset X.pt 1 ⟨0, by decide⟩]
    | 0, 3 =>
      dsimp only [f]
      rw [h1_0, degPt_face X.sset X.pt 1 ⟨2, by decide⟩]
    | 1, 3 =>
      dsimp only [f]
      rw [h1_1, h2_2]
    | 0, 0 | 1, 0 | 1, 1 | 3, 0 | 3, 1 | 3, 3 | _ + 4, _ | _, _ + 4 => omega
  rcases hX.fill3 ⟨2, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨τ, _, hτ⟩
  refine ⟨X.sset.face 2 ⟨2, by decide⟩ τ, ?_, ?_, ?_⟩
  · have hff := X.sset.face_face 1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hτ ⟨3, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [h1_2] at hff
    exact hff.symm
  · have hff := X.sset.face_face 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) τ
    rw [hτ ⟨1, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [h2_1] at hff
    exact hff
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) τ
    rw [hτ ⟨0, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [degPt_face X.sset X.pt 1 ⟨1, by decide⟩] at hff
    exact hff

private theorem pi1_exact {X : PointedSSet} (hX : IsKanComplex X.sset) {e1 e2 : Loop1 X}
    (h : pi1Mk e1 = pi1Mk e2) : Pi1Rel X e1 e2 :=
  quot_exact_of_equiv (pi1Rel_refl X) (pi1Rel_symm hX) (pi1Rel_trans hX) h

private theorem pi1Rel_of_d0 {X : PointedSSet} (hX : IsKanComplex X.sset) {γ : Loop1 X}
    (σ : X.sset.obj 2)
    (h2 : X.sset.face 1 ⟨2, by decide⟩ σ = degPt X.sset X.pt 1)
    (h1 : X.sset.face 1 ⟨1, by decide⟩ σ = degPt X.sset X.pt 1)
    (h0 : X.sset.face 1 ⟨0, by decide⟩ σ = γ.val) :
    Pi1Rel X γ (loop1One X) := by
  let f : (i : Fin 4) → i ≠ ⟨0, by decide⟩ → X.sset.obj 2 := fun i hi =>
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => degPt X.sset X.pt 2
    | ⟨2, _⟩ => degPt X.sset X.pt 2
    | ⟨3, _⟩ => σ
  have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨0, by decide⟩) (hj : j ≠ ⟨0, by decide⟩)
      (hij : i.val < j.val),
      X.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      X.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 0, _ => exact absurd (Fin.ext rfl) hi
    | _, 0 => exact absurd (Fin.ext rfl) hj
    | 1, 2 => rfl
    | 1, 3 =>
      dsimp only [f]
      rw [h1, degPt_face X.sset X.pt 1 ⟨2, by decide⟩]
    | 2, 3 =>
      dsimp only [f]
      rw [h2, degPt_face X.sset X.pt 1 ⟨2, by decide⟩]
    | 1, 1 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 | _ + 4, _ | _, _ + 4 => omega
  rcases hX.fill3 ⟨0, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨τ, _, hτ⟩
  refine ⟨X.sset.face 2 ⟨0, by decide⟩ τ, ?_, ?_, ?_⟩
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hτ ⟨3, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [h0] at hff
    exact hff.symm
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) τ
    rw [hτ ⟨2, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [degPt_face X.sset X.pt 1 ⟨0, by decide⟩] at hff
    exact hff.symm
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) τ
    rw [hτ ⟨1, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [degPt_face X.sset X.pt 1 ⟨0, by decide⟩] at hff
    exact hff.symm

private theorem d0_of_pi1Rel {X : PointedSSet} (hX : IsKanComplex X.sset) {γ : Loop1 X}
    (h : Pi1Rel X γ (loop1One X)) :
    ∃ σ : X.sset.obj 2,
      X.sset.face 1 ⟨2, by decide⟩ σ = degPt X.sset X.pt 1 ∧
      X.sset.face 1 ⟨1, by decide⟩ σ = degPt X.sset X.pt 1 ∧
      X.sset.face 1 ⟨0, by decide⟩ σ = γ.val := by
  rcases h with ⟨σ0, hσ2, hσ1, hσ0⟩
  let f : (i : Fin 4) → i ≠ ⟨3, by decide⟩ → X.sset.obj 2 := fun i hi =>
    match i with
    | ⟨0, _⟩ => σ0
    | ⟨1, _⟩ => degPt X.sset X.pt 2
    | ⟨2, _⟩ => degPt X.sset X.pt 2
    | ⟨3, _⟩ => absurd rfl hi
  have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨3, by decide⟩) (hj : j ≠ ⟨3, by decide⟩)
      (hij : i.val < j.val),
      X.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      X.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 3, _ => exact absurd (Fin.ext rfl) hi
    | _, 3 => exact absurd (Fin.ext rfl) hj
    | 0, 1 =>
      dsimp only [f]
      rw [hσ0, degPt_face X.sset X.pt 1 ⟨0, by decide⟩]
    | 0, 2 =>
      dsimp only [f]
      rw [hσ1, degPt_face X.sset X.pt 1 ⟨0, by decide⟩]
      rfl
    | 1, 2 => rfl
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | _ + 4, _ | _, _ + 4 => omega
  rcases hX.fill3 ⟨3, by decide⟩ f () (fun _ _ => rfl) hcompat with ⟨τ, _, hτ⟩
  refine ⟨X.sset.face 2 ⟨3, by decide⟩ τ, ?_, ?_, ?_⟩
  · have hff := X.sset.face_face 1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hff, hτ ⟨2, by decide⟩ (by decide)]
    dsimp only [f]
    exact degPt_face X.sset X.pt 1 ⟨2, by decide⟩
  · have hff := X.sset.face_face 1 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hff, hτ ⟨1, by decide⟩ (by decide)]
    dsimp only [f]
    exact degPt_face X.sset X.pt 1 ⟨2, by decide⟩
  · have hff := X.sset.face_face 1 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) τ
    rw [hff, hτ ⟨0, by decide⟩ (by decide)]
    dsimp only [f]
    exact hσ2

/-! ## Section 3: Long Exact Sequence of a General Kan Fibration -/

private theorem sphere2_lift_exists {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (α : Sphere2 B) :
    ∃ α' : E.sset.obj 2,
      p.map 2 α' = α.val ∧
      E.sset.face 1 ⟨1, by decide⟩ α' = degPt E.sset E.pt 1 ∧
      E.sset.face 1 ⟨2, by decide⟩ α' = degPt E.sset E.pt 1 := by
  let f : (i : Fin 3) → i ≠ ⟨0, by decide⟩ → E.sset.obj 1 := fun i hi =>
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => degPt E.sset E.pt 1
    | ⟨2, _⟩ => degPt E.sset E.pt 1
  have hproj : ∀ (i : Fin 3) (hi : i ≠ ⟨0, by decide⟩),
      p.map 1 (f i hi) = B.sset.face 1 i α.val := by
    intro i hi
    match i with
    | ⟨0, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩ => dsimp only [f]; rw [ptMap_degPt p 1, α.property.2.1]
    | ⟨2, _⟩ => dsimp only [f]; rw [ptMap_degPt p 1, α.property.2.2]
  have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨0, by decide⟩) (hj : j ≠ ⟨0, by decide⟩)
      (hij : i.val < j.val),
      E.sset.face 0 ⟨i.val, by omega⟩ (f j hj) =
      E.sset.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 0, _ => exact absurd (Fin.ext rfl) hi
    | _, 0 => exact absurd (Fin.ext rfl) hj
    | 1, 2 => rfl
    | 1, 1 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
  rcases hp.fill2 ⟨0, by decide⟩ f α.val hproj hcompat with ⟨α', hpα', hface⟩
  exact ⟨α', hpα', hface ⟨1, by decide⟩ (by decide), hface ⟨2, by decide⟩ (by decide)⟩

private def d0LoopOfLift {E B : PointedSSet} (p : PointedSSetMap E B)
    (α : Sphere2 B) (α' : E.sset.obj 2)
    (hpα' : p.map 2 α' = α.val)
    (h1 : E.sset.face 1 ⟨1, by decide⟩ α' = degPt E.sset E.pt 1)
    (h2 : E.sset.face 1 ⟨2, by decide⟩ α' = degPt E.sset E.pt 1) :
    Loop1 (PointedFiber p) :=
  ⟨⟨E.sset.face 1 ⟨0, by decide⟩ α', by
      rw [p.map_face, hpα', α.property.1]⟩,
   Subtype.ext (by
     change E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ α') = E.pt
     have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) α'
     rw [h1, degPt_face E.sset E.pt 0 ⟨0, by decide⟩] at hff
     exact hff.symm),
   Subtype.ext (by
     change E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ α') = E.pt
     have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) α'
     rw [h2, degPt_face E.sset E.pt 0 ⟨0, by decide⟩] at hff
     exact hff.symm)⟩

private theorem d2_rel_of_pi2Rel {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap)
    {α β : Sphere2 B} (hrel : Pi2Rel B α β)
    (α' β' : E.sset.obj 2)
    (hpα' : p.map 2 α' = α.val)
    (hα1 : E.sset.face 1 ⟨1, by decide⟩ α' = degPt E.sset E.pt 1)
    (hα2 : E.sset.face 1 ⟨2, by decide⟩ α' = degPt E.sset E.pt 1)
    (hpβ' : p.map 2 β' = β.val)
    (hβ1 : E.sset.face 1 ⟨1, by decide⟩ β' = degPt E.sset E.pt 1)
    (hβ2 : E.sset.face 1 ⟨2, by decide⟩ β' = degPt E.sset E.pt 1) :
    Pi1Rel (PointedFiber p)
      (d0LoopOfLift p α α' hpα' hα1 hα2)
      (d0LoopOfLift p β β' hpβ' hβ1 hβ2) := by
  rcases hrel with ⟨τ, hτ3, hτ2, hτ1, hτ0⟩
  let f : (i : Fin 4) → i ≠ ⟨0, by decide⟩ → E.sset.obj 2 := fun i hi =>
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => degPt E.sset E.pt 2
    | ⟨2, _⟩ => β'
    | ⟨3, _⟩ => α'
  have hproj : ∀ (i : Fin 4) (hi : i ≠ ⟨0, by decide⟩),
      p.map 2 (f i hi) = B.sset.face 2 i τ := by
    intro i hi
    match i with
    | ⟨0, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩ => dsimp only [f]; rw [ptMap_degPt p 2, hτ1]
    | ⟨2, _⟩ => dsimp only [f]; rw [hpβ', hτ2]
    | ⟨3, _⟩ => dsimp only [f]; rw [hpα', hτ3]
  have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨0, by decide⟩) (hj : j ≠ ⟨0, by decide⟩)
      (hij : i.val < j.val),
      E.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
      E.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 0, _ => exact absurd (Fin.ext rfl) hi
    | _, 0 => exact absurd (Fin.ext rfl) hj
    | 1, 2 => dsimp only [f]; rw [hβ1, degPt_face E.sset E.pt 1 ⟨1, by decide⟩]
    | 1, 3 => dsimp only [f]; rw [hα1, degPt_face E.sset E.pt 1 ⟨2, by decide⟩]
    | 2, 3 => dsimp only [f]; rw [hα2, hβ2]
    | 1, 1 | 2, 1 | 2, 2 | 3, 1 | 3, 2 | 3, 3 | _ + 4, _ | _, _ + 4 => omega
  rcases hp.fill3 ⟨0, by decide⟩ f τ hproj hcompat with ⟨τ', hpτ', hτ'⟩
  refine ⟨⟨E.sset.face 2 ⟨0, by decide⟩ τ', by rw [p.map_face, hpτ', hτ0]⟩,
    Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · change E.sset.face 1 ⟨2, by decide⟩ (E.sset.face 2 ⟨0, by decide⟩ τ') =
      E.sset.face 1 ⟨0, by decide⟩ α'
    have hff := E.sset.face_face 1 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) τ'
    rw [hτ' ⟨3, by decide⟩ (by decide)] at hff
    exact hff.symm
  · change E.sset.face 1 ⟨1, by decide⟩ (E.sset.face 2 ⟨0, by decide⟩ τ') =
      E.sset.face 1 ⟨0, by decide⟩ β'
    have hff := E.sset.face_face 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) τ'
    rw [hτ' ⟨2, by decide⟩ (by decide)] at hff
    exact hff.symm
  · change E.sset.face 1 ⟨0, by decide⟩ (E.sset.face 2 ⟨0, by decide⟩ τ') =
      degPt E.sset E.pt 1
    have hff := E.sset.face_face 1 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) τ'
    rw [hτ' ⟨1, by decide⟩ (by decide)] at hff
    dsimp only [f] at hff
    rw [degPt_face E.sset E.pt 1 ⟨0, by decide⟩] at hff
    exact hff.symm

private theorem pi2Rel_refl (X : PointedSSet) (α : Sphere2 X) : Pi2Rel X α α :=
  ⟨X.sset.degen 2 ⟨2, by decide⟩ α.val,
   X.sset.face_degen_succ 2 ⟨2, by decide⟩ α.val,
   X.sset.face_degen_eq 2 ⟨2, by decide⟩ α.val,
   by
     have h := X.sset.face_degen_lt 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) α.val
     dsimp only at h
     rw [h, α.property.2.1, degPt_degen X.sset X.pt 1 ⟨1, by decide⟩],
   by
     have h := X.sset.face_degen_lt 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) α.val
     dsimp only at h
     rw [h, α.property.1, degPt_degen X.sset X.pt 1 ⟨1, by decide⟩]⟩

private theorem loop1_lift_exists {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (b : Loop1 B) :
    ∃ b' : E.sset.obj 1, p.map 1 b' = b.val ∧ E.sset.face 0 ⟨1, by decide⟩ b' = E.pt := by
  have h0 : p.map 0 E.pt = B.sset.face 0 ⟨1 - 0, by decide⟩ b.val := by
    rw [p.map_pt, b.property.2]
  exact hp.fill1 ⟨0, by decide⟩ E.pt b.val h0

private def d0PtOfLift {E B : PointedSSet} (p : PointedSSetMap E B)
    (b : Loop1 B) (b' : E.sset.obj 1) (hpb' : p.map 1 b' = b.val) :
    (PointedFiber p).sset.obj 0 :=
  ⟨E.sset.face 0 ⟨0, by decide⟩ b', by
    rw [p.map_face, hpb', b.property.1]; rfl⟩

private theorem d1_rel_of_pi1Rel {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap)
    {b1 b2 : Loop1 B} (hrel : Pi1Rel B b1 b2)
    (b1' b2' : E.sset.obj 1)
    (hpb1 : p.map 1 b1' = b1.val) (hb1 : E.sset.face 0 ⟨1, by decide⟩ b1' = E.pt)
    (hpb2 : p.map 1 b2' = b2.val) (hb2 : E.sset.face 0 ⟨1, by decide⟩ b2' = E.pt) :
    Pi0Rel (PointedFiber p).sset (d0PtOfLift p b1 b1' hpb1) (d0PtOfLift p b2 b2' hpb2) := by
  rcases hrel with ⟨σ, hσ2, hσ1, hσ0⟩
  let f : (i : Fin 3) → i ≠ ⟨0, by decide⟩ → E.sset.obj 1 := fun i hi =>
    match i with
    | ⟨0, _⟩ => absurd rfl hi
    | ⟨1, _⟩ => b2'
    | ⟨2, _⟩ => b1'
  have hproj : ∀ (i : Fin 3) (hi : i ≠ ⟨0, by decide⟩),
      p.map 1 (f i hi) = B.sset.face 1 i σ := by
    intro i hi
    match i with
    | ⟨0, _⟩ => exact absurd rfl hi
    | ⟨1, _⟩ => dsimp only [f]; rw [hpb2, hσ1]
    | ⟨2, _⟩ => dsimp only [f]; rw [hpb1, hσ2]
  have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨0, by decide⟩) (hj : j ≠ ⟨0, by decide⟩)
      (hij : i.val < j.val),
      E.sset.face 0 ⟨i.val, by omega⟩ (f j hj) =
      E.sset.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
    rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
    dsimp only at hij
    match iv, jv with
    | 0, _ => exact absurd (Fin.ext rfl) hi
    | _, 0 => exact absurd (Fin.ext rfl) hj
    | 1, 2 => dsimp only [f]; rw [hb1, hb2]
    | 1, 1 | 2, 1 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
  rcases hp.fill2 ⟨0, by decide⟩ f σ hproj hcompat with ⟨σ', hpσ', hσ'⟩
  refine ⟨⟨E.sset.face 1 ⟨0, by decide⟩ σ', by rw [p.map_face, hpσ', hσ0]⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩
  · change E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ σ') =
      E.sset.face 0 ⟨0, by decide⟩ b1'
    have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) σ'
    rw [hσ' ⟨2, by decide⟩ (by decide)] at hff
    exact hff.symm
  · change E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨0, by decide⟩ σ') =
      E.sset.face 0 ⟨0, by decide⟩ b2'
    have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) σ'
    rw [hσ' ⟨1, by decide⟩ (by decide)] at hff
    exact hff.symm

private theorem kanFibration_hasHomotopyLES {E B : PointedSSet} (p : PointedSSetMap E B)
    (hp : IsKanFibration p.toSSetMap) (hB : IsKanComplex B.sset) :
    HasHomotopyLES p := by
  have hF : IsKanComplex (PointedFiber p).sset := fiber_isKan p.toSSetMap B.pt hp
  have hE : IsKanComplex E.sset := total_isKan p.toSSetMap hp hB
  let lift2 (α : Sphere2 B) := Classical.choose (sphere2_lift_exists p hp α)
  let hlift2 (α : Sphere2 B) := Classical.choose_spec (sphere2_lift_exists p hp α)
  let d2 : Pi2 B → Pi1 (PointedFiber p) :=
    Quot.lift
      (fun α => pi1Mk (d0LoopOfLift p α (lift2 α) (hlift2 α).1 (hlift2 α).2.1 (hlift2 α).2.2))
      (fun α β hrel => Quot.sound (d2_rel_of_pi2Rel p hp hrel (lift2 α) (lift2 β)
        (hlift2 α).1 (hlift2 α).2.1 (hlift2 α).2.2
        (hlift2 β).1 (hlift2 β).2.1 (hlift2 β).2.2))
  have hd2_eq : ∀ (α : Sphere2 B) (α' : E.sset.obj 2)
      (hpα' : p.map 2 α' = α.val)
      (h1 : E.sset.face 1 ⟨1, by decide⟩ α' = degPt E.sset E.pt 1)
      (h2 : E.sset.face 1 ⟨2, by decide⟩ α' = degPt E.sset E.pt 1),
      d2 (pi2Mk α) = pi1Mk (d0LoopOfLift p α α' hpα' h1 h2) := fun α α' hpα' h1 h2 =>
    Quot.sound (d2_rel_of_pi2Rel p hp (pi2Rel_refl B α) (lift2 α) α'
      (hlift2 α).1 (hlift2 α).2.1 (hlift2 α).2.2 hpα' h1 h2)
  let lift1 (b : Loop1 B) := Classical.choose (loop1_lift_exists p hp b)
  let hlift1 (b : Loop1 B) := Classical.choose_spec (loop1_lift_exists p hp b)
  let d1 : Pi1 B → Pi0 (PointedFiber p).sset :=
    Quot.lift
      (fun b => pi0Mk (d0PtOfLift p b (lift1 b) (hlift1 b).1))
      (fun b1 b2 hrel => Quot.sound (d1_rel_of_pi1Rel p hp hrel (lift1 b1) (lift1 b2)
        (hlift1 b1).1 (hlift1 b1).2 (hlift1 b2).1 (hlift1 b2).2))
  have hd1_eq : ∀ (b : Loop1 B) (b' : E.sset.obj 1)
      (hpb' : p.map 1 b' = b.val) (hb' : E.sset.face 0 ⟨1, by decide⟩ b' = E.pt),
      d1 (pi1Mk b) = pi0Mk (d0PtOfLift p b b' hpb') := fun b b' hpb' hb' =>
    Quot.sound (d1_rel_of_pi1Rel p hp (pi1Rel_refl B b) (lift1 b) b'
      (hlift1 b).1 (hlift1 b).2 hpb' hb')
  refine ⟨d2, d1, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Exactness at Pi2 B
  · intro x
    refine Quot.inductionOn x (fun α => ⟨?_, ?_⟩)
    · intro hd2
      have hrel := pi1_exact hF hd2
      rcases hrel with ⟨σ, hσ2, hσ1, hσ0⟩
      let τB := B.sset.degen 2 ⟨2, by decide⟩ α.val
      let f : (i : Fin 4) → i ≠ ⟨2, by decide⟩ → E.sset.obj 2 := fun i hi =>
        match i with
        | ⟨0, _⟩ => σ.val
        | ⟨1, _⟩ => degPt E.sset E.pt 2
        | ⟨2, _⟩ => absurd rfl hi
        | ⟨3, _⟩ => lift2 α
      have hproj : ∀ (i : Fin 4) (hi : i ≠ ⟨2, by decide⟩),
          p.map 2 (f i hi) = B.sset.face 2 i τB := by
        intro i hi
        match i with
        | ⟨0, _⟩ =>
          dsimp only [f, τB]
          have h := B.sset.face_degen_lt 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) α.val
          dsimp only at h
          rw [σ.property, h, α.property.1, degPt_degen B.sset B.pt 1 ⟨1, by decide⟩]
        | ⟨1, _⟩ =>
          dsimp only [f, τB]
          have h := B.sset.face_degen_lt 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) α.val
          dsimp only at h
          rw [ptMap_degPt p 2, h, α.property.2.1, degPt_degen B.sset B.pt 1 ⟨1, by decide⟩]
        | ⟨2, _⟩ => exact absurd rfl hi
        | ⟨3, _⟩ =>
          dsimp only [f, τB]
          rw [(hlift2 α).1, B.sset.face_degen_succ 2 ⟨2, by decide⟩ α.val]
      have hcompat : ∀ (i j : Fin 4) (hi : i ≠ ⟨2, by decide⟩) (hj : j ≠ ⟨2, by decide⟩)
          (hij : i.val < j.val),
          E.sset.face 1 ⟨i.val, by omega⟩ (f j hj) =
          E.sset.face 1 ⟨j.val - 1, by omega⟩ (f i hi) := by
        rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
        dsimp only at hij
        match iv, jv with
        | 2, _ => exact absurd (Fin.ext rfl) hi
        | _, 2 => exact absurd (Fin.ext rfl) hj
        | 0, 1 =>
          dsimp only [f]
          have h0' : E.sset.face 1 ⟨0, by decide⟩ σ.val = degPt E.sset E.pt 1 :=
            congrArg Subtype.val hσ0
          rw [h0', degPt_face E.sset E.pt 1 ⟨0, by decide⟩]
        | 0, 3 =>
          dsimp only [f]
          have h2' : E.sset.face 1 ⟨2, by decide⟩ σ.val = E.sset.face 1 ⟨0, by decide⟩ (lift2 α) :=
            congrArg Subtype.val hσ2
          exact h2'.symm
        | 1, 3 =>
          dsimp only [f]
          rw [(hlift2 α).2.1, degPt_face E.sset E.pt 1 ⟨2, by decide⟩]
        | 0, 0 | 1, 0 | 1, 1 | 3, 0 | 3, 1 | 3, 3 | _ + 4, _ | _, _ + 4 => omega
      rcases hp.fill3 ⟨2, by decide⟩ f τB hproj hcompat with ⟨τ', hpτ', hτ'⟩
      let β : Sphere2 E := ⟨E.sset.face 2 ⟨2, by decide⟩ τ',
        by
          have hff := E.sset.face_face 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) τ'
          dsimp only at hff
          rw [hff, hτ' ⟨0, by decide⟩ (by decide)]
          exact congrArg Subtype.val hσ1,
        by
          have hff := E.sset.face_face 1 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) τ'
          dsimp only at hff
          rw [hff, hτ' ⟨1, by decide⟩ (by decide)]
          exact degPt_face E.sset E.pt 1 ⟨1, by decide⟩,
        by
          have hff := E.sset.face_face 1 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) τ'
          dsimp only at hff
          rw [← hff, hτ' ⟨3, by decide⟩ (by decide)]
          exact (hlift2 α).2.2⟩
      refine ⟨pi2Mk β, congrArg pi2Mk (Subtype.ext ?_)⟩
      change p.map 2 (E.sset.face 2 ⟨2, by decide⟩ τ') = α.val
      rw [p.map_face, hpτ']
      exact B.sset.face_degen_eq 2 ⟨2, by decide⟩ α.val
    · rintro ⟨y, hy⟩
      refine Quot.inductionOn y (fun β hy' => ?_) hy
      rw [← hy']
      let pβ : Sphere2 B := ⟨p.map 2 β.val,
        by rw [← p.map_face, β.property.1, ptMap_degPt p 1],
        by rw [← p.map_face, β.property.2.1, ptMap_degPt p 1],
        by rw [← p.map_face, β.property.2.2, ptMap_degPt p 1]⟩
      change d2 (pi2Mk pβ) = pi1One (PointedFiber p)
      rw [hd2_eq pβ β.val rfl β.property.2.1 β.property.2.2]
      exact congrArg pi1Mk (Subtype.ext (Subtype.ext β.property.1))
  -- 2. Exactness at Pi1 F
  · intro x
    refine Quot.inductionOn x (fun γ => ⟨?_, ?_⟩)
    · intro htriv
      have hrel := pi1_exact hE htriv
      rcases d0_of_pi1Rel hE hrel with ⟨α', hα2, hα1, hα0⟩
      let α : Sphere2 B := ⟨p.map 2 α',
        by rw [← p.map_face, hα0]; exact γ.val.property,
        by rw [← p.map_face, hα1, ptMap_degPt p 1],
        by rw [← p.map_face, hα2, ptMap_degPt p 1]⟩
      refine ⟨pi2Mk α, ?_⟩
      change d2 (pi2Mk α) = pi1Mk γ
      rw [hd2_eq α α' rfl hα1 hα2]
      exact congrArg pi1Mk (Subtype.ext (Subtype.ext hα0))
    · rintro ⟨y, hy⟩
      refine Quot.inductionOn y (fun α hy' => ?_) hy
      rw [← hy']
      have hrel : Pi1Rel E
          ⟨E.sset.face 1 ⟨0, by decide⟩ (lift2 α),
           congrArg Subtype.val
             (d0LoopOfLift p α (lift2 α) (hlift2 α).1 (hlift2 α).2.1 (hlift2 α).2.2).property.1,
           congrArg Subtype.val
             (d0LoopOfLift p α (lift2 α) (hlift2 α).1 (hlift2 α).2.1 (hlift2 α).2.2).property.2⟩
          (loop1One E) :=
        pi1Rel_of_d0 hE (lift2 α) (hlift2 α).2.2 (hlift2 α).2.1 rfl
      exact Quot.sound hrel
  -- 3. Exactness at Pi1 E
  · intro x
    refine Quot.inductionOn x (fun e => ⟨?_, ?_⟩)
    · intro htriv
      have hrel := pi1_exact hB htriv
      rcases hrel with ⟨σ, hσ2, hσ1, hσ0⟩
      let f : (i : Fin 3) → i ≠ ⟨1, by decide⟩ → E.sset.obj 1 := fun i hi =>
        match i with
        | ⟨0, _⟩ => degPt E.sset E.pt 1
        | ⟨1, _⟩ => absurd rfl hi
        | ⟨2, _⟩ => e.val
      have hproj : ∀ (i : Fin 3) (hi : i ≠ ⟨1, by decide⟩),
          p.map 1 (f i hi) = B.sset.face 1 i σ := by
        intro i hi
        match i with
        | ⟨0, _⟩ => dsimp only [f]; rw [ptMap_degPt p 1, hσ0]
        | ⟨1, _⟩ => exact absurd rfl hi
        | ⟨2, _⟩ => dsimp only [f]; exact hσ2.symm
      have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨1, by decide⟩) (hj : j ≠ ⟨1, by decide⟩)
          (hij : i.val < j.val),
          E.sset.face 0 ⟨i.val, by omega⟩ (f j hj) =
          E.sset.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
        rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
        dsimp only at hij
        match iv, jv with
        | 1, _ => exact absurd (Fin.ext rfl) hi
        | _, 1 => exact absurd (Fin.ext rfl) hj
        | 0, 2 =>
          dsimp only [f]
          rw [e.property.1]
          exact (degPt_face E.sset E.pt 0 ⟨1, by decide⟩).symm
        | 0, 0 | 2, 0 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
      rcases hp.fill2 ⟨1, by decide⟩ f σ hproj hcompat with ⟨σ', hpσ', hσ'⟩
      let γ : Loop1 (PointedFiber p) :=
        ⟨⟨E.sset.face 1 ⟨1, by decide⟩ σ', by rw [p.map_face, hpσ', hσ1]; rfl⟩,
         Subtype.ext (by
           change E.sset.face 0 ⟨0, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ') = E.pt
           have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) σ'
           dsimp only at hff
           rw [hff, hσ' ⟨0, by decide⟩ (by decide)]
           exact degPt_face E.sset E.pt 0 ⟨0, by decide⟩),
         Subtype.ext (by
           change E.sset.face 0 ⟨1, by decide⟩ (E.sset.face 1 ⟨1, by decide⟩ σ') = E.pt
           have hff := E.sset.face_face 0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) σ'
           dsimp only at hff
           rw [← hff, hσ' ⟨2, by decide⟩ (by decide)]
           exact e.property.2)⟩
      refine ⟨pi1Mk γ, (Quot.sound ?_).symm⟩
      exact ⟨σ', hσ' ⟨2, by decide⟩ (by decide), rfl, hσ' ⟨0, by decide⟩ (by decide)⟩
    · rintro ⟨y, hy⟩
      refine Quot.inductionOn y (fun γ hy' => ?_) hy
      rw [← hy']
      exact congrArg pi1Mk (Subtype.ext γ.val.property)
  -- 4. Exactness at Pi1 B
  · intro x
    refine Quot.inductionOn x (fun b => ⟨?_, ?_⟩)
    · intro hd1
      have hrel := pi0_exact hF hd1
      rcases hrel with ⟨γ, hγ1, hγ0⟩
      let σB := B.sset.degen 1 ⟨1, by decide⟩ b.val
      let f : (i : Fin 3) → i ≠ ⟨1, by decide⟩ → E.sset.obj 1 := fun i hi =>
        match i with
        | ⟨0, _⟩ => γ.val
        | ⟨1, _⟩ => absurd rfl hi
        | ⟨2, _⟩ => lift1 b
      have hproj : ∀ (i : Fin 3) (hi : i ≠ ⟨1, by decide⟩),
          p.map 1 (f i hi) = B.sset.face 1 i σB := by
        intro i hi
        match i with
        | ⟨0, _⟩ =>
          dsimp only [f, σB]
          rw [γ.property, B.sset.face_degen_lt 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) b.val,
            b.property.1]
          rfl
        | ⟨1, _⟩ => exact absurd rfl hi
        | ⟨2, _⟩ =>
          dsimp only [f, σB]
          rw [(hlift1 b).1, B.sset.face_degen_succ 1 ⟨1, by decide⟩ b.val]
      have hcompat : ∀ (i j : Fin 3) (hi : i ≠ ⟨1, by decide⟩) (hj : j ≠ ⟨1, by decide⟩)
          (hij : i.val < j.val),
          E.sset.face 0 ⟨i.val, by omega⟩ (f j hj) =
          E.sset.face 0 ⟨j.val - 1, by omega⟩ (f i hi) := by
        rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ hi hj hij
        dsimp only at hij
        match iv, jv with
        | 1, _ => exact absurd (Fin.ext rfl) hi
        | _, 1 => exact absurd (Fin.ext rfl) hj
        | 0, 2 =>
          dsimp only [f]
          exact (congrArg Subtype.val hγ1).symm
        | 0, 0 | 2, 0 | 2, 2 | _ + 3, _ | _, _ + 3 => omega
      rcases hp.fill2 ⟨1, by decide⟩ f σB hproj hcompat with ⟨σ', hpσ', hσ'⟩
      let e : Loop1 E := ⟨E.sset.face 1 ⟨1, by decide⟩ σ',
        by
          have hff := E.sset.face_face 0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) σ'
          dsimp only at hff
          rw [hff, hσ' ⟨0, by decide⟩ (by decide)]
          exact congrArg Subtype.val hγ0,
        by
          have hff := E.sset.face_face 0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) σ'
          dsimp only at hff
          rw [← hff, hσ' ⟨2, by decide⟩ (by decide)]
          exact (hlift1 b).2⟩
      refine ⟨pi1Mk e, congrArg pi1Mk (Subtype.ext ?_)⟩
      change p.map 1 (E.sset.face 1 ⟨1, by decide⟩ σ') = b.val
      rw [p.map_face, hpσ']
      exact B.sset.face_degen_eq 1 ⟨1, by decide⟩ b.val
    · rintro ⟨y, hy⟩
      refine Quot.inductionOn y (fun e hy' => ?_) hy
      rw [← hy']
      let pe : Loop1 B := ⟨p.map 1 e.val,
        by rw [← p.map_face, e.property.1, p.map_pt],
        by rw [← p.map_face, e.property.2, p.map_pt]⟩
      change d1 (pi1Mk pe) = pi0Mk (PointedFiber p).pt
      rw [hd1_eq pe e.val rfl e.property.2]
      exact congrArg pi0Mk (Subtype.ext e.property.1)
  -- 5. Exactness at Pi0 F
  · intro x
    refine Quot.inductionOn x (fun x0 => ⟨?_, ?_⟩)
    · intro htriv
      have hrel := pi0Rel_symm hE (pi0_exact hE htriv)
      rcases hrel with ⟨e, he1, he0⟩
      let b : Loop1 B := ⟨p.map 1 e,
        by rw [← p.map_face, he0]; exact x0.property,
        by rw [← p.map_face, he1, p.map_pt]⟩
      refine ⟨pi1Mk b, ?_⟩
      change d1 (pi1Mk b) = pi0Mk x0
      rw [hd1_eq b e rfl he1]
      exact congrArg pi0Mk (Subtype.ext he0)
    · rintro ⟨y, hy⟩
      refine Quot.inductionOn y (fun b hy' => ?_) hy
      rw [← hy']
      exact Quot.sound (pi0Rel_symm hE ⟨lift1 b, (hlift1 b).2, rfl⟩)

/-! ## Section 4: Abelian Group Helpers & Profinite Artin–Mazur Tower -/

private theorem ab_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private theorem ab_neg_neg (A : AbGrp) (x : A.Carrier) : A.neg (A.neg x) = x := by
  have h := congrArg (A.add (A.neg (A.neg x))) (A.add_left_neg x)
  rw [← A.add_assoc, A.add_left_neg, A.zero_add, ab_add_zero] at h
  exact h.symm

private theorem ab_neg_add (A : AbGrp) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
      A.add_assoc x (A.neg y) y, A.add_left_neg, ab_add_zero, A.add_left_neg]
  have h2 := congrArg (fun z => A.add z (A.neg (A.add x y))) h1
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private theorem ab_add_left_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem ab_add_right_cancel (A : AbGrp) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  rw [A.add_comm a c, A.add_comm b c] at h
  exact ab_add_left_cancel A h

private theorem ab_neg_inj (A : AbGrp) {a b : A.Carrier}
    (h : A.neg a = A.neg b) : a = b := by
  have h2 := congrArg A.neg h
  rw [ab_neg_neg, ab_neg_neg] at h2
  exact h2

private theorem ab_eq_of_sub_zero (A : AbGrp) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h2 := congrArg (fun z => A.add z y) h
  rw [A.add_assoc, A.add_left_neg, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_add_four_swap (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private def AbHom (A B : AbGrp) : Type :=
  { f : A.Carrier → B.Carrier //
      f A.zero = B.zero ∧
      (∀ x y, f (A.add x y) = B.add (f x) (f y)) ∧
      (∀ x, f (A.neg x) = B.neg (f x)) }

private def mapEK1 {A B : AbGrp} (φ : AbHom A B) :
    PointedSSetMap (EK1Pointed A) (EK1Pointed B) where
  map _ c := ⟨fun u v => φ.val (c.val u v),
    fun u => by dsimp only; rw [c.property.1 u, φ.property.1],
    fun u v => by dsimp only; rw [c.property.2 u v, φ.property.2.2]⟩
  map_face _ _ _ := Subtype.ext (funext fun _ => funext fun _ => rfl)
  map_degen _ _ _ := Subtype.ext (funext fun _ => funext fun _ => rfl)
  map_pt := Subtype.ext (funext fun _ => funext fun _ => φ.property.1)

private def mapK2 {A B : AbGrp} (φ : AbHom A B) :
    PointedSSetMap (K2Pointed A) (K2Pointed B) where
  map _ f := ⟨fun u v w => φ.val (f.val u v w),
    fun u v => by dsimp only; rw [f.property.1 u v, φ.property.1],
    fun u v => by dsimp only; rw [f.property.2.1 u v, φ.property.1],
    fun u v => by dsimp only; rw [f.property.2.2.1 u v, φ.property.1],
    fun u v w => by dsimp only; rw [f.property.2.2.2.1 u v w, φ.property.2.2],
    fun u v w => by dsimp only; rw [f.property.2.2.2.2.1 u v w, φ.property.2.2],
    fun i j k l => by
      dsimp only
      have h := congrArg φ.val (f.property.2.2.2.2.2 i j k l)
      rw [φ.property.1, φ.property.2.1, φ.property.2.1, φ.property.2.1,
        φ.property.2.2, φ.property.2.2] at h
      exact h⟩
  map_face _ _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)
  map_degen _ _ _ := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => rfl)
  map_pt := Subtype.ext (funext fun _ => funext fun _ => funext fun _ => φ.property.1)

private theorem map_coboundary_comm {A B : AbGrp} (φ : AbHom A B) (n : Nat)
    (x : (EK1Pointed A).sset.obj n) :
    (coboundaryMap B).map n ((mapEK1 φ).map n x) =
    (mapK2 φ).map n ((coboundaryMap A).map n x) :=
  Subtype.ext (funext fun u => funext fun v => funext fun w => by
    change B.add (φ.val (x.val v w)) (B.add (B.neg (φ.val (x.val u w))) (φ.val (x.val u v))) =
      φ.val (A.add (x.val v w) (A.add (A.neg (x.val u w)) (x.val u v)))
    rw [φ.property.2.1, φ.property.2.1, φ.property.2.2])

private def zmodModHom {i j : profiniteIdx.Idx} (h : profiniteIdx.le i j) :
    AbHom (zmodAbGrp i.val i.property) (zmodAbGrp j.val j.property) := by
  let f : Fin i.val → Fin j.val := fun x => ⟨x.val % j.val, Nat.mod_lt _ j.property⟩
  have hf0 : f (zmodAbGrp i.val i.property).zero = (zmodAbGrp j.val j.property).zero :=
    Fin.ext (Nat.zero_mod j.val)
  have hfadd : ∀ x y, f ((zmodAbGrp i.val i.property).add x y) =
      (zmodAbGrp j.val j.property).add (f x) (f y) := fun x y => by
    rcases h with ⟨k, hk⟩
    apply Fin.ext
    change ((x.val + y.val) % i.val) % j.val = (x.val % j.val + y.val % j.val) % j.val
    have hmod : ((x.val + y.val) % i.val) % j.val = (x.val + y.val) % j.val := by
      generalize x.val + y.val = s
      rw [hk, Nat.mod_mul_right_mod]
    rw [hmod, Nat.add_mod]
  have hfneg : ∀ x, f ((zmodAbGrp i.val i.property).neg x) =
      (zmodAbGrp j.val j.property).neg (f x) := fun x => by
    have hsum : (zmodAbGrp j.val j.property).add
        (f ((zmodAbGrp i.val i.property).neg x)) (f x) = (zmodAbGrp j.val j.property).zero := by
      rw [← hfadd, (zmodAbGrp i.val i.property).add_left_neg, hf0]
    exact ab_add_right_cancel (zmodAbGrp j.val j.property)
      (hsum.trans ((zmodAbGrp j.val j.property).add_left_neg (f x)).symm)
  exact ⟨f, hf0, hfadd, hfneg⟩

/-! ## Section 5: Concrete `K(A, 1) → E K(A, 1) → K(A, 2)` Fibration -/

private theorem cochain1_0_eq_zero (A : AbGrp) (c : Cochain1 A 0) :
    c = (EK1Pointed A).pt := by
  apply Subtype.ext; funext u; funext v
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ => exact c.property.1 ⟨0, by decide⟩

private theorem cocycle2_1_eq_zero (A : AbGrp) (f : Cocycle2 A 1) :
    f = degPt (K2SSet A) (K2Pointed A).pt 1 := by
  apply Subtype.ext; funext u; funext v; funext w
  change f.val u v w = A.zero
  match u, v, w with
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact f.property.1 _ _
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact f.property.1 _ _
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact f.property.2.2.1 _ _
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact f.property.2.1 _ _
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact f.property.2.1 _ _
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact f.property.2.2.1 _ _

private theorem cocycle2_0_eq_zero (A : AbGrp) (f : Cocycle2 A 0) :
    f = (K2Pointed A).pt := by
  apply Subtype.ext; funext u; funext v; funext w
  match u, v, w with
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact f.property.1 _ _

private def mkCochain1_1 (A : AbGrp) (a : A.Carrier) : Cochain1 A 1 :=
  ⟨fun u v =>
    match u.val, v.val with
    | 0, 1 => a
    | 1, 0 => A.neg a
    | _, _ => A.zero,
   fun u => by match u with | ⟨0, _⟩ | ⟨1, _⟩ => rfl,
   fun u v => by
     match u, v with
     | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact (ab_neg_zero A).symm
     | ⟨0, _⟩, ⟨1, _⟩ => rfl
     | ⟨1, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A a).symm⟩

private theorem cochain1_1_ext (A : AbGrp) {c1 c2 : Cochain1 A 1}
    (h : c1.val ⟨0, by decide⟩ ⟨1, by decide⟩ = c2.val ⟨0, by decide⟩ ⟨1, by decide⟩) :
    c1 = c2 := by
  apply Subtype.ext; funext u; funext v
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ => rw [c1.property.1, c2.property.1]
  | ⟨1, _⟩, ⟨1, _⟩ => rw [c1.property.1, c2.property.1]
  | ⟨0, _⟩, ⟨1, _⟩ => exact h
  | ⟨1, _⟩, ⟨0, _⟩ => rw [c1.property.2, c2.property.2, h]

private def mkCochain1_2 (A : AbGrp) (e12 e02 e01 : A.Carrier) : Cochain1 A 2 :=
  ⟨fun u v =>
    match u.val, v.val with
    | 0, 1 => e01
    | 1, 0 => A.neg e01
    | 0, 2 => e02
    | 2, 0 => A.neg e02
    | 1, 2 => e12
    | 2, 1 => A.neg e12
    | _, _ => A.zero,
   fun u => by match u with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl,
   fun u v => by
     match u, v with
     | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact (ab_neg_zero A).symm
     | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => rfl
     | ⟨1, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A e01).symm
     | ⟨2, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A e02).symm
     | ⟨2, _⟩, ⟨1, _⟩ => exact (ab_neg_neg A e12).symm⟩

private theorem cochain1_2_ext (A : AbGrp) {c1 c2 : Cochain1 A 2}
    (h12 : c1.val ⟨1, by decide⟩ ⟨2, by decide⟩ = c2.val ⟨1, by decide⟩ ⟨2, by decide⟩)
    (h02 : c1.val ⟨0, by decide⟩ ⟨2, by decide⟩ = c2.val ⟨0, by decide⟩ ⟨2, by decide⟩)
    (h01 : c1.val ⟨0, by decide⟩ ⟨1, by decide⟩ = c2.val ⟨0, by decide⟩ ⟨1, by decide⟩) :
    c1 = c2 := by
  apply Subtype.ext; funext u; funext v
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rw [c1.property.1, c2.property.1]
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨1, _⟩, ⟨0, _⟩ => rw [c1.property.2, c2.property.2, h01]
  | ⟨2, _⟩, ⟨0, _⟩ => rw [c1.property.2, c2.property.2, h02]
  | ⟨2, _⟩, ⟨1, _⟩ => rw [c1.property.2, c2.property.2, h12]

private def mkCochain1_3 (A : AbGrp) (e01 e02 e03 e12 e13 e23 : A.Carrier) : Cochain1 A 3 :=
  ⟨fun u v =>
    match u.val, v.val with
    | 0, 1 => e01
    | 1, 0 => A.neg e01
    | 0, 2 => e02
    | 2, 0 => A.neg e02
    | 0, 3 => e03
    | 3, 0 => A.neg e03
    | 1, 2 => e12
    | 2, 1 => A.neg e12
    | 1, 3 => e13
    | 3, 1 => A.neg e13
    | 2, 3 => e23
    | 3, 2 => A.neg e23
    | _, _ => A.zero,
   fun u => by match u with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl,
   fun u v => by
     match u, v with
     | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
       exact (ab_neg_zero A).symm
     | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
     | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩ | ⟨2, _⟩, ⟨3, _⟩ => rfl
     | ⟨1, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A e01).symm
     | ⟨2, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A e02).symm
     | ⟨3, _⟩, ⟨0, _⟩ => exact (ab_neg_neg A e03).symm
     | ⟨2, _⟩, ⟨1, _⟩ => exact (ab_neg_neg A e12).symm
     | ⟨3, _⟩, ⟨1, _⟩ => exact (ab_neg_neg A e13).symm
     | ⟨3, _⟩, ⟨2, _⟩ => exact (ab_neg_neg A e23).symm⟩

private theorem alt3_cocycle_of_dup (A : AbGrp) {n : Nat}
    (g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A.Carrier)
    (h11 : ∀ i j, g i i j = A.zero)
    (h22 : ∀ i j, g i j j = A.zero)
    (h13 : ∀ i j, g i j i = A.zero)
    (hswap1 : ∀ i j k, g j i k = A.neg (g i j k))
    (hswap2 : ∀ i j k, g i k j = A.neg (g i j k))
    (i j k l : Fin (n + 1))
    (hdup : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l) :
    A.add (g j k l) (A.add (A.neg (g i k l)) (A.add (g i j l) (A.neg (g i j k)))) = A.zero := by
  rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h11, h11, ab_neg_zero, A.zero_add, ab_add_zero, ab_add_right_neg]
  · rw [h13, h11, ab_neg_zero, ab_add_zero, hswap1 i j l, A.zero_add, A.add_left_neg]
  · rw [h13, h13, ab_neg_zero, A.zero_add, A.zero_add]
    have heven : g j k i = g i j k := by
      rw [hswap2 j i k, hswap1 i j k, ab_neg_neg]
    rw [heven, ab_add_right_neg]
  · rw [h11, h22, ab_neg_zero, ab_add_zero, A.zero_add, A.add_left_neg]
  · rw [h13, h22, A.zero_add, A.zero_add, hswap2 i j k, ab_neg_neg, A.add_comm, A.add_left_neg]
  · rw [h22, h22, ab_neg_zero, A.zero_add, A.zero_add, ab_add_right_neg]

private theorem cocycle2_2_ext (A : AbGrp) {f1 f2 : Cocycle2 A 2}
    (h : f1.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
         f2.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) : f1 = f2 := by
  apply Subtype.ext; funext u; funext v; funext w
  by_cases huv : u = v
  · subst huv; rw [f1.property.1, f2.property.1]
  · by_cases hvw : v = w
    · subst hvw; rw [f1.property.2.1, f2.property.2.1]
    · by_cases huw : u = w
      · subst huw; rw [f1.property.2.2.1, f2.property.2.2.1]
      · rcases u with ⟨uv, huv'⟩; rcases v with ⟨vv, hvv'⟩; rcases w with ⟨wv, hwv'⟩
        have h1 : uv ≠ vv := fun e => huv (Fin.ext e)
        have h2 : vv ≠ wv := fun e => hvw (Fin.ext e)
        have h3 : uv ≠ wv := fun e => huw (Fin.ext e)
        match uv, vv, wv with
        | 0, 1, 2 => exact h
        | 1, 0, 2 => rw [f1.property.2.2.2.1, f2.property.2.2.2.1, h]
        | 0, 2, 1 => rw [f1.property.2.2.2.2.1, f2.property.2.2.2.2.1, h]
        | 1, 2, 0 =>
          rw [f1.property.2.2.2.2.1, f1.property.2.2.2.1, f2.property.2.2.2.2.1, f2.property.2.2.2.1, h]
        | 2, 0, 1 =>
          rw [f1.property.2.2.2.1, f1.property.2.2.2.2.1, f2.property.2.2.2.1, f2.property.2.2.2.2.1, h]
        | 2, 1, 0 =>
          rw [f1.property.2.2.2.1, f1.property.2.2.2.2.1, f1.property.2.2.2.1,
            f2.property.2.2.2.1, f2.property.2.2.2.2.1, f2.property.2.2.2.1, h]
        | 0, 0, _ | 1, 1, _ | 2, 2, _
        | _, 0, 0 | _, 1, 1 | _, 2, 2
        | 0, _, 0 | 1, _, 1 | 2, _, 2
        | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

private theorem cocycle2_3_ext (A : AbGrp) {f1 f2 : Cocycle2 A 3}
    (h0 : f1.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
          f2.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)
    (h1 : f1.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
          f2.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)
    (h2 : f1.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
          f2.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩)
    (h3 : f1.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
          f2.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) : f1 = f2 := by
  apply Subtype.ext; funext u; funext v; funext w
  have hface : ∀ (i : Fin 4),
      (K2SSet A).face 2 i f1 = (K2SSet A).face 2 i f2 := fun i =>
    cocycle2_2_ext A (by
      match i with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
      | ⟨3, _⟩ => exact h3)
  by_cases huv : u = v
  · subst huv; rw [f1.property.1, f2.property.1]
  · by_cases hvw : v = w
    · subst hvw; rw [f1.property.2.1, f2.property.2.1]
    · by_cases huw : u = w
      · subst huw; rw [f1.property.2.2.1, f2.property.2.2.1]
      · have hmiss : ∃ (i : Fin 4) (u' v' w' : Fin 3),
            deltaMap 2 i u' = u ∧ deltaMap 2 i v' = v ∧ deltaMap 2 i w' = w := by
          rcases u with ⟨uv, huv'⟩; rcases v with ⟨vv, hvv'⟩; rcases w with ⟨wv, hwv'⟩
          match uv, vv, wv with
          | 1, 2, 3 => exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 1, 3, 2 => exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 2, 1, 3 => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 2, 3, 1 => exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 3, 1, 2 => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 3, 2, 1 => exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 0, 2, 3 => exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 0, 3, 2 => exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 2, 0, 3 => exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 2, 3, 0 => exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 3, 0, 2 => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 3, 2, 0 => exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 0, 1, 3 => exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 0, 3, 1 => exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 1, 0, 3 => exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 1, 3, 0 => exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 3, 0, 1 => exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 3, 1, 0 => exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 0, 1, 2 => exact ⟨⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 0, 2, 1 => exact ⟨⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 1, 0, 2 => exact ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, rfl, rfl, rfl⟩
          | 1, 2, 0 => exact ⟨⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 2, 0, 1 => exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, rfl⟩
          | 2, 1, 0 => exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, rfl, rfl, rfl⟩
          | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => exact absurd (Fin.ext rfl) huv
          | _, 0, 0 | _, 1, 1 | _, 2, 2 | _, 3, 3 => exact absurd (Fin.ext rfl) hvw
          | 0, _, 0 | 1, _, 1 | 2, _, 2 | 3, _, 3 => exact absurd (Fin.ext rfl) huw
          | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => omega
        rcases hmiss with ⟨i, u', v', w', rfl, rfl, rfl⟩
        exact congrFun (congrFun (congrFun (congrArg Subtype.val (hface i)) u') v') w'

private def mkCocycle2_2 (A : AbGrp) (a : A.Carrier) : Cocycle2 A 2 :=
  let g : Fin 3 → Fin 3 → Fin 3 → A.Carrier := fun u v w =>
    match u.val, v.val, w.val with
    | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => a
    | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => A.neg a
    | _, _, _ => A.zero
  have h11 : ∀ i j, g i i j = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
  have h22 : ∀ i j, g i j j = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
  have h13 : ∀ i j, g i j i = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => rfl
  have hswap1 : ∀ i j k, g j i k = A.neg (g i j k) := by
    intro i j k
    by_cases h1 : i = j
    · subst h1; rw [h11, ab_neg_zero]
    · by_cases h2 : j = k
      · subst h2; rw [h13, h22, ab_neg_zero]
      · by_cases h3 : i = k
        · subst h3; rw [h22, h13, ab_neg_zero]
        · rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
          match iv, jv, kv with
          | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => rfl
          | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => exact (ab_neg_neg A a).symm
          | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd (Fin.ext rfl) h1
          | _, 0, 0 | _, 1, 1 | _, 2, 2 => exact absurd (Fin.ext rfl) h2
          | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact absurd (Fin.ext rfl) h3
          | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega
  have hswap2 : ∀ i j k, g i k j = A.neg (g i j k) := by
    intro i j k
    by_cases h1 : i = j
    · subst h1; rw [h13, h11, ab_neg_zero]
    · by_cases h2 : j = k
      · subst h2; rw [h22, ab_neg_zero]
      · by_cases h3 : i = k
        · subst h3; rw [h11, h13, ab_neg_zero]
        · rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
          match iv, jv, kv with
          | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => rfl
          | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => exact (ab_neg_neg A a).symm
          | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd (Fin.ext rfl) h1
          | _, 0, 0 | _, 1, 1 | _, 2, 2 => exact absurd (Fin.ext rfl) h2
          | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact absurd (Fin.ext rfl) h3
          | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega
  ⟨g, h11, h22, h13, hswap1, hswap2, fun i j k l => by
    have hdup : i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l := by
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      rcases k with ⟨kv, hkv⟩; rcases l with ⟨lv, hlv⟩
      by_cases h1 : iv = jv
      · exact Or.inl (Fin.ext h1)
      · by_cases h2 : iv = kv
        · exact Or.inr (Or.inl (Fin.ext h2))
        · by_cases h3 : iv = lv
          · exact Or.inr (Or.inr (Or.inl (Fin.ext h3)))
          · by_cases h4 : jv = kv
            · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))
            · by_cases h5 : jv = lv
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h5)))))
              · have h6 : kv = lv := by omega
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h6)))))
    exact alt3_cocycle_of_dup A g h11 h22 h13 hswap1 hswap2 i j k l hdup⟩

private def mkCocycle2_3 (A : AbGrp) (v0 v1 v2 v3 : A.Carrier)
    (hcoc : A.add v0 (A.add (A.neg v1) (A.add v2 (A.neg v3))) = A.zero) : Cocycle2 A 3 :=
  let g : Fin 4 → Fin 4 → Fin 4 → A.Carrier := fun u v w =>
    match u.val, v.val, w.val with
    | 1, 2, 3 | 2, 3, 1 | 3, 1, 2 => v0
    | 2, 1, 3 | 1, 3, 2 | 3, 2, 1 => A.neg v0
    | 0, 2, 3 | 2, 3, 0 | 3, 0, 2 => v1
    | 2, 0, 3 | 0, 3, 2 | 3, 2, 0 => A.neg v1
    | 0, 1, 3 | 1, 3, 0 | 3, 0, 1 => v2
    | 1, 0, 3 | 0, 3, 1 | 3, 1, 0 => A.neg v2
    | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => v3
    | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => A.neg v3
    | _, _, _ => A.zero
  have h11 : ∀ i j, g i i j = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  have h22 : ∀ i j, g i j j = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  have h13 : ∀ i j, g i j i = A.zero := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  have hswap1 : ∀ i j k, g j i k = A.neg (g i j k) := by
    intro i j k
    by_cases h1 : i = j
    · subst h1; rw [h11, ab_neg_zero]
    · by_cases h2 : j = k
      · subst h2; rw [h13, h22, ab_neg_zero]
      · by_cases h3 : i = k
        · subst h3; rw [h22, h13, ab_neg_zero]
        · rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
          match iv, jv, kv with
          | 1, 2, 3 | 2, 3, 1 | 3, 1, 2
          | 0, 2, 3 | 2, 3, 0 | 3, 0, 2
          | 0, 1, 3 | 1, 3, 0 | 3, 0, 1
          | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => rfl
          | 2, 1, 3 | 1, 3, 2 | 3, 2, 1 => exact (ab_neg_neg A v0).symm
          | 2, 0, 3 | 0, 3, 2 | 3, 2, 0 => exact (ab_neg_neg A v1).symm
          | 1, 0, 3 | 0, 3, 1 | 3, 1, 0 => exact (ab_neg_neg A v2).symm
          | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => exact (ab_neg_neg A v3).symm
          | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => exact absurd (Fin.ext rfl) h1
          | _, 0, 0 | _, 1, 1 | _, 2, 2 | _, 3, 3 => exact absurd (Fin.ext rfl) h2
          | 0, _, 0 | 1, _, 1 | 2, _, 2 | 3, _, 3 => exact absurd (Fin.ext rfl) h3
          | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => omega
  have hswap2 : ∀ i j k, g i k j = A.neg (g i j k) := by
    intro i j k
    by_cases h1 : i = j
    · subst h1; rw [h13, h11, ab_neg_zero]
    · by_cases h2 : j = k
      · subst h2; rw [h22, ab_neg_zero]
      · by_cases h3 : i = k
        · subst h3; rw [h11, h13, ab_neg_zero]
        · rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
          match iv, jv, kv with
          | 1, 2, 3 | 2, 3, 1 | 3, 1, 2
          | 0, 2, 3 | 2, 3, 0 | 3, 0, 2
          | 0, 1, 3 | 1, 3, 0 | 3, 0, 1
          | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => rfl
          | 2, 1, 3 | 1, 3, 2 | 3, 2, 1 => exact (ab_neg_neg A v0).symm
          | 2, 0, 3 | 0, 3, 2 | 3, 2, 0 => exact (ab_neg_neg A v1).symm
          | 1, 0, 3 | 0, 3, 1 | 3, 1, 0 => exact (ab_neg_neg A v2).symm
          | 1, 0, 2 | 0, 2, 1 | 2, 1, 0 => exact (ab_neg_neg A v3).symm
          | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ => exact absurd (Fin.ext rfl) h1
          | _, 0, 0 | _, 1, 1 | _, 2, 2 | _, 3, 3 => exact absurd (Fin.ext rfl) h2
          | 0, _, 0 | 1, _, 1 | 2, _, 2 | 3, _, 3 => exact absurd (Fin.ext rfl) h3
          | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => omega
  let δg (i j k l : Fin 4) : A.Carrier :=
    A.add (g j k l) (A.add (A.neg (g i k l)) (A.add (g i j l) (A.neg (g i j k))))
  have hδ12 : ∀ i j k l, δg j i k l = A.neg (δg i j k l) := fun i j k l => by
    dsimp only [δg]
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg, hswap1 i j l, hswap1 i j k,
      ab_neg_neg, ← A.add_assoc, A.add_comm (g i k l) (A.neg (g j k l)), A.add_assoc,
      A.add_comm (A.neg (g i j l)) (g i j k)]
  have hδ23 : ∀ i j k l, δg i k j l = A.neg (δg i j k l) := fun i j k l => by
    dsimp only [δg]
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg,
      hswap1 j k l, hswap2 i j k, ab_neg_neg]
    have hmid : A.add (A.neg (g i j l)) (A.add (g i k l) (g i j k)) =
        A.add (g i k l) (A.add (A.neg (g i j l)) (g i j k)) := by
      rw [← A.add_assoc, A.add_comm (A.neg (g i j l)) (g i k l), A.add_assoc]
    rw [hmid]
  have hδ34 : ∀ i j k l, δg i j l k = A.neg (δg i j k l) := fun i j k l => by
    dsimp only [δg]
    rw [ab_neg_add, ab_neg_add, ab_neg_add, ab_neg_neg, ab_neg_neg,
      hswap2 j k l, hswap2 i k l, ab_neg_neg,
      A.add_comm (A.neg (g i j l)) (g i j k)]
  have hδ0 : δg ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ = A.zero := hcoc
  have hδ_neg : ∀ i j k l, δg i j k l = A.zero → A.neg (δg i j k l) = A.zero := fun _ _ _ _ h => by
    rw [h, ab_neg_zero]
  have hδ_all : ∀ i j k l : Fin 4, δg i j k l = A.zero := by
    have hsort : ∀ (n : Nat) (i j k l : Fin 4),
        (if j.val < i.val then 1 else 0) + (if k.val < i.val then 1 else 0) +
        (if l.val < i.val then 1 else 0) + (if k.val < j.val then 1 else 0) +
        (if l.val < j.val then 1 else 0) + (if l.val < k.val then 1 else 0) = n →
        δg i j k l = A.zero := by
      intro n
      induction n with
      | zero =>
        rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ ⟨kv, hkv⟩ ⟨lv, hlv⟩ hinv
        dsimp only at hinv
        by_cases hdup : (⟨iv, hiv⟩ : Fin 4) = ⟨jv, hjv⟩ ∨
            (⟨iv, hiv⟩ : Fin 4) = ⟨kv, hkv⟩ ∨ (⟨iv, hiv⟩ : Fin 4) = ⟨lv, hlv⟩ ∨
            (⟨jv, hjv⟩ : Fin 4) = ⟨kv, hkv⟩ ∨ (⟨jv, hjv⟩ : Fin 4) = ⟨lv, hlv⟩ ∨
            (⟨kv, hkv⟩ : Fin 4) = ⟨lv, hlv⟩
        · exact alt3_cocycle_of_dup A g h11 h22 h13 hswap1 hswap2 _ _ _ _ hdup
        · have hord : iv ≤ jv ∧ jv ≤ kv ∧ kv ≤ lv := by
            repeat (first | split at hinv | omega)
          have h12 := hord.1; have h23 := hord.2.1; have h34 := hord.2.2
          have hne1 : iv ≠ jv := fun h => hdup (Or.inl (Fin.ext h))
          have hne2 : jv ≠ kv := fun h => hdup (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
          have hne3 : kv ≠ lv := fun h => hdup (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
          have hi : (⟨iv, hiv⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext (show iv = 0 by omega)
          have hj : (⟨jv, hjv⟩ : Fin 4) = ⟨1, by decide⟩ := Fin.ext (show jv = 1 by omega)
          have hk : (⟨kv, hkv⟩ : Fin 4) = ⟨2, by decide⟩ := Fin.ext (show kv = 2 by omega)
          have hl : (⟨lv, hlv⟩ : Fin 4) = ⟨3, by decide⟩ := Fin.ext (show lv = 3 by omega)
          rw [hi, hj, hk, hl]; exact hδ0
      | succ n' ih =>
        rintro ⟨iv, hiv⟩ ⟨jv, hjv⟩ ⟨kv, hkv⟩ ⟨lv, hlv⟩ hinv
        dsimp only at hinv
        by_cases h1 : jv < iv
        · rw [hδ12 ⟨jv, hjv⟩ ⟨iv, hiv⟩ ⟨kv, hkv⟩ ⟨lv, hlv⟩]
          apply hδ_neg
          apply ih ⟨jv, hjv⟩ ⟨iv, hiv⟩ ⟨kv, hkv⟩ ⟨lv, hlv⟩
          dsimp only
          repeat (first | split | split at hinv | omega)
        · by_cases h2 : kv < jv
          · rw [hδ23 ⟨iv, hiv⟩ ⟨kv, hkv⟩ ⟨jv, hjv⟩ ⟨lv, hlv⟩]
            apply hδ_neg
            apply ih ⟨iv, hiv⟩ ⟨kv, hkv⟩ ⟨jv, hjv⟩ ⟨lv, hlv⟩
            dsimp only
            repeat (first | split | split at hinv | omega)
          · have h3 : lv < kv := by
              by_cases h3' : lv < kv
              · exact h3'
              · exfalso
                repeat (first | split at hinv | omega)
            rw [hδ34 ⟨iv, hiv⟩ ⟨jv, hjv⟩ ⟨lv, hlv⟩ ⟨kv, hkv⟩]
            apply hδ_neg
            apply ih ⟨iv, hiv⟩ ⟨jv, hjv⟩ ⟨lv, hlv⟩ ⟨kv, hkv⟩
            dsimp only
            repeat (first | split | split at hinv | omega)
    intro i j k l
    exact hsort _ i j k l rfl
  ⟨g, h11, h22, h13, hswap1, hswap2, hδ_all⟩

private theorem K2_isKan (A : AbGrp) : IsKanComplex (K2SSet A) where
  fill1 k e _ _ :=
    ⟨degPt (K2SSet A) (K2Pointed A).pt 1, rfl,
     (cocycle2_0_eq_zero A e).symm ▸ degPt_face (K2SSet A) (K2Pointed A).pt 0 ⟨1 - k.val, by omega⟩⟩
  fill2 k f _ _ _ :=
    ⟨degPt (K2SSet A) (K2Pointed A).pt 2, rfl, fun i hi =>
      (cocycle2_1_eq_zero A (f i hi)).symm ▸ degPt_face (K2SSet A) (K2Pointed A).pt 1 i⟩
  fill3 k f _ _ _ := by
    match k with
    | ⟨0, _⟩ =>
      let v1 := (f ⟨1, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v2 := (f ⟨2, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v3 := (f ⟨3, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v0 := A.add v1 (A.add (A.neg v2) v3)
      have hcoc : A.add v0 (A.add (A.neg v1) (A.add v2 (A.neg v3))) = A.zero := by
        dsimp only [v0]
        rw [ab_add_four_swap A v1 (A.add (A.neg v2) v3) (A.neg v1) (A.add v2 (A.neg v3)),
          ab_add_right_neg A v1, A.zero_add,
          ab_add_four_swap A (A.neg v2) v3 v2 (A.neg v3),
          A.add_left_neg v2, ab_add_right_neg A v3, A.zero_add]
      refine ⟨mkCocycle2_3 A v0 v1 v2 v3 hcoc, rfl, fun i hi => cocycle2_2_ext A ?_⟩
      match i with
      | ⟨0, _⟩ => exact absurd rfl hi
      | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨1, _⟩ =>
      let v0 := (f ⟨0, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v2 := (f ⟨2, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v3 := (f ⟨3, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v1 := A.add v0 (A.add v2 (A.neg v3))
      have hcoc : A.add v0 (A.add (A.neg v1) (A.add v2 (A.neg v3))) = A.zero := by
        dsimp only [v1]
        rw [ab_neg_add A, ← A.add_assoc v0, ← A.add_assoc v0 (A.neg v0),
          ab_add_right_neg A v0, A.zero_add, A.add_left_neg]
      refine ⟨mkCocycle2_3 A v0 v1 v2 v3 hcoc, rfl, fun i hi => cocycle2_2_ext A ?_⟩
      match i with
      | ⟨1, _⟩ => exact absurd rfl hi
      | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨2, _⟩ =>
      let v0 := (f ⟨0, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v1 := (f ⟨1, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v3 := (f ⟨3, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v2 := A.add (A.neg v0) (A.add v1 v3)
      have hcoc : A.add v0 (A.add (A.neg v1) (A.add v2 (A.neg v3))) = A.zero := by
        dsimp only [v2]
        rw [A.add_assoc (A.neg v0) (A.add v1 v3) (A.neg v3), A.add_assoc v1 v3 (A.neg v3),
          ab_add_right_neg A v3, ab_add_zero A v1,
          A.add_comm (A.neg v1) (A.add (A.neg v0) v1),
          A.add_assoc (A.neg v0) v1 (A.neg v1), ab_add_right_neg A v1, ab_add_zero A,
          ab_add_right_neg A v0]
      refine ⟨mkCocycle2_3 A v0 v1 v2 v3 hcoc, rfl, fun i hi => cocycle2_2_ext A ?_⟩
      match i with
      | ⟨2, _⟩ => exact absurd rfl hi
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => rfl
    | ⟨3, _⟩ =>
      let v0 := (f ⟨0, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v1 := (f ⟨1, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v2 := (f ⟨2, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      let v3 := A.add v0 (A.add (A.neg v1) v2)
      have hcoc : A.add v0 (A.add (A.neg v1) (A.add v2 (A.neg v3))) = A.zero := by
        rw [← A.add_assoc (A.neg v1) v2 (A.neg v3), ← A.add_assoc v0 (A.add (A.neg v1) v2) (A.neg v3)]
        exact ab_add_right_neg A v3
      refine ⟨mkCocycle2_3 A v0 v1 v2 v3 hcoc, rfl, fun i hi => cocycle2_2_ext A ?_⟩
      match i with
      | ⟨3, _⟩ => exact absurd rfl hi
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private theorem coboundaryMap_isKanFibration (A : AbGrp) :
    IsKanFibration (coboundaryMap A).toSSetMap where
  fill1 k e b _ :=
    ⟨degPt (EK1SSet A) (EK1Pointed A).pt 1,
     (cocycle2_1_eq_zero A b).symm ▸ ptMap_degPt (coboundaryMap A) 1,
     (cochain1_0_eq_zero A e).symm ▸ degPt_face (EK1SSet A) (EK1Pointed A).pt 0 ⟨1 - k.val, by omega⟩⟩
  fill2 k f b _ _ := by
    let bv := b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    match k with
    | ⟨0, _⟩ =>
      let e02 := (f ⟨1, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e01 := (f ⟨2, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e12 := A.add bv (A.add e02 (A.neg e01))
      refine ⟨mkCochain1_2 A e12 e02 e01, cocycle2_2_ext A ?_, fun i hi => cochain1_1_ext A ?_⟩
      · change A.add e12 (A.add (A.neg e02) e01) = bv
        dsimp only [e12]
        rw [A.add_assoc bv, ab_add_four_swap A e02 (A.neg e01) (A.neg e02) e01,
          ab_add_right_neg A e02, A.add_left_neg e01, A.zero_add, ab_add_zero A bv]
      · match i with
        | ⟨0, _⟩ => exact absurd rfl hi
        | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨1, _⟩ =>
      let e12 := (f ⟨0, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e01 := (f ⟨2, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e02 := A.add e12 (A.add e01 (A.neg bv))
      refine ⟨mkCochain1_2 A e12 e02 e01, cocycle2_2_ext A ?_, fun i hi => cochain1_1_ext A ?_⟩
      · change A.add e12 (A.add (A.neg e02) e01) = bv
        dsimp only [e02]
        rw [ab_neg_add A, ab_neg_add A, ab_neg_neg A,
          A.add_assoc (A.neg e12) (A.add (A.neg e01) bv) e01,
          ← A.add_assoc e12 (A.neg e12), ab_add_right_neg A e12, A.zero_add,
          A.add_comm (A.neg e01) bv, A.add_assoc bv (A.neg e01) e01,
          A.add_left_neg e01, ab_add_zero A bv]
      · match i with
        | ⟨1, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩ | ⟨2, _⟩ => rfl
    | ⟨2, _⟩ =>
      let e12 := (f ⟨0, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e02 := (f ⟨1, by decide⟩ (fun h => by cases h)).val ⟨0, by decide⟩ ⟨1, by decide⟩
      let e01 := A.add bv (A.add (A.neg e12) e02)
      refine ⟨mkCochain1_2 A e12 e02 e01, cocycle2_2_ext A ?_, fun i hi => cochain1_1_ext A ?_⟩
      · change A.add e12 (A.add (A.neg e02) e01) = bv
        dsimp only [e01]
        rw [A.add_comm (A.neg e02) (A.add bv (A.add (A.neg e12) e02)),
          A.add_assoc bv (A.add (A.neg e12) e02) (A.neg e02),
          A.add_assoc (A.neg e12) e02 (A.neg e02), ab_add_right_neg A e02, ab_add_zero A,
          A.add_comm bv (A.neg e12), ← A.add_assoc e12 (A.neg e12) bv,
          ab_add_right_neg A e12, A.zero_add]
      · match i with
        | ⟨2, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  fill3 k f b hp hcompat := by
    have hface_proj : ∀ (x : (EK1Pointed A).sset.obj 3),
        (∀ (i : Fin 4) (hi : i ≠ k), (EK1Pointed A).sset.face 2 i x = f i hi) →
        (coboundaryMap A).map 3 x = b := fun x hfx => by
      have hagree : ∀ (i : Fin 4) (hi : i ≠ k),
          ((coboundaryMap A).map 3 x).val (deltaMap 2 i ⟨0, by decide⟩)
            (deltaMap 2 i ⟨1, by decide⟩) (deltaMap 2 i ⟨2, by decide⟩) =
          b.val (deltaMap 2 i ⟨0, by decide⟩)
            (deltaMap 2 i ⟨1, by decide⟩) (deltaMap 2 i ⟨2, by decide⟩) := fun i hi => by
        have h1 : (coboundaryMap A).map 2 ((EK1Pointed A).sset.face 2 i x) =
            (K2Pointed A).sset.face 2 i b := by rw [hfx i hi, hp i hi]
        rw [(coboundaryMap A).map_face] at h1
        exact congrFun (congrFun (congrFun (congrArg Subtype.val h1)
          ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
      have hcx := ((coboundaryMap A).map 3 x).property.2.2.2.2.2
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      have hcb := b.property.2.2.2.2.2
        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
      have heq : A.add (((coboundaryMap A).map 3 x).val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)
          (A.add (A.neg (((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩))
            (A.add (((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩)
              (A.neg (((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)))) =
          A.add (b.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩)
            (A.add (A.neg (b.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩))
              (A.add (b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩)
                (A.neg (b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)))) := hcx.trans hcb.symm
      revert hagree
      match k with
      | ⟨0, _⟩ =>
        intro hagree
        have h1 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h3 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
          hagree ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h1, h2, h3] at heq
        exact cocycle2_3_ext A (ab_add_right_cancel A heq) h1 h2 h3
      | ⟨1, _⟩ =>
        intro hagree
        have h0 : ((coboundaryMap A).map 3 x).val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h3 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
          hagree ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h0, h2, h3] at heq
        have h1 := ab_neg_inj A (ab_add_right_cancel A (ab_add_left_cancel A heq))
        exact cocycle2_3_ext A h0 h1 h2 h3
      | ⟨2, _⟩ =>
        intro hagree
        have h0 : ((coboundaryMap A).map 3 x).val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h1 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h3 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
          hagree ⟨3, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h0, h1, h3] at heq
        have h2 := ab_add_right_cancel A (ab_add_left_cancel A (ab_add_left_cancel A heq))
        exact cocycle2_3_ext A h0 h1 h2 h3
      | ⟨3, _⟩ =>
        intro hagree
        have h0 : ((coboundaryMap A).map 3 x).val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨0, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h1 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨1, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : ((coboundaryMap A).map 3 x).val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
            b.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ :=
          hagree ⟨2, by decide⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [h0, h1, h2] at heq
        have h3 := ab_neg_inj A (ab_add_left_cancel A (ab_add_left_cancel A (ab_add_left_cancel A heq)))
        exact cocycle2_3_ext A h0 h1 h2 h3
    match k with
    | ⟨0, _⟩ =>
      let f1 := f ⟨1, by decide⟩ (fun h => by cases h)
      let f2 := f ⟨2, by decide⟩ (fun h => by cases h)
      let f3 := f ⟨3, by decide⟩ (fun h => by cases h)
      let x := mkCochain1_3 A
        (f3.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f3.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f2.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f3.val ⟨1, by decide⟩ ⟨2, by decide⟩)
        (f2.val ⟨1, by decide⟩ ⟨2, by decide⟩)
        (f1.val ⟨1, by decide⟩ ⟨2, by decide⟩)
      have hfx : ∀ (i : Fin 4) (hi : i ≠ ⟨0, _⟩), (EK1Pointed A).sset.face 2 i x = f i hi := by
        intro i hi
        match i with
        | ⟨0, _⟩ => exact absurd rfl hi
        | ⟨1, _⟩ =>
          apply cochain1_2_ext A
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨1, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨1, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨2, _⟩ =>
          apply cochain1_2_ext A
          · rfl
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨2, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨3, _⟩ => exact cochain1_2_ext A rfl rfl rfl
      exact ⟨x, hface_proj x hfx, hfx⟩
    | ⟨1, _⟩ =>
      let f0 := f ⟨0, by decide⟩ (fun h => by cases h)
      let f2 := f ⟨2, by decide⟩ (fun h => by cases h)
      let f3 := f ⟨3, by decide⟩ (fun h => by cases h)
      let x := mkCochain1_3 A
        (f3.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f3.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f2.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f3.val ⟨1, by decide⟩ ⟨2, by decide⟩)
        (f2.val ⟨1, by decide⟩ ⟨2, by decide⟩)
        (f0.val ⟨1, by decide⟩ ⟨2, by decide⟩)
      have hfx : ∀ (i : Fin 4) (hi : i ≠ ⟨1, _⟩), (EK1Pointed A).sset.face 2 i x = f i hi := by
        intro i hi
        match i with
        | ⟨1, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩ =>
          apply cochain1_2_ext A
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨2, _⟩ =>
          apply cochain1_2_ext A
          · rfl
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨2, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨3, _⟩ => exact cochain1_2_ext A rfl rfl rfl
      exact ⟨x, hface_proj x hfx, hfx⟩
    | ⟨2, _⟩ =>
      let f0 := f ⟨0, by decide⟩ (fun h => by cases h)
      let f1 := f ⟨1, by decide⟩ (fun h => by cases h)
      let f3 := f ⟨3, by decide⟩ (fun h => by cases h)
      let x := mkCochain1_3 A
        (f3.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f3.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f1.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f3.val ⟨1, by decide⟩ ⟨2, by decide⟩)
        (f0.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f0.val ⟨1, by decide⟩ ⟨2, by decide⟩)
      have hfx : ∀ (i : Fin 4) (hi : i ≠ ⟨2, _⟩), (EK1Pointed A).sset.face 2 i x = f i hi := by
        intro i hi
        match i with
        | ⟨2, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩ =>
          apply cochain1_2_ext A
          · rfl
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨1, _⟩ =>
          apply cochain1_2_ext A
          · exact (congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨1, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩).symm
          · rfl
          · exact congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨1, by decide⟩ ⟨3, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩
        | ⟨3, _⟩ => exact cochain1_2_ext A rfl rfl rfl
      exact ⟨x, hface_proj x hfx, hfx⟩
    | ⟨3, _⟩ =>
      let f0 := f ⟨0, by decide⟩ (fun h => by cases h)
      let f1 := f ⟨1, by decide⟩ (fun h => by cases h)
      let f2 := f ⟨2, by decide⟩ (fun h => by cases h)
      let x := mkCochain1_3 A
        (f2.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f1.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f1.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f0.val ⟨0, by decide⟩ ⟨1, by decide⟩)
        (f0.val ⟨0, by decide⟩ ⟨2, by decide⟩)
        (f0.val ⟨1, by decide⟩ ⟨2, by decide⟩)
      have hfx : ∀ (i : Fin 4) (hi : i ≠ ⟨3, _⟩), (EK1Pointed A).sset.face 2 i x = f i hi := by
        intro i hi
        match i with
        | ⟨3, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩ => exact cochain1_2_ext A rfl rfl rfl
        | ⟨1, _⟩ =>
          apply cochain1_2_ext A
          · exact (congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨1, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩).symm
          · rfl
          · rfl
        | ⟨2, _⟩ =>
          apply cochain1_2_ext A
          · exact (congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨0, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩).symm
          · exact (congrFun (congrFun (congrArg Subtype.val
              (hcompat ⟨1, by decide⟩ ⟨2, by decide⟩ (fun h => by cases h) (fun h => by cases h) (by decide)))
              ⟨0, by decide⟩) ⟨1, by decide⟩).symm
          · rfl
      exact ⟨x, hface_proj x hfx, hfx⟩

private theorem part4_concrete (A : AbGrp) :
    IsKanFibration (coboundaryMap A).toSSetMap ∧
    IsKanComplex (K2SSet A) ∧
    (∀ x : Pi2 (EK1Pointed A), x = pi2One (EK1Pointed A)) ∧
    (∀ x : Pi1 (EK1Pointed A), x = pi1One (EK1Pointed A)) ∧
    (∀ x : Pi1 (K2Pointed A), x = pi1One (K2Pointed A)) ∧
    (∀ x : Pi0 (PointedFiber (coboundaryMap A)).sset,
      x = pi0Mk (PointedFiber (coboundaryMap A)).pt) ∧
    ∃ (d2 : Pi2 (K2Pointed A) → Pi1 (PointedFiber (coboundaryMap A)))
      (d1 : Pi1 (K2Pointed A) → Pi0 (PointedFiber (coboundaryMap A)).sset)
      (eB : Pi2 (K2Pointed A) → A.Carrier)
      (eB_inv : A.Carrier → Pi2 (K2Pointed A))
      (eF : Pi1 (PointedFiber (coboundaryMap A)) → A.Carrier)
      (eF_inv : A.Carrier → Pi1 (PointedFiber (coboundaryMap A))),
      IsPointedExact (pi1One (PointedFiber (coboundaryMap A)))
        (pi2Map (coboundaryMap A)) d2 ∧
      IsPointedExact (pi1One (EK1Pointed A))
        d2 (pi1Map (fiberIncl (coboundaryMap A))) ∧
      IsPointedExact (pi1One (K2Pointed A))
        (pi1Map (fiberIncl (coboundaryMap A))) (pi1Map (coboundaryMap A)) ∧
      IsPointedExact (pi0Mk (PointedFiber (coboundaryMap A)).pt)
        (pi1Map (coboundaryMap A)) d1 ∧
      IsPointedExact (pi0Mk (EK1Pointed A).pt)
        d1 (pi0Map (fiberIncl (coboundaryMap A)).toSSetMap) ∧
      (∀ x, eB_inv (eB x) = x) ∧ (∀ a, eB (eB_inv a) = a) ∧
      (∀ y, eF_inv (eF y) = y) ∧ (∀ a, eF (eF_inv a) = a) ∧
      (∀ a : A.Carrier, eF (d2 (eB_inv a)) = a) := by
  have hpi1E : ∀ x : Pi1 (EK1Pointed A), x = pi1One (EK1Pointed A) := fun x =>
    Quot.inductionOn x (fun e => Quot.sound ⟨mkCochain1_2 A A.zero A.zero
      (e.val.val ⟨0, by decide⟩ ⟨1, by decide⟩),
      cochain1_1_ext A rfl,
      cochain1_1_ext A rfl,
      cochain1_1_ext A rfl⟩)
  have hpi1B : ∀ x : Pi1 (K2Pointed A), x = pi1One (K2Pointed A) := fun x =>
    Quot.inductionOn x (fun e => congrArg pi1Mk (Subtype.ext (cocycle2_1_eq_zero A e.val)))
  have hpi0F : ∀ x : Pi0 (PointedFiber (coboundaryMap A)).sset,
      x = pi0Mk (PointedFiber (coboundaryMap A)).pt := fun x =>
    Quot.inductionOn x (fun c => congrArg pi0Mk (Subtype.ext (cochain1_0_eq_zero A c.val)))
  have hpi2E : ∀ x : Pi2 (EK1Pointed A), x = pi2One (EK1Pointed A) := fun x =>
    Quot.inductionOn x (fun α => congrArg pi2Mk (Subtype.ext (cochain1_2_ext A
      (congrFun (congrFun (congrArg Subtype.val α.property.1) ⟨0, by decide⟩) ⟨1, by decide⟩)
      (congrFun (congrFun (congrArg Subtype.val α.property.2.1) ⟨0, by decide⟩) ⟨1, by decide⟩)
      (congrFun (congrFun (congrArg Subtype.val α.property.2.2) ⟨0, by decide⟩) ⟨1, by decide⟩))))
  let eB : Pi2 (K2Pointed A) → A.Carrier :=
    Quot.lift (fun α => α.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
      (fun α β ⟨τ, h3, h2, h1, h0⟩ => by
        have hcoc := τ.property.2.2.2.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
        have hv0 : τ.val ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ = A.zero :=
          congrFun (congrFun (congrFun (congrArg Subtype.val h0)
            ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
        have hv1 : τ.val ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ = A.zero :=
          congrFun (congrFun (congrFun (congrArg Subtype.val h1)
            ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
        have hv2 : τ.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ =
            β.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
          congrFun (congrFun (congrFun (congrArg Subtype.val h2)
            ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
        have hv3 : τ.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ =
            α.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ :=
          congrFun (congrFun (congrFun (congrArg Subtype.val h3)
            ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
        rw [hv0, hv1, hv2, hv3, ab_neg_zero, A.zero_add, A.zero_add] at hcoc
        exact (ab_eq_of_sub_zero A hcoc).symm)
  let eB_inv : A.Carrier → Pi2 (K2Pointed A) := fun a =>
    pi2Mk ⟨mkCocycle2_2 A a,
      cocycle2_1_eq_zero A _, cocycle2_1_eq_zero A _, cocycle2_1_eq_zero A _⟩
  have heB_left : ∀ x, eB_inv (eB x) = x := fun x =>
    Quot.inductionOn x (fun α => congrArg pi2Mk (Subtype.ext (cocycle2_2_ext A rfl)))
  have heB_right : ∀ a, eB (eB_inv a) = a := fun _ => rfl
  let eF : Pi1 (PointedFiber (coboundaryMap A)) → A.Carrier :=
    Quot.lift (fun γ => γ.val.val.val ⟨0, by decide⟩ ⟨1, by decide⟩)
      (fun γ1 γ2 ⟨σ, h2, h1, h0⟩ => by
        have hfib : ((coboundaryMap A).map 2 σ.val).val
            ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ = A.zero :=
          congrFun (congrFun (congrFun (congrArg Subtype.val σ.property)
            ⟨0, by decide⟩) ⟨1, by decide⟩) ⟨2, by decide⟩
        have hv12 : σ.val.val ⟨1, by decide⟩ ⟨2, by decide⟩ = A.zero :=
          congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h0))
            ⟨0, by decide⟩) ⟨1, by decide⟩
        have hv02 : σ.val.val ⟨0, by decide⟩ ⟨2, by decide⟩ =
            γ2.val.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ :=
          congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h1))
            ⟨0, by decide⟩) ⟨1, by decide⟩
        have hv01 : σ.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ =
            γ1.val.val.val ⟨0, by decide⟩ ⟨1, by decide⟩ :=
          congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h2))
            ⟨0, by decide⟩) ⟨1, by decide⟩
        change A.add (σ.val.val ⟨1, by decide⟩ ⟨2, by decide⟩)
          (A.add (A.neg (σ.val.val ⟨0, by decide⟩ ⟨2, by decide⟩))
            (σ.val.val ⟨0, by decide⟩ ⟨1, by decide⟩)) = A.zero at hfib
        rw [hv12, hv02, hv01, A.zero_add, A.add_comm] at hfib
        exact ab_eq_of_sub_zero A hfib)
  let eF_inv : A.Carrier → Pi1 (PointedFiber (coboundaryMap A)) := fun a =>
    pi1Mk ⟨⟨mkCochain1_1 A a, cocycle2_1_eq_zero A _⟩,
      Subtype.ext (cochain1_0_eq_zero A _), Subtype.ext (cochain1_0_eq_zero A _)⟩
  have heF_left : ∀ y, eF_inv (eF y) = y := fun y =>
    Quot.inductionOn y (fun γ => congrArg pi1Mk (Subtype.ext (Subtype.ext (cochain1_1_ext A rfl))))
  have heF_right : ∀ a, eF (eF_inv a) = a := fun _ => rfl
  let d2 : Pi2 (K2Pointed A) → Pi1 (PointedFiber (coboundaryMap A)) := fun x => eF_inv (eB x)
  let d1 : Pi1 (K2Pointed A) → Pi0 (PointedFiber (coboundaryMap A)).sset :=
    fun _ => pi0Mk (PointedFiber (coboundaryMap A)).pt
  refine ⟨coboundaryMap_isKanFibration A, K2_isKan A, hpi2E, hpi1E, hpi1B, hpi0F,
    d2, d1, eB, eB_inv, eF, eF_inv, ?_, ?_, ?_, ?_, ?_,
    heB_left, heB_right, heF_left, heF_right, fun a => by dsimp only [d2]; rw [heB_right, heF_right]⟩
  · intro x
    constructor
    · intro hd2
      have h0 : eB x = A.zero := by
        have h := congrArg eF hd2
        dsimp only [d2] at h
        rw [heF_right] at h
        exact h
      refine ⟨pi2One (EK1Pointed A), ?_⟩
      have hx : x = eB_inv A.zero := by rw [← h0, heB_left]
      rw [hx]
      exact congrArg pi2Mk (Subtype.ext (cocycle2_2_ext A (by
        change A.add A.zero (A.add (A.neg A.zero) A.zero) = A.zero
        rw [ab_neg_zero, A.zero_add, A.zero_add])))
    · rintro ⟨y, rfl⟩
      rw [hpi2E y]
      have h0 : eB (pi2Map (coboundaryMap A) (pi2One (EK1Pointed A))) = A.zero := by
        change A.add A.zero (A.add (A.neg A.zero) A.zero) = A.zero
        rw [ab_neg_zero, A.zero_add, A.zero_add]
      dsimp only [d2]
      rw [h0]
      exact congrArg pi1Mk (Subtype.ext (Subtype.ext (cochain1_1_ext A rfl)))
  · intro y
    exact ⟨fun _ => ⟨eB_inv (eF y), by dsimp only [d2]; rw [heB_right, heF_left]⟩,
      fun _ => hpi1E _⟩
  · intro y
    exact ⟨fun _ => ⟨pi1One (PointedFiber (coboundaryMap A)),
        (hpi1E _).trans (hpi1E y).symm⟩,
      fun _ => hpi1B _⟩
  · intro x
    exact ⟨fun _ => ⟨pi1One (EK1Pointed A), (hpi1B _).trans (hpi1B x).symm⟩,
      fun _ => rfl⟩
  · intro x
    exact ⟨fun _ => ⟨pi1One (K2Pointed A), (hpi0F x).symm⟩,
      fun _ => by rw [hpi0F x]; rfl⟩

/-! ## Final Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_83554.main :=
  ⟨fun p hp hB => ⟨fiber_isKan p.toSSetMap _ hp, kanFibration_hasHomotopyLES p hp hB⟩,
   fun P i => ⟨fiber_isKan (P.p i).toSSetMap _ (P.isFib i),
     kanFibration_hasHomotopyLES (P.p i) (P.isFib i) (P.isKanB i)⟩,
   ⟨fun h => mapEK1 (zmodModHom h), fun h => mapK2 (zmodModHom h),
    fun h n x => map_coboundary_comm (zmodModHom h) n x⟩,
   part4_concrete,
   ⟨(1 : Int), by change (1 : Int) ≠ 0; decide⟩,
   fun m hm => ⟨⟨1, by omega⟩, fun h => by
     have hval : (1 : Nat) = 0 := congrArg Fin.val h
     omega⟩⟩
