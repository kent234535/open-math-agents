import OMAStatements.S_mo_362269

namespace OMA.S_mo_362269.Proof

private theorem galoisHom_ext {G : GroupData} {M N : GaloisRep G} {f g : GaloisHom M N}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private theorem section_eq_inv (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) (X : S.Obj) (s : S.Hom X (S.cyl X)) (hs : S.comp (S.proj X) s = S.id X)
    (e : GaloisIso (E.H i X) (E.H i (S.cyl X))) (he : e.toHom = E.map i (S.proj X)) :
    E.map i s = e.invHom := by
  have hcomp : GaloisHom.comp (E.map i s) (E.map i (S.proj X)) = GaloisHom.id (E.H i X) := by
    rw [← E.map_comp, hs, E.map_id]
  apply galoisHom_ext
  intro w
  have hw := congrArg (fun φ : GaloisHom (E.H i X) (E.H i X) => φ.toFun (e.invHom.toFun w)) hcomp
  change (E.map i s).toFun ((E.map i (S.proj X)).toFun (e.invHom.toFun w)) = e.invHom.toFun w at hw
  rw [← he, e.right_inv w] at hw
  exact hw

private theorem sections_map_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  rcases E.proj_iso i X with ⟨e, he⟩
  rw [section_eq_inv S G E i X (S.i0 X) (S.proj_i0 X) e he,
      section_eq_inv S G E i X (S.i1 X) (S.proj_i1 X) e he]

private theorem a1Homotopic_map_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) {X Y : S.Obj} (f g : S.Hom X Y) (h : A1Homotopic S f g) :
    E.map i f = E.map i g := by
  rcases h with ⟨H, rfl, rfl⟩
  rw [E.map_comp, E.map_comp, sections_map_eq]

private theorem a1HomotopyRel_map_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G)
    (i : Nat) {X Y : S.Obj} (f g : S.Hom X Y) (h : A1HomotopyRel S f g) :
    E.map i f = E.map i g := by
  induction h with
  | refl _ => rfl
  | step hstep => exact a1Homotopic_map_eq S G E i _ _ hstep
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem a1HomotopyEquiv_galoisIso (S : A1Site) (G : GroupData)
    (E : EtaleCohomologyTheory S G) (i : Nat) {X Y : S.Obj} (eqv : A1HomotopyEquiv S X Y) :
    ∃ iso : GaloisIso (E.H i Y) (E.H i X),
      iso.toHom = E.map i eqv.toMor ∧ iso.invHom = E.map i eqv.invMor := by
  have hleft : GaloisHom.comp (E.map i eqv.toMor) (E.map i eqv.invMor) = GaloisHom.id (E.H i X) := by
    rw [← E.map_comp, a1HomotopyRel_map_eq S G E i _ _ eqv.left_hom, E.map_id]
  have hright : GaloisHom.comp (E.map i eqv.invMor) (E.map i eqv.toMor) = GaloisHom.id (E.H i Y) := by
    rw [← E.map_comp, a1HomotopyRel_map_eq S G E i _ _ eqv.right_hom, E.map_id]
  refine ⟨⟨E.map i eqv.toMor, E.map i eqv.invMor, ?_, ?_⟩, rfl, rfl⟩
  · intro v
    exact congrArg (fun φ : GaloisHom (E.H i Y) (E.H i Y) => φ.toFun v) hright
  · intro w
    exact congrArg (fun φ : GaloisHom (E.H i X) (E.H i X) => φ.toFun w) hleft

end OMA.S_mo_362269.Proof

theorem OMA.solution : type_of% @OMA.S_mo_362269.main :=
  ⟨OMA.S_mo_362269.Proof.sections_map_eq,
   OMA.S_mo_362269.Proof.a1Homotopic_map_eq,
   OMA.S_mo_362269.Proof.a1HomotopyRel_map_eq,
   OMA.S_mo_362269.Proof.a1HomotopyEquiv_galoisIso⟩
