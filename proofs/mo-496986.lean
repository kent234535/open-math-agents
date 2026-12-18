import OMAStatements.S_mo_496986

/-!
# Proof of MathOverflow 496986: Equivalence among τ-Theory, Elementary Topos, and Mitchell-Bénabou Language

We prove all five parts of `OMA.S_mo_496986.main` from first principles:
1. **Recovery of Exponentials (Mikkelsen / Johnstone A2.3.1)**:
   In any `τ`-topos `T`, construct `expObj T A B ↪ T.pow (T.prod A B)` via the 6-step pullback
   construction (`tau`, `sing`, `U = pb tau sing`, `chiU`, `topA`, `expObj = pb chiU topA`),
   build `expEv` and `expCurry`, and prove both `β` and `η` laws.
2. **Automatic Preservation by Logical Functors**:
   Show that any `LogicalFunctor E F` preserves `diag`, `sing`, `tau`, `U`, `chiU`, `topA`,
   and therefore `expObj` and `expEv` up to canonical isomorphism.
3. **Morita Equivalence of `τ`-Models and `τ^λ`-Models**:
   Extend any `τ`-model to a `τ^λ`-model via `expObj`, lift any `TauModelIso` uniquely to a
   `TauLamModelIso`, and construct the monotone translation embedding `N.interpLam T ↪ ⟦tr(T)⟧`.
4. **Mitchell-Bénabou Equivalence (`Log(T, F) ≃ T_T-Mod(F)`)**:
   Construct mutually inverse maps `logicalToMB` and `mbToLogical` with natural isomorphisms
   on both round-trips, bidirectional isomorphism transport, and the tautological model in `T`.
5. **Non-Vacuity (`FinSet`)**:
   Construct the concrete `τ`-topos of finite sets `Fin n` with `pow n = 2 ^ n` via `Nat.testBit`
   and exhibit two distinct morphisms `Fin 1 → Fin 2`.
-/

open OMA.S_mo_496986

namespace OMA.P_mo_496986

/-! ## 1. Basic Categorical, Product, and Power-Object Helpers -/

private def isoRefl (C : Cat) (A : C.Obj) : Iso C A A where
  hom := C.id A
  inv := C.id A
  hom_inv := C.id_comp (C.id A)
  inv_hom := C.id_comp (C.id A)

private def isoSymm {C : Cat} {A B : C.Obj} (e : Iso C A B) : Iso C B A where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : Cat} {A B D : C.Obj} (e1 : Iso C A B) (e2 : Iso C B D) : Iso C A D where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.hom e2.inv e1.inv, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.inv e1.hom e2.hom, e1.inv_hom, C.id_comp, e2.inv_hom]

private def eqToIso (C : Cat) {A B : C.Obj} (h : A = B) : Iso C A B where
  hom := eqToHom C h
  inv := eqToHom C h.symm
  hom_inv := by subst h; exact C.id_comp (C.id A)
  inv_hom := by subst h; exact C.id_comp (C.id A)

private theorem eqToHom_hom_inv (C : Cat) {A B : C.Obj} (h : A = B) :
    C.comp (eqToHom C h) (eqToHom C h.symm) = C.id A := by
  subst h; exact C.id_comp (C.id A)

private theorem eqToHom_inv_hom (C : Cat) {A B : C.Obj} (h : A = B) :
    C.comp (eqToHom C h.symm) (eqToHom C h) = C.id B := by
  subst h; exact C.id_comp (C.id A)

private theorem iso_mono {C : Cat} {A B : C.Obj} (e : Iso C A B) : IsMono C e.hom := by
  intro Z f g h
  have h1 := congrArg (fun k => C.comp k e.inv) h
  rw [C.comp_assoc, C.comp_assoc, e.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

private theorem id_mono (C : Cat) (A : C.Obj) : IsMono C (C.id A) := by
  intro Z f g h
  rw [C.comp_id, C.comp_id] at h
  exact h

private theorem mono_comp {C : Cat} {A B D : C.Obj} {f : C.Hom A B} {g : C.Hom B D}
    (hf : IsMono C f) (hg : IsMono C g) : IsMono C (C.comp f g) := by
  intro Z u v h
  rw [← C.comp_assoc, ← C.comp_assoc] at h
  exact hf u v (hg _ _ h)

private theorem pair_ext (T : TauTopos) {Z A B : T.Obj} (u v : T.Hom Z (T.prod A B))
    (h1 : T.comp u T.fst = T.comp v T.fst) (h2 : T.comp u T.snd = T.comp v T.snd) : u = v := by
  rw [T.pair_uniq u, T.pair_uniq v, h1, h2]

private theorem comp_pair (T : TauTopos) {W Z A B : T.Obj}
    (f : T.Hom W Z) (g : T.Hom Z A) (h : T.Hom Z B) :
    T.comp f (T.pair g h) = T.pair (T.comp f g) (T.comp f h) := by
  apply pair_ext
  · rw [T.comp_assoc, T.pair_fst, T.pair_fst]
  · rw [T.comp_assoc, T.pair_snd, T.pair_snd]

private theorem prodMap_fst (T : TauTopos) {A B A' B' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') :
    T.comp (prodMap T f g) T.fst = T.comp T.fst f :=
  T.pair_fst _ _

private theorem prodMap_snd (T : TauTopos) {A B A' B' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') :
    T.comp (prodMap T f g) T.snd = T.comp T.snd g :=
  T.pair_snd _ _

private theorem prodMap_id (T : TauTopos) (A B : T.Obj) :
    prodMap T (T.id A) (T.id B) = T.id (T.prod A B) := by
  apply pair_ext
  · rw [prodMap_fst, T.comp_id, T.id_comp]
  · rw [prodMap_snd, T.comp_id, T.id_comp]

private theorem prodMap_comp (T : TauTopos) {A B A' B' A'' B'' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') (f' : T.Hom A' A'') (g' : T.Hom B' B'') :
    T.comp (prodMap T f g) (prodMap T f' g') = prodMap T (T.comp f f') (T.comp g g') := by
  apply pair_ext
  · rw [T.comp_assoc, prodMap_fst, ← T.comp_assoc, prodMap_fst, T.comp_assoc, prodMap_fst]
  · rw [T.comp_assoc, prodMap_snd, ← T.comp_assoc, prodMap_snd, T.comp_assoc, prodMap_snd]

private theorem pair_comp_prodMap (T : TauTopos) {Z A B A' B' : T.Obj}
    (u : T.Hom Z A) (v : T.Hom Z B) (f : T.Hom A A') (g : T.Hom B B') :
    T.comp (T.pair u v) (prodMap T f g) = T.pair (T.comp u f) (T.comp v g) := by
  apply pair_ext
  · rw [T.comp_assoc, prodMap_fst, ← T.comp_assoc, T.pair_fst, T.pair_fst]
  · rw [T.comp_assoc, prodMap_snd, ← T.comp_assoc, T.pair_snd, T.pair_snd]

private theorem prodMap_mono (T : TauTopos) {A B A' B' : T.Obj}
    {f : T.Hom A A'} {g : T.Hom B B'} (hf : IsMono T.toCat f) (hg : IsMono T.toCat g) :
    IsMono T.toCat (prodMap T f g) := by
  intro Z u v h
  apply pair_ext
  · apply hf
    have h1 := congrArg (fun k => T.comp k T.fst) h
    rw [T.comp_assoc, T.comp_assoc, prodMap_fst, ← T.comp_assoc, ← T.comp_assoc] at h1
    exact h1
  · apply hg
    have h2 := congrArg (fun k => T.comp k T.snd) h
    rw [T.comp_assoc, T.comp_assoc, prodMap_snd, ← T.comp_assoc, ← T.comp_assoc] at h2
    exact h2

private def prodIso (T : TauTopos) {A B A' B' : T.Obj}
    (e1 : Iso T.toCat A A') (e2 : Iso T.toCat B B') : Iso T.toCat (T.prod A B) (T.prod A' B') where
  hom := prodMap T e1.hom e2.hom
  inv := prodMap T e1.inv e2.inv
  hom_inv := by rw [prodMap_comp, e1.hom_inv, e2.hom_inv, prodMap_id]
  inv_hom := by rw [prodMap_comp, e1.inv_hom, e2.inv_hom, prodMap_id]

private def assocLR (T : TauTopos) (A B C : T.Obj) :
    T.Hom (T.prod (T.prod A B) C) (T.prod A (T.prod B C)) :=
  T.pair (T.comp T.fst T.fst) (T.pair (T.comp T.fst T.snd) T.snd)

private def assocRL (T : TauTopos) (A B C : T.Obj) :
    T.Hom (T.prod A (T.prod B C)) (T.prod (T.prod A B) C) :=
  T.pair (T.pair T.fst (T.comp T.snd T.fst)) (T.comp T.snd T.snd)

private theorem assocRL_fst (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocRL T A B C) T.fst = T.pair T.fst (T.comp T.snd T.fst) :=
  T.pair_fst _ _

private theorem assocRL_snd (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocRL T A B C) T.snd = T.comp T.snd T.snd :=
  T.pair_snd _ _

private theorem assocLR_fst (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocLR T A B C) T.fst = T.comp T.fst T.fst :=
  T.pair_fst _ _

private theorem assocLR_snd (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocLR T A B C) T.snd = T.pair (T.comp T.fst T.snd) T.snd :=
  T.pair_snd _ _

private def assocIso (T : TauTopos) (A B C : T.Obj) :
    Iso T.toCat (T.prod (T.prod A B) C) (T.prod A (T.prod B C)) where
  hom := assocLR T A B C
  inv := assocRL T A B C
  hom_inv := by
    apply pair_ext
    · apply pair_ext
      · rw [T.comp_assoc (assocLR T A B C), assocRL_fst, T.comp_assoc, T.pair_fst,
            assocLR_fst, T.id_comp]
      · rw [T.comp_assoc (assocLR T A B C), assocRL_fst, T.comp_assoc, T.pair_snd,
            ← T.comp_assoc, assocLR_snd, T.pair_fst, T.id_comp]
    · rw [T.comp_assoc (assocLR T A B C), assocRL_snd, ← T.comp_assoc,
          assocLR_snd, T.pair_snd, T.id_comp]
  inv_hom := by
    apply pair_ext
    · rw [T.comp_assoc (assocRL T A B C), assocLR_fst, ← T.comp_assoc,
          assocRL_fst, T.pair_fst, T.id_comp]
    · apply pair_ext
      · rw [T.comp_assoc (assocRL T A B C), assocLR_snd, T.comp_assoc, T.pair_fst,
            ← T.comp_assoc, assocRL_fst, T.pair_snd, T.id_comp]
      · rw [T.comp_assoc (assocRL T A B C), assocLR_snd, T.comp_assoc, T.pair_snd,
            assocRL_snd, T.id_comp]

private theorem assocLR_comp_RL (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocLR T A B C) (assocRL T A B C) = T.id (T.prod (T.prod A B) C) :=
  (assocIso T A B C).hom_inv

private theorem assocRL_comp_LR (T : TauTopos) (A B C : T.Obj) :
    T.comp (assocRL T A B C) (assocLR T A B C) = T.id (T.prod A (T.prod B C)) :=
  (assocIso T A B C).inv_hom

private theorem assocRL_natural (T : TauTopos) {A A' B B' C C' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') (h : T.Hom C C') :
    T.comp (prodMap T f (prodMap T g h)) (assocRL T A' B' C') =
    T.comp (assocRL T A B C) (prodMap T (prodMap T f g) h) := by
  apply pair_ext
  · apply pair_ext
    · calc T.comp (T.comp (T.comp (prodMap T f (prodMap T g h)) (assocRL T A' B' C')) T.fst) T.fst
        _ = T.comp (prodMap T f (prodMap T g h)) T.fst := by
              rw [T.comp_assoc (prodMap T f (prodMap T g h)), assocRL_fst, T.comp_assoc, T.pair_fst]
        _ = T.comp T.fst f := prodMap_fst T _ _
        _ = T.comp (T.comp (T.pair T.fst (T.comp T.snd T.fst)) T.fst) f := by rw [T.pair_fst]
        _ = T.comp (T.comp (assocRL T A B C) T.fst) (T.comp T.fst f) := by
              rw [assocRL_fst, T.comp_assoc]
        _ = T.comp (T.comp (T.comp (assocRL T A B C) (prodMap T (prodMap T f g) h)) T.fst) T.fst := by
              symm
              rw [T.comp_assoc (assocRL T A B C), prodMap_fst, ← T.comp_assoc (assocRL T A B C),
                  T.comp_assoc (T.comp (assocRL T A B C) T.fst), prodMap_fst]
    · calc T.comp (T.comp (T.comp (prodMap T f (prodMap T g h)) (assocRL T A' B' C')) T.fst) T.snd
        _ = T.comp (T.comp (prodMap T f (prodMap T g h)) T.snd) T.fst := by
              rw [T.comp_assoc (prodMap T f (prodMap T g h)), assocRL_fst, T.comp_assoc, T.pair_snd,
                  ← T.comp_assoc]
        _ = T.comp T.snd (T.comp T.fst g) := by
              rw [prodMap_snd, T.comp_assoc, prodMap_fst]
        _ = T.comp (T.comp (T.pair T.fst (T.comp T.snd T.fst)) T.snd) g := by
              rw [T.pair_snd, T.comp_assoc]
        _ = T.comp (T.comp (assocRL T A B C) T.fst) (T.comp T.snd g) := by
              rw [assocRL_fst, T.comp_assoc]
        _ = T.comp (T.comp (T.comp (assocRL T A B C) (prodMap T (prodMap T f g) h)) T.fst) T.snd := by
              symm
              rw [T.comp_assoc (assocRL T A B C), prodMap_fst, ← T.comp_assoc (assocRL T A B C),
                  T.comp_assoc (T.comp (assocRL T A B C) T.fst), prodMap_snd]
  · calc T.comp (T.comp (prodMap T f (prodMap T g h)) (assocRL T A' B' C')) T.snd
      _ = T.comp (T.comp (prodMap T f (prodMap T g h)) T.snd) T.snd := by
            rw [T.comp_assoc (prodMap T f (prodMap T g h)), assocRL_snd, ← T.comp_assoc]
      _ = T.comp (T.comp T.snd T.snd) h := by
            rw [prodMap_snd, T.comp_assoc, prodMap_snd, ← T.comp_assoc]
      _ = T.comp (T.comp (assocRL T A B C) T.snd) h := by rw [assocRL_snd]
      _ = T.comp (T.comp (assocRL T A B C) (prodMap T (prodMap T f g) h)) T.snd := by
            symm
            rw [T.comp_assoc (assocRL T A B C), prodMap_snd, ← T.comp_assoc]

private theorem assocLR_natural (T : TauTopos) {A A' B B' C C' : T.Obj}
    (f : T.Hom A A') (g : T.Hom B B') (h : T.Hom C C') :
    T.comp (prodMap T (prodMap T f g) h) (assocLR T A' B' C') =
    T.comp (assocLR T A B C) (prodMap T f (prodMap T g h)) := by
  have h1 := assocRL_natural T f g h
  have h2 := congrArg (fun k => T.comp (assocLR T A B C) (T.comp k (assocLR T A' B' C'))) h1
  rw [T.comp_assoc (prodMap T f (prodMap T g h)), assocRL_comp_LR, T.comp_id,
      T.comp_assoc (assocRL T A B C), ← T.comp_assoc (assocLR T A B C),
      assocLR_comp_RL, T.id_comp] at h2
  exact h2.symm

private theorem pbFst_mono (T : TauTopos) {A B D : T.Obj}
    (f : T.Hom A D) (g : T.Hom B D) (hg : IsMono T.toCat g) :
    IsMono T.toCat (T.pbFst f g) := by
  intro Z u v h
  apply T.pbLift_uniq
  · exact h
  · apply hg
    rw [T.comp_assoc, T.comp_assoc, ← T.pbComm, ← T.comp_assoc, ← T.comp_assoc, h]

private theorem termHom_mono (T : TauTopos) {A : T.Obj} (f : T.Hom T.term A) :
    IsMono T.toCat f := by
  intro Z u v _
  rw [T.termHom_uniq u, T.termHom_uniq v]

private theorem prodMap_id_right (T : TauTopos) {X Y A : T.Obj} (χ : T.Hom X Y) :
    T.pair (T.comp T.fst χ) T.snd = prodMap T χ (T.id A) := by
  apply pair_ext
  · rw [T.pair_fst, prodMap_fst]
  · rw [T.pair_snd, prodMap_snd, T.comp_id]

private theorem classify_comm' (T : TauTopos) {X A R : T.Obj}
    (r : T.Hom R (T.prod X A)) (hr : IsMono T.toCat r) :
    T.comp (T.classifyMap r hr) (T.mem A) = T.comp r (prodMap T (T.classify r hr) (T.id A)) := by
  rw [← prodMap_id_right]
  exact T.classify_comm r hr

private theorem classify_pbLift_eq (T : TauTopos) {X A R Z : T.Obj}
    (r : T.Hom R (T.prod X A)) (hr : IsMono T.toCat r)
    (q1 : T.Hom Z (T.prod X A)) (q2 : T.Hom Z (T.memObj A))
    (h : T.comp q1 (prodMap T (T.classify r hr) (T.id A)) = T.comp q2 (T.mem A)) :
    ∃ v : T.Hom Z R, T.comp v r = q1 ∧ T.comp v (T.classifyMap r hr) = q2 := by
  have h' : T.comp q1 (T.pair (T.comp T.fst (T.classify r hr)) T.snd) = T.comp q2 (T.mem A) := by
    rw [prodMap_id_right]; exact h
  refine ⟨T.classify_pbLift r hr q1 q2 h', T.classify_pbLift_fst r hr q1 q2 h', ?_⟩
  apply T.mem_mono A
  rw [T.comp_assoc, classify_comm', ← T.comp_assoc, T.classify_pbLift_fst, h]

private theorem classify_uniq' (T : TauTopos) {X A R : T.Obj}
    (r : T.Hom R (T.prod X A)) (hr : IsMono T.toCat r)
    (χ : T.Hom X (T.pow A)) (u : T.Hom R (T.memObj A))
    (hcomm : T.comp u (T.mem A) = T.comp r (prodMap T χ (T.id A)))
    (hpb : ∀ {Z : T.Obj} (q1 : T.Hom Z (T.prod X A)) (q2 : T.Hom Z (T.memObj A)),
      T.comp q1 (prodMap T χ (T.id A)) = T.comp q2 (T.mem A) →
      ∃ v : T.Hom Z R, T.comp v r = q1) :
    χ = T.classify r hr := by
  apply T.classify_uniq r hr χ u
  · rw [prodMap_id_right]; exact hcomm
  · intro Z q1 q2 hq
    rw [prodMap_id_right] at hq
    exact hpb q1 q2 hq

/-- Direct image `P(m) : P(A) ↪ P(B)` of a monomorphism `m : A ↪ B`. -/
private def powMonoHom (T : TauTopos) {A B : T.Obj} (m : T.Hom A B) (hm : IsMono T.toCat m) :
    T.Hom (T.pow A) (T.pow B) :=
  T.classify (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
    (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) hm))

private def powMonoMem (T : TauTopos) {A B : T.Obj} (m : T.Hom A B) (hm : IsMono T.toCat m) :
    T.Hom (T.memObj A) (T.memObj B) :=
  T.classifyMap (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
    (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) hm))

private theorem powMono_comm (T : TauTopos) {A B : T.Obj} (m : T.Hom A B) (hm : IsMono T.toCat m) :
    T.comp (powMonoMem T m hm) (T.mem B) =
    T.comp (T.mem A) (prodMap T (powMonoHom T m hm) m) := by
  calc T.comp (powMonoMem T m hm) (T.mem B)
    _ = T.comp (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
          (prodMap T (powMonoHom T m hm) (T.id B)) :=
          classify_comm' T _ (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) hm))
    _ = T.comp (T.mem A) (T.comp (prodMap T (T.id (T.pow A)) m)
          (prodMap T (powMonoHom T m hm) (T.id B))) := T.comp_assoc _ _ _
    _ = T.comp (T.mem A) (prodMap T (powMonoHom T m hm) m) := by
          rw [prodMap_comp, T.id_comp, T.comp_id]

private theorem powMonoHom_mono (T : TauTopos) {A B : T.Obj}
    (m : T.Hom A B) (hm : IsMono T.toCat m) :
    IsMono T.toCat (powMonoHom T m hm) := by
  intro Z f g hfg
  let R := T.pb (prodMap T f (T.id A)) (T.mem A)
  let r : T.Hom R (T.prod Z A) := T.pbFst (prodMap T f (T.id A)) (T.mem A)
  let s : T.Hom R (T.memObj A) := T.pbSnd (prodMap T f (T.id A)) (T.mem A)
  have hr : IsMono T.toCat r := pbFst_mono T _ _ (T.mem_mono A)
  have hf_eq : f = T.classify r hr := by
    apply classify_uniq' T r hr f s (T.pbComm _ _).symm
    intro W q1 q2 hq
    exact ⟨T.pbLift q1 q2 hq, T.pbLift_fst _ _ _⟩
  have hg_eq : g = T.classify r hr := by
    have hq_lift : T.comp (T.comp r (prodMap T g m)) (prodMap T (powMonoHom T m hm) (T.id B)) =
        T.comp (T.comp s (powMonoMem T m hm)) (T.mem B) := by
      calc T.comp (T.comp r (prodMap T g m)) (prodMap T (powMonoHom T m hm) (T.id B))
        _ = T.comp r (prodMap T (T.comp g (powMonoHom T m hm)) m) := by
              rw [T.comp_assoc, prodMap_comp, T.comp_id]
        _ = T.comp r (prodMap T (T.comp f (powMonoHom T m hm)) m) := by rw [← hfg]
        _ = T.comp (T.comp r (prodMap T f (T.id A))) (prodMap T (powMonoHom T m hm) m) := by
              rw [T.comp_assoc, prodMap_comp, T.id_comp]
        _ = T.comp (T.comp s (T.mem A)) (prodMap T (powMonoHom T m hm) m) := by
              rw [T.pbComm]
        _ = T.comp s (T.comp (T.mem A) (prodMap T (powMonoHom T m hm) m)) := T.comp_assoc _ _ _
        _ = T.comp s (T.comp (powMonoMem T m hm) (T.mem B)) := by rw [← powMono_comm T m hm]
        _ = T.comp (T.comp s (powMonoMem T m hm)) (T.mem B) := (T.comp_assoc _ _ _).symm
    rcases classify_pbLift_eq T (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
      (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) hm))
      (T.comp r (prodMap T g m)) (T.comp s (powMonoMem T m hm)) hq_lift with ⟨u, hu, _⟩
    have hu' : T.comp u (T.mem A) = T.comp r (prodMap T g (T.id A)) := by
      apply prodMap_mono T (id_mono T.toCat (T.pow A)) hm
      rw [T.comp_assoc, hu, T.comp_assoc, prodMap_comp, T.comp_id, T.id_comp]
    apply classify_uniq' T r hr g u hu'
    intro W q1 q2 hq
    have hq2 : T.comp (T.comp q1 (prodMap T f m)) (prodMap T (powMonoHom T m hm) (T.id B)) =
        T.comp (T.comp q2 (powMonoMem T m hm)) (T.mem B) := by
      rw [T.comp_assoc, prodMap_comp, T.comp_id, hfg,
          T.comp_assoc, powMono_comm, ← T.comp_assoc, ← hq,
          T.comp_assoc, prodMap_comp, T.id_comp]
    rcases classify_pbLift_eq T (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) m))
      (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) hm))
      (T.comp q1 (prodMap T f m)) (T.comp q2 (powMonoMem T m hm)) hq2 with ⟨w, hw, _⟩
    have hw' : T.comp q1 (prodMap T f (T.id A)) = T.comp w (T.mem A) := by
      apply prodMap_mono T (id_mono T.toCat (T.pow A)) hm
      rw [T.comp_assoc, T.comp_assoc, hw, prodMap_comp, T.comp_id, T.id_comp]
    exact ⟨T.pbLift q1 w hw', T.pbLift_fst _ _ _⟩
  exact hf_eq.trans hg_eq.symm

private theorem powMonoHom_iso_comp (T : TauTopos) {A B : T.Obj} (e : Iso T.toCat A B) :
    T.comp (powMonoHom T e.hom (iso_mono e)) (powMonoHom T e.inv (iso_mono (isoSymm e))) =
    T.id (T.pow A) := by
  have h1 : T.comp (powMonoHom T e.hom (iso_mono e)) (powMonoHom T e.inv (iso_mono (isoSymm e))) =
      T.classify (T.mem A) (T.mem_mono A) := by
    apply classify_uniq' T (T.mem A) (T.mem_mono A) _
      (T.comp (powMonoMem T e.hom (iso_mono e)) (powMonoMem T e.inv (iso_mono (isoSymm e))))
    · rw [T.comp_assoc, powMono_comm T e.inv (iso_mono (isoSymm e)), ← T.comp_assoc,
          powMono_comm T e.hom (iso_mono e), T.comp_assoc, prodMap_comp, e.hom_inv]
    · intro Z q1 q2 hq
      have hq1 : T.comp (T.comp q1 (prodMap T (powMonoHom T e.hom (iso_mono e)) (T.id A)))
          (prodMap T (powMonoHom T e.inv (iso_mono (isoSymm e))) (T.id A)) =
          T.comp q2 (T.mem A) := by
        rw [T.comp_assoc, prodMap_comp, T.id_comp]; exact hq
      rcases classify_pbLift_eq T (T.comp (T.mem B) (prodMap T (T.id (T.pow B)) e.inv))
        (mono_comp (T.mem_mono B) (prodMap_mono T (id_mono T.toCat _) (iso_mono (isoSymm e))))
        (T.comp q1 (prodMap T (powMonoHom T e.hom (iso_mono e)) (T.id A))) q2 hq1 with ⟨w, hw, _⟩
      have hw' : T.comp (T.comp q1 (prodMap T (T.id (T.pow A)) e.hom))
          (prodMap T (powMonoHom T e.hom (iso_mono e)) (T.id B)) = T.comp w (T.mem B) := by
        have hw2 := congrArg (fun k => T.comp k (prodMap T (T.id (T.pow B)) e.hom)) hw
        rw [T.comp_assoc, T.comp_assoc, prodMap_comp, T.id_comp, e.inv_hom, prodMap_id, T.comp_id,
            T.comp_assoc, prodMap_comp, T.comp_id, T.id_comp] at hw2
        rw [T.comp_assoc, prodMap_comp, T.id_comp, T.comp_id, ← hw2]
      rcases classify_pbLift_eq T (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) e.hom))
        (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) (iso_mono e)))
        (T.comp q1 (prodMap T (T.id (T.pow A)) e.hom)) w hw' with ⟨v, hv, _⟩
      refine ⟨v, ?_⟩
      apply prodMap_mono T (id_mono T.toCat (T.pow A)) (iso_mono e)
      rw [T.comp_assoc]; exact hv
  have h2 : T.id (T.pow A) = T.classify (T.mem A) (T.mem_mono A) := by
    apply classify_uniq' T (T.mem A) (T.mem_mono A) (T.id (T.pow A)) (T.id (T.memObj A))
    · rw [prodMap_id, T.id_comp, T.comp_id]
    · intro Z q1 q2 hq
      rw [prodMap_id, T.comp_id] at hq
      exact ⟨q2, hq.symm⟩
  exact h1.trans h2.symm

private def powIso (T : TauTopos) {A B : T.Obj} (e : Iso T.toCat A B) :
    Iso T.toCat (T.pow A) (T.pow B) where
  hom := powMonoHom T e.hom (iso_mono e)
  inv := powMonoHom T e.inv (iso_mono (isoSymm e))
  hom_inv := powMonoHom_iso_comp T e
  inv_hom := powMonoHom_iso_comp T (isoSymm e)

private def memObjIso (T : TauTopos) {A B : T.Obj} (e : Iso T.toCat A B) :
    Iso T.toCat (T.memObj A) (T.memObj B) where
  hom := powMonoMem T e.hom (iso_mono e)
  inv := powMonoMem T e.inv (iso_mono (isoSymm e))
  hom_inv := by
    apply T.mem_mono A
    rw [T.comp_assoc, powMono_comm T e.inv (iso_mono (isoSymm e)), ← T.comp_assoc,
        powMono_comm T e.hom (iso_mono e), T.comp_assoc, prodMap_comp,
        powMonoHom_iso_comp T e, e.hom_inv, prodMap_id, T.comp_id, T.id_comp]
  inv_hom := by
    apply T.mem_mono B
    rw [T.comp_assoc, powMono_comm T e.hom (iso_mono e), ← T.comp_assoc,
        powMono_comm T e.inv (iso_mono (isoSymm e)), T.comp_assoc, prodMap_comp]
    have hcomp : T.comp (powMonoHom T e.inv (iso_mono (isoSymm e)))
        (powMonoHom T e.hom (iso_mono e)) = T.id (T.pow B) :=
      powMonoHom_iso_comp T (isoSymm e)
    rw [hcomp, e.inv_hom, prodMap_id, T.comp_id, T.id_comp]

private theorem powIso_refl (T : TauTopos) (A : T.Obj) :
    (powIso T (isoRefl T.toCat A)).hom = T.id (T.pow A) := by
  change T.classify (T.comp (T.mem A) (prodMap T (T.id (T.pow A)) (T.id A)))
    (mono_comp (T.mem_mono A) (prodMap_mono T (id_mono T.toCat _) (iso_mono (isoRefl T.toCat A)))) =
    T.id (T.pow A)
  symm
  apply classify_uniq' T _ _ (T.id (T.pow A)) (T.id (T.memObj A))
  · rw [prodMap_id, T.comp_id, T.comp_id, T.id_comp]
  · intro Z q1 q2 hq
    rw [prodMap_id, T.comp_id] at hq
    exact ⟨q2, by rw [prodMap_id, T.comp_id]; exact hq.symm⟩

/-! ## 2. Part 1: Mikkelsen's Construction of Exponentials in Any τ-Topos -/

private def diag (T : TauTopos) (B : T.Obj) : T.Hom B (T.prod B B) :=
  T.pair (T.id B) (T.id B)

private theorem diag_mono (T : TauTopos) (B : T.Obj) : IsMono T.toCat (diag T B) := by
  intro Z f g h
  have h1 := congrArg (fun k => T.comp k T.fst) h
  rw [T.comp_assoc, T.comp_assoc, diag, T.pair_fst, T.comp_id, T.comp_id] at h1
  exact h1

private def sing (T : TauTopos) (B : T.Obj) : T.Hom B (T.pow B) :=
  T.classify (diag T B) (diag_mono T B)

private theorem sing_mono (T : TauTopos) (B : T.Obj) : IsMono T.toCat (sing T B) := by
  intro Z f g h
  have hcomm : T.comp (T.pair f g) (prodMap T (sing T B) (T.id B)) =
      T.comp (T.comp g (T.classifyMap (diag T B) (diag_mono T B))) (T.mem B) := by
    rw [T.comp_assoc, classify_comm', ← T.comp_assoc]
    change T.comp (T.pair f g) (prodMap T (sing T B) (T.id B)) =
        T.comp (T.comp g (T.pair (T.id B) (T.id B))) (prodMap T (sing T B) (T.id B))
    rw [comp_pair, T.comp_id, pair_comp_prodMap, pair_comp_prodMap, T.comp_id, h]
  rcases classify_pbLift_eq T (diag T B) (diag_mono T B) (T.pair f g)
    (T.comp g (T.classifyMap (diag T B) (diag_mono T B))) hcomm with ⟨v, hv, _⟩
  have hf : v = f := by
    have h1 := congrArg (fun k => T.comp k T.fst) hv
    rw [T.comp_assoc, diag, T.pair_fst, T.comp_id, T.pair_fst] at h1
    exact h1
  have hg : v = g := by
    have h2 := congrArg (fun k => T.comp k T.snd) hv
    rw [T.comp_assoc, diag, T.pair_snd, T.comp_id, T.pair_snd] at h2
    exact h2
  exact hf.symm.trans hg

private def rEv (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.memObj (T.prod A B)) (T.prod (T.prod (T.pow (T.prod A B)) A) B) :=
  T.comp (T.mem (T.prod A B)) (assocRL T (T.pow (T.prod A B)) A B)

private theorem rEv_mono (T : TauTopos) (A B : T.Obj) : IsMono T.toCat (rEv T A B) :=
  mono_comp (T.mem_mono (T.prod A B)) (iso_mono (isoSymm (assocIso T (T.pow (T.prod A B)) A B)))

private def tau (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.prod (T.pow (T.prod A B)) A) (T.pow B) :=
  T.classify (rEv T A B) (rEv_mono T A B)

private def uObj (T : TauTopos) (A B : T.Obj) : T.Obj :=
  T.pb (tau T A B) (sing T B)

private def uFst (T : TauTopos) (A B : T.Obj) :
    T.Hom (uObj T A B) (T.prod (T.pow (T.prod A B)) A) :=
  T.pbFst (tau T A B) (sing T B)

private def uSnd (T : TauTopos) (A B : T.Obj) :
    T.Hom (uObj T A B) B :=
  T.pbSnd (tau T A B) (sing T B)

private theorem uFst_mono (T : TauTopos) (A B : T.Obj) : IsMono T.toCat (uFst T A B) :=
  pbFst_mono T (tau T A B) (sing T B) (sing_mono T B)

private def chiU (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.pow (T.prod A B)) (T.pow A) :=
  T.classify (uFst T A B) (uFst_mono T A B)

private def topA (T : TauTopos) (A : T.Obj) : T.Hom T.term (T.pow A) :=
  T.classify (T.id (T.prod T.term A)) (id_mono T.toCat (T.prod T.term A))

private def expObj (T : TauTopos) (A B : T.Obj) : T.Obj :=
  T.pb (chiU T A B) (topA T A)

private def expIncl (T : TauTopos) (A B : T.Obj) :
    T.Hom (expObj T A B) (T.pow (T.prod A B)) :=
  T.pbFst (chiU T A B) (topA T A)

private theorem expIncl_mono (T : TauTopos) (A B : T.Obj) : IsMono T.toCat (expIncl T A B) :=
  pbFst_mono T (chiU T A B) (topA T A) (termHom_mono T (topA T A))

private theorem expIncl_chiU_eq (T : TauTopos) (A B : T.Obj) :
    T.comp (prodMap T (expIncl T A B) (T.id A))
      (T.pair (T.comp T.fst (chiU T A B)) T.snd) =
    T.comp
      (T.comp (prodMap T (T.pbSnd (chiU T A B) (topA T A)) (T.id A))
        (T.classifyMap (T.id (T.prod T.term A)) (id_mono T.toCat _)))
      (T.mem A) := by
  rw [prodMap_id_right, prodMap_comp, T.id_comp, T.comp_assoc, classify_comm',
      T.id_comp]
  change prodMap T (T.comp (expIncl T A B) (chiU T A B)) (T.id A) =
      T.comp (prodMap T (T.pbSnd (chiU T A B) (topA T A)) (T.id A))
        (prodMap T (topA T A) (T.id A))
  rw [prodMap_comp, T.id_comp]
  exact congrArg (fun k => prodMap T k (T.id A)) (T.pbComm (chiU T A B) (topA T A))

private def expEvLift (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.prod (expObj T A B) A) (uObj T A B) :=
  T.classify_pbLift (uFst T A B) (uFst_mono T A B)
    (prodMap T (expIncl T A B) (T.id A))
    (T.comp (prodMap T (T.pbSnd (chiU T A B) (topA T A)) (T.id A))
      (T.classifyMap (T.id (T.prod T.term A)) (id_mono T.toCat _)))
    (expIncl_chiU_eq T A B)

private def expEv (T : TauTopos) (A B : T.Obj) :
    T.Hom (T.prod (expObj T A B) A) B :=
  T.comp (expEvLift T A B) (uSnd T A B)

private theorem expEv_sing (T : TauTopos) (A B : T.Obj) :
    T.comp (expEv T A B) (sing T B) =
    T.comp (prodMap T (expIncl T A B) (T.id A)) (tau T A B) := by
  have hcomm : T.comp (uFst T A B) (tau T A B) = T.comp (uSnd T A B) (sing T B) :=
    T.pbComm (tau T A B) (sing T B)
  have h1 : T.comp (expEvLift T A B) (uFst T A B) = prodMap T (expIncl T A B) (T.id A) :=
    T.classify_pbLift_fst _ _ _ _ _
  calc T.comp (expEv T A B) (sing T B)
    _ = T.comp (expEvLift T A B) (T.comp (uSnd T A B) (sing T B)) := T.comp_assoc _ _ _
    _ = T.comp (expEvLift T A B) (T.comp (uFst T A B) (tau T A B)) := by rw [← hcomm]
    _ = T.comp (T.comp (expEvLift T A B) (uFst T A B)) (tau T A B) := (T.comp_assoc _ _ _).symm
    _ = T.comp (prodMap T (expIncl T A B) (T.id A)) (tau T A B) := by rw [h1]

private def graphRel (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    T.Hom (T.prod X A) (T.prod X (T.prod A B)) :=
  T.comp (T.pair (T.id (T.prod X A)) f) (assocLR T X A B)

private theorem graphRel_mono (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    IsMono T.toCat (graphRel T f) := by
  intro Z u v h
  have h1 := congrArg (fun k => T.comp k (T.comp (assocRL T X A B) T.fst)) h
  rw [T.comp_assoc, T.comp_assoc, graphRel,
      T.comp_assoc, ← T.comp_assoc (assocLR T X A B) (assocRL T X A B),
      assocLR_comp_RL, T.id_comp, T.pair_fst, T.comp_id, T.comp_id] at h1
  exact h1

private theorem tau_comp_graph (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    let g := T.classify (graphRel T f) (graphRel_mono T f)
    T.comp (prodMap T g (T.id A)) (tau T A B) = T.comp f (sing T B) := by
  intro g
  have hpair_mono : IsMono T.toCat (T.pair (T.id (T.prod X A)) f) := by
    intro Z u v h
    have h1 := congrArg (fun k => T.comp k T.fst) h
    rw [T.comp_assoc, T.comp_assoc, T.pair_fst, T.comp_id, T.comp_id] at h1
    exact h1
  have hLHS : T.comp (prodMap T g (T.id A)) (tau T A B) =
      T.classify (T.pair (T.id (T.prod X A)) f) hpair_mono := by
    apply classify_uniq' T (T.pair (T.id (T.prod X A)) f) hpair_mono
      (T.comp (prodMap T g (T.id A)) (tau T A B))
      (T.comp (T.classifyMap (graphRel T f) (graphRel_mono T f))
        (T.classifyMap (rEv T A B) (rEv_mono T A B)))
    · rw [T.comp_assoc, classify_comm' T (rEv T A B) (rEv_mono T A B), ← T.comp_assoc]
      change T.comp (T.comp (T.classifyMap (graphRel T f) (graphRel_mono T f))
          (T.comp (T.mem (T.prod A B)) (assocRL T (T.pow (T.prod A B)) A B)))
          (prodMap T (tau T A B) (T.id B)) = _
      have hnat := assocRL_natural T g (T.id A) (T.id B)
      rw [prodMap_id] at hnat
      dsimp only [g] at hnat
      rw [← T.comp_assoc (T.classifyMap (graphRel T f) (graphRel_mono T f)),
          classify_comm' T (graphRel T f) (graphRel_mono T f),
          T.comp_assoc, T.comp_assoc,
          ← T.comp_assoc (prodMap T (T.classify (graphRel T f) (graphRel_mono T f)) (T.id (T.prod A B))),
          hnat, ← T.comp_assoc (graphRel T f)]
      have hgr_cancel : T.comp (graphRel T f) (assocRL T X A B) = T.pair (T.id (T.prod X A)) f := by
        unfold graphRel
        rw [T.comp_assoc, assocLR_comp_RL, T.comp_id]
      rw [← T.comp_assoc (graphRel T f), hgr_cancel, T.comp_assoc, prodMap_comp, T.id_comp]
    · intro Z q1 q2 hq
      have hq' : T.comp (T.comp q1 (prodMap T (prodMap T g (T.id A)) (T.id B)))
          (prodMap T (tau T A B) (T.id B)) = T.comp q2 (T.mem B) := by
        rw [T.comp_assoc, prodMap_comp, T.id_comp]; exact hq
      rcases classify_pbLift_eq T (rEv T A B) (rEv_mono T A B)
        (T.comp q1 (prodMap T (prodMap T g (T.id A)) (T.id B))) q2 hq' with ⟨w, hw, _⟩
      have hq2 : T.comp (T.comp q1 (assocLR T X A B)) (prodMap T g (T.id (T.prod A B))) =
          T.comp w (T.mem (T.prod A B)) := by
        have hw' := congrArg (fun k => T.comp k (assocLR T (T.pow (T.prod A B)) A B)) hw
        unfold rEv at hw'
        rw [T.comp_assoc, T.comp_assoc, assocRL_comp_LR, T.comp_id] at hw'
        rw [hw', T.comp_assoc, T.comp_assoc]
        apply congrArg (T.comp q1)
        have hnat := assocLR_natural T g (T.id A) (T.id B)
        rw [prodMap_id] at hnat
        exact hnat.symm
      rcases classify_pbLift_eq T (graphRel T f) (graphRel_mono T f)
        (T.comp q1 (assocLR T X A B)) w hq2 with ⟨v, hv, _⟩
      refine ⟨v, ?_⟩
      have hv' := congrArg (fun k => T.comp k (assocRL T X A B)) hv
      unfold graphRel at hv'
      rw [T.comp_assoc, T.comp_assoc, assocLR_comp_RL, T.comp_id,
          T.comp_assoc, assocLR_comp_RL, T.comp_id] at hv'
      exact hv'
  have hRHS : T.comp f (sing T B) =
      T.classify (T.pair (T.id (T.prod X A)) f) hpair_mono := by
    apply classify_uniq' T (T.pair (T.id (T.prod X A)) f) hpair_mono
      (T.comp f (sing T B))
      (T.comp f (T.classifyMap (diag T B) (diag_mono T B)))
    · rw [T.comp_assoc, classify_comm', ← T.comp_assoc]
      change T.comp (T.comp f (T.pair (T.id B) (T.id B))) (prodMap T (sing T B) (T.id B)) = _
      rw [comp_pair, T.comp_id, pair_comp_prodMap, pair_comp_prodMap,
          T.id_comp, T.comp_id]
    · intro Z q1 q2 hq
      have hq' : T.comp (T.comp q1 (prodMap T f (T.id B))) (prodMap T (sing T B) (T.id B)) =
          T.comp q2 (T.mem B) := by
        rw [T.comp_assoc, prodMap_comp, T.id_comp]; exact hq
      rcases classify_pbLift_eq T (diag T B) (diag_mono T B)
        (T.comp q1 (prodMap T f (T.id B))) q2 hq' with ⟨w, hw, _⟩
      refine ⟨T.comp q1 T.fst, ?_⟩
      apply pair_ext
      · rw [T.comp_assoc, T.pair_fst, T.comp_id]
      · rw [T.comp_assoc, T.pair_snd]
        have hw1 := congrArg (fun k => T.comp k T.fst) hw
        have hw2 := congrArg (fun k => T.comp k T.snd) hw
        rw [T.comp_assoc, diag, T.pair_fst, T.comp_id, T.comp_assoc, prodMap_fst,
            ← T.comp_assoc] at hw1
        rw [T.comp_assoc, diag, T.pair_snd, T.comp_id, T.comp_assoc, prodMap_snd,
            T.comp_id] at hw2
        exact hw1.symm.trans hw2
  exact hLHS.trans hRHS.symm

private theorem chiU_comp_graph (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    let g := T.classify (graphRel T f) (graphRel_mono T f)
    T.comp g (chiU T A B) = T.comp (T.termHom X) (topA T A) := by
  intro g
  have hLHS : T.comp g (chiU T A B) = T.classify (T.id (T.prod X A)) (id_mono T.toCat _) := by
    let w : T.Hom (T.prod X A) (uObj T A B) :=
      T.pbLift (prodMap T g (T.id A)) f (tau_comp_graph T f)
    apply classify_uniq' T (T.id (T.prod X A)) (id_mono T.toCat _)
      (T.comp g (chiU T A B))
      (T.comp w (T.classifyMap (uFst T A B) (uFst_mono T A B)))
    · rw [T.comp_assoc, classify_comm', ← T.comp_assoc, T.id_comp]
      have hw1 : T.comp w (uFst T A B) = prodMap T g (T.id A) := T.pbLift_fst _ _ _
      rw [hw1, prodMap_comp, T.id_comp]
      rfl
    · intro Z q1 _ _
      exact ⟨q1, T.comp_id q1⟩
  have hRHS : T.comp (T.termHom X) (topA T A) =
      T.classify (T.id (T.prod X A)) (id_mono T.toCat _) := by
    apply classify_uniq' T (T.id (T.prod X A)) (id_mono T.toCat _)
      (T.comp (T.termHom X) (topA T A))
      (T.comp (prodMap T (T.termHom X) (T.id A))
        (T.classifyMap (T.id (T.prod T.term A)) (id_mono T.toCat _)))
    · rw [T.comp_assoc, classify_comm', T.id_comp, prodMap_comp, T.id_comp, T.id_comp]
      rfl
    · intro Z q1 _ _
      exact ⟨q1, T.comp_id q1⟩
  exact hLHS.trans hRHS.symm

private def expCurry (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    T.Hom X (expObj T A B) :=
  T.pbLift (T.classify (graphRel T f) (graphRel_mono T f)) (T.termHom X) (chiU_comp_graph T f)

private theorem expCurry_beta (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B) :
    T.comp (prodMap T (expCurry T f) (T.id A)) (expEv T A B) = f := by
  apply sing_mono T B
  rw [T.comp_assoc, expEv_sing, ← T.comp_assoc, prodMap_comp, T.id_comp]
  have h1 : T.comp (expCurry T f) (expIncl T A B) =
      T.classify (graphRel T f) (graphRel_mono T f) := T.pbLift_fst _ _ _
  rw [h1]
  exact tau_comp_graph T f

private theorem expCurry_eta (T : TauTopos) {X A B : T.Obj} (f : T.Hom (T.prod X A) B)
    (h : T.Hom X (expObj T A B)) (hh : T.comp (prodMap T h (T.id A)) (expEv T A B) = f) :
    h = expCurry T f := by
  apply expIncl_mono T A B
  have h1 : T.comp (expCurry T f) (expIncl T A B) =
      T.classify (graphRel T f) (graphRel_mono T f) := T.pbLift_fst _ _ _
  rw [h1]
  let g' : T.Hom X (T.pow (T.prod A B)) := T.comp h (expIncl T A B)
  have htau : T.comp (prodMap T g' (T.id A)) (tau T A B) = T.comp f (sing T B) := by
    calc T.comp (prodMap T g' (T.id A)) (tau T A B)
      _ = T.comp (T.comp (prodMap T h (T.id A)) (prodMap T (expIncl T A B) (T.id A))) (tau T A B) := by
            rw [prodMap_comp, T.id_comp]
      _ = T.comp (prodMap T h (T.id A)) (T.comp (prodMap T (expIncl T A B) (T.id A)) (tau T A B)) :=
            T.comp_assoc _ _ _
      _ = T.comp (prodMap T h (T.id A)) (T.comp (expEv T A B) (sing T B)) := by rw [← expEv_sing]
      _ = T.comp (T.comp (prodMap T h (T.id A)) (expEv T A B)) (sing T B) := (T.comp_assoc _ _ _).symm
      _ = T.comp f (sing T B) := by rw [hh]
  have hlift_eq :
      T.comp (T.comp (T.pair (T.id (T.prod X A)) f) (prodMap T (prodMap T g' (T.id A)) (T.id B)))
        (T.pair (T.comp T.fst (T.classify (rEv T A B) (rEv_mono T A B))) T.snd) =
      T.comp (T.comp f (T.classifyMap (diag T B) (diag_mono T B))) (T.mem B) := by
    rw [prodMap_id_right, T.comp_assoc, prodMap_comp, T.id_comp]
    change T.comp (T.pair (T.id (T.prod X A)) f)
        (prodMap T (T.comp (prodMap T g' (T.id A)) (tau T A B)) (T.id B)) = _
    rw [htau, T.comp_assoc, classify_comm', ← T.comp_assoc]
    change _ = T.comp (T.comp f (T.pair (T.id B) (T.id B))) (prodMap T (sing T B) (T.id B))
    rw [comp_pair, T.comp_id, pair_comp_prodMap, pair_comp_prodMap,
        T.id_comp, T.comp_id]
  apply classify_uniq' T (graphRel T f) (graphRel_mono T f) g'
    (T.classify_pbLift (rEv T A B) (rEv_mono T A B)
      (T.comp (T.pair (T.id (T.prod X A)) f) (prodMap T (prodMap T g' (T.id A)) (T.id B)))
      (T.comp f (T.classifyMap (diag T B) (diag_mono T B)))
      hlift_eq)
  · have hlift := T.classify_pbLift_fst (rEv T A B) (rEv_mono T A B)
      (T.comp (T.pair (T.id (T.prod X A)) f) (prodMap T (prodMap T g' (T.id A)) (T.id B)))
      (T.comp f (T.classifyMap (diag T B) (diag_mono T B)))
      hlift_eq
    have hlift' : T.comp (T.comp (T.classify_pbLift (rEv T A B) (rEv_mono T A B)
        (T.comp (T.pair (T.id (T.prod X A)) f) (prodMap T (prodMap T g' (T.id A)) (T.id B)))
        (T.comp f (T.classifyMap (diag T B) (diag_mono T B))) hlift_eq)
        (T.comp (T.mem (T.prod A B)) (assocRL T (T.pow (T.prod A B)) A B)))
        (assocLR T (T.pow (T.prod A B)) A B) =
        T.comp (T.comp (T.pair (T.id (T.prod X A)) f) (prodMap T (prodMap T g' (T.id A)) (T.id B)))
        (assocLR T (T.pow (T.prod A B)) A B) :=
      congrArg (fun k => T.comp k (assocLR T (T.pow (T.prod A B)) A B)) hlift
    rw [T.comp_assoc, T.comp_assoc, assocRL_comp_LR, T.comp_id] at hlift'
    rw [hlift', graphRel, T.comp_assoc, T.comp_assoc]
    apply congrArg (T.comp (T.pair (T.id (T.prod X A)) f))
    have hnat := assocLR_natural T g' (T.id A) (T.id B)
    rw [prodMap_id] at hnat
    exact hnat
  · intro Z q1 q2 hq
    have hq' : T.comp (T.comp (T.comp q1 (assocRL T X A B)) (prodMap T f (T.id B)))
        (prodMap T (sing T B) (T.id B)) =
        T.comp (T.comp q2 (T.classifyMap (rEv T A B) (rEv_mono T A B))) (T.mem B) := by
      rw [T.comp_assoc, prodMap_comp, T.id_comp, ← htau, T.comp_assoc q2,
          classify_comm' T (rEv T A B) (rEv_mono T A B), ← T.comp_assoc q2]
      have h1' : prodMap T (T.comp (prodMap T g' (T.id A)) (tau T A B)) (T.id B) =
          T.comp (prodMap T (prodMap T g' (T.id A)) (T.id B)) (prodMap T (tau T A B) (T.id B)) := by
        rw [prodMap_comp, T.id_comp]
      change T.comp (T.comp q1 (assocRL T X A B))
          (prodMap T (T.comp (prodMap T g' (T.id A)) (tau T A B)) (T.id B)) =
          T.comp (T.comp q2 (rEv T A B)) (prodMap T (tau T A B) (T.id B))
      rw [h1', ← T.comp_assoc]
      apply congrArg (fun k => T.comp k (prodMap T (tau T A B) (T.id B)))
      have hnat := assocRL_natural T g' (T.id A) (T.id B)
      rw [prodMap_id] at hnat
      rw [T.comp_assoc, ← hnat, ← T.comp_assoc, hq, T.comp_assoc]
      rfl
    rcases classify_pbLift_eq T (diag T B) (diag_mono T B)
      (T.comp (T.comp q1 (assocRL T X A B)) (prodMap T f (T.id B)))
      (T.comp q2 (T.classifyMap (rEv T A B) (rEv_mono T A B))) hq' with ⟨w, hw, _⟩
    refine ⟨T.comp (T.comp q1 (assocRL T X A B)) T.fst, ?_⟩
    have hw1 := congrArg (fun k => T.comp k T.fst) hw
    have hw2 := congrArg (fun k => T.comp k T.snd) hw
    rw [T.comp_assoc, diag, T.pair_fst, T.comp_id, T.comp_assoc, prodMap_fst,
        ← T.comp_assoc] at hw1
    rw [T.comp_assoc, diag, T.pair_snd, T.comp_id, T.comp_assoc, prodMap_snd,
        T.comp_id] at hw2
    have hpair : T.comp (T.comp (T.comp q1 (assocRL T X A B)) T.fst)
        (T.pair (T.id (T.prod X A)) f) = T.comp q1 (assocRL T X A B) := by
      apply pair_ext
      · rw [T.comp_assoc, T.pair_fst, T.comp_id]
      · rw [T.comp_assoc, T.pair_snd, hw1.symm, hw2]
    rw [graphRel, ← T.comp_assoc, hpair, T.comp_assoc, assocRL_comp_LR, T.comp_id]

private theorem exp_isExponential (T : TauTopos) (A B : T.Obj) :
    IsExponential T.toCat T.prod (prodMap T) A B (expObj T A B) (expEv T A B) := by
  intro X f
  exact ⟨expCurry T f, expCurry_beta T f, expCurry_eta T f⟩

/-! ## 3. Part 2: Automatic Preservation of Exponentials by Logical Functors -/

private theorem exp_unique_iso (T : TauTopos) {A B E1 E2 : T.Obj}
    {ev1 : T.Hom (T.prod E1 A) B} {ev2 : T.Hom (T.prod E2 A) B}
    (h1 : IsExponential T.toCat T.prod (prodMap T) A B E1 ev1)
    (h2 : IsExponential T.toCat T.prod (prodMap T) A B E2 ev2) :
    ∃ e : Iso T.toCat E1 E2, T.comp (prodMap T e.hom (T.id A)) ev2 = ev1 := by
  rcases h2 E1 ev1 with ⟨u, hu, _⟩
  rcases h1 E2 ev2 with ⟨v, hv, _⟩
  have huv : T.comp u v = T.id E1 := by
    rcases h1 E1 ev1 with ⟨_, _, huniq⟩
    have hcomp : T.comp (prodMap T (T.comp u v) (T.id A)) ev1 = ev1 := by
      rw [← T.id_comp (T.id A), ← prodMap_comp, T.comp_assoc, hv, hu]
    have hid : T.comp (prodMap T (T.id E1) (T.id A)) ev1 = ev1 := by
      rw [prodMap_id, T.id_comp]
    exact (huniq (T.comp u v) hcomp).trans (huniq (T.id E1) hid).symm
  have hvu : T.comp v u = T.id E2 := by
    rcases h2 E2 ev2 with ⟨_, _, huniq⟩
    have hcomp : T.comp (prodMap T (T.comp v u) (T.id A)) ev2 = ev2 := by
      rw [← T.id_comp (T.id A), ← prodMap_comp, T.comp_assoc, hu, hv]
    have hid : T.comp (prodMap T (T.id E2) (T.id A)) ev2 = ev2 := by
      rw [prodMap_id, T.id_comp]
    exact (huniq (T.comp v u) hcomp).trans (huniq (T.id E2) hid).symm
  exact ⟨⟨u, v, huv, hvu⟩, hu⟩

private theorem isExponential_of_iso (T : TauTopos) {A B E1 E2 : T.Obj}
    {ev1 : T.Hom (T.prod E1 A) B} {ev2 : T.Hom (T.prod E2 A) B}
    (e : Iso T.toCat E1 E2)
    (hev : T.comp (prodMap T e.hom (T.id A)) ev2 = ev1)
    (h2 : IsExponential T.toCat T.prod (prodMap T) A B E2 ev2) :
    IsExponential T.toCat T.prod (prodMap T) A B E1 ev1 := by
  intro X f
  dsimp only
  rcases h2 X f with ⟨k, hk, hkuniq⟩
  dsimp only at hk hkuniq
  refine ⟨T.comp k e.inv, ?_, ?_⟩
  · have h1 : prodMap T (T.comp k e.inv) (T.id A) =
        T.comp (prodMap T k (T.id A)) (prodMap T e.inv (T.id A)) := by
      rw [prodMap_comp, T.id_comp]
    rw [h1, T.comp_assoc, ← hev, ← T.comp_assoc (prodMap T e.inv (T.id A)),
        prodMap_comp, e.inv_hom, T.id_comp, prodMap_id, T.id_comp, hk]
  · intro k' hk'
    have h' : T.comp (prodMap T (T.comp k' e.hom) (T.id A)) ev2 = f := by
      have h1 : prodMap T (T.comp k' e.hom) (T.id A) =
          T.comp (prodMap T k' (T.id A)) (prodMap T e.hom (T.id A)) := by
        rw [prodMap_comp, T.id_comp]
      rw [h1, T.comp_assoc, hev, hk']
    have heq : T.comp k' e.hom = k := hkuniq (T.comp k' e.hom) h'
    calc k' = T.comp k' (T.id E1) := (T.comp_id k').symm
      _ = T.comp k' (T.comp e.hom e.inv) := by rw [e.hom_inv]
      _ = T.comp (T.comp k' e.hom) e.inv := (T.comp_assoc _ _ _).symm
      _ = T.comp k e.inv := by rw [heq]

private theorem logicalProdIso {E F : TauTopos} (Φ : LogicalFunctor E F) (A B : E.Obj) :
    ∃ pIso : Iso F.toCat (Φ.mapObj (E.prod A B)) (F.prod (Φ.mapObj A) (Φ.mapObj B)),
      pIso.hom = logicalProdComp Φ A B := by
  rcases Φ.pres_prod A B F.fst F.snd with ⟨inv, ⟨h1, h2⟩, _⟩
  have hcomp_inv : F.comp (logicalProdComp Φ A B) inv = F.id (Φ.mapObj (E.prod A B)) := by
    rcases Φ.pres_prod A B (Φ.mapHom (@E.fst A B)) (Φ.mapHom (@E.snd A B)) with ⟨_, _, huniq2⟩
    have hL : F.comp (F.comp (logicalProdComp Φ A B) inv) (Φ.mapHom (@E.fst A B)) =
        Φ.mapHom (@E.fst A B) ∧
        F.comp (F.comp (logicalProdComp Φ A B) inv) (Φ.mapHom (@E.snd A B)) =
        Φ.mapHom (@E.snd A B) := by
      constructor
      · rw [F.comp_assoc, h1, logicalProdComp, F.pair_fst]
      · rw [F.comp_assoc, h2, logicalProdComp, F.pair_snd]
    have hR : F.comp (F.id (Φ.mapObj (E.prod A B))) (Φ.mapHom (@E.fst A B)) =
        Φ.mapHom (@E.fst A B) ∧
        F.comp (F.id (Φ.mapObj (E.prod A B))) (Φ.mapHom (@E.snd A B)) =
        Φ.mapHom (@E.snd A B) := by
      rw [F.id_comp, F.id_comp]; exact ⟨rfl, rfl⟩
    exact (huniq2 _ hL).trans (huniq2 _ hR).symm
  have hinv_comp : F.comp inv (logicalProdComp Φ A B) =
      F.id (F.prod (Φ.mapObj A) (Φ.mapObj B)) := by
    apply pair_ext
    · rw [F.comp_assoc, logicalProdComp, F.pair_fst, h1, F.id_comp]
    · rw [F.comp_assoc, logicalProdComp, F.pair_snd, h2, F.id_comp]
  exact ⟨⟨logicalProdComp Φ A B, inv, hcomp_inv, hinv_comp⟩, rfl⟩

private theorem logicalProdComp_natural {E F : TauTopos} (Φ : LogicalFunctor E F)
    {A B A' B' : E.Obj} (f : E.Hom A A') (g : E.Hom B B') :
    F.comp (Φ.mapHom (prodMap E f g)) (logicalProdComp Φ A' B') =
    F.comp (logicalProdComp Φ A B) (prodMap F (Φ.mapHom f) (Φ.mapHom g)) := by
  apply pair_ext
  · rw [F.comp_assoc, logicalProdComp, F.pair_fst, ← Φ.map_comp, prodMap_fst, Φ.map_comp,
        F.comp_assoc, prodMap_fst, ← F.comp_assoc, logicalProdComp, F.pair_fst]
  · rw [F.comp_assoc, logicalProdComp, F.pair_snd, ← Φ.map_comp, prodMap_snd, Φ.map_comp,
        F.comp_assoc, prodMap_snd, ← F.comp_assoc, logicalProdComp, F.pair_snd]

private theorem logicalTermIso {E F : TauTopos} (Φ : LogicalFunctor E F) :
    ∃ tIso : Iso F.toCat (Φ.mapObj E.term) F.term, tIso.hom = F.termHom (Φ.mapObj E.term) := by
  rcases Φ.pres_term F.term with ⟨tInv, _⟩
  rcases Φ.pres_term (Φ.mapObj E.term) with ⟨_, htUniq⟩
  refine ⟨⟨F.termHom (Φ.mapObj E.term), tInv, ?_, ?_⟩, rfl⟩
  · exact (htUniq _).trans (htUniq (F.id _)).symm
  · exact (F.termHom_uniq _).trans (F.termHom_uniq (F.id F.term)).symm

private theorem logicalPowIso {E F : TauTopos} (Φ : LogicalFunctor E F) (A : E.Obj) :
    ∃ (pwIso : Iso F.toCat (Φ.mapObj (E.pow A)) (F.pow (Φ.mapObj A)))
      (mIso : Iso F.toCat (Φ.mapObj (E.memObj A)) (F.memObj (Φ.mapObj A))),
      F.comp mIso.hom (F.mem (Φ.mapObj A)) =
      F.comp (F.comp (Φ.mapHom (E.mem A)) (logicalProdComp Φ (E.pow A) A))
        (prodMap F pwIso.hom (F.id (Φ.mapObj A))) := by
  let memPhi : F.Hom (Φ.mapObj (E.memObj A)) (F.prod (Φ.mapObj (E.pow A)) (Φ.mapObj A)) :=
    F.comp (Φ.mapHom (E.mem A)) (logicalProdComp Φ (E.pow A) A)
  rcases Φ.pres_pow A with ⟨hmemPhi_mono, hpowPhi⟩
  have hmemPhi_mono' : IsMono F.toCat memPhi := hmemPhi_mono
  let pwHom : F.Hom (Φ.mapObj (E.pow A)) (F.pow (Φ.mapObj A)) :=
    F.classify memPhi hmemPhi_mono'
  let mHom : F.Hom (Φ.mapObj (E.memObj A)) (F.memObj (Φ.mapObj A)) :=
    F.classifyMap memPhi hmemPhi_mono'
  have hmHom_comm : F.comp mHom (F.mem (Φ.mapObj A)) =
      F.comp memPhi (prodMap F pwHom (F.id (Φ.mapObj A))) :=
    classify_comm' F memPhi hmemPhi_mono'
  rcases hpowPhi (F.pow (Φ.mapObj A)) (F.memObj (Φ.mapObj A))
    (F.mem (Φ.mapObj A)) (F.mem_mono (Φ.mapObj A)) with ⟨pwInv, ⟨mInv, hpbInv⟩, _⟩
  have hpbInv1 : F.comp (F.mem (Φ.mapObj A)) (prodMap F pwInv (F.id (Φ.mapObj A))) =
      F.comp mInv memPhi := hpbInv.1
  have h_pw_hi : F.comp pwHom pwInv = F.id (Φ.mapObj (E.pow A)) := by
    rcases hpowPhi (Φ.mapObj (E.pow A)) (Φ.mapObj (E.memObj A)) memPhi hmemPhi_mono'
      with ⟨_, _, huniqPhi⟩
    have hcomp_pb : IsPullback F.toCat memPhi (F.comp mHom mInv)
        (prodMap F (F.comp pwHom pwInv) (F.id (Φ.mapObj A))) memPhi := by
      constructor
      · calc F.comp memPhi (prodMap F (F.comp pwHom pwInv) (F.id (Φ.mapObj A)))
          _ = F.comp (F.comp memPhi (prodMap F pwHom (F.id (Φ.mapObj A))))
                (prodMap F pwInv (F.id (Φ.mapObj A))) := by
                rw [F.comp_assoc memPhi, prodMap_comp, F.id_comp]
          _ = F.comp (F.comp mHom (F.mem (Φ.mapObj A)))
                (prodMap F pwInv (F.id (Φ.mapObj A))) := by rw [← hmHom_comm]
          _ = F.comp mHom (F.comp (F.mem (Φ.mapObj A)) (prodMap F pwInv (F.id (Φ.mapObj A)))) :=
                F.comp_assoc _ _ _
          _ = F.comp mHom (F.comp mInv memPhi) := by rw [hpbInv1]
          _ = F.comp (F.comp mHom mInv) memPhi := (F.comp_assoc _ _ _).symm
      · intro Z q1 q2 hq
        have hq1 : F.comp (F.comp q1 (prodMap F pwHom (F.id (Φ.mapObj A))))
            (prodMap F pwInv (F.id (Φ.mapObj A))) = F.comp q2 memPhi := by
          rw [F.comp_assoc, prodMap_comp, F.id_comp]; exact hq
        rcases hpbInv.2 _ q2 hq1 with ⟨w, ⟨hw1, hw2⟩, _⟩
        rcases classify_pbLift_eq F memPhi hmemPhi_mono' q1 w hw1.symm with ⟨v, hv1, hv2⟩
        refine ⟨v, ⟨hv1, ?_⟩, ?_⟩
        · rw [← F.comp_assoc, hv2, hw2]
        · intro v' ⟨hv'1, _⟩
          exact hmemPhi_mono' v' v (hv'1.trans hv1.symm)
    have hid_pb : IsPullback F.toCat memPhi (F.id (Φ.mapObj (E.memObj A)))
        (prodMap F (F.id (Φ.mapObj (E.pow A))) (F.id (Φ.mapObj A))) memPhi := by
      constructor
      · rw [prodMap_id, F.comp_id, F.id_comp]
      · intro Z q1 q2 hq
        rw [prodMap_id, F.comp_id] at hq
        refine ⟨q2, ⟨hq.symm, F.comp_id q2⟩, ?_⟩
        intro v ⟨_, hv2⟩; rw [F.comp_id] at hv2; exact hv2
    exact (huniqPhi _ ⟨_, hcomp_pb⟩).trans (huniqPhi _ ⟨_, hid_pb⟩).symm
  have h_pw_ih : F.comp pwInv pwHom = F.id (F.pow (Φ.mapObj A)) := by
    have h1 : F.comp pwInv pwHom = F.classify (F.mem (Φ.mapObj A)) (F.mem_mono (Φ.mapObj A)) := by
      apply classify_uniq' F (F.mem (Φ.mapObj A)) (F.mem_mono (Φ.mapObj A))
        (F.comp pwInv pwHom) (F.comp mInv mHom)
      · rw [F.comp_assoc, hmHom_comm, ← F.comp_assoc, ← hpbInv1, F.comp_assoc,
            prodMap_comp, F.id_comp]
      · intro Z q1 q2 hq
        have hq1 : F.comp (F.comp q1 (prodMap F pwInv (F.id (Φ.mapObj A))))
            (prodMap F pwHom (F.id (Φ.mapObj A))) = F.comp q2 (F.mem (Φ.mapObj A)) := by
          rw [F.comp_assoc, prodMap_comp, F.id_comp]; exact hq
        rcases classify_pbLift_eq F memPhi hmemPhi_mono' _ q2 hq1 with ⟨w, hw1, _⟩
        rcases hpbInv.2 q1 w hw1.symm with ⟨v, ⟨hv1, _⟩, _⟩
        exact ⟨v, hv1⟩
    have h2 : F.id (F.pow (Φ.mapObj A)) =
        F.classify (F.mem (Φ.mapObj A)) (F.mem_mono (Φ.mapObj A)) := by
      apply classify_uniq' F (F.mem (Φ.mapObj A)) (F.mem_mono (Φ.mapObj A))
        (F.id (F.pow (Φ.mapObj A))) (F.id (F.memObj (Φ.mapObj A)))
      · rw [prodMap_id, F.id_comp, F.comp_id]
      · intro Z q1 q2 hq
        rw [prodMap_id, F.comp_id] at hq
        exact ⟨q2, hq.symm⟩
    exact h1.trans h2.symm
  have h_m_hi : F.comp mHom mInv = F.id (Φ.mapObj (E.memObj A)) := by
    apply hmemPhi_mono'
    rw [F.comp_assoc, ← hpbInv1, ← F.comp_assoc, hmHom_comm, F.comp_assoc,
        prodMap_comp, F.id_comp, h_pw_hi, prodMap_id, F.comp_id, F.id_comp]
  have h_m_ih : F.comp mInv mHom = F.id (F.memObj (Φ.mapObj A)) := by
    apply F.mem_mono (Φ.mapObj A)
    rw [F.comp_assoc, hmHom_comm, ← F.comp_assoc, ← hpbInv1, F.comp_assoc,
        prodMap_comp, F.id_comp, h_pw_ih, prodMap_id, F.comp_id, F.id_comp]
  exact ⟨⟨pwHom, pwInv, h_pw_hi, h_pw_ih⟩, ⟨mHom, mInv, h_m_hi, h_m_ih⟩, hmHom_comm⟩

private theorem logical_pres_mono {E F : TauTopos} (Φ : LogicalFunctor E F)
    {A B : E.Obj} (m : E.Hom A B) (hm : IsMono E.toCat m) :
    IsMono F.toCat (Φ.mapHom m) := by
  have hpbEq : E.pbFst m m = E.pbSnd m m := hm _ _ (E.pbComm m m)
  have hpbF := Φ.pres_pb m m
  intro Z f g h
  rcases hpbF.2 f g h with ⟨u, ⟨hu1, hu2⟩, _⟩
  rw [← hu1, ← hu2, hpbEq]

private theorem logical_classify_compat {E F : TauTopos} (Φ : LogicalFunctor E F)
    {X A R : E.Obj} (r : E.Hom R (E.prod X A)) (hr : IsMono E.toCat r)
    (pwIso : Iso F.toCat (Φ.mapObj (E.pow A)) (F.pow (Φ.mapObj A)))
    (mIso : Iso F.toCat (Φ.mapObj (E.memObj A)) (F.memObj (Φ.mapObj A)))
    (hmem : F.comp mIso.hom (F.mem (Φ.mapObj A)) =
      F.comp (F.comp (Φ.mapHom (E.mem A)) (logicalProdComp Φ (E.pow A) A))
        (prodMap F pwIso.hom (F.id (Φ.mapObj A))))
    (hrF : IsMono F.toCat (F.comp (Φ.mapHom r) (logicalProdComp Φ X A))) :
    F.comp (Φ.mapHom (E.classify r hr)) pwIso.hom =
    F.classify (F.comp (Φ.mapHom r) (logicalProdComp Φ X A)) hrF := by
  let χ := E.classify r hr
  let pbObj := E.pb (prodMap E χ (E.id A)) (E.mem A)
  let pbToR : E.Hom pbObj R :=
    E.classify_pbLift r hr (E.pbFst _ _) (E.pbSnd _ _)
      (by rw [prodMap_id_right]; exact E.pbComm _ _)
  have hpbToR_r : E.comp pbToR r = E.pbFst (prodMap E χ (E.id A)) (E.mem A) :=
    E.classify_pbLift_fst _ _ _ _ _
  have hpbF := Φ.pres_pb (prodMap E χ (E.id A)) (E.mem A)
  apply classify_uniq' F (F.comp (Φ.mapHom r) (logicalProdComp Φ X A)) hrF
    (F.comp (Φ.mapHom χ) pwIso.hom)
    (F.comp (Φ.mapHom (E.classifyMap r hr)) mIso.hom)
  · rw [F.comp_assoc, hmem, ← F.comp_assoc (Φ.mapHom (E.classifyMap r hr)),
        ← F.comp_assoc (Φ.mapHom (E.classifyMap r hr)), ← Φ.map_comp, classify_comm',
        Φ.map_comp]
    change F.comp (F.comp (F.comp (Φ.mapHom r) (Φ.mapHom (prodMap E χ (E.id A))))
        (logicalProdComp Φ (E.pow A) A)) (prodMap F pwIso.hom (F.id (Φ.mapObj A))) = _
    rw [F.comp_assoc (Φ.mapHom r), logicalProdComp_natural,
        ← F.comp_assoc (Φ.mapHom r), F.comp_assoc, prodMap_comp, Φ.map_id, F.id_comp]
  · intro Z q1 q2 hq
    rcases logicalProdIso Φ X A with ⟨pXAIso, hpXA⟩
    rcases logicalProdIso Φ (E.pow A) A with ⟨pPAIso, hpPA⟩
    have hq_pb : F.comp (F.comp q1 pXAIso.inv) (Φ.mapHom (prodMap E χ (E.id A))) =
        F.comp (F.comp q2 mIso.inv) (Φ.mapHom (E.mem A)) := by
      apply iso_mono pPAIso
      rw [F.comp_assoc (F.comp q1 pXAIso.inv), F.comp_assoc (F.comp q2 mIso.inv),
          hpPA, logicalProdComp_natural]
      have h1 : F.comp (F.comp q1 pXAIso.inv) (F.comp (logicalProdComp Φ X A)
          (prodMap F (Φ.mapHom χ) (Φ.mapHom (E.id A)))) =
          F.comp q1 (prodMap F (Φ.mapHom χ) (F.id (Φ.mapObj A))) := by
        rw [← F.comp_assoc, F.comp_assoc q1 pXAIso.inv, ← hpXA, pXAIso.inv_hom,
            F.comp_id, Φ.map_id]
      rw [h1]
      apply iso_mono (prodIso F pwIso (isoRefl F.toCat (Φ.mapObj A)))
      dsimp only [prodIso, isoRefl]
      rw [F.comp_assoc q1, prodMap_comp, F.id_comp, hq,
          F.comp_assoc (F.comp q2 mIso.inv), ← hmem,
          ← F.comp_assoc (F.comp q2 mIso.inv), F.comp_assoc q2 mIso.inv mIso.hom,
          mIso.inv_hom, F.comp_id]
    rcases hpbF.2 _ _ hq_pb with ⟨w, ⟨hw1, _⟩, _⟩
    refine ⟨F.comp w (Φ.mapHom pbToR), ?_⟩
    rw [F.comp_assoc, ← F.comp_assoc (Φ.mapHom pbToR), ← Φ.map_comp, hpbToR_r,
        ← F.comp_assoc, hw1, F.comp_assoc, ← hpXA, pXAIso.inv_hom, F.comp_id]

/-- Comparing `classify` of two isomorphic relations. -/
private theorem classify_iso_compat (F : TauTopos) {X X' A A' R R' : F.Obj}
    (r : F.Hom R (F.prod X A)) (hr : IsMono F.toCat r)
    (r' : F.Hom R' (F.prod X' A')) (hr' : IsMono F.toCat r')
    (eX : Iso F.toCat X X') (eA : Iso F.toCat A A') (eR : Iso F.toCat R R')
    (hcomm : F.comp eR.hom r' = F.comp r (prodMap F eX.hom eA.hom)) :
    F.comp (F.classify r hr) (powIso F eA).hom = F.comp eX.hom (F.classify r' hr') := by
  have h1 : F.comp (F.comp (F.classify r hr) (powIso F eA).hom) (F.id (F.pow A')) =
      F.comp (F.classify r hr) (powIso F eA).hom := F.comp_id _
  -- Apply `classify_uniq'` to `r_shifted := r ∘ (eX.hom × eA.hom)` vs `eR.hom ∘ r'`
  -- Equivalently, show `eX.inv ∘ classify r ∘ (powIso eA).hom = classify r'`!
  have hkey : F.comp eX.inv (F.comp (F.classify r hr) (powIso F eA).hom) = F.classify r' hr' := by
    apply classify_uniq' F r' hr' _
      (F.comp eR.inv (F.comp (F.classifyMap r hr) (memObjIso F eA).hom))
    · rw [F.comp_assoc, F.comp_assoc]
      have hpm : F.comp (memObjIso F eA).hom (F.mem A') =
          F.comp (F.mem A) (prodMap F (powIso F eA).hom eA.hom) :=
        powMono_comm F eA.hom (iso_mono eA)
      rw [hpm, ← F.comp_assoc (F.classifyMap r hr), classify_comm',
          F.comp_assoc, prodMap_comp, F.id_comp, ← F.comp_assoc eR.inv]
      have hr_inv : F.comp eR.inv r = F.comp r' (prodMap F eX.inv eA.inv) := by
        apply iso_mono (prodIso F eX eA)
        dsimp only [prodIso]
        rw [F.comp_assoc, ← hcomm, ← F.comp_assoc, eR.inv_hom, F.id_comp,
            F.comp_assoc, prodMap_comp, eX.inv_hom, eA.inv_hom, prodMap_id, F.comp_id]
      rw [hr_inv, F.comp_assoc, prodMap_comp, eA.inv_hom]
    · intro Z q1 q2 hq
      have hq1 : F.comp (F.comp q1 (prodMap F eX.inv eA.inv))
          (prodMap F (F.classify r hr) (F.id A)) =
          F.comp (F.comp q2 (memObjIso F eA).inv) (F.mem A) := by
        apply iso_mono (prodIso F (powIso F eA) eA)
        dsimp only [prodIso]
        calc F.comp (F.comp (F.comp q1 (prodMap F eX.inv eA.inv))
                (prodMap F (F.classify r hr) (F.id A))) (prodMap F (powIso F eA).hom eA.hom)
          _ = F.comp q1 (prodMap F (F.comp eX.inv (F.comp (F.classify r hr) (powIso F eA).hom)) (F.id A')) := by
                rw [F.comp_assoc, F.comp_assoc, prodMap_comp, prodMap_comp, F.id_comp, eA.inv_hom]
          _ = F.comp q2 (F.mem A') := hq
          _ = F.comp (F.comp q2 (memObjIso F eA).inv) (F.comp (memObjIso F eA).hom (F.mem A')) := by
                rw [← F.comp_assoc, F.comp_assoc q2, (memObjIso F eA).inv_hom, F.comp_id]
          _ = F.comp (F.comp (F.comp q2 (memObjIso F eA).inv) (F.mem A))
                (prodMap F (powIso F eA).hom eA.hom) := by
                dsimp only [memObjIso, powIso]
                rw [powMono_comm F eA.hom (iso_mono eA), ← F.comp_assoc]
      rcases classify_pbLift_eq F r hr (F.comp q1 (prodMap F eX.inv eA.inv))
        (F.comp q2 (memObjIso F eA).inv) hq1 with ⟨v, hv, _⟩
      refine ⟨F.comp v eR.hom, ?_⟩
      rw [F.comp_assoc, hcomm, ← F.comp_assoc, hv, F.comp_assoc,
          prodMap_comp, eX.inv_hom, eA.inv_hom, prodMap_id, F.comp_id]
  calc F.comp (F.classify r hr) (powIso F eA).hom
    _ = F.comp (F.comp eX.hom eX.inv) (F.comp (F.classify r hr) (powIso F eA).hom) := by
          rw [eX.hom_inv, F.id_comp]
    _ = F.comp eX.hom (F.comp eX.inv (F.comp (F.classify r hr) (powIso F eA).hom)) :=
          F.comp_assoc _ _ _
    _ = F.comp eX.hom (F.classify r' hr') := by rw [hkey]

/-- Isomorphism between two pullbacks of isomorphic cospans. -/
private theorem pullback_iso_compat (F : TauTopos)
    {P A B D P' A' B' D' : F.Obj}
    {p1 : F.Hom P A} {p2 : F.Hom P B} {f : F.Hom A D} {g : F.Hom B D}
    {p1' : F.Hom P' A'} {p2' : F.Hom P' B'} {f' : F.Hom A' D'} {g' : F.Hom B' D'}
    (hpb : IsPullback F.toCat p1 p2 f g) (hpb' : IsPullback F.toCat p1' p2' f' g')
    (eA : Iso F.toCat A A') (eB : Iso F.toCat B B') (eD : Iso F.toCat D D')
    (hf : F.comp f eD.hom = F.comp eA.hom f')
    (hg : F.comp g eD.hom = F.comp eB.hom g') :
    ∃ eP : Iso F.toCat P P',
      F.comp eP.hom p1' = F.comp p1 eA.hom ∧
      F.comp eP.hom p2' = F.comp p2 eB.hom := by
  have hcomm1 : F.comp (F.comp p1 eA.hom) f' = F.comp (F.comp p2 eB.hom) g' := by
    rw [F.comp_assoc, ← hf, ← F.comp_assoc, hpb.1, F.comp_assoc, hg, ← F.comp_assoc]
  rcases hpb'.2 (F.comp p1 eA.hom) (F.comp p2 eB.hom) hcomm1 with ⟨u, ⟨hu1, hu2⟩, _⟩
  have hcomm2 : F.comp (F.comp p1' eA.inv) f = F.comp (F.comp p2' eB.inv) g := by
    apply iso_mono eD
    rw [F.comp_assoc, F.comp_assoc, F.comp_assoc, F.comp_assoc, hf, hg,
        ← F.comp_assoc eA.inv, eA.inv_hom, F.id_comp,
        ← F.comp_assoc eB.inv, eB.inv_hom, F.id_comp, hpb'.1]
  rcases hpb.2 (F.comp p1' eA.inv) (F.comp p2' eB.inv) hcomm2 with ⟨v, ⟨hv1, hv2⟩, _⟩
  have huv : F.comp u v = F.id P := by
    rcases hpb.2 p1 p2 hpb.1 with ⟨_, _, huniq⟩
    have hL : F.comp (F.comp u v) p1 = p1 ∧ F.comp (F.comp u v) p2 = p2 := by
      constructor
      · rw [F.comp_assoc, hv1, ← F.comp_assoc, hu1, F.comp_assoc, eA.hom_inv, F.comp_id]
      · rw [F.comp_assoc, hv2, ← F.comp_assoc, hu2, F.comp_assoc, eB.hom_inv, F.comp_id]
    have hR : F.comp (F.id P) p1 = p1 ∧ F.comp (F.id P) p2 = p2 := by
      rw [F.id_comp, F.id_comp]; exact ⟨rfl, rfl⟩
    exact (huniq _ hL).trans (huniq _ hR).symm
  have hvu : F.comp v u = F.id P' := by
    rcases hpb'.2 p1' p2' hpb'.1 with ⟨_, _, huniq⟩
    have hL : F.comp (F.comp v u) p1' = p1' ∧ F.comp (F.comp v u) p2' = p2' := by
      constructor
      · rw [F.comp_assoc, hu1, ← F.comp_assoc, hv1, F.comp_assoc, eA.inv_hom, F.comp_id]
      · rw [F.comp_assoc, hu2, ← F.comp_assoc, hv2, F.comp_assoc, eB.inv_hom, F.comp_id]
    have hR : F.comp (F.id P') p1' = p1' ∧ F.comp (F.id P') p2' = p2' := by
      rw [F.id_comp, F.id_comp]; exact ⟨rfl, rfl⟩
    exact (huniq _ hL).trans (huniq _ hR).symm
  exact ⟨⟨u, v, huv, hvu⟩, hu1, hu2⟩

private theorem tau_pb_isPullback (T : TauTopos) {A B D : T.Obj}
    (f : T.Hom A D) (g : T.Hom B D) :
    IsPullback T.toCat (T.pbFst f g) (T.pbSnd f g) f g := by
  refine ⟨T.pbComm f g, ?_⟩
  intro Z q1 q2 hq
  refine ⟨T.pbLift q1 q2 hq, ⟨T.pbLift_fst _ _ _, T.pbLift_snd _ _ _⟩, ?_⟩
  intro v ⟨hv1, hv2⟩
  exact T.pbLift_uniq v (T.pbLift q1 q2 hq) (hv1.trans (T.pbLift_fst _ _ _).symm)
    (hv2.trans (T.pbLift_snd _ _ _).symm)

/-- Part 2: Every logical functor `Φ : E → F` preserves exponentials. -/
private theorem part2_logical_pres_exp (E F : TauTopos) (Φ : LogicalFunctor E F)
    (A B Eab : E.Obj) (ev : E.Hom (E.prod Eab A) B)
    (hExp : IsExponential E.toCat E.prod (prodMap E) A B Eab ev) :
    ∃ (pIso : Iso F.toCat (Φ.mapObj (E.prod Eab A)) (F.prod (Φ.mapObj Eab) (Φ.mapObj A))),
      pIso.hom = logicalProdComp Φ Eab A ∧
      IsExponential F.toCat F.prod (prodMap F)
        (Φ.mapObj A) (Φ.mapObj B) (Φ.mapObj Eab) (F.comp pIso.inv (Φ.mapHom ev)) := by
  rcases logicalProdIso Φ Eab A with ⟨pIso, hpIso⟩
  refine ⟨pIso, hpIso, ?_⟩
  -- Step 1: Reduce to the canonical exponential `expObj E A B` in `E`.
  rcases exp_unique_iso E hExp (exp_isExponential E A B) with ⟨eCan, heCan⟩
  rcases logicalProdIso Φ (expObj E A B) A with ⟨pCan, hpCan⟩
  let heCanF : Iso F.toCat (Φ.mapObj Eab) (Φ.mapObj (expObj E A B)) :=
    { hom := Φ.mapHom eCan.hom
      inv := Φ.mapHom eCan.inv
      hom_inv := by rw [← Φ.map_comp, eCan.hom_inv, Φ.map_id]
      inv_hom := by rw [← Φ.map_comp, eCan.inv_hom, Φ.map_id] }
  have hevCanF :
      F.comp (prodMap F heCanF.hom (F.id (Φ.mapObj A))) (F.comp pCan.inv (Φ.mapHom (expEv E A B))) =
      F.comp pIso.inv (Φ.mapHom ev) := by
    have hnat : F.comp (Φ.mapHom (prodMap E eCan.hom (E.id A))) pCan.hom =
        F.comp pIso.hom (prodMap F heCanF.hom (F.id (Φ.mapObj A))) := by
      rw [hpCan, hpIso, logicalProdComp_natural, Φ.map_id]
    have hnat' : F.comp (prodMap F heCanF.hom (F.id (Φ.mapObj A))) pCan.inv =
        F.comp pIso.inv (Φ.mapHom (prodMap E eCan.hom (E.id A))) := by
      calc F.comp (prodMap F heCanF.hom (F.id (Φ.mapObj A))) pCan.inv
        _ = F.comp (F.comp pIso.inv pIso.hom)
              (F.comp (prodMap F heCanF.hom (F.id (Φ.mapObj A))) pCan.inv) := by
              rw [pIso.inv_hom, F.id_comp]
        _ = F.comp pIso.inv
              (F.comp (F.comp pIso.hom (prodMap F heCanF.hom (F.id (Φ.mapObj A)))) pCan.inv) := by
              rw [F.comp_assoc, F.comp_assoc]
        _ = F.comp pIso.inv
              (F.comp (F.comp (Φ.mapHom (prodMap E eCan.hom (E.id A))) pCan.hom) pCan.inv) := by
              rw [hnat]
        _ = F.comp pIso.inv (Φ.mapHom (prodMap E eCan.hom (E.id A))) := by
              rw [F.comp_assoc, pCan.hom_inv, F.comp_id]
    rw [← F.comp_assoc, hnat', F.comp_assoc, ← Φ.map_comp, heCan]
  apply isExponential_of_iso F heCanF hevCanF
  -- Step 2: Trace Mikkelsen's 6-step construction from `E` to `F`.
  rcases logicalTermIso Φ with ⟨tIso, htIso⟩
  rcases logicalProdIso Φ A B with ⟨pAB, hpAB⟩
  rcases logicalProdIso Φ (E.pow (E.prod A B)) A with ⟨pPABA, hpPABA⟩
  rcases logicalProdIso Φ (E.pow (E.prod A B)) (E.prod A B) with ⟨pPAB_AB, hpPAB_AB⟩
  rcases logicalPowIso Φ B with ⟨pwB, mB, hmemB⟩
  rcases logicalPowIso Φ A with ⟨pwA, mA, hmemA⟩
  rcases logicalPowIso Φ (E.prod A B) with ⟨pwAB_raw, mAB_raw, hmemAB_raw⟩
  let pwAB : Iso F.toCat (Φ.mapObj (E.pow (E.prod A B))) (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) :=
    isoTrans pwAB_raw (powIso F pAB)
  let mAB : Iso F.toCat (Φ.mapObj (E.memObj (E.prod A B))) (F.memObj (F.prod (Φ.mapObj A) (Φ.mapObj B))) :=
    isoTrans mAB_raw (memObjIso F pAB)
  -- (a) `sing` compatibility: `Φ(sing E B) ∘ pwB.hom = sing F (Φ B)`
  have hsing_compat : F.comp (Φ.mapHom (sing E B)) pwB.hom = sing F (Φ.mapObj B) := by
    have hdiag_eq : F.comp (Φ.mapHom (diag E B)) (logicalProdComp Φ B B) = diag F (Φ.mapObj B) := by
      apply pair_ext
      · rw [F.comp_assoc, logicalProdComp, F.pair_fst, ← Φ.map_comp, diag, E.pair_fst,
            Φ.map_id, diag, F.pair_fst]
      · rw [F.comp_assoc, logicalProdComp, F.pair_snd, ← Φ.map_comp, diag, E.pair_snd,
            Φ.map_id, diag, F.pair_snd]
    have hrF : IsMono F.toCat (F.comp (Φ.mapHom (diag E B)) (logicalProdComp Φ B B)) := by
      rw [hdiag_eq]; exact diag_mono F (Φ.mapObj B)
    rw [sing, logical_classify_compat Φ (diag E B) (diag_mono E B) pwB mB hmemB hrF]
    unfold sing
    apply classify_uniq' F (diag F (Φ.mapObj B)) (diag_mono F (Φ.mapObj B))
      (F.classify (F.comp (Φ.mapHom (diag E B)) (logicalProdComp Φ B B)) hrF)
      (F.classifyMap (F.comp (Φ.mapHom (diag E B)) (logicalProdComp Φ B B)) hrF)
    · exact (classify_comm' F _ hrF).trans
        (congrArg (fun k => F.comp k (prodMap F (F.classify _ hrF) (F.id (Φ.mapObj B)))) hdiag_eq)
    · intro Z q1 q2 hq
      rcases classify_pbLift_eq F (F.comp (Φ.mapHom (diag E B)) (logicalProdComp Φ B B)) hrF
        q1 q2 hq with ⟨v, hv, _⟩
      rw [hdiag_eq] at hv; exact ⟨v, hv⟩
  -- (b) `tau` compatibility: `Φ(tau E A B) ∘ pwB.hom = pPABA.hom ∘ (pwAB.hom × id) ∘ tau F (Φ A) (Φ B)`
  have htau_compat :
      F.comp (Φ.mapHom (tau E A B)) pwB.hom =
      F.comp (F.comp pPABA.hom (prodMap F pwAB.hom (F.id (Φ.mapObj A))))
        (tau F (Φ.mapObj A) (Φ.mapObj B)) := by
    rcases logicalProdIso Φ (E.prod (E.pow (E.prod A B)) A) B with ⟨pTriple, hpTriple⟩
    have hrEvF_mono : IsMono F.toCat
        (F.comp (Φ.mapHom (rEv E A B)) (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B)) :=
      mono_comp (logical_pres_mono Φ (rEv E A B) (rEv_mono E A B)) (by rw [← hpTriple]; exact iso_mono pTriple)
    rw [tau, logical_classify_compat Φ (rEv E A B) (rEv_mono E A B) pwB mB hmemB hrEvF_mono]
    -- Compare the two relations `rEv E A B` image and `rEv F (Φ A) (Φ B)`
    let eX : Iso F.toCat (Φ.mapObj (E.prod (E.pow (E.prod A B)) A))
        (F.prod (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) (Φ.mapObj A)) :=
      isoTrans pPABA (prodIso F pwAB (isoRefl F.toCat (Φ.mapObj A)))
    have hcomm_rEv :
        F.comp mAB.hom (rEv F (Φ.mapObj A) (Φ.mapObj B)) =
        F.comp (F.comp (Φ.mapHom (rEv E A B)) (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B))
          (prodMap F eX.hom (F.id (Φ.mapObj B))) := by
      -- Both sides map `Φ(memObj (A × B))` to `((P(Φ A × Φ B) × Φ A) × Φ B)`
      have hmAB_mem : F.comp mAB.hom (F.mem (F.prod (Φ.mapObj A) (Φ.mapObj B))) =
          F.comp (F.comp (Φ.mapHom (E.mem (E.prod A B))) (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)))
            (prodMap F pwAB.hom pAB.hom) := by
        dsimp only [mAB, pwAB, isoTrans, memObjIso, powIso]
        rw [F.comp_assoc, powMono_comm F pAB.hom (iso_mono pAB), ← F.comp_assoc, hmemAB_raw,
            F.comp_assoc, prodMap_comp, F.id_comp]
      have hsplit : prodMap F pwAB.hom pAB.hom =
          F.comp (prodMap F (F.id (Φ.mapObj (E.pow (E.prod A B)))) pAB.hom)
            (prodMap F pwAB.hom (prodMap F (F.id (Φ.mapObj A)) (F.id (Φ.mapObj B)))) := by
        rw [prodMap_id, prodMap_comp, F.id_comp, F.comp_id]
      rw [rEv, ← F.comp_assoc, hmAB_mem, F.comp_assoc, hsplit,
          F.comp_assoc (prodMap F (F.id (Φ.mapObj (E.pow (E.prod A B)))) pAB.hom),
          assocRL_natural]
      dsimp only [eX, isoTrans, prodIso, isoRefl]
      rw [rEv, Φ.map_comp,
          F.comp_assoc (Φ.mapHom (E.mem (E.prod A B))),
          F.comp_assoc (Φ.mapHom (E.mem (E.prod A B))),
          F.comp_assoc (Φ.mapHom (E.mem (E.prod A B)))]
      apply congrArg (F.comp (Φ.mapHom (E.mem (E.prod A B))))
      have hpm : prodMap F (F.comp pPABA.hom (prodMap F pwAB.hom (F.id (Φ.mapObj A))))
          (F.id (Φ.mapObj B)) =
          F.comp (prodMap F pPABA.hom (F.id (Φ.mapObj B)))
            (prodMap F (prodMap F pwAB.hom (F.id (Φ.mapObj A))) (F.id (Φ.mapObj B))) := by
        rw [prodMap_comp, F.id_comp]
      rw [hpm]
      rw [← F.comp_assoc (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)),
          ← F.comp_assoc (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)) _),
          ← F.comp_assoc (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B)) _)]
      apply congrArg (fun k => F.comp k (prodMap F (prodMap F pwAB.hom (F.id (Φ.mapObj A))) (F.id (Φ.mapObj B))))
      -- Prove `Φ(assocRL) ∘ logicalProdComp ∘ (pPABA × id) = logicalProdComp ∘ (id × pAB) ∘ assocRL`
      symm
      apply pair_ext
      · apply pair_ext
        · calc F.comp (F.comp (F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                  (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B))
                  (prodMap F pPABA.hom (F.id (Φ.mapObj B)))) F.fst) F.fst
            _ = F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                  (F.comp (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B) F.fst))
                  (F.comp pPABA.hom F.fst) := by
                  rw [F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _), prodMap_fst,
                      ← F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _),
                      F.comp_assoc (Φ.mapHom (assocRL E _ A B)),
                      F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _)]
            _ = Φ.mapHom (@E.fst (E.pow (E.prod A B)) (E.prod A B)) := by
                  rw [logicalProdComp, F.pair_fst, hpPABA, logicalProdComp, F.pair_fst,
                      ← Φ.map_comp, ← Φ.map_comp, assocRL_fst, E.pair_fst]
            _ = F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)) F.fst)
                  (F.id (Φ.mapObj (E.pow (E.prod A B)))) := by
                  rw [logicalProdComp, F.pair_fst, F.comp_id]
            _ = F.comp (F.comp (F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B))
                  (prodMap F (F.id (Φ.mapObj (E.pow (E.prod A B)))) pAB.hom))
                  (assocRL F (Φ.mapObj (E.pow (E.prod A B))) (Φ.mapObj A) (Φ.mapObj B))) F.fst) F.fst := by
                  symm
                  rw [F.comp_assoc (F.comp (logicalProdComp Φ _ _) _), assocRL_fst,
                      F.comp_assoc, F.pair_fst,
                      F.comp_assoc (logicalProdComp Φ _ _), prodMap_fst, ← F.comp_assoc]
        · calc F.comp (F.comp (F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                  (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B))
                  (prodMap F pPABA.hom (F.id (Φ.mapObj B)))) F.fst) F.snd
            _ = F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                  (F.comp (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B) F.fst))
                  (F.comp pPABA.hom F.snd) := by
                  rw [F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _), prodMap_fst,
                      ← F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _),
                      F.comp_assoc (Φ.mapHom (assocRL E _ A B)),
                      F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _)]
            _ = Φ.mapHom (E.comp (@E.snd (E.pow (E.prod A B)) (E.prod A B)) (@E.fst A B)) := by
                  rw [logicalProdComp, F.pair_fst, hpPABA, logicalProdComp, F.pair_snd,
                      ← Φ.map_comp, ← Φ.map_comp, assocRL_fst, E.pair_snd]
            _ = F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)) F.snd)
                  (F.comp pAB.hom F.fst) := by
                  rw [logicalProdComp, F.pair_snd, hpAB, logicalProdComp, F.pair_fst, ← Φ.map_comp]
            _ = F.comp (F.comp (F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B))
                  (prodMap F (F.id (Φ.mapObj (E.pow (E.prod A B)))) pAB.hom))
                  (assocRL F (Φ.mapObj (E.pow (E.prod A B))) (Φ.mapObj A) (Φ.mapObj B))) F.fst) F.snd := by
                  symm
                  rw [F.comp_assoc (F.comp (logicalProdComp Φ _ _) _), assocRL_fst,
                      F.comp_assoc, F.pair_snd, ← F.comp_assoc,
                      F.comp_assoc (logicalProdComp Φ _ _), prodMap_snd,
                      ← F.comp_assoc (logicalProdComp Φ _ _), F.comp_assoc]
      · calc F.comp (F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B))
                (prodMap F pPABA.hom (F.id (Φ.mapObj B)))) F.snd
          _ = F.comp (F.comp (Φ.mapHom (assocRL E (E.pow (E.prod A B)) A B))
                (F.comp (logicalProdComp Φ (E.prod (E.pow (E.prod A B)) A) B) F.snd))
                (F.id (Φ.mapObj B)) := by
                rw [F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _), prodMap_snd,
                    ← F.comp_assoc (F.comp (Φ.mapHom (assocRL E _ A B)) _),
                    F.comp_assoc (Φ.mapHom (assocRL E _ A B))]
          _ = Φ.mapHom (E.comp (@E.snd (E.pow (E.prod A B)) (E.prod A B)) (@E.snd A B)) := by
                rw [F.comp_id, logicalProdComp, F.pair_snd, ← Φ.map_comp, assocRL_snd]
          _ = F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B)) F.snd)
                (F.comp pAB.hom F.snd) := by
                rw [logicalProdComp, F.pair_snd, hpAB, logicalProdComp, F.pair_snd, ← Φ.map_comp]
          _ = F.comp (F.comp (F.comp (logicalProdComp Φ (E.pow (E.prod A B)) (E.prod A B))
                (prodMap F (F.id (Φ.mapObj (E.pow (E.prod A B)))) pAB.hom))
                (assocRL F (Φ.mapObj (E.pow (E.prod A B))) (Φ.mapObj A) (Φ.mapObj B))) F.snd := by
                symm
                rw [F.comp_assoc (F.comp (logicalProdComp Φ _ _) _), assocRL_snd, ← F.comp_assoc,
                    F.comp_assoc (logicalProdComp Φ _ _), prodMap_snd,
                    ← F.comp_assoc (logicalProdComp Φ _ _), F.comp_assoc]
    have hci := classify_iso_compat F _ hrEvF_mono (rEv F (Φ.mapObj A) (Φ.mapObj B))
      (rEv_mono F (Φ.mapObj A) (Φ.mapObj B)) eX (isoRefl F.toCat (Φ.mapObj B)) mAB hcomm_rEv
    rw [powIso_refl, F.comp_id] at hci
    exact hci
  -- (c) `U` pullback compatibility: `Φ(uObj E A B) ≅ uObj F (Φ A) (Φ B)`
  let ePABA : Iso F.toCat (Φ.mapObj (E.prod (E.pow (E.prod A B)) A))
      (F.prod (F.pow (F.prod (Φ.mapObj A) (Φ.mapObj B))) (Φ.mapObj A)) :=
    isoTrans pPABA (prodIso F pwAB (isoRefl F.toCat (Φ.mapObj A)))
  rcases pullback_iso_compat F
    (Φ.pres_pb (tau E A B) (sing E B))
    (tau_pb_isPullback F (tau F (Φ.mapObj A) (Φ.mapObj B)) (sing F (Φ.mapObj B)))
    ePABA (isoRefl F.toCat (Φ.mapObj B)) pwB
    htau_compat (by dsimp only [isoRefl]; rw [F.id_comp]; exact hsing_compat)
    with ⟨eU, heU1, heU2⟩
  -- (d) `chiU` compatibility: `Φ(chiU E A B) ∘ pwA.hom = pwAB.hom ∘ chiU F (Φ A) (Φ B)`
  have hchiU_compat :
      F.comp (Φ.mapHom (chiU E A B)) pwA.hom =
      F.comp pwAB.hom (chiU F (Φ.mapObj A) (Φ.mapObj B)) := by
    have huF_mono : IsMono F.toCat
        (F.comp (Φ.mapHom (uFst E A B)) (logicalProdComp Φ (E.pow (E.prod A B)) A)) :=
      mono_comp (logical_pres_mono Φ (uFst E A B) (uFst_mono E A B))
        (by rw [← hpPABA]; exact iso_mono pPABA)
    rw [chiU, logical_classify_compat Φ (uFst E A B) (uFst_mono E A B) pwA mA hmemA huF_mono]
    have hcomm_u : F.comp eU.hom (uFst F (Φ.mapObj A) (Φ.mapObj B)) =
        F.comp (F.comp (Φ.mapHom (uFst E A B)) (logicalProdComp Φ (E.pow (E.prod A B)) A))
          (prodMap F pwAB.hom (F.id (Φ.mapObj A))) := by
      change F.comp eU.hom (F.pbFst _ _) = _
      rw [heU1]; dsimp only [ePABA, isoTrans, prodIso, isoRefl]; rw [hpPABA, F.comp_assoc]; rfl
    have hci := classify_iso_compat F _ huF_mono (uFst F (Φ.mapObj A) (Φ.mapObj B))
      (uFst_mono F (Φ.mapObj A) (Φ.mapObj B)) pwAB (isoRefl F.toCat (Φ.mapObj A)) eU hcomm_u
    rw [powIso_refl, F.comp_id] at hci
    exact hci
  -- (e) `topA` compatibility: `Φ(topA E A) ∘ pwA.hom = tIso.hom ∘ topA F (Φ A)`
  have htopA_compat :
      F.comp (Φ.mapHom (topA E A)) pwA.hom = F.comp tIso.hom (topA F (Φ.mapObj A)) := by
    rcases logicalProdIso Φ E.term A with ⟨pTA, hpTA⟩
    have hidF_mono : IsMono F.toCat
        (F.comp (Φ.mapHom (E.id (E.prod E.term A))) (logicalProdComp Φ E.term A)) := by
      rw [Φ.map_id, F.id_comp, ← hpTA]; exact iso_mono pTA
    rw [topA, logical_classify_compat Φ (E.id (E.prod E.term A)) (id_mono E.toCat _) pwA mA hmemA hidF_mono]
    let eTA : Iso F.toCat (Φ.mapObj (E.prod E.term A)) (F.prod F.term (Φ.mapObj A)) :=
      isoTrans pTA (prodIso F tIso (isoRefl F.toCat (Φ.mapObj A)))
    have hcomm_top : F.comp eTA.hom (F.id (F.prod F.term (Φ.mapObj A))) =
        F.comp (F.comp (Φ.mapHom (E.id (E.prod E.term A))) (logicalProdComp Φ E.term A))
          (prodMap F tIso.hom (F.id (Φ.mapObj A))) := by
      rw [F.comp_id, Φ.map_id, F.id_comp, ← hpTA]; rfl
    have hci := classify_iso_compat F _ hidF_mono (F.id (F.prod F.term (Φ.mapObj A)))
      (id_mono F.toCat _) tIso (isoRefl F.toCat (Φ.mapObj A)) eTA hcomm_top
    rw [powIso_refl, F.comp_id] at hci
    exact hci
  -- (f) `expObj` pullback compatibility: `Φ(expObj E A B) ≅ expObj F (Φ A) (Φ B)`
  rcases pullback_iso_compat F
    (Φ.pres_pb (chiU E A B) (topA E A))
    (tau_pb_isPullback F (chiU F (Φ.mapObj A) (Φ.mapObj B)) (topA F (Φ.mapObj A)))
    pwAB tIso pwA hchiU_compat htopA_compat
    with ⟨eExp, heExp1, _⟩
  -- (g) Show `eExp` commutes with evaluation maps using `sing_mono F (Φ B)`!
  let eExp' : Iso F.toCat (Φ.mapObj (expObj E A B)) (expObj F (Φ.mapObj A) (Φ.mapObj B)) := eExp
  have hev_compat :
      F.comp (prodMap F eExp'.hom (F.id (Φ.mapObj A))) (expEv F (Φ.mapObj A) (Φ.mapObj B)) =
      F.comp pCan.inv (Φ.mapHom (expEv E A B)) := by
    apply sing_mono F (Φ.mapObj B)
    have heExp1' : F.comp eExp'.hom (expIncl F (Φ.mapObj A) (Φ.mapObj B)) =
        F.comp (Φ.mapHom (expIncl E A B)) pwAB.hom := heExp1
    calc F.comp (F.comp (prodMap F eExp'.hom (F.id (Φ.mapObj A))) (expEv F (Φ.mapObj A) (Φ.mapObj B)))
            (sing F (Φ.mapObj B))
      _ = F.comp (prodMap F (F.comp eExp'.hom (expIncl F (Φ.mapObj A) (Φ.mapObj B))) (F.id (Φ.mapObj A)))
            (tau F (Φ.mapObj A) (Φ.mapObj B)) := by
            rw [F.comp_assoc, expEv_sing, ← F.comp_assoc, prodMap_comp, F.id_comp]
      _ = F.comp (prodMap F (Φ.mapHom (expIncl E A B)) (F.id (Φ.mapObj A)))
            (F.comp (prodMap F pwAB.hom (F.id (Φ.mapObj A))) (tau F (Φ.mapObj A) (Φ.mapObj B))) := by
            rw [heExp1', ← F.comp_assoc (prodMap F (Φ.mapHom (expIncl E A B)) (F.id (Φ.mapObj A))),
                prodMap_comp, F.id_comp]
      _ = F.comp (F.comp pCan.inv (F.comp pCan.hom (prodMap F (Φ.mapHom (expIncl E A B)) (Φ.mapHom (E.id A)))))
            (F.comp (prodMap F pwAB.hom (F.id (Φ.mapObj A))) (tau F (Φ.mapObj A) (Φ.mapObj B))) := by
            rw [Φ.map_id, ← F.comp_assoc pCan.inv, pCan.inv_hom, F.id_comp]
      _ = F.comp (F.comp pCan.inv (F.comp (Φ.mapHom (prodMap E (expIncl E A B) (E.id A))) pPABA.hom))
            (F.comp (prodMap F pwAB.hom (F.id (Φ.mapObj A))) (tau F (Φ.mapObj A) (Φ.mapObj B))) := by
            rw [hpCan, hpPABA, logicalProdComp_natural]
      _ = F.comp pCan.inv (F.comp (Φ.mapHom (prodMap E (expIncl E A B) (E.id A)))
            (F.comp (F.comp pPABA.hom (prodMap F pwAB.hom (F.id (Φ.mapObj A))))
              (tau F (Φ.mapObj A) (Φ.mapObj B)))) := by
            rw [F.comp_assoc pCan.inv, F.comp_assoc, F.comp_assoc]
      _ = F.comp pCan.inv (F.comp (Φ.mapHom (prodMap E (expIncl E A B) (E.id A)))
            (F.comp (Φ.mapHom (tau E A B)) pwB.hom)) := by
            rw [← htau_compat]
      _ = F.comp pCan.inv (F.comp (Φ.mapHom (expEv E A B)) (F.comp (Φ.mapHom (sing E B)) pwB.hom)) := by
            rw [← F.comp_assoc (Φ.mapHom (prodMap E (expIncl E A B) (E.id A))),
                ← Φ.map_comp, ← expEv_sing, Φ.map_comp, F.comp_assoc]
      _ = F.comp (F.comp pCan.inv (Φ.mapHom (expEv E A B))) (sing F (Φ.mapObj B)) := by
            rw [hsing_compat, F.comp_assoc]
  exact isExponential_of_iso F eExp' hev_compat (exp_isExponential F (Φ.mapObj A) (Φ.mapObj B))

/-! ## 4. Part 3: Morita Equivalence of τ-Models and τ^λ-Models -/

private def extendLamInterp (F : TauTopos) {S : Type} (I : S → F.Obj) : TauLamType S → F.Obj
  | .base s => I s
  | .unit => F.term
  | .prod A B => F.prod (extendLamInterp F I A) (extendLamInterp F I B)
  | .power A => F.pow (extendLamInterp F I A)
  | .func A B => expObj F (extendLamInterp F I A) (extendLamInterp F I B)

private def extendLam {Sig : TauSignature} {F : TauTopos} (M : TauModel Sig F) :
    TauLamModel Sig F where
  toTauModel := M
  interpLam := extendLamInterp F M.interpSort
  lam_base := fun _ => rfl
  lam_unit := rfl
  lam_prod := fun _ _ => rfl
  lam_power := fun _ => rfl
  lam_eval := fun A B => expEv F (extendLamInterp F M.interpSort A) (extendLamInterp F M.interpSort B)
  lam_isExp := fun _ _ => exp_isExponential F _ _

/-- Unique exponential isomorphism induced by `eA : A1 ≅ A2` and `eB : B1 ≅ B2`. -/
private noncomputable def expIsoFrom (F : TauTopos) {A1 A2 B1 B2 E1 E2 : F.Obj}
    {ev1 : F.Hom (F.prod E1 A1) B1} {ev2 : F.Hom (F.prod E2 A2) B2}
    (h1 : IsExponential F.toCat F.prod (prodMap F) A1 B1 E1 ev1)
    (h2 : IsExponential F.toCat F.prod (prodMap F) A2 B2 E2 ev2)
    (eA : Iso F.toCat A1 A2) (eB : Iso F.toCat B1 B2) :
    Iso F.toCat E1 E2 :=
  let f1 : F.Hom (F.prod E1 A2) B2 :=
    F.comp (prodMap F (F.id E1) eA.inv) (F.comp ev1 eB.hom)
  let f2 : F.Hom (F.prod E2 A1) B1 :=
    F.comp (prodMap F (F.id E2) eA.hom) (F.comp ev2 eB.inv)
  let u := Classical.choose (h2 E1 f1)
  let v := Classical.choose (h1 E2 f2)
  have hu : F.comp (prodMap F u (F.id A2)) ev2 = f1 := (Classical.choose_spec (h2 E1 f1)).1
  have hv : F.comp (prodMap F v (F.id A1)) ev1 = f2 := (Classical.choose_spec (h1 E2 f2)).1
  { hom := u
    inv := v
    hom_inv := by
      have huniq := (Classical.choose_spec (h1 E1 ev1)).2
      have hL : F.comp (prodMap F (F.comp u v) (F.id A1)) ev1 = ev1 := by
        calc F.comp (prodMap F (F.comp u v) (F.id A1)) ev1
          _ = F.comp (prodMap F u (F.id A1)) (F.comp (prodMap F v (F.id A1)) ev1) := by
                rw [← F.comp_assoc, prodMap_comp, F.id_comp]
          _ = F.comp (prodMap F u (F.id A1)) f2 := by rw [hv]
          _ = F.comp (F.comp (prodMap F u (F.id A1)) (prodMap F (F.id E2) eA.hom))
                (F.comp ev2 eB.inv) := (F.comp_assoc _ _ _).symm
          _ = F.comp (F.comp (prodMap F (F.id E1) eA.hom) (prodMap F u (F.id A2)))
                (F.comp ev2 eB.inv) := by
                rw [prodMap_comp, prodMap_comp, F.comp_id, F.id_comp, F.id_comp, F.comp_id]
          _ = F.comp (prodMap F (F.id E1) eA.hom)
                (F.comp (F.comp (prodMap F u (F.id A2)) ev2) eB.inv) := by
                rw [F.comp_assoc, F.comp_assoc]
          _ = F.comp (prodMap F (F.id E1) eA.hom) (F.comp f1 eB.inv) := by rw [hu]
          _ = F.comp (F.comp (prodMap F (F.id E1) eA.hom) (prodMap F (F.id E1) eA.inv))
                (F.comp ev1 (F.comp eB.hom eB.inv)) := by
                dsimp only [f1]; rw [F.comp_assoc, F.comp_assoc, F.comp_assoc]
          _ = ev1 := by
                rw [prodMap_comp, F.id_comp, eA.hom_inv, prodMap_id, F.id_comp,
                    eB.hom_inv, F.comp_id]
      have hR : F.comp (prodMap F (F.id E1) (F.id A1)) ev1 = ev1 := by
        rw [prodMap_id, F.id_comp]
      exact (huniq (F.comp u v) hL).trans (huniq (F.id E1) hR).symm
    inv_hom := by
      have huniq := (Classical.choose_spec (h2 E2 ev2)).2
      have hL : F.comp (prodMap F (F.comp v u) (F.id A2)) ev2 = ev2 := by
        calc F.comp (prodMap F (F.comp v u) (F.id A2)) ev2
          _ = F.comp (prodMap F v (F.id A2)) (F.comp (prodMap F u (F.id A2)) ev2) := by
                rw [← F.comp_assoc, prodMap_comp, F.id_comp]
          _ = F.comp (prodMap F v (F.id A2)) f1 := by rw [hu]
          _ = F.comp (F.comp (prodMap F v (F.id A2)) (prodMap F (F.id E1) eA.inv))
                (F.comp ev1 eB.hom) := (F.comp_assoc _ _ _).symm
          _ = F.comp (F.comp (prodMap F (F.id E2) eA.inv) (prodMap F v (F.id A1)))
                (F.comp ev1 eB.hom) := by
                rw [prodMap_comp, prodMap_comp, F.comp_id, F.id_comp, F.id_comp, F.comp_id]
          _ = F.comp (prodMap F (F.id E2) eA.inv)
                (F.comp (F.comp (prodMap F v (F.id A1)) ev1) eB.hom) := by
                rw [F.comp_assoc, F.comp_assoc]
          _ = F.comp (prodMap F (F.id E2) eA.inv) (F.comp f2 eB.hom) := by rw [hv]
          _ = F.comp (F.comp (prodMap F (F.id E2) eA.inv) (prodMap F (F.id E2) eA.hom))
                (F.comp ev2 (F.comp eB.inv eB.hom)) := by
                dsimp only [f2]; rw [F.comp_assoc, F.comp_assoc, F.comp_assoc]
          _ = ev2 := by
                rw [prodMap_comp, F.id_comp, eA.inv_hom, prodMap_id, F.id_comp,
                    eB.inv_hom, F.comp_id]
      have hR : F.comp (prodMap F (F.id E2) (F.id A2)) ev2 = ev2 := by
        rw [prodMap_id, F.id_comp]
      exact (huniq (F.comp v u) hL).trans (huniq (F.id E2) hR).symm }

private theorem expIsoFrom_eval (F : TauTopos) {A1 A2 B1 B2 E1 E2 : F.Obj}
    {ev1 : F.Hom (F.prod E1 A1) B1} {ev2 : F.Hom (F.prod E2 A2) B2}
    (h1 : IsExponential F.toCat F.prod (prodMap F) A1 B1 E1 ev1)
    (h2 : IsExponential F.toCat F.prod (prodMap F) A2 B2 E2 ev2)
    (eA : Iso F.toCat A1 A2) (eB : Iso F.toCat B1 B2) :
    F.comp (prodMap F (expIsoFrom F h1 h2 eA eB).hom eA.hom) ev2 = F.comp ev1 eB.hom := by
  let f1 : F.Hom (F.prod E1 A2) B2 :=
    F.comp (prodMap F (F.id E1) eA.inv) (F.comp ev1 eB.hom)
  have hu : F.comp (prodMap F (expIsoFrom F h1 h2 eA eB).hom (F.id A2)) ev2 = f1 :=
    (Classical.choose_spec (h2 E1 f1)).1
  calc F.comp (prodMap F (expIsoFrom F h1 h2 eA eB).hom eA.hom) ev2
    _ = F.comp (prodMap F (F.id E1) eA.hom)
          (F.comp (prodMap F (expIsoFrom F h1 h2 eA eB).hom (F.id A2)) ev2) := by
          rw [← F.comp_assoc, prodMap_comp, F.id_comp, F.comp_id]
    _ = F.comp (prodMap F (F.id E1) eA.hom) f1 := by rw [hu]
    _ = F.comp (F.comp (prodMap F (F.id E1) eA.hom) (prodMap F (F.id E1) eA.inv))
          (F.comp ev1 eB.hom) := (F.comp_assoc _ _ _).symm
    _ = F.comp ev1 eB.hom := by
          rw [prodMap_comp, F.id_comp, eA.hom_inv, prodMap_id, F.id_comp]

private noncomputable def liftLamIso {Sig : TauSignature} {F : TauTopos}
    (N1 N2 : TauLamModel Sig F) (α : TauModelIso N1.toTauModel N2.toTauModel) :
    (T : TauLamType Sig.Sorts) → Iso F.toCat (N1.interpLam T) (N2.interpLam T)
  | .base s =>
    isoTrans (eqToIso F.toCat (N1.lam_base s))
      (isoTrans (α.isoSort s) (isoSymm (eqToIso F.toCat (N2.lam_base s))))
  | .unit =>
    isoTrans (eqToIso F.toCat N1.lam_unit) (isoSymm (eqToIso F.toCat N2.lam_unit))
  | .prod A B =>
    isoTrans (eqToIso F.toCat (N1.lam_prod A B))
      (isoTrans (prodIso F (liftLamIso N1 N2 α A) (liftLamIso N1 N2 α B))
        (isoSymm (eqToIso F.toCat (N2.lam_prod A B))))
  | .power A =>
    isoTrans (eqToIso F.toCat (N1.lam_power A))
      (isoTrans (powIso F (liftLamIso N1 N2 α A))
        (isoSymm (eqToIso F.toCat (N2.lam_power A))))
  | .func A B =>
    expIsoFrom F (N1.lam_isExp A B) (N2.lam_isExp A B)
      (liftLamIso N1 N2 α A) (liftLamIso N1 N2 α B)

/-- Uniqueness of a power-object isomorphism compatible with `u` and `e`. -/
private theorem powIso_uniq_iso (F : TauTopos) {A B : F.Obj} (e : Iso F.toCat A B)
    (k : Iso F.toCat (F.pow A) (F.pow B)) (u : Iso F.toCat (F.memObj A) (F.memObj B))
    (hcomm : F.comp u.hom (F.mem B) = F.comp (F.mem A) (prodMap F k.hom e.hom)) :
    k.hom = (powIso F e).hom := by
  unfold powIso powMonoHom
  apply classify_uniq' F (F.comp (F.mem A) (prodMap F (F.id (F.pow A)) e.hom))
    (mono_comp (F.mem_mono A) (prodMap_mono F (id_mono F.toCat _) (iso_mono e))) k.hom u.hom
  · rw [F.comp_assoc, prodMap_comp, F.id_comp, F.comp_id]; exact hcomm
  · intro Z q1 q2 hq
    refine ⟨F.comp q2 u.inv, ?_⟩
    apply iso_mono (prodIso F k (isoRefl F.toCat B))
    dsimp only [prodIso, isoRefl]
    rw [F.comp_assoc (F.comp q2 u.inv), F.comp_assoc (F.mem A), prodMap_comp, F.id_comp,
        F.comp_id, ← hcomm, ← F.comp_assoc (F.comp q2 u.inv), F.comp_assoc q2 u.inv u.hom,
        u.inv_hom, F.comp_id, hq]

private theorem part3_morita {Sig : TauSignature} {F : TauTopos} :
    (∀ M : TauModel Sig F, ∃ N : TauLamModel Sig F, N.toTauModel = M) ∧
    (∀ (N1 N2 : TauLamModel Sig F) (α : TauModelIso N1.toTauModel N2.toTauModel),
      ∃ β : TauLamModelIso N1 N2,
        β.toTauModelIso = α ∧
        ∀ β' : TauLamModelIso N1 N2, β'.toTauModelIso = α →
          ∀ T : TauLamType Sig.Sorts, (β'.isoLam T).hom = (β.isoLam T).hom) ∧
    (∀ (N : TauLamModel Sig F) (T : TauLamType Sig.Sorts),
      ∃ ι : F.Hom (N.interpLam T) (interpTauType F N.interpSort (translateType T)),
        IsMono F.toCat ι) := by
  refine ⟨fun M => ⟨extendLam M, rfl⟩, ?_, ?_⟩
  · intro N1 N2 α
    let β : TauLamModelIso N1 N2 :=
      { toTauModelIso := α
        isoLam := liftLamIso N1 N2 α
        isoLam_base := fun s => by
          dsimp only [liftLamIso, isoTrans, isoSymm, eqToIso]
          rw [F.comp_assoc, F.comp_assoc, eqToHom_inv_hom, F.comp_id]
        isoLam_unit := by
          dsimp only [liftLamIso, isoTrans, isoSymm, eqToIso]
          rw [F.comp_assoc, eqToHom_inv_hom, F.comp_id]
        isoLam_prod := fun A B => by
          dsimp only [liftLamIso, isoTrans, isoSymm, eqToIso, prodIso]
          rw [F.comp_assoc, F.comp_assoc, eqToHom_inv_hom, F.comp_id]
        isoLam_power := fun A => by
          refine ⟨memObjIso F (liftLamIso N1 N2 α A), ?_⟩
          dsimp only [liftLamIso, isoTrans, isoSymm, eqToIso]
          rw [← F.comp_assoc (eqToHom F.toCat (N1.lam_power A).symm),
              ← F.comp_assoc (eqToHom F.toCat (N1.lam_power A).symm),
              eqToHom_inv_hom, F.id_comp, F.comp_assoc, eqToHom_inv_hom, F.comp_id]
          exact powMono_comm F (liftLamIso N1 N2 α A).hom (iso_mono (liftLamIso N1 N2 α A))
        isoLam_eval := fun A B =>
          expIsoFrom_eval F (N1.lam_isExp A B) (N2.lam_isExp A B)
            (liftLamIso N1 N2 α A) (liftLamIso N1 N2 α B) }
    refine ⟨β, rfl, ?_⟩
    intro β' hβ' T
    induction T with
    | base s =>
      have h1 := β'.isoLam_base s
      have h2 := β.isoLam_base s
      rw [hβ'] at h1
      apply iso_mono (eqToIso F.toCat (N2.lam_base s))
      exact h1.trans h2.symm
    | unit =>
      have h1 := β'.isoLam_unit
      have h2 := β.isoLam_unit
      apply iso_mono (eqToIso F.toCat N2.lam_unit)
      exact h1.trans h2.symm
    | prod A B ihA ihB =>
      have h1 := β'.isoLam_prod A B
      have h2 := β.isoLam_prod A B
      rw [ihA, ihB] at h1
      apply iso_mono (eqToIso F.toCat (N2.lam_prod A B))
      exact h1.trans h2.symm
    | power A ihA =>
      rcases β'.isoLam_power A with ⟨u', hu'⟩
      have heqA : (β'.isoLam A).hom = (β.isoLam A).hom := ihA
      rw [heqA] at hu'
      let kIso : Iso F.toCat (F.pow (N1.interpLam A)) (F.pow (N2.interpLam A)) :=
        isoTrans (isoSymm (eqToIso F.toCat (N1.lam_power A)))
          (isoTrans (β'.isoLam (.power A)) (eqToIso F.toCat (N2.lam_power A)))
      have hk := powIso_uniq_iso F (β.isoLam A) kIso u' hu'
      dsimp only [kIso, isoTrans, isoSymm, eqToIso] at hk
      apply iso_mono (eqToIso F.toCat (N2.lam_power A))
      dsimp only [eqToIso]
      have hβp : F.comp (β.isoLam (.power A)).hom (eqToHom F.toCat (N2.lam_power A)) =
          F.comp (eqToHom F.toCat (N1.lam_power A)) (powIso F (β.isoLam A)).hom := by
        dsimp only [β, liftLamIso, isoTrans, isoSymm, eqToIso]
        rw [F.comp_assoc, F.comp_assoc, eqToHom_inv_hom, F.comp_id]
      rw [hβp, ← hk, ← F.comp_assoc, ← F.comp_assoc, eqToHom_hom_inv, F.id_comp]
    | func A B ihA ihB =>
      have h1 := β'.isoLam_eval A B
      have h2 := β.isoLam_eval A B
      rw [ihA, ihB] at h1
      -- Both `(β'.isoLam (.func A B)).hom` and `(β.isoLam (.func A B)).hom` satisfy the same
      -- exponential equation for `N2.lam_isExp A B`!
      have heq1 : F.comp (prodMap F (β'.isoLam (.func A B)).hom (F.id (N2.interpLam A)))
          (N2.lam_eval A B) =
          F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β.isoLam A).inv)
            (F.comp (N1.lam_eval A B) (β.isoLam B).hom) := by
        rw [← h1, ← F.comp_assoc, prodMap_comp, F.id_comp, (β.isoLam A).inv_hom]
      have heq2 : F.comp (prodMap F (β.isoLam (.func A B)).hom (F.id (N2.interpLam A)))
          (N2.lam_eval A B) =
          F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β.isoLam A).inv)
            (F.comp (N1.lam_eval A B) (β.isoLam B).hom) := by
        rw [← h2, ← F.comp_assoc, prodMap_comp, F.id_comp, (β.isoLam A).inv_hom]
      rcases N2.lam_isExp A B (N1.interpLam (.func A B))
        (F.comp (prodMap F (F.id (N1.interpLam (.func A B))) (β.isoLam A).inv)
          (F.comp (N1.lam_eval A B) (β.isoLam B).hom)) with ⟨_, _, huniq⟩
      exact (huniq _ heq1).trans (huniq _ heq2).symm
  · intro N T
    induction T with
    | base s =>
      exact ⟨eqToHom F.toCat (N.lam_base s), iso_mono (eqToIso F.toCat (N.lam_base s))⟩
    | unit =>
      exact ⟨eqToHom F.toCat N.lam_unit, iso_mono (eqToIso F.toCat N.lam_unit)⟩
    | prod A B ihA ihB =>
      rcases ihA with ⟨ιA, hιA⟩
      rcases ihB with ⟨ιB, hιB⟩
      exact ⟨F.comp (eqToHom F.toCat (N.lam_prod A B)) (prodMap F ιA ιB),
        mono_comp (iso_mono (eqToIso F.toCat (N.lam_prod A B))) (prodMap_mono F hιA hιB)⟩
    | power A ihA =>
      rcases ihA with ⟨ιA, hιA⟩
      exact ⟨F.comp (eqToHom F.toCat (N.lam_power A)) (powMonoHom F ιA hιA),
        mono_comp (iso_mono (eqToIso F.toCat (N.lam_power A))) (powMonoHom_mono F ιA hιA)⟩
    | func A B ihA ihB =>
      rcases ihA with ⟨ιA, hιA⟩
      rcases ihB with ⟨ιB, hιB⟩
      rcases exp_unique_iso F (N.lam_isExp A B)
        (exp_isExponential F (N.interpLam A) (N.interpLam B)) with ⟨eCan, _⟩
      exact ⟨F.comp eCan.hom
        (F.comp (expIncl F (N.interpLam A) (N.interpLam B))
          (powMonoHom F (prodMap F ιA ιB) (prodMap_mono F hιA hιB))),
        mono_comp (iso_mono eCan)
          (mono_comp (expIncl_mono F _ _) (powMonoHom_mono F _ (prodMap_mono F hιA hιB)))⟩

/-! ## 5. Part 4: Equivalence of Logical Functors and Mitchell-Bénabou Models -/

private def logicalToMB {T F : TauTopos} (Φ : LogicalFunctor T F) : MBModel T F where
  interpSort := Φ.mapObj
  interpRelObj := fun ⟨A, _, _⟩ => Φ.mapObj A
  interpRel := fun ⟨A, _, f⟩ => F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f)
  interpRel_mono := fun ⟨A, _, _⟩ {Z} u v h => by
    dsimp only [mbSignature, interpTauType] at h ⊢
    have h1 := congrArg (fun k => F.comp k F.fst) h
    rw [F.comp_assoc, F.comp_assoc, F.pair_fst, F.comp_id, F.comp_id] at h1
    exact h1
  domIso := fun {A _} _ => isoRefl F.toCat (Φ.mapObj A)
  domIso_hom := fun {A _} _ => by
    dsimp only [mbSignature, interpTauType, isoRefl]; rw [F.pair_fst]
  mb_id := fun A => by
    dsimp only [mbSignature, interpTauType, isoRefl]
    rw [F.id_comp, F.pair_snd, Φ.map_id]
  mb_comp := fun f g => by
    dsimp only [mbSignature, interpTauType, isoRefl]
    rw [F.id_comp, F.id_comp, F.id_comp, F.pair_snd, F.pair_snd, F.pair_snd, Φ.map_comp]
  mb_term := Φ.pres_term
  mb_prod := fun A B => by
    dsimp only [mbSignature, interpTauType, isoRefl]
    rw [F.id_comp, F.id_comp, F.pair_snd, F.pair_snd]
    exact Φ.pres_prod A B
  mb_pb := fun f g => by
    dsimp only [mbSignature, interpTauType, isoRefl]
    rw [F.id_comp, F.id_comp, F.id_comp, F.id_comp, F.pair_snd, F.pair_snd, F.pair_snd, F.pair_snd]
    exact Φ.pres_pb f g
  mb_pow := fun A => by
    dsimp only [mbSignature, interpTauType, isoRefl]
    rw [F.id_comp, F.id_comp, F.id_comp, F.pair_snd, F.pair_snd, F.pair_snd]
    exact Φ.pres_pow A

private def mbToLogical {T F : TauTopos} (M : MBModel T F) : LogicalFunctor T F where
  mapObj := M.interpSort
  mapHom := fun {A B} f =>
    F.comp (M.domIso f).inv (F.comp (M.interpRel ⟨A, B, f⟩) F.snd)
  map_id := M.mb_id
  map_comp := M.mb_comp
  pres_term := M.mb_term
  pres_prod := M.mb_prod
  pres_pb := M.mb_pb
  pres_pow := M.mb_pow

private def liftTauTypeIso (F : TauTopos) {S : Type} {I J : S → F.Obj}
    (isoSort : ∀ s : S, Iso F.toCat (I s) (J s)) :
    (T : TauType S) → Iso F.toCat (interpTauType F I T) (interpTauType F J T)
  | .base s => isoSort s
  | .unit => isoRefl F.toCat F.term
  | .prod A B => prodIso F (liftTauTypeIso F isoSort A) (liftTauTypeIso F isoSort B)
  | .power A => powIso F (liftTauTypeIso F isoSort A)

private def idLogicalFunctor (T : TauTopos) : LogicalFunctor T T where
  mapObj := fun A => A
  mapHom := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  pres_term := fun X => ⟨T.termHom X, fun u => T.termHom_uniq u⟩
  pres_prod := fun A B => by
    intro Z f g
    refine ⟨T.pair f g, ⟨T.pair_fst f g, T.pair_snd f g⟩, ?_⟩
    intro v ⟨hv1, hv2⟩
    exact pair_ext T v (T.pair f g) (hv1.trans (T.pair_fst f g).symm)
      (hv2.trans (T.pair_snd f g).symm)
  pres_pb := fun f g => tau_pb_isPullback T f g
  pres_pow := fun A => by
    have hmemEq : T.comp (T.mem A) (T.pair (@T.fst (T.pow A) A) (@T.snd (T.pow A) A)) = T.mem A := by
      have hp : T.pair (@T.fst (T.pow A) A) (@T.snd (T.pow A) A) = T.id (T.prod (T.pow A) A) := by
        apply pair_ext
        · rw [T.pair_fst, T.id_comp]
        · rw [T.pair_snd, T.id_comp]
      rw [hp, T.comp_id]
    rw [hmemEq]
    refine ⟨T.mem_mono A, ?_⟩
    intro X R r hr
    refine ⟨T.classify r hr, ⟨T.classifyMap r hr, ?_⟩, ?_⟩
    · refine ⟨(classify_comm' T r hr).symm, ?_⟩
      intro Z q1 q2 hq
      rcases classify_pbLift_eq T r hr q1 q2 hq with ⟨v, hv1, hv2⟩
      exact ⟨v, ⟨hv1, hv2⟩, fun v' ⟨hv'1, _⟩ => hr v' v (hv'1.trans hv1.symm)⟩
    · intro χ' ⟨u', hpb'⟩
      exact classify_uniq' T r hr χ' u' hpb'.1.symm
        (fun q1 q2 hq => let ⟨v, ⟨hv1, _⟩, _⟩ := hpb'.2 q1 q2 hq; ⟨v, hv1⟩)

private theorem part4_mitchell_benabou (T F : TauTopos) :
    ∃ (toMB : LogicalFunctor T F → MBModel T F)
      (toLog : MBModel T F → LogicalFunctor T F),
      (∀ Φ : LogicalFunctor T F, Nonempty (LogicalFunctorIso (toLog (toMB Φ)) Φ)) ∧
      (∀ M : MBModel T F, Nonempty (TauModelIso (toMB (toLog M)).toTauModel M.toTauModel)) ∧
      (∀ Φ Ψ : LogicalFunctor T F,
        (Nonempty (LogicalFunctorIso Φ Ψ) ↔
         Nonempty (TauModelIso (toMB Φ).toTauModel (toMB Ψ).toTauModel))) ∧
      Nonempty (MBModel T T) := by
  refine ⟨logicalToMB, mbToLogical, ?_, ?_, ?_, ⟨logicalToMB (idLogicalFunctor T)⟩⟩
  · intro Φ
    refine ⟨{ compIso := fun A => isoRefl F.toCat (Φ.mapObj A), naturality := fun f => ?_ }⟩
    dsimp only [mbToLogical, logicalToMB, isoRefl, mbSignature, interpTauType]
    rw [F.id_comp, F.id_comp, F.comp_id, F.pair_snd]
  · intro M
    refine ⟨{
      isoSort := fun A => isoRefl F.toCat (M.interpSort A)
      isoType := liftTauTypeIso F (fun A => isoRefl F.toCat (M.interpSort A))
      isoType_base := fun _ => rfl
      isoType_unit := rfl
      isoType_prod := fun _ _ => rfl
      isoType_power := fun A =>
        ⟨memObjIso F (liftTauTypeIso F (fun B => isoRefl F.toCat (M.interpSort B)) A),
         powMono_comm F _ (iso_mono _)⟩
      isoRel := fun ⟨_, _, f⟩ => isoSymm (M.domIso f)
      rel_comm := fun ⟨A, B, f⟩ => by
        dsimp only [logicalToMB, mbToLogical, isoSymm, liftTauTypeIso, prodIso, isoRefl, mbSignature, interpTauType]
        rw [prodMap_id, F.comp_id]
        apply pair_ext
        · exact (F.comp_assoc (M.domIso f).inv (M.interpRel ⟨A, B, f⟩) F.fst).trans
            (by rw [← M.domIso_hom f]; exact ((M.domIso f).inv_hom).trans (F.pair_fst _ _).symm)
        · exact (F.comp_assoc (M.domIso f).inv (M.interpRel ⟨A, B, f⟩) F.snd).trans
            (F.pair_snd _ _).symm }⟩
  · intro Φ Ψ
    constructor
    · rintro ⟨e⟩
      refine ⟨{
        isoSort := e.compIso
        isoType := liftTauTypeIso F e.compIso
        isoType_base := fun _ => rfl
        isoType_unit := rfl
        isoType_prod := fun _ _ => rfl
        isoType_power := fun A =>
          ⟨memObjIso F (liftTauTypeIso F e.compIso A), powMono_comm F _ (iso_mono _)⟩
        isoRel := fun ⟨A, _, _⟩ => e.compIso A
        rel_comm := fun ⟨A, B, f⟩ => by
          dsimp only [logicalToMB, liftTauTypeIso, prodIso, mbSignature, interpTauType]
          apply pair_ext
          · rw [F.comp_assoc, F.pair_fst, F.comp_id, F.comp_assoc, prodMap_fst,
                ← F.comp_assoc, F.pair_fst, F.id_comp]
          · rw [F.comp_assoc, F.pair_snd, F.comp_assoc, prodMap_snd,
                ← F.comp_assoc, F.pair_snd, e.naturality f] }⟩
    · rintro ⟨e⟩
      refine ⟨{ compIso := e.isoSort, naturality := fun {A B} f => ?_ }⟩
      have hcomm : F.comp (e.isoRel ⟨A, B, f⟩).hom (F.pair (F.id (Ψ.mapObj A)) (Ψ.mapHom f)) =
          F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f))
            (e.isoType (.prod (.base A) (.base B))).hom := e.rel_comm ⟨A, B, f⟩
      rw [e.isoType_prod] at hcomm
      have hA : (e.isoType (.base A)).hom = (e.isoSort A).hom := e.isoType_base A
      have hB : (e.isoType (.base B)).hom = (e.isoSort B).hom := e.isoType_base B
      rw [hA, hB] at hcomm
      have hcomm' : F.comp (e.isoRel ⟨A, B, f⟩).hom (F.pair (F.id (Ψ.mapObj A)) (Ψ.mapHom f)) =
          F.comp (F.pair (F.id (Φ.mapObj A)) (Φ.mapHom f))
            (prodMap F (e.isoSort A).hom (e.isoSort B).hom) := hcomm
      have h1 := congrArg (fun k => F.comp k F.fst) hcomm'
      have h2 := congrArg (fun k => F.comp k F.snd) hcomm'
      dsimp only [logicalToMB] at h1 h2
      rw [F.comp_assoc, F.pair_fst, F.comp_id, F.comp_assoc, prodMap_fst,
          ← F.comp_assoc, F.pair_fst, F.id_comp] at h1
      rw [F.comp_assoc, F.pair_snd, F.comp_assoc, prodMap_snd,
          ← F.comp_assoc, F.pair_snd] at h2
      rw [← h1]
      exact h2.symm

/-! ## 6. Part 5: Concrete Non-Vacuity Witness (FinSet as a τ-Topos) -/

private def finEncode {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (i.val * n)) h2⟩

private def finFst {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.val / n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    exact (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩

private def finSnd {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.val % n, by
    have hn : 0 < n := by
      cases n with
      | zero => simp at k; exact Fin.elim0 k
      | succ n' => exact Nat.zero_lt_succ n'
    exact Nat.mod_lt k.val hn⟩

private theorem finFst_encode {m n : Nat} (i : Fin m) (j : Fin n) :
    finFst (finEncode i j) = i := by
  apply Fin.ext
  dsimp only [finFst, finEncode]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem finSnd_encode {m n : Nat} (i : Fin m) (j : Fin n) :
    finSnd (finEncode i j) = j := by
  apply Fin.ext
  dsimp only [finSnd, finEncode]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem finEncode_eta {m n : Nat} (k : Fin (m * n)) :
    finEncode (finFst k) (finSnd k) = k := by
  apply Fin.ext
  dsimp only [finEncode, finFst, finSnd]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- List of all `Fin n` in order `0, 1, ..., n - 1`. -/
private def finAll : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    (finAll n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨n, Nat.lt_succ_self n⟩]

private theorem mem_finAll {n : Nat} (i : Fin n) : i ∈ finAll n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    dsimp only [finAll]
    rw [List.mem_append]
    by_cases h : i.val < n
    · left
      rw [List.mem_map]
      exact ⟨⟨i.val, h⟩, ih ⟨i.val, h⟩, rfl⟩
    · right
      have heq : i = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h)
      simp [heq]

/-- Computable index lookup in a list given membership proof. -/
private def listIdxOf {α : Type} [DecidableEq α] (a : α) : (l : List α) → a ∈ l → Fin l.length
  | [], h => absurd h (List.not_mem_nil)
  | x :: xs, h =>
    if hx : a = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      let idx := listIdxOf a xs (by
        rcases List.mem_cons.mp h with hax | hxs
        · exact absurd hax hx
        · exact hxs)
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem listGet_idxOf {α : Type} [DecidableEq α] (a : α) (l : List α) (h : a ∈ l) :
    l[listIdxOf a l h] = a := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
    dsimp only [listIdxOf]
    split
    · next hx => exact hx.symm
    · next hx => exact ih _

/-- Pullback list of pairs `(i, j) : Fin a × Fin b` with `f i = g j`. -/
private def pbList {a b d : Nat} (f : Fin a → Fin d) (g : Fin b → Fin d) :
    List (Fin a × Fin b) :=
  ((finAll a).flatMap fun i => (finAll b).map fun j => (i, j)).filter (fun p => decide (f p.1 = g p.2))

private theorem mem_pbList {a b d : Nat} (f : Fin a → Fin d) (g : Fin b → Fin d)
    (i : Fin a) (j : Fin b) (h : f i = g j) : (i, j) ∈ pbList f g := by
  unfold pbList
  rw [List.mem_filter]
  refine ⟨?_, by simp [h]⟩
  rw [List.mem_flatMap]
  refine ⟨i, mem_finAll i, ?_⟩
  rw [List.mem_map]
  exact ⟨j, mem_finAll j, rfl⟩

private theorem pbList_prop {a b d : Nat} (f : Fin a → Fin d) (g : Fin b → Fin d)
    (k : Fin (pbList f g).length) : f ((pbList f g)[k].1) = g ((pbList f g)[k].2) := by
  have hmem : (pbList f g)[k] ∈ pbList f g := List.getElem_mem k.isLt
  unfold pbList at hmem
  rw [List.mem_filter] at hmem
  exact of_decide_eq_true hmem.2

private theorem nodup_singleton' {α : Type} (a : α) : [a].Nodup :=
  List.pairwise_singleton _ _

private theorem nodup_filter' {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

private theorem nodup_map' {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun hne heq => hne (hf _ _ heq))

private theorem nodup_append' {α : Type} {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hdisj : ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b) : (l1 ++ l2).Nodup :=
  List.pairwise_append.mpr ⟨h1, h2, hdisj⟩

private theorem nodup_flatMap' {α β : Type} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, a1 ≠ a2 → ∀ b ∈ f a1, b ∉ f a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hl with ⟨hx, hxs⟩
    rw [List.flatMap_cons]
    apply nodup_append'
    · exact hf x (List.mem_cons_self ..)
    · exact ih hxs (fun a ha => hf a (List.mem_cons_of_mem x ha))
        (fun a1 ha1 a2 ha2 => hdisj a1 (List.mem_cons_of_mem x ha1) a2 (List.mem_cons_of_mem x ha2))
    · intro b hb1 c hc2 hbc
      subst hbc
      rw [List.mem_flatMap] at hc2
      rcases hc2 with ⟨y, hy, hby⟩
      exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) (hx y hy) b hb1 hby

private theorem nodup_finAll (n : Nat) : (finAll n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    dsimp only [finAll]
    apply nodup_append'
    · exact nodup_map' (f := fun i : Fin n => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
        (fun _ _ h => Fin.ext (Fin.mk.inj h)) ih
    · exact nodup_singleton' _
    · intro x hx y hy hxy
      rw [List.mem_map] at hx
      rcases hx with ⟨a, _, rfl⟩
      rw [List.mem_singleton] at hy
      subst hy
      exact Nat.ne_of_lt a.isLt (congrArg Fin.val hxy)

private theorem nodup_pbList {a b d : Nat} (f : Fin a → Fin d) (g : Fin b → Fin d) :
    (pbList f g).Nodup := by
  unfold pbList
  apply nodup_filter'
  apply nodup_flatMap' (nodup_finAll a)
  · intro i _
    exact nodup_map' (fun j1 j2 h => (Prod.mk.inj h).2) (nodup_finAll b)
  · intro i1 _ i2 _ hne p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨j1, _, rfl⟩
    rcases hp2 with ⟨j2, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

private theorem list_getElem_inj_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (h : l[i] = l[j]) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hx, hxs⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact absurd h (hx _ (List.getElem_mem j'.isLt))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd h.symm (hx _ (List.getElem_mem i'.isLt))
      | succ j' => exact congrArg Fin.succ (ih hxs h)

/-- Bitmask representation of subsets of `Fin a` inside `Fin (2 ^ a)`. -/
private def bitsToNat : (a : Nat) → (Fin a → Bool) → Nat
  | 0, _ => 0
  | a + 1, p =>
    bitsToNat a (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      if p ⟨a, Nat.lt_succ_self a⟩ then 2 ^ a else 0

private theorem bitsToNat_lt (a : Nat) (p : Fin a → Bool) : bitsToNat a p < 2 ^ a := by
  induction a with
  | zero => exact Nat.zero_lt_one
  | succ a ih =>
    dsimp only [bitsToNat]
    have h1 := ih (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    cases p ⟨a, Nat.lt_succ_self a⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
    · simp only [↓reduceIte]
      exact Nat.add_lt_add_right h1 (2 ^ a)

private theorem testBit_add_pow2_of_lt {x a k : Nat} (hx : x < 2 ^ a) :
    Nat.testBit (x + 2 ^ a) k = if k = a then true else Nat.testBit x k := by
  by_cases hka : k = a
  · subst hka
    simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)), Nat.div_eq_of_lt hx]
    rfl
  · simp only [hka, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hlt : k < a
    · obtain ⟨d, hd⟩ : ∃ d, a = k + (d + 1) := ⟨a - k - 1, by omega⟩
      have hpow_eq : 2 ^ a = 2 ^ k * (2 ^ d * 2) := by
        rw [hd, Nat.pow_add, Nat.pow_succ]
      rw [hpow_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2))]
      have : (x / 2 ^ k + 2 ^ d * 2) % 2 = (x / 2 ^ k) % 2 := by
        rw [Nat.add_mul_mod_self_right]
      simp [this]
    · have hgt : a < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hka)
      have hsum : x + 2 ^ a < 2 ^ k := by
        have hpow : 2 ^ a + 2 ^ a ≤ 2 ^ k := by
          rw [← Nat.mul_two, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hx (2 ^ a)) hpow
      have hx2 : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt))
      rw [Nat.div_eq_of_lt hsum, Nat.div_eq_of_lt hx2]

private theorem testBit_bitsToNat (a : Nat) (p : Fin a → Bool) (i : Fin a) :
    Nat.testBit (bitsToNat a p) i.val = p i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    dsimp only [bitsToNat]
    by_cases hlt : i.val < a
    · have hne : i.val ≠ a := Nat.ne_of_lt hlt
      cases hp : p ⟨a, Nat.lt_succ_self a⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih _ ⟨i.val, hlt⟩
      · simp only [↓reduceIte]
        rw [testBit_add_pow2_of_lt (bitsToNat_lt a _)]
        simp only [hne, ↓reduceIte]
        exact ih _ ⟨i.val, hlt⟩
    · have heq : i.val = a := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hlt)
      have hi : i = ⟨a, Nat.lt_succ_self a⟩ := Fin.ext heq
      subst hi
      cases hp : p ⟨a, Nat.lt_succ_self a⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.testBit_lt_two_pow (bitsToNat_lt a _)
      · simp only [↓reduceIte]
        rw [testBit_add_pow2_of_lt (bitsToNat_lt a _)]
        simp

private theorem eq_of_testBit_lt {a x y : Nat} (hx : x < 2 ^ a) (hy : y < 2 ^ a)
    (h : ∀ i : Fin a, Nat.testBit x i.val = Nat.testBit y i.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < a
  · exact h ⟨k, hk⟩
  · have hle : a ≤ k := Nat.le_of_not_lt hk
    have hx' : x < 2 ^ k := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle)
    have hy' : y < 2 ^ k := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hle)
    rw [Nat.testBit_lt_two_pow hx', Nat.testBit_lt_two_pow hy']

private def memList (a : Nat) : List (Fin (2 ^ a) × Fin a) :=
  ((finAll (2 ^ a)).flatMap fun m => (finAll a).map fun i => (m, i)).filter
    (fun p => Nat.testBit p.1.val p.2.val)

private theorem mem_memList (a : Nat) (m : Fin (2 ^ a)) (i : Fin a)
    (h : Nat.testBit m.val i.val = true) : (m, i) ∈ memList a := by
  unfold memList
  rw [List.mem_filter]
  refine ⟨?_, h⟩
  rw [List.mem_flatMap]
  refine ⟨m, mem_finAll m, ?_⟩
  rw [List.mem_map]
  exact ⟨i, mem_finAll i, rfl⟩

private theorem memList_prop (a : Nat) (k : Fin (memList a).length) :
    Nat.testBit ((memList a)[k].1.val) ((memList a)[k].2.val) = true := by
  have hmem := List.getElem_mem k.isLt
  unfold memList at hmem
  rw [List.mem_filter] at hmem
  exact hmem.2

private theorem nodup_memList (a : Nat) : (memList a).Nodup := by
  unfold memList
  apply nodup_filter'
  apply nodup_flatMap' (nodup_finAll (2 ^ a))
  · intro m _
    exact nodup_map' (fun i1 i2 h => (Prod.mk.inj h).2) (nodup_finAll a)
  · intro m1 _ m2 _ hne p hp1 hp2
    rw [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨i1, _, rfl⟩
    rcases hp2 with ⟨i2, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Computable preimage lookup for an injective function `r : Fin k → Fin n`. -/
private def finFindPreimage {k n : Nat} (r : Fin k → Fin n) (y : Fin n) : Option (Fin k) :=
  (finAll k).find? (fun u => decide (r u = y))

private theorem finFindPreimage_some {k n : Nat} (r : Fin k → Fin n) (y : Fin n) (u : Fin k)
    (h : finFindPreimage r y = some u) : r u = y := by
  unfold finFindPreimage at h
  exact of_decide_eq_true (List.find?_some (p := fun u => decide (r u = y)) h)

private theorem finFindPreimage_isSome {k n : Nat} (r : Fin k → Fin n) (y : Fin n)
    (hex : ∃ u : Fin k, r u = y) : (finFindPreimage r y).isSome = true := by
  unfold finFindPreimage
  rw [List.find?_isSome]
  rcases hex with ⟨u, hu⟩
  exact ⟨u, mem_finAll u, by simp [hu]⟩

/-- The concrete `τ`-topos of finite sets `FinSet`. -/
private def finSetTopos : TauTopos where
  Obj := Nat
  Hom := fun m n => Fin m → Fin n
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  term := 1
  termHom := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  termHom_uniq := fun f => funext fun x => Fin.ext (Nat.lt_one_iff.mp (f x).isLt)
  prod := fun m n => m * n
  fst := finFst
  snd := finSnd
  pair := fun f g z => finEncode (f z) (g z)
  pair_fst := fun f g => funext fun z => finFst_encode (f z) (g z)
  pair_snd := fun f g => funext fun z => finSnd_encode (f z) (g z)
  pair_uniq := fun u => funext fun z => (finEncode_eta (u z)).symm
  pb := fun f g => (pbList f g).length
  pbFst := fun f g k => (pbList f g)[k].1
  pbSnd := fun f g k => (pbList f g)[k].2
  pbComm := fun f g => funext fun k => pbList_prop f g k
  pbLift := fun {Z a b d} {f} {g} q1 q2 h z =>
    listIdxOf (q1 z, q2 z) (pbList f g) (mem_pbList f g (q1 z) (q2 z) (congrFun h z))
  pbLift_fst := fun q1 q2 h => funext fun z =>
    congrArg Prod.fst (listGet_idxOf (q1 z, q2 z) (pbList _ _) _)
  pbLift_snd := fun q1 q2 h => funext fun z =>
    congrArg Prod.snd (listGet_idxOf (q1 z, q2 z) (pbList _ _) _)
  pbLift_uniq := fun {Z a b d} {f} {g} u v h1 h2 => funext fun z => by
    apply list_getElem_inj_of_nodup (nodup_pbList f g)
    exact Prod.ext (congrFun h1 z) (congrFun h2 z)
  pow := fun a => 2 ^ a
  memObj := fun a => (memList a).length
  mem := fun a k => finEncode (memList a)[k].1 (memList a)[k].2
  mem_mono := fun a Z f g h => funext fun z => by
    apply list_getElem_inj_of_nodup (nodup_memList a)
    have hz := congrFun h z
    have h1 := congrArg finFst hz
    have h2 := congrArg finSnd hz
    rw [finFst_encode, finFst_encode] at h1
    rw [finSnd_encode, finSnd_encode] at h2
    exact Prod.ext h1 h2
  classify := fun {x a k} r _ u =>
    ⟨bitsToNat a (fun i => (finFindPreimage r (finEncode u i)).isSome), bitsToNat_lt a _⟩
  classifyMap := fun {x a k} r _ j =>
    let u := finFst (r j)
    let i := finSnd (r j)
    let m : Fin (2 ^ a) :=
      ⟨bitsToNat a (fun i' => (finFindPreimage r (finEncode u i')).isSome), bitsToNat_lt a _⟩
    listIdxOf (m, i) (memList a) (mem_memList a m i (by
      rw [testBit_bitsToNat]
      exact finFindPreimage_isSome r (finEncode u i) ⟨j, (finEncode_eta (r j)).symm⟩))
  classify_comm := fun {x a k} r _ => funext fun j => by
    dsimp only
    rw [listGet_idxOf]
  classify_pbLift := fun {x a k z} r _ q1 q2 h w =>
    let y := q1 w
    have htest : Nat.testBit
        (bitsToNat a (fun i' => (finFindPreimage r (finEncode (finFst y) i')).isSome))
        (finSnd y).val = true := by
      have hw := congrFun h w
      have h1 := congrArg finFst hw
      have h2 := congrArg finSnd hw
      rw [finFst_encode, finFst_encode] at h1
      rw [finSnd_encode, finSnd_encode] at h2
      have hp := memList_prop a (q2 w)
      rw [← h1, ← h2] at hp
      exact hp
    have hisSome : (finFindPreimage r y).isSome = true := by
      rw [testBit_bitsToNat, finEncode_eta] at htest
      exact htest
    Option.get (finFindPreimage r y) hisSome
  classify_pbLift_fst := fun {x a k z} r _ q1 q2 h => funext fun w => by
    dsimp only
    exact finFindPreimage_some r (q1 w) _ (Option.some_get _).symm
  classify_uniq := fun {x a k} r _ χ u hcomm hpb => funext fun v => by
    apply Fin.ext
    apply eq_of_testBit_lt (χ v).isLt (bitsToNat_lt a _)
    intro i
    rw [testBit_bitsToNat]
    cases htb : Nat.testBit (χ v).val i.val
    · -- Show `finFindPreimage r (finEncode v i)` is `none`
      cases hfind : finFindPreimage r (finEncode v i) with
      | none => rfl
      | some j =>
        have hrj : r j = finEncode v i := finFindPreimage_some r _ j hfind
        have hj := congrFun hcomm j
        dsimp only at hj
        rw [hrj] at hj
        have h1 := congrArg finFst hj
        have h2 := congrArg finSnd hj
        rw [finFst_encode, finFst_encode, finFst_encode] at h1
        rw [finSnd_encode, finSnd_encode, finSnd_encode] at h2
        have hp := memList_prop a (u j)
        rw [h1, h2] at hp
        rw [htb] at hp
        exact absurd hp (by decide)
    · -- Show `finFindPreimage r (finEncode v i)` is `some _`
      have hq : (fun _ : Fin 1 => finEncode (χ v) i) =
          (fun _ : Fin 1 => finEncode (memList a)[listIdxOf (χ v, i) (memList a) (mem_memList a (χ v) i htb)].1
            (memList a)[listIdxOf (χ v, i) (memList a) (mem_memList a (χ v) i htb)].2) := by
        funext _
        rw [listGet_idxOf]
      have hq' : (fun _ : Fin 1 =>
            finEncode (χ (finFst (finEncode v i))) (finSnd (finEncode v i))) =
          (fun _ : Fin 1 => finEncode (memList a)[listIdxOf (χ v, i) (memList a) (mem_memList a (χ v) i htb)].1
            (memList a)[listIdxOf (χ v, i) (memList a) (mem_memList a (χ v) i htb)].2) := by
        funext _
        rw [finFst_encode, finSnd_encode, listGet_idxOf]
      rcases hpb (Z := 1) (fun _ => finEncode v i)
        (fun _ => listIdxOf (χ v, i) (memList a) (mem_memList a (χ v) i htb)) hq' with ⟨w, hw⟩
      exact (finFindPreimage_isSome r (finEncode v i) ⟨w ⟨0, Nat.zero_lt_one⟩, congrFun hw ⟨0, Nat.zero_lt_one⟩⟩).symm

private theorem part5_nonvacuity :
    ∃ (T : TauTopos) (A B : T.Obj) (f g : T.Hom A B), f ≠ g := by
  refine ⟨finSetTopos, (1 : Nat), (2 : Nat), (fun _ => ⟨0, by decide⟩), (fun _ => ⟨1, by decide⟩), ?_⟩
  intro h
  have h0 := congrArg Fin.val (congrFun h ⟨0, by decide⟩)
  exact absurd h0 (by decide)

/-! ## 7. Final Assembly -/

private theorem main_proof : type_of% @OMA.S_mo_496986.main :=
  ⟨fun T A B => ⟨expObj T A B, expEv T A B, expIncl T A B, expIncl_mono T A B, exp_isExponential T A B⟩,
   part2_logical_pres_exp,
   fun _ _ => part3_morita,
   part4_mitchell_benabou,
   part5_nonvacuity⟩

end OMA.P_mo_496986

theorem OMA.solution : type_of% @OMA.S_mo_496986.main :=
  OMA.P_mo_496986.main_proof
