import OMAStatements.S_mo_110052
import Mathlib.Topology.LocalAtTarget

open OMA.S_mo_110052 Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem restrictHomeo {q : X → Y} (hc : Continuous q) (hk : IsClosedMap q)
    (hs : Function.Surjective q) {V : Set Y} (hv : SimpleOver q V) :
    ∃ e : (q ⁻¹' V) ≃ₜ V, ∀ x, (e x).val = q x.val := by
  have bij : Function.Bijective (V.restrictPreimage q) :=
    ⟨fun x z he => Subtype.ext (hv _ _ x.property (congrArg Subtype.val he)),
      V.restrictPreimage_surjective hs⟩
  exact ⟨(Equiv.ofBijective _ bij).toHomeomorphOfContinuousClosed
    hc.restrictPreimage (hk.restrictPreimage V),fun _ => rfl⟩

private theorem transport {q r : X → Y} (cq : Continuous q) (kq : IsClosedMap q)
    (sq : Function.Surjective q) (cr : Continuous r) (kr : IsClosedMap r)
    (sr : Function.Surjective r) {V : Set Y} (sv : SimpleOver q V)
    {W D : Set X} (hw : Collar W D) (wv : W ⊆ q ⁻¹' V) (dv : D ⊆ q ⁻¹' V)
    (sd : SimpleOver r (q '' D)) :
    Collar (r ⁻¹' (q '' W)) (r ⁻¹' (q '' D)) ∧
    r ⁻¹' (q '' interior W) ⊆ interior (r ⁻¹' (q '' W)) := by
  have saturated (A : Set X) (ha : A ⊆ q ⁻¹' V) : q ⁻¹' (q '' A) = A := by
    ext x
    constructor
    · rintro ⟨z,hz,he⟩
      exact (sv z x (ha hz) he) ▸ hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  have op (A : Set X) (ha : A ⊆ q ⁻¹' V) (oa : IsOpen A) :
      IsOpen (r ⁻¹' (q '' A)) := by
    apply IsOpen.preimage cr
    rw [← (kq.isQuotientMap cq sq).isOpen_preimage, saturated A ha]
    exact oa
  have hi : r ⁻¹' (q '' interior W) ⊆ interior (r ⁻¹' (q '' W)) :=
    interior_maximal (preimage_mono (image_mono interior_subset))
      (op _ (interior_subset.trans wv) isOpen_interior)
  refine ⟨⟨(kq W hw.1).preimage cr,op D dv hw.2.1,?_,?_⟩,hi⟩
  · rintro z ⟨x,hx,he⟩
    rcases hw.2.2.1 x hx with h | h
    · exact Or.inl ⟨x,h,he⟩
    · exact Or.inr (hi ⟨x,h,he⟩)
  · have hv : SimpleOver q (q '' D) := by
      rintro x z ⟨u,hu,h⟩ e
      exact sv x z (h ▸ (show q u ∈ V from dv hu)) e
    obtain ⟨er,her⟩ := restrictHomeo cr kr sr sd
    obtain ⟨eq,heq⟩ := restrictHomeo cq kq sq hv
    have collar : Collar W (q ⁻¹' (q '' D)) := by rwa [saturated D dv]
    obtain ⟨coord,hcoord⟩ := collar.2.2.2
    refine ⟨(er.trans eq.symm).trans coord,fun x => ?_⟩
    change r x.val ∈ q '' W ↔ ‖(coord (eq.symm (er x))).val‖ ≤ 1
    have rel : q (eq.symm (er x)).val = r x.val := by
      rw [← heq,eq.apply_symm_apply,her]
    rw [← hcoord,← rel]
    exact Iff.of_eq (congrArg (fun A : Set X => (eq.symm (er x)).val ∈ A) (saturated W wv))

theorem OMA.solution : type_of% @OMA.S_mo_110052.main := by
  intro M Z _ _ _ localBall schoen q cq kq sq p U ou pu single noncell
  have fixed (h : Z ≃ₜ Z) (hp : h p ∈ U) : h p = p := by
    by_contra ne
    apply noncell
    intro O oo ko
    let r := h ∘ q
    have cr : Continuous r := h.continuous.comp cq
    have kr : IsClosedMap r := h.isClosedMap.comp kq
    have sr : Function.Surjective r := h.surjective.comp sq
    let V := (U \ {p}) ∩ (h '' U) ∩ (r '' Oᶜ)ᶜ
    have ov : IsOpen V :=
      ((ou.sdiff isClosed_singleton).inter (h.isOpenMap _ ou)).inter
        (kr _ oo.isClosed_compl).isOpen_compl
    have yv : h p ∈ V := by
      refine ⟨⟨⟨hp,ne⟩,p,pu,rfl⟩,?_⟩
      rintro ⟨z,hz,e⟩
      exact hz (ko (show q z = p from h.injective e))
    obtain ⟨x,hx⟩ := sq (h p)
    obtain ⟨W,D,hw,xw,xd,wv,dv⟩ := localBall x (q ⁻¹' V) (ov.preimage cq)
      (show q x ∈ V by rwa [hx])
    have sv : SimpleOver q V := fun a b hq e => single a b hq.1.1 e
    have sd : SimpleOver r (q '' D) := by
      rintro a b ⟨z,hz,e⟩ he
      refine single a b ?_ (h.injective he)
      obtain ⟨v,hv,ev⟩ := (show q z ∈ V from dv hz).1.2
      refine ⟨h.injective (ev.trans e) ▸ hv,?_⟩
      intro ap
      have zz : q z = q x := e.trans ((congrArg h (show q a = p from ap)).trans hx.symm)
      exact xd (sv z x (dv hz) zz ▸ hz)
    obtain ⟨coll,hi⟩ := transport cq kq sq cr kr sr sv hw wv dv sd
    refine ⟨_,?_,?_,schoen _ _ coll⟩
    · intro a ha
      apply hi
      exact ⟨x,xw,hx.trans (congrArg h (show q a = p from ha)).symm⟩
    · rintro a ⟨z,hz,e⟩
      by_contra ha
      exact (show q z ∈ V from wv hz).2 ⟨a,ha,e.symm⟩
  refine ⟨fixed,?_⟩
  intro I _ _ h ch i hi j
  let A := {k | h k p = p}
  have he : A = (fun k => h k p) ⁻¹' U := by
    ext k
    change h k p = p ↔ h k p ∈ U
    exact ⟨fun e => e.symm ▸ pu, fixed (h k)⟩
  have hc : IsClopen A := ⟨isClosed_eq ch continuous_const,by rw [he]; exact ou.preimage ch⟩
  show j ∈ A
  rw [hc.eq_univ ⟨i,hi⟩]
  trivial
