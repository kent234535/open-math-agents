import OMAStatements.S_mo_326320

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_326320.main := by
  intro J C _ _ F t ht c
  constructor
  · intro h
    constructor
    intro W f g eq
    apply h W f g
    intro j
    simpa only [Category.assoc, ht.fac] using
      congrArg (fun u => u ≫ t.π.app j) eq
  · intro h W f g eq
    apply (cancel_mono (ht.lift c)).mp
    apply ht.hom_ext
    intro j
    simpa only [Category.assoc, ht.fac] using eq j
