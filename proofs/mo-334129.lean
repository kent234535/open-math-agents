import OMAStatements.S_mo_334129

/-!
# Proof of MathOverflow 334129 (Lambda calculus as set-theoretic currying of function graphs)

Given `R : Set ((Γ × A) × B)` with `IsFunctionGraph R`:
1. `abstraction R` is a function graph: each `γ` maps uniquely to `{q | ((γ, q.1), q.2) ∈ R}`.
2. Each section `G` with `(γ, G) ∈ abstraction R` is a function graph whose `application G a`
   equals `application R (γ, a)`.
3. `abstraction R` is the unique function graph `S` satisfying `application G a = application R (γ, a)`
   for all `(γ, G) ∈ S` and `a : A`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334129.main := by
  intro Γ A B R hR
  have habs_fg : OMA.S_mo_334129.IsFunctionGraph (OMA.S_mo_334129.abstraction R) := by
    intro γ
    refine ⟨{q | ((γ, q.1), q.2) ∈ R}, rfl, ?_⟩
    intro G hG
    exact hG
  have habs_spec : ∀ γ G, (γ, G) ∈ OMA.S_mo_334129.abstraction R →
      OMA.S_mo_334129.IsFunctionGraph G ∧
        ∀ a, OMA.S_mo_334129.application G a = OMA.S_mo_334129.application R (γ, a) := by
    intro γ G hG
    change G = {q | ((γ, q.1), q.2) ∈ R} at hG
    subst hG
    refine ⟨?_, fun a => rfl⟩
    intro a
    exact hR (γ, a)
  refine ⟨habs_fg, habs_spec, ?_⟩
  refine ⟨OMA.S_mo_334129.abstraction R,
    ⟨habs_fg, fun γ G hG => (habs_spec γ G hG).2⟩, ?_⟩
  rintro S ⟨hS_fg, hS_app⟩
  ext ⟨γ, G⟩
  constructor
  · intro hmem
    change G = {q | ((γ, q.1), q.2) ∈ R}
    ext ⟨a, b⟩
    have ha := Set.ext_iff.mp (hS_app γ G hmem a) b
    simpa [OMA.S_mo_334129.application] using ha
  · intro hmem
    change G = {q | ((γ, q.1), q.2) ∈ R} at hmem
    rcases (hS_fg γ).exists with ⟨G', hG'⟩
    have hG'_eq : G' = {q | ((γ, q.1), q.2) ∈ R} := by
      ext ⟨a, b⟩
      have ha := Set.ext_iff.mp (hS_app γ G' hG' a) b
      simpa [OMA.S_mo_334129.application] using ha
    rw [hmem, ← hG'_eq]
    exact hG'
