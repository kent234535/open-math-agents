import OMAStatements.S_arxiv_2407_02734

open OMA.S_arxiv_2407_02734

private lemma welded_braid_rep {Q : Type} (op inv : Q → Q → Q) (hq : IsQuandle op inv) :
    (∀ t, sigma1Inv inv (sigma1 op t) = t) ∧
    (∀ t, sigma1 op (sigma1Inv inv t) = t) ∧
    (∀ t, sigma2Inv inv (sigma2 op t) = t) ∧
    (∀ t, sigma2 op (sigma2Inv inv t) = t) ∧
    (∀ t, sigma1 op (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (sigma2 op t))) ∧
    (∀ t : Q × Q × Q, virt1 (virt1 t) = t) ∧
    (∀ t : Q × Q × Q, virt2 (virt2 t) = t) ∧
    (∀ t : Q × Q × Q, virt1 (virt2 (virt1 t)) = virt2 (virt1 (virt2 t))) ∧
    (∀ t, virt1 (virt2 (sigma1 op t)) = sigma2 op (virt1 (virt2 t))) ∧
    (∀ t, virt2 (virt1 (sigma2 op t)) = sigma1 op (virt2 (virt1 t))) ∧
    (∀ t, virt1 (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (virt2 t))) := by
  rcases hq with ⟨_, hlinv, hrinv, hdist⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a, b, c⟩
    dsimp [sigma1Inv, sigma1]
    rw [hlinv]
  · intro ⟨a, b, c⟩
    dsimp [sigma1, sigma1Inv]
    rw [hrinv]
  · intro ⟨a, b, c⟩
    dsimp [sigma2Inv, sigma2]
    rw [hlinv]
  · intro ⟨a, b, c⟩
    dsimp [sigma2, sigma2Inv]
    rw [hrinv]
  · intro ⟨a, b, c⟩
    dsimp [sigma1, sigma2]
    rw [← hdist]
  · intro ⟨a, b, c⟩; rfl
  · intro ⟨a, b, c⟩; rfl
  · intro ⟨a, b, c⟩; rfl
  · intro ⟨a, b, c⟩; rfl
  · intro ⟨a, b, c⟩; rfl
  · intro ⟨a, b, c⟩; rfl

private lemma dihedral3_quandle_and_uc :
    IsQuandle dihedral3 dihedral3 ∧
    sigma1 dihedral3 (sigma2 dihedral3 (virt1 (.z0, .z1, .z2))) ≠
    virt2 (sigma1 dihedral3 (sigma2 dihedral3 (.z0, .z1, .z2))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; cases x <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · decide

private lemma s3_quandle_and_monodromy :
    IsQuandle conjS3 conjInvS3 ∧
    (∀ t, prod3 (sigma1 conjS3 t) = prod3 t) ∧
    (∀ t, prod3 (sigma2 conjS3 t) = prod3 t) ∧
    prod3 (virt1 (.r, .s, .e)) ≠ prod3 (.r, .s, .e) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; cases x <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y z; cases x <;> cases y <;> cases z <;> rfl
  · intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  · intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  · decide

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02734.main :=
  ⟨fun op inv hq => welded_braid_rep op inv hq, dihedral3_quandle_and_uc, s3_quandle_and_monodromy⟩
