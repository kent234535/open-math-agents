import OMAStatements.S_mo_288559

/-!
# Proof for Problem mo-288559
-/

namespace OMA.P_mo_288559

open OMA.S_mo_288559

private lemma map_nsmul {G H : AbGroup} (f : AbHom G H) :
    ∀ (n : Nat) (x : G.carrier), f.toFun (nsmul G n x) = nsmul H n (f.toFun x)
  | 0, _ => f.map_zero
  | n + 1, x => by
      change f.toFun (G.add x (nsmul G n x)) = H.add (f.toFun x) (nsmul H n (f.toFun x))
      rw [f.map_add, map_nsmul f n x]

private lemma nsmul_add (G : AbGroup) :
    ∀ (n : Nat) (x y : G.carrier),
      nsmul G n (G.add x y) = G.add (nsmul G n x) (nsmul G n y)
  | 0, _, _ => (G.zero_add G.zero).symm
  | n + 1, x, y => by
      change G.add (G.add x y) (nsmul G n (G.add x y)) =
        G.add (G.add x (nsmul G n x)) (G.add y (nsmul G n y))
      rw [nsmul_add G n x y]
      rw [G.add_assoc, G.add_assoc]
      have hmid :
          G.add y (G.add (nsmul G n x) (nsmul G n y)) =
            G.add (nsmul G n x) (G.add y (nsmul G n y)) := by
        rw [← G.add_assoc, G.add_comm y (nsmul G n x), G.add_assoc]
      rw [hmid]

private lemma nsmul_add_nat (G : AbGroup) :
    ∀ (m n : Nat) (x : G.carrier),
      nsmul G (m + n) x = G.add (nsmul G m x) (nsmul G n x)
  | 0, n, x => by
      rw [Nat.zero_add]
      exact (G.zero_add (nsmul G n x)).symm
  | m + 1, n, x => by
      rw [Nat.succ_add]
      change G.add x (nsmul G (m + n) x) = G.add (G.add x (nsmul G m x)) (nsmul G n x)
      rw [nsmul_add_nat G m n x, G.add_assoc]

private lemma nsmul_mul (G : AbGroup) :
    ∀ (k N : Nat) (x : G.carrier),
      nsmul G k (nsmul G N x) = nsmul G (k * N) x
  | 0, N, x => by
      rw [Nat.zero_mul]
      rfl
  | k + 1, N, x => by
      change G.add (nsmul G N x) (nsmul G k (nsmul G N x)) = nsmul G ((k + 1) * N) x
      rw [nsmul_mul G k N x, Nat.succ_mul, Nat.add_comm (k * N) N, nsmul_add_nat G N (k * N) x]

private lemma cyclic_nsmul_val (m : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (x : Fin m),
      (nsmul (cyclicAbGroup m hm) k x).val = (k * x.val) % m
  | 0, x => by
      rw [Nat.zero_mul, Nat.zero_mod]
      rfl
  | k + 1, x => by
      change (x.val + (nsmul (cyclicAbGroup m hm) k x).val) % m = ((k + 1) * x.val) % m
      rw [cyclic_nsmul_val m hm k x, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm (k * x.val) x.val]

private lemma part1 (C : CoarseModuliPic) (N : Nat) (hN : HasUniformStabBound C N)
    (L : C.PicStack.carrier) :
    ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
      ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M := by
  have htriv : ∀ x : C.Point, (C.charMap x).toFun (nsmul C.PicStack N L) = (C.StabChar x).zero := by
    intro x
    rw [map_nsmul (C.charMap x) N L]
    exact hN.2 x ((C.charMap x).toFun L)
  rcases (C.descent_iff (nsmul C.PicStack N L)).mpr htriv with ⟨L_M, hLM⟩
  refine ⟨L_M, hLM, ?_⟩
  intro L_M' hLM'
  exact C.pullback_injective L_M' L_M (hLM'.trans hLM.symm)

private lemma m11Pic_hasBound12 : HasUniformStabBound m11Pic 12 := by
  refine ⟨by decide, ?_⟩
  intro b χ
  cases b with
  | true =>
    apply Fin.ext
    change (nsmul (cyclicAbGroup 4 (by decide)) 12 χ).val = 0
    rw [cyclic_nsmul_val 4 (by decide) 12 χ]
    omega
  | false =>
    apply Fin.ext
    change (nsmul (cyclicAbGroup 6 (by decide)) 12 χ).val = 0
    rw [cyclic_nsmul_val 6 (by decide) 12 χ]
    omega

end OMA.P_mo_288559

theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  open OMA.S_mo_288559 OMA.P_mo_288559 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact part1
  · intro C N hN
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a ha
        have h0 : C.pullback.toFun a = C.pullback.toFun C.PicM.zero := ha.trans C.pullback.map_zero.symm
        have ha0 : a = C.PicM.zero := C.pullback_injective a C.PicM.zero h0
        refine ⟨1, by decide, ?_⟩
        rw [ha0]
        change C.PicM.add C.PicM.zero C.PicM.zero = C.PicM.zero
        exact C.PicM.zero_add C.PicM.zero
      · intro b
        rcases part1 C N hN b with ⟨L_M, hLM, _⟩
        exact ⟨N, hN.1, L_M, hLM⟩
    · intro L₁ L₂ M₁ M₂ h₁ h₂
      rw [C.pullback.map_add, h₁, h₂, nsmul_add]
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk0 hk12
      rintro ⟨L_M, hLM⟩
      have h1 : (0 : Nat) = (nsmul (cyclicAbGroup 12 (by decide)) k hodgeClassM11).val :=
        congrArg Fin.val hLM
      rw [cyclic_nsmul_val 12 (by decide) k hodgeClassM11] at h1
      change (0 : Nat) = (k * 1) % 12 at h1
      omega
    · refine ⟨PUnit.unit, ?_⟩
      apply Fin.ext
      change (0 : Nat) = (nsmul (cyclicAbGroup 12 (by decide)) 12 hodgeClassM11).val
      rw [cyclic_nsmul_val 12 (by decide) 12 hodgeClassM11]
      rfl
    · refine ⟨?_, ?_⟩
      · intro a _
        exact ⟨1, by decide, rfl⟩
      · intro b
        rcases part1 m11Pic 12 m11Pic_hasBound12 b with ⟨L_M, hLM, _⟩
        exact ⟨12, by decide, L_M, hLM⟩
  · intro C S N L_M L hLM k
    have hpow : C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L := by
      rw [map_nsmul C.pullback k L_M, hLM, nsmul_mul]
    refine ⟨hpow, ?_⟩
    have hbij : Bijection (S.H0M (nsmul C.PicM k L_M))
        (S.H0Stack (C.pullback.toFun (nsmul C.PicM k L_M))) :=
      S.secPullback (nsmul C.PicM k L_M)
    rw [hpow] at hbij
    exact ⟨hbij⟩
