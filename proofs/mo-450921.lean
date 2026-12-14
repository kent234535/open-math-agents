import OMAStatements.S_mo_450921

namespace OMA.P_mo_450921

open OMA.S_mo_450921
open Nat.Partrec (Code)

private lemma lt_of_testBit_true {m q : ℕ} (h : m.testBit q = true) : q < m := by
  have hpow : 2 ^ q ≤ m := by
    by_contra hlt
    have hm : m < 2 ^ q := Nat.lt_of_not_ge hlt
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hm] at h
    simp at h
  exact lt_of_lt_of_le Nat.lt_two_pow_self hpow

private lemma oracleValid_zero (O : Set ℕ) : OracleValid O 0 := by
  refine ⟨fun _ hq => ?_, fun _ hq => ?_⟩ <;> simp at hq

private lemma oracleValid_neg_singleton (O : Set ℕ) (q : ℕ) :
    OracleValid O (Nat.pair 0 (2 ^ q)) ↔ q ∉ O := by
  refine ⟨fun ⟨_, hneg⟩ => ?_, fun hq => ⟨fun _ hr => ?_, fun r hr => ?_⟩⟩
  · have hbit : (Nat.pair 0 (2 ^ q)).unpair.2.testBit q = true := by simp
    exact hneg q hbit
  · simp at hr
  · rw [Nat.unpair_pair, Nat.testBit_two_pow, decide_eq_true_eq] at hr
    rwa [← hr]

private lemma oracleValid_bound (O : Set ℕ) (t : ℕ) :
    OracleValid O t ↔
      (∀ q < t.unpair.1, t.unpair.1.testBit q = true → q ∈ O) ∧
      (∀ q < t.unpair.2, t.unpair.2.testBit q = true → q ∉ O) := by
  refine ⟨fun ⟨hp, hn⟩ => ⟨fun q _ hq => hp q hq, fun q _ hq => hn q hq⟩,
    fun ⟨hp, hn⟩ => ⟨fun q hq => hp q (lt_of_testBit_true hq) hq,
      fun q hq => hn q (lt_of_testBit_true hq) hq⟩⟩

private lemma primrec_nat_pair2 : Primrec₂ Nat.pair :=
  Primrec.encode

private lemma computable_nat_pair2 : Computable₂ Nat.pair :=
  primrec_nat_pair2.to_comp

private lemma primrec_nat_unpair : Primrec Nat.unpair :=
  Primrec.pair (Primrec.nat_iff.mpr Nat.Primrec.left) (Primrec.nat_iff.mpr Nat.Primrec.right)

private lemma computable_nat_unpair : Computable Nat.unpair :=
  primrec_nat_unpair.to_comp

private lemma primrec_two_pow : Primrec (fun q : ℕ => 2 ^ q) := by
  have h : (fun q : ℕ => 2 ^ q) = fun q => q.rec 1 (fun _ ih => 2 * ih) := by
    ext q
    induction q with
    | zero => simp
    | succ q ih => simp [Nat.pow_succ, Nat.mul_comm, ih]
  rw [h]
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => 2 * p.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec (Primrec.const 1) hstep).comp Primrec.id Primrec.id

private lemma computable_isZero : Computable (fun n : ℕ => decide (n = 0)) := by
  have h : (fun n : ℕ => decide (n = 0)) = fun n => n.rec true (fun _ _ => false) := by
    ext n; cases n <;> simp
  rw [h]
  have hstep : Computable₂ (fun (_ : ℕ) (_ : ℕ × Bool) => false) :=
    Computable.const false
  exact Computable.nat_rec Computable.id (Computable.const true) hstep

private lemma computable_beq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a = g a)) := by
  have h : (fun a => decide (f a = g a)) =
      fun a => decide ((f a - g a) + (g a - f a) = 0) := by
    ext a
    simp only [decide_eq_decide]
    omega
  rw [h]
  exact computable_isZero.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_sub.to_comp.comp hf hg)
      (Primrec.nat_sub.to_comp.comp hg hf))

private lemma computable_ble {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a ≤ g a)) := by
  have h : (fun a => decide (f a ≤ g a)) = fun a => decide (f a - g a = 0) := by
    ext a
    simp only [Nat.sub_eq_zero_iff_le]
  rw [h]
  exact computable_isZero.comp (Primrec.nat_sub.to_comp.comp hf hg)

private lemma computable₂_testBit : Computable₂ Nat.testBit := by
  have h : (fun p : ℕ × ℕ => Nat.testBit p.1 p.2) =
      fun p : ℕ × ℕ => decide ((p.1 / 2 ^ p.2) % 2 = 1) := by
    ext ⟨n, q⟩
    exact Nat.testBit_eq_decide_div_mod_eq
  rw [Computable₂, h]
  exact computable_beq
    (Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp Computable.fst (primrec_two_pow.to_comp.comp Computable.snd))
      (Computable.const 2))
    (Computable.const 1)

private lemma computable_bool_not {α : Type*} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    Computable (fun x => !f x) := by
  have h : (fun x => !f x) = fun x => bif f x then false else true := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf (Computable.const false) (Computable.const true)

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x && g x) := by
  have h : (fun x => f x && g x) = fun x => bif f x then g x else false := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf hg (Computable.const false)

private lemma computable_bool_or {α : Type*} [Primcodable α] {f g : α → Bool} (hf : Computable f) (hg : Computable g) :
    Computable (fun x => f x || g x) := by
  have h : (fun x => f x || g x) = fun x => bif f x then true else g x := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf (Computable.const true) hg

private lemma code_ofNat_encode (c : Code) : Code.ofNatCode (Code.encodeCode c) = c := by
  rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq]
  exact Denumerable.ofNat_encode c

private lemma computable_ofNatCode : Computable Code.ofNatCode := by
  have h : Code.ofNatCode = Denumerable.ofNat Code := by
    ext n; rw [Code.ofNatCode_eq]
  rw [h]
  exact (Primrec.ofNat Code).to_comp

private lemma partrec_rfind_bool {g : ℕ → Bool} (hg : Computable g) :
    Nat.Partrec (fun a : ℕ => Nat.rfind (fun n => Part.some (g (Nat.pair a n)))) := by
  have hf : Nat.Partrec (fun p : ℕ => Part.some (if g p then 0 else 1)) := by
    have hcomp : Computable (fun p : ℕ => if g p then 0 else 1) := by
      have h : (fun p : ℕ => if g p then 0 else 1) = fun p => bif g p then 0 else 1 := by
        ext p; cases g p <;> rfl
      rw [h]
      exact Computable.cond hg (Computable.const 0) (Computable.const 1)
    exact Partrec.nat_iff.mp hcomp.partrec
  have hr := Nat.Partrec.rfind hf
  refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hr).of_eq fun a => ?_)
  congr 1
  ext n
  cases g (Nat.pair a n) <;> simp

private lemma computableSet_iff {B : Set ℕ} :
    ComputableSet B ↔ ∃ f : ℕ → Bool, Computable f ∧ ∀ x : ℕ, x ∈ B ↔ f x = true := by
  constructor
  · rintro ⟨c, hc⟩
    have hdom : ∀ x : ℕ, (c.eval x).Dom := by
      intro x
      by_cases hx : x ∈ B
      · exact ((hc x).1 hx).fst
      · exact ((hc x).2 hx).fst
    let f : ℕ → Bool := fun x => decide ((c.eval x).get (hdom x) = 0)
    have hf_part : Partrec (fun x : ℕ => (f x : Part Bool)) := by
      have hce : Partrec c.eval := Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c, rfl⟩)
      have hpred : Computable₂ (fun (_ : ℕ) (v : ℕ) => decide (v = 0)) :=
        computable_beq Computable.snd (Computable.const 0)
      have hmap : Partrec (fun x => Part.map (fun v : ℕ => decide (v = 0)) (c.eval x)) :=
        hce.map hpred
      refine hmap.of_eq fun x => ?_
      ext b
      simp only [f]
      constructor
      · intro hb
        obtain ⟨v, hv, rfl⟩ := (Part.mem_map_iff (fun v : ℕ => decide (v = 0))).mp hb
        have hv' : v = (c.eval x).get (hdom x) := Part.mem_unique hv (Part.get_mem (hdom x))
        rw [hv']
        exact Part.mem_some_iff.mpr rfl
      · intro hb
        have hb' : b = decide ((c.eval x).get (hdom x) = 0) := Part.mem_some_iff.mp hb
        exact (Part.mem_map_iff (fun v : ℕ => decide (v = 0))).mpr
          ⟨(c.eval x).get (hdom x), Part.get_mem (hdom x), hb'.symm⟩
    refine ⟨f, hf_part, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h0 : 0 ∈ c.eval x := (hc x).1 hx
      have hget : (c.eval x).get (hdom x) = 0 := Part.mem_unique (Part.get_mem (hdom x)) h0
      simp [f, hget]
    · by_contra hnx
      have h1 : 1 ∈ c.eval x := (hc x).2 hnx
      have hget : (c.eval x).get (hdom x) = 1 := Part.mem_unique (Part.get_mem (hdom x)) h1
      simp [f, hget] at hx
  · rintro ⟨f, hf, hB⟩
    have hcomp : Computable (fun x : ℕ => if f x = true then 0 else 1) := by
      have h : (fun x : ℕ => if f x = true then 0 else 1) =
          fun x => bif f x then 0 else 1 := by
        ext x; cases f x <;> rfl
      rw [h]
      exact Computable.cond hf (Computable.const 0) (Computable.const 1)
    have hf' : Nat.Partrec (fun x : ℕ => Part.some (if f x = true then 0 else 1)) :=
      Partrec.nat_iff.mp hcomp.partrec
    obtain ⟨c, hc⟩ := Code.exists_code.mp hf'
    refine ⟨c, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rw [hc]
      simp [(hB x).mp hx]
    · have hfx : f x = false := by
        cases h : f x
        · rfl
        · exact absurd ((hB x).mpr h) hx
      rw [hc]
      simp [hfx]

private lemma computableSet_of_computable {B : Set ℕ} {f : ℕ → Bool}
    (hf : Computable f) (hB : ∀ x : ℕ, x ∈ B ↔ f x = true) : ComputableSet B :=
  computableSet_iff.mpr ⟨f, hf, hB⟩

private lemma computableSet_compl {B : Set ℕ} (hB : ComputableSet B) : ComputableSet Bᶜ := by
  obtain ⟨f, hf, h⟩ := computableSet_iff.mp hB
  refine computableSet_of_computable (computable_bool_not hf) fun x => ?_
  simp [h x]

private lemma computableSet_inter {A B : Set ℕ} (hA : ComputableSet A) (hB : ComputableSet B) :
    ComputableSet (A ∩ B) := by
  obtain ⟨f, hf, hfA⟩ := computableSet_iff.mp hA
  obtain ⟨g, hg, hgB⟩ := computableSet_iff.mp hB
  refine computableSet_of_computable (computable_bool_and hf hg) fun x => ?_
  simp [hfA x, hgB x]

private lemma computableSet_union {A B : Set ℕ} (hA : ComputableSet A) (hB : ComputableSet B) :
    ComputableSet (A ∪ B) := by
  obtain ⟨f, hf, hfA⟩ := computableSet_iff.mp hA
  obtain ⟨g, hg, hgB⟩ := computableSet_iff.mp hB
  refine computableSet_of_computable (computable_bool_or hf hg) fun x => ?_
  simp [hfA x, hgB x]

private lemma computableSet_preimage {A : Set ℕ} (hA : ComputableSet A)
    {f : ℕ → ℕ} (hf : Computable f) : ComputableSet {x : ℕ | f x ∈ A} := by
  obtain ⟨g, hg, hgA⟩ := computableSet_iff.mp hA
  refine computableSet_of_computable (hg.comp hf) fun x => ?_
  exact hgA (f x)

private lemma computableSet_bAll {A : Set ℕ} (hA : ComputableSet A)
    {b : ℕ → ℕ} (hb : Computable b) :
    ComputableSet {x : ℕ | ∀ q < b x, Nat.pair x q ∈ A} := by
  obtain ⟨g, hg, hgA⟩ := computableSet_iff.mp hA
  let step : ℕ × ℕ → Bool := fun p => Nat.rec (motive := fun _ => Bool) true (fun q ih => ih && g (Nat.pair p.1 q)) p.2
  have hrec : Computable step := by
    dsimp only [step]
    have hstep : Computable₂ (fun (p : ℕ × ℕ) (r : ℕ × Bool) => r.2 && g (Nat.pair p.1 r.1)) :=
      computable_bool_and
        (Computable.snd.comp (Computable.snd : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.2)))
        (hg.comp (computable_nat_pair2.comp
          (Computable.fst.comp (Computable.fst : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.1)))
          (Computable.fst.comp (Computable.snd : Computable (fun x : (ℕ × ℕ) × (ℕ × Bool) => x.2)))))
    exact Computable.nat_rec (Computable.snd : Computable (fun p : ℕ × ℕ => p.2))
      (Computable.const true) hstep
  refine computableSet_of_computable (hrec.comp ((Computable.id : Computable (fun x : ℕ => x)).pair hb)) fun x => ?_
  have hfold : ∀ k : ℕ, step (x, k) = true ↔ ∀ q < k, Nat.pair x q ∈ A := by
    intro k
    induction k with
    | zero => simp [step]
    | succ k ih =>
      simp only [step, Bool.and_eq_true, ih, hgA]
      constructor
      · rintro ⟨hk, hlast⟩ q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq' | rfl
        · exact hk q hq'
        · exact hlast
      · intro h
        exact ⟨fun q hq => h q (Nat.lt_succ_of_lt hq), h k (Nat.lt_succ_self k)⟩
  simpa using (hfold (b x)).symm

private lemma computableSet_bExists {A : Set ℕ} (hA : ComputableSet A)
    {b : ℕ → ℕ} (hb : Computable b) :
    ComputableSet {x : ℕ | ∃ q < b x, Nat.pair x q ∈ A} := by
  have hcompl : ComputableSet {x : ℕ | ∀ q < b x, Nat.pair x q ∈ Aᶜ} :=
    computableSet_bAll (computableSet_compl hA) hb
  have heq : {x : ℕ | ∃ q < b x, Nat.pair x q ∈ A} =
      {x : ℕ | ∀ q < b x, Nat.pair x q ∈ Aᶜ}ᶜ := by
    ext x
    simp
  rw [heq]
  exact computableSet_compl hcompl

private def getNth (w q : ℕ) : ℕ :=
  ((Encodable.decode (α := List ℕ) w).getD []).getD q 0

private lemma computable_getNth : Computable₂ getNth := by
  have h : (fun p : ℕ × ℕ => getNth p.1 p.2) =
      fun p : ℕ × ℕ => ((Encodable.decode (α := List ℕ) p.1).getD []).getD p.2 0 := rfl
  rw [Computable₂, h]
  refine (Primrec₂.comp (Primrec.list_getD 0) ?_ Primrec.snd).to_comp
  exact Primrec.option_getD.comp (Primrec.decode (α := List ℕ) |>.comp Primrec.fst)
    (Primrec.const [])

private lemma exists_encode_list (f : ℕ → ℕ) (b : ℕ) :
    ∃ w : ℕ, ∀ q < b, getNth w q = f q := by
  refine ⟨Encodable.encode (List.ofFn (fun i : Fin b => f i.1)), fun q hq => ?_⟩
  simp only [getNth, Encodable.encodek, Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hq, ↓reduceDIte]

private lemma sigma0Fin_preimage :
    ∀ (n : ℕ) {A : Set ℕ} {f : ℕ → ℕ},
      Sigma0Fin n A → Computable f → Sigma0Fin n {x : ℕ | f x ∈ A}
  | 0, _, _, hA, hf => computableSet_preimage hA hf
  | n + 1, _, f, ⟨B, hB, hAB⟩, hf => by
    refine ⟨{p : ℕ | Nat.pair (f p.unpair.1) p.unpair.2 ∈ B}, ?_, fun x => ?_⟩
    · have hcomp : Computable (fun p : ℕ => Nat.pair (f p.unpair.1) p.unpair.2) :=
        computable_nat_pair2.comp (hf.comp (Computable.fst.comp computable_nat_unpair))
          (Computable.snd.comp computable_nat_unpair)
      have heq : {p : ℕ | Nat.pair (f p.unpair.1) p.unpair.2 ∈ B}ᶜ =
          {p : ℕ | Nat.pair (f p.unpair.1) p.unpair.2 ∈ Bᶜ} := by
        ext p; simp
      rw [heq]
      exact sigma0Fin_preimage n hB hcomp
    · simp [hAB (f x)]

private lemma sigma0Fin_inter_union :
    ∀ (n : ℕ),
      (∀ {A B : Set ℕ}, Sigma0Fin n A → Sigma0Fin n B → Sigma0Fin n (A ∩ B)) ∧
      (∀ {A B : Set ℕ}, Sigma0Fin n A → Sigma0Fin n B → Sigma0Fin n (A ∪ B))
  | 0 => ⟨fun hA hB => computableSet_inter hA hB, fun hA hB => computableSet_union hA hB⟩
  | n + 1 => by
    obtain ⟨_, ih_union⟩ := sigma0Fin_inter_union n
    refine ⟨?_, ?_⟩
    · intro A B ⟨A₀, hA₀, hA⟩ ⟨B₀, hB₀, hB⟩
      refine ⟨{p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.1 ∈ A₀ ∧
          Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀}, ?_, fun x => ?_⟩
      · have heq : {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.1 ∈ A₀ ∧
            Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀}ᶜ =
            {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.1 ∈ A₀ᶜ} ∪
            {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀ᶜ} := by
          ext p
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
          tauto
        rw [heq]
        have hf1 : Computable (fun p : ℕ => Nat.pair p.unpair.1 p.unpair.2.unpair.1) :=
          computable_nat_pair2.comp (Computable.fst.comp computable_nat_unpair)
            (Computable.fst.comp (computable_nat_unpair.comp
              (Computable.snd.comp computable_nat_unpair)))
        have hf2 : Computable (fun p : ℕ => Nat.pair p.unpair.1 p.unpair.2.unpair.2) :=
          computable_nat_pair2.comp (Computable.fst.comp computable_nat_unpair)
            (Computable.snd.comp (computable_nat_unpair.comp
              (Computable.snd.comp computable_nat_unpair)))
        exact ih_union (sigma0Fin_preimage n hA₀ hf1) (sigma0Fin_preimage n hB₀ hf2)
      · simp only [Set.mem_inter_iff, hA x, hB x, Set.mem_ofPred_eq, Nat.unpair_pair]
        constructor
        · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
          exact ⟨Nat.pair y₁ y₂, by simpa using ⟨hy₁, hy₂⟩⟩
        · rintro ⟨y, hy₁, hy₂⟩
          exact ⟨⟨y.unpair.1, hy₁⟩, ⟨y.unpair.2, hy₂⟩⟩
    · intro A B ⟨A₀, hA₀, hA⟩ ⟨B₀, hB₀, hB⟩
      refine ⟨{p : ℕ | (p.unpair.2.unpair.1 = 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ A₀) ∨
          (p.unpair.2.unpair.1 ≠ 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀)}, ?_, fun x => ?_⟩
      · have heq : {p : ℕ | (p.unpair.2.unpair.1 = 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ A₀) ∨
            (p.unpair.2.unpair.1 ≠ 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀)}ᶜ =
            {p : ℕ | (p.unpair.2.unpair.1 = 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ A₀ᶜ) ∨
              (p.unpair.2.unpair.1 ≠ 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀ᶜ)} := by
          ext p
          by_cases h0 : p.unpair.2.unpair.1 = 0 <;> simp [h0]
        rw [heq]
        have heq2 : {p : ℕ | (p.unpair.2.unpair.1 = 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ A₀ᶜ) ∨
            (p.unpair.2.unpair.1 ≠ 0 ∧ Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀ᶜ)} =
            ({p : ℕ | p.unpair.2.unpair.1 = 0} ∩
              {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ A₀ᶜ}) ∪
            ({p : ℕ | p.unpair.2.unpair.1 ≠ 0} ∩
              {p : ℕ | Nat.pair p.unpair.1 p.unpair.2.unpair.2 ∈ B₀ᶜ}) := by
          ext p; simp
        rw [heq2]
        have hf : Computable (fun p : ℕ => Nat.pair p.unpair.1 p.unpair.2.unpair.2) :=
          computable_nat_pair2.comp (Computable.fst.comp computable_nat_unpair)
            (Computable.snd.comp (computable_nat_unpair.comp
              (Computable.snd.comp computable_nat_unpair)))
        have hc0 : Sigma0Fin n {p : ℕ | p.unpair.2.unpair.1 = 0} := by
          have h0 : ComputableSet {p : ℕ | p.unpair.2.unpair.1 = 0} :=
            computableSet_of_computable
              (computable_beq
                (Computable.fst.comp (computable_nat_unpair.comp
                  (Computable.snd.comp computable_nat_unpair)))
                (Computable.const 0))
              (fun p => by simp)
          exact sigma0Fin_mono_zero n h0
        have hc1 : Sigma0Fin n {p : ℕ | p.unpair.2.unpair.1 ≠ 0} := by
          have h1 : ComputableSet {p : ℕ | p.unpair.2.unpair.1 ≠ 0} :=
            computableSet_compl (computableSet_of_computable
              (computable_beq
                (Computable.fst.comp (computable_nat_unpair.comp
                  (Computable.snd.comp computable_nat_unpair)))
                (Computable.const 0))
              (fun p => by simp; rfl))
          exact sigma0Fin_mono_zero n h1
        exact ih_union
          ((sigma0Fin_inter_union n).1 hc0 (sigma0Fin_preimage n hA₀ hf))
          ((sigma0Fin_inter_union n).1 hc1 (sigma0Fin_preimage n hB₀ hf))
      · simp only [Set.mem_union, hA x, hB x, Set.mem_ofPred_eq, Nat.unpair_pair]
        constructor
        · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
          · exact ⟨Nat.pair 0 y, Or.inl ⟨by simp, by simpa using hy⟩⟩
          · exact ⟨Nat.pair 1 y, Or.inr ⟨by simp, by simpa using hy⟩⟩
        · rintro ⟨y, ⟨_, hy⟩ | ⟨_, hy⟩⟩
          · exact Or.inl ⟨y.unpair.2, hy⟩
          · exact Or.inr ⟨y.unpair.2, hy⟩
where
  sigma0Fin_mono_zero : ∀ (m : ℕ) {S : Set ℕ}, ComputableSet S → Sigma0Fin m S
    | 0, _, hS => hS
    | m + 1, S, hS => by
      refine ⟨{p : ℕ | p.unpair.1 ∈ S}, ?_, fun x => ?_⟩
      · have heq : {p : ℕ | p.unpair.1 ∈ S}ᶜ = {p : ℕ | p.unpair.1 ∈ Sᶜ} := by ext p; simp
        rw [heq]
        exact sigma0Fin_mono_zero m (computableSet_preimage (computableSet_compl hS)
          (Computable.fst.comp computable_nat_unpair))
      · simp

private lemma sigma0Fin_inter {n : ℕ} {A B : Set ℕ}
    (hA : Sigma0Fin n A) (hB : Sigma0Fin n B) : Sigma0Fin n (A ∩ B) :=
  (sigma0Fin_inter_union n).1 hA hB

private lemma sigma0Fin_union {n : ℕ} {A B : Set ℕ}
    (hA : Sigma0Fin n A) (hB : Sigma0Fin n B) : Sigma0Fin n (A ∪ B) :=
  (sigma0Fin_inter_union n).2 hA hB

private lemma sigma0Fin_mono :
    ∀ (n : ℕ) {B : Set ℕ},
      (Sigma0Fin n B → Sigma0Fin (n + 1) B) ∧
      (Sigma0Fin n B → Sigma0Fin (n + 1) Bᶜ)
  | 0, B => by
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · refine ⟨{p : ℕ | p.unpair.1 ∈ B}, ?_, fun x => by simp⟩
      have heq : {p : ℕ | p.unpair.1 ∈ B}ᶜ = {p : ℕ | p.unpair.1 ∈ Bᶜ} := by ext p; simp
      rw [heq]
      exact computableSet_preimage (computableSet_compl hB) (Computable.fst.comp computable_nat_unpair)
    · refine ⟨{p : ℕ | p.unpair.1 ∈ Bᶜ}, ?_, fun x => by simp⟩
      have heq : {p : ℕ | p.unpair.1 ∈ Bᶜ}ᶜ = {p : ℕ | p.unpair.1 ∈ B} := by ext p; simp
      rw [heq]
      exact computableSet_preimage hB (Computable.fst.comp computable_nat_unpair)
  | n + 1, B => by
    refine ⟨fun ⟨A, hA, hB⟩ => ?_, fun hB => ?_⟩
    · exact ⟨A, (sigma0Fin_mono n).1 hA, hB⟩
    · refine ⟨{p : ℕ | p.unpair.1 ∈ Bᶜ}, ?_, fun x => by simp⟩
      have heq : {p : ℕ | p.unpair.1 ∈ Bᶜ}ᶜ = {p : ℕ | p.unpair.1 ∈ B} := by ext p; simp
      rw [heq]
      exact sigma0Fin_preimage (n + 1) hB (Computable.fst.comp computable_nat_unpair)

private lemma sigma0Fin_bAll_bExists :
    ∀ (n : ℕ),
      (∀ {A : Set ℕ} {b : ℕ → ℕ}, Sigma0Fin n A → Computable b →
        Sigma0Fin n {x : ℕ | ∀ q < b x, Nat.pair x q ∈ A}) ∧
      (∀ {A : Set ℕ} {b : ℕ → ℕ}, Sigma0Fin n A → Computable b →
        Sigma0Fin n {x : ℕ | ∃ q < b x, Nat.pair x q ∈ A})
  | 0 => ⟨fun hA hb => computableSet_bAll hA hb, fun hA hb => computableSet_bExists hA hb⟩
  | n + 1 => by
    obtain ⟨_, ih_ex⟩ := sigma0Fin_bAll_bExists n
    refine ⟨?_, ?_⟩
    · intro A b ⟨A₀, hA₀, hA⟩ hb
      refine ⟨{p : ℕ | ∀ q < b p.unpair.1,
          Nat.pair (Nat.pair p.unpair.1 q) (getNth p.unpair.2 q) ∈ A₀}, ?_, fun x => ?_⟩
      · have heq : {p : ℕ | ∀ q < b p.unpair.1,
            Nat.pair (Nat.pair p.unpair.1 q) (getNth p.unpair.2 q) ∈ A₀}ᶜ =
            {p : ℕ | ∃ q < b p.unpair.1,
              Nat.pair p q ∈ {z : ℕ | Nat.pair (Nat.pair z.unpair.1.unpair.1 z.unpair.2)
                (getNth z.unpair.1.unpair.2 z.unpair.2) ∈ A₀ᶜ}} := by
          ext p; simp
        rw [heq]
        have hcomp : Computable (fun z : ℕ =>
            Nat.pair (Nat.pair z.unpair.1.unpair.1 z.unpair.2)
              (getNth z.unpair.1.unpair.2 z.unpair.2)) :=
          computable_nat_pair2.comp
            (computable_nat_pair2.comp
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.fst.comp computable_nat_unpair)))
              (Computable.snd.comp computable_nat_unpair))
            (computable_getNth.comp
              (Computable.snd.comp (computable_nat_unpair.comp
                (Computable.fst.comp computable_nat_unpair)))
              (Computable.snd.comp computable_nat_unpair))
        exact ih_ex (sigma0Fin_preimage n hA₀ hcomp) (hb.comp (Computable.fst.comp computable_nat_unpair))
      · simp only [Set.mem_ofPred_eq, Nat.unpair_pair, hA]
        constructor
        · intro h
          choose f hf using h
          obtain ⟨w, hw⟩ := exists_encode_list (fun q => if hq : q < b x then f q hq else 0) (b x)
          refine ⟨w, fun q hq => ?_⟩
          rw [hw q hq, dif_pos hq]
          exact hf q hq
        · rintro ⟨w, hw⟩ q hq
          exact ⟨getNth w q, hw q hq⟩
    · intro A b ⟨A₀, hA₀, hA⟩ hb
      refine ⟨{p : ℕ | p.unpair.2.unpair.1 < b p.unpair.1 ∧
          Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2 ∈ A₀}, ?_, fun x => ?_⟩
      · have heq : {p : ℕ | p.unpair.2.unpair.1 < b p.unpair.1 ∧
            Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2 ∈ A₀}ᶜ =
            {p : ℕ | b p.unpair.1 ≤ p.unpair.2.unpair.1} ∪
            {p : ℕ | Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1)
              p.unpair.2.unpair.2 ∈ A₀ᶜ} := by
          ext p
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
          by_cases hlt : (Nat.unpair (Nat.unpair p).2).1 < b (Nat.unpair p).1
          · simp [hlt, not_le_of_gt hlt]
          · simp [hlt, Nat.le_of_not_lt hlt]
        rw [heq]
        have hlt : ComputableSet {p : ℕ | b p.unpair.1 ≤ p.unpair.2.unpair.1} :=
          computableSet_of_computable
            (computable_ble (hb.comp (Computable.fst.comp computable_nat_unpair))
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.snd.comp computable_nat_unpair))))
            (fun p => by simp)
        have hcomp : Computable (fun p : ℕ =>
            Nat.pair (Nat.pair p.unpair.1 p.unpair.2.unpair.1) p.unpair.2.unpair.2) :=
          computable_nat_pair2.comp
            (computable_nat_pair2.comp (Computable.fst.comp computable_nat_unpair)
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.snd.comp computable_nat_unpair))))
            (Computable.snd.comp (computable_nat_unpair.comp
              (Computable.snd.comp computable_nat_unpair)))
        exact sigma0Fin_union (sigma0Fin_mono_zero_aux n hlt) (sigma0Fin_preimage n hA₀ hcomp)
      · simp only [Set.mem_ofPred_eq, Nat.unpair_pair, hA]
        constructor
        · rintro ⟨q, hq, y, hy⟩
          exact ⟨Nat.pair q y, by simpa using ⟨hq, hy⟩⟩
        · rintro ⟨y, hq, hy⟩
          exact ⟨y.unpair.1, hq, y.unpair.2, hy⟩
where
  sigma0Fin_mono_zero_aux : ∀ (m : ℕ) {S : Set ℕ}, ComputableSet S → Sigma0Fin m S
    | 0, _, hS => hS
    | m + 1, _, hS => (sigma0Fin_mono m).1 (sigma0Fin_mono_zero_aux m hS)

private lemma turingJump_reIn (O : Set ℕ) : REIn O (turingJump O) := by
  have hf : Nat.Partrec (fun p : ℕ =>
      (Code.ofNatCode p.unpair.1.unpair.1).eval (Nat.pair p.unpair.1.unpair.2 p.unpair.2)) := by
    have hev : Partrec (fun a : Code × ℕ => a.1.eval a.2) := Code.eval_part
    have hc : Computable (fun p : ℕ => Code.ofNatCode p.unpair.1.unpair.1) :=
      computable_ofNatCode.comp
        (Computable.fst.comp (computable_nat_unpair.comp
          (Computable.fst.comp computable_nat_unpair)))
    have ha : Computable (fun p : ℕ => Nat.pair p.unpair.1.unpair.2 p.unpair.2) :=
      computable_nat_pair2.comp
        (Computable.snd.comp (computable_nat_unpair.comp
          (Computable.fst.comp computable_nat_unpair)))
        (Computable.snd.comp computable_nat_unpair)
    exact Partrec.nat_iff.mp (hev.comp (hc.pair ha))
  obtain ⟨u, hu⟩ := Code.exists_code.mp hf
  refine ⟨u, fun x => ?_⟩
  simp only [turingJump, Set.mem_ofPred_eq, hu, Nat.unpair_pair]

private lemma reIn_iff_one_red (O B : Set ℕ) :
    REIn O B ↔ ∃ f : ℕ → ℕ, Computable f ∧ ∀ x : ℕ, x ∈ B ↔ f x ∈ turingJump O := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => Nat.pair (Code.encodeCode c) x,
      computable_nat_pair2.comp (Computable.const _) Computable.id, fun x => ?_⟩
    rw [hc x]
    simp [turingJump, code_ofNat_encode]
  · rintro ⟨f, hf, hB⟩
    have hp : Nat.Partrec (fun p : ℕ =>
        (Code.ofNatCode (f p.unpair.1).unpair.1).eval
          (Nat.pair (f p.unpair.1).unpair.2 p.unpair.2)) := by
      have hev : Partrec (fun a : Code × ℕ => a.1.eval a.2) := Code.eval_part
      have hc : Computable (fun p : ℕ => Code.ofNatCode (f p.unpair.1).unpair.1) :=
        computable_ofNatCode.comp
          (Computable.fst.comp (computable_nat_unpair.comp
            (hf.comp (Computable.fst.comp computable_nat_unpair))))
      have ha : Computable (fun p : ℕ => Nat.pair (f p.unpair.1).unpair.2 p.unpair.2) :=
        computable_nat_pair2.comp
          (Computable.snd.comp (computable_nat_unpair.comp
            (hf.comp (Computable.fst.comp computable_nat_unpair))))
          (Computable.snd.comp computable_nat_unpair)
      exact Partrec.nat_iff.mp (hev.comp (hc.pair ha))
    obtain ⟨c, hc⟩ := Code.exists_code.mp hp
    refine ⟨c, fun x => ?_⟩
    rw [hB x]
    simp [turingJump, hc]

private lemma finite_post :
    ∀ (n : ℕ) (B : Set ℕ), Sigma0Fin (n + 1) B ↔ REIn (iterJump n) B
  | 0, B => by
    constructor
    · rintro ⟨A, hA, hB⟩
      have hAc : ComputableSet A := by
        have : Aᶜᶜ = A := compl_compl A
        rw [← this]
        exact computableSet_compl hA
      obtain ⟨g, hg, hgA⟩ := computableSet_iff.mp hAc
      have hpart : Nat.Partrec (fun p : ℕ =>
          Nat.rfind fun y => Part.some (g (Nat.pair p.unpair.1 y))) := by
        have hcomp : Computable (fun q : ℕ => g (Nat.pair q.unpair.1.unpair.1 q.unpair.2)) :=
          hg.comp (computable_nat_pair2.comp
            (Computable.fst.comp (computable_nat_unpair.comp
              (Computable.fst.comp computable_nat_unpair)))
            (Computable.snd.comp computable_nat_unpair))
        have hr := partrec_rfind_bool hcomp
        refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hr).of_eq fun p => ?_)
        congr 1
        ext y
        simp
      obtain ⟨c, hc⟩ := Code.exists_code.mp hpart
      refine ⟨c, fun x => ?_⟩
      rw [hB x]
      constructor
      · rintro ⟨y, hy⟩
        classical
        have hex : ∃ y, g (Nat.pair x y) = true := ⟨y, (hgA _).mp hy⟩
        let y₀ := Nat.find hex
        refine ⟨0, oracleValid_zero ∅, ?_⟩
        rw [hc]
        refine Part.dom_iff_mem.mpr ⟨y₀, Nat.mem_rfind.mpr ⟨?_, ?_⟩⟩
        · simp only [Nat.unpair_pair, Part.mem_some_iff]
          exact (Nat.find_spec hex).symm
        · intro m hm
          simp only [Nat.unpair_pair, Part.mem_some_iff]
          exact (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm
      · rintro ⟨t, _, hdom⟩
        rw [hc] at hdom
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
        have hy1 := (Nat.mem_rfind.mp hy).1
        simp only [Nat.unpair_pair, Part.mem_some_iff] at hy1
        exact ⟨y, (hgA _).mpr hy1.symm⟩
    · rintro ⟨c, hc⟩
      let A : Set ℕ := {p : ℕ |
        p.unpair.2.unpair.1.unpair.1 = 0 ∧
        (Code.evaln p.unpair.2.unpair.2 c (Nat.pair p.unpair.1 p.unpair.2.unpair.1)).isSome = true}
      have hA : ComputableSet A := by
        have h0 : ComputableSet {p : ℕ | p.unpair.2.unpair.1.unpair.1 = 0} :=
          computableSet_of_computable
            (computable_beq
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.fst.comp (computable_nat_unpair.comp
                  (Computable.snd.comp computable_nat_unpair)))))
              (Computable.const 0))
            (fun p => by simp)
        have h1 : ComputableSet {p : ℕ |
            (Code.evaln p.unpair.2.unpair.2 c (Nat.pair p.unpair.1 p.unpair.2.unpair.1)).isSome = true} := by
          have heval : Primrec (fun p : ℕ =>
              (Code.evaln p.unpair.2.unpair.2 c (Nat.pair p.unpair.1 p.unpair.2.unpair.1)).isSome) :=
            Primrec.option_isSome.comp (Code.primrec_evaln.comp
              ((Primrec.pair (Primrec.snd.comp (primrec_nat_unpair.comp (Primrec.snd.comp primrec_nat_unpair)))
                (Primrec.const c)).pair
                (primrec_nat_pair2.comp (Primrec.fst.comp primrec_nat_unpair)
                  (Primrec.fst.comp (primrec_nat_unpair.comp (Primrec.snd.comp primrec_nat_unpair))))))
          exact computableSet_of_computable heval.to_comp (fun p => by simp)
        exact computableSet_inter h0 h1
      refine ⟨A, computableSet_compl hA, fun x => ?_⟩
      rw [hc x]
      constructor
      · rintro ⟨t, ht, hdom⟩
        obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨k, hk⟩ := Code.evaln_complete.mp hv
        have ht0 : t.unpair.1 = 0 := by
          by_contra hne
          have hbit : ∃ q, t.unpair.1.testBit q = true := by
            by_contra hno
            push Not at hno
            apply hne
            apply Nat.eq_of_testBit_eq
            intro q
            cases hq : t.unpair.1.testBit q
            · simp
            · exact absurd hq (hno q)
          obtain ⟨q, hq⟩ := hbit
          exact ht.1 q hq
        refine ⟨Nat.pair t k, ?_⟩
        simp only [A, Set.mem_ofPred_eq, Nat.unpair_pair]
        exact ⟨ht0, Option.isSome_iff_exists.mpr ⟨v, hk⟩⟩
      · rintro ⟨y, hy0, hsome⟩
        simp only [Nat.unpair_pair] at hy0 hsome
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        refine ⟨y.unpair.1, ⟨fun _ hq => by simp [hy0] at hq, fun _ _ h => h⟩, ?_⟩
        exact Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩
  | n + 1, B => by
    have ih := finite_post n
    constructor
    · rintro ⟨A, hA, hB⟩
      obtain ⟨c, hc⟩ := (ih Aᶜ).mp hA
      let e := Code.encodeCode c
      have hpart : Nat.Partrec (fun p : ℕ =>
          if p.unpair.2.unpair.1 = 0 ∧
              ∃ y ≤ p.unpair.2.unpair.2,
                p.unpair.2.unpair.2 = 2 ^ Nat.pair e (Nat.pair p.unpair.1 y)
          then Part.some 0 else Part.none) := by
        have hset : ComputableSet {p : ℕ |
            p.unpair.2.unpair.1 = 0 ∧
            ∃ y ≤ p.unpair.2.unpair.2,
              p.unpair.2.unpair.2 = 2 ^ Nat.pair e (Nat.pair p.unpair.1 y)} := by
          have h0 : ComputableSet {p : ℕ | p.unpair.2.unpair.1 = 0} :=
            computableSet_of_computable
              (computable_beq
                (Computable.fst.comp (computable_nat_unpair.comp
                  (Computable.snd.comp computable_nat_unpair)))
                (Computable.const 0))
              (fun p => by simp)
          have h1 : ComputableSet {z : ℕ | z.unpair.1.unpair.2.unpair.2 =
              2 ^ Nat.pair e (Nat.pair z.unpair.1.unpair.1 z.unpair.2)} :=
            computableSet_of_computable
              (computable_beq
                (Computable.snd.comp (computable_nat_unpair.comp
                  (Computable.snd.comp (computable_nat_unpair.comp
                    (Computable.fst.comp computable_nat_unpair)))))
                (primrec_two_pow.to_comp.comp (computable_nat_pair2.comp
                  (Computable.const e)
                  (computable_nat_pair2.comp
                    (Computable.fst.comp (computable_nat_unpair.comp
                      (Computable.fst.comp computable_nat_unpair)))
                    (Computable.snd.comp computable_nat_unpair)))))
              (fun z => by simp)
          have hb := computableSet_bExists h1
            (Computable.succ.comp (Computable.snd.comp (computable_nat_unpair.comp
              (Computable.snd.comp computable_nat_unpair))))
          have heq : {p : ℕ | p.unpair.2.unpair.1 = 0 ∧
              ∃ y ≤ p.unpair.2.unpair.2,
                p.unpair.2.unpair.2 = 2 ^ Nat.pair e (Nat.pair p.unpair.1 y)} =
              {p : ℕ | p.unpair.2.unpair.1 = 0} ∩
              {p : ℕ | ∃ y < p.unpair.2.unpair.2 + 1,
                Nat.pair p y ∈ {z : ℕ | z.unpair.1.unpair.2.unpair.2 =
                  2 ^ Nat.pair e (Nat.pair z.unpair.1.unpair.1 z.unpair.2)}} := by
            ext p; simp [Nat.lt_succ_iff]
          rw [heq]
          exact computableSet_inter h0 hb
        obtain ⟨f, hf, hf_eq⟩ := computableSet_iff.mp hset
        have hpart' : Nat.Partrec (fun p : ℕ => Nat.rfind (fun _ => Part.some (f p))) := by
          have hcomp : Computable (fun q : ℕ => f q.unpair.1) :=
            hf.comp (Computable.fst.comp computable_nat_unpair)
          have hr := partrec_rfind_bool hcomp
          refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hr).of_eq fun p => ?_)
          congr 1; ext _; simp
        refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hpart').of_eq fun p => ?_)
        ext v
        have hiff := hf_eq p
        simp only [Set.mem_ofPred_eq] at hiff
        by_cases hp : p.unpair.2.unpair.1 = 0 ∧
            ∃ y ≤ p.unpair.2.unpair.2,
              p.unpair.2.unpair.2 = 2 ^ Nat.pair e (Nat.pair p.unpair.1 y)
        · have hfp : f p = true := hiff.mp hp
          rw [if_pos hp, Part.mem_some_iff, @Nat.mem_rfind (fun _ => Part.some (f p)) v]
          simp only [Part.mem_some_iff, hfp]
          constructor
          · rintro ⟨_, hm⟩
            cases v with
            | zero => rfl
            | succ v => exact absurd (hm (Nat.zero_lt_succ v)) Bool.false_ne_true
          · rintro rfl
            exact ⟨trivial, fun hm => absurd hm (Nat.not_lt_zero _)⟩
        · have hfp : f p = false := by
            cases h : f p
            · rfl
            · exact absurd (hiff.mpr h) hp
          rw [if_neg hp, @Nat.mem_rfind (fun _ => Part.some (f p)) v]
          simp only [Part.mem_some_iff, hfp]
          constructor <;> simp
      obtain ⟨c', hc'⟩ := Code.exists_code.mp hpart
      refine ⟨c', fun x => ?_⟩
      rw [hB x]
      constructor
      · rintro ⟨y, hy⟩
        have hnot : Nat.pair e (Nat.pair x y) ∉ iterJump (n + 1) := by
          intro hmem
          simp only [iterJump, turingJump, Set.mem_ofPred_eq, Nat.unpair_pair,
            e, code_ofNat_encode] at hmem
          exact ((hc (Nat.pair x y)).mpr hmem) hy
        refine ⟨Nat.pair 0 (2 ^ Nat.pair e (Nat.pair x y)),
          (oracleValid_neg_singleton _ _).mpr hnot, ?_⟩
        rw [hc']
        simp only [Nat.unpair_pair]
        have hy_le : y ≤ 2 ^ Nat.pair e (Nat.pair x y) := by
          calc y ≤ Nat.pair x y := Nat.right_le_pair x y
            _ ≤ Nat.pair e (Nat.pair x y) := Nat.right_le_pair _ _
            _ ≤ 2 ^ Nat.pair e (Nat.pair x y) := Nat.lt_two_pow_self.le
        rw [if_pos ⟨trivial, y, hy_le, rfl⟩]
        exact Part.dom_iff_mem.mpr ⟨0, Part.mem_some_iff.mpr rfl⟩
      · rintro ⟨t, ht, hdom⟩
        rw [hc'] at hdom
        simp only [Nat.unpair_pair] at hdom
        split_ifs at hdom with hcond
        · obtain ⟨ht0, y, _, hpow⟩ := hcond
          have hpair : t = Nat.pair 0 (2 ^ Nat.pair e (Nat.pair x y)) := by
            rw [← Nat.pair_unpair t, ht0, hpow]
          rw [hpair, oracleValid_neg_singleton] at ht
          have hnot_re : ¬ ∃ t', OracleValid (iterJump n) t' ∧ (c.eval (Nat.pair (Nat.pair x y) t')).Dom := by
            intro hre
            apply ht
            simp only [iterJump, turingJump, Set.mem_ofPred_eq, Nat.unpair_pair,
              e, code_ofNat_encode]
            exact hre
          have hnot_compl : Nat.pair x y ∉ Aᶜ := by
            rw [hc (Nat.pair x y)]
            exact hnot_re
          exact ⟨y, not_not.mp hnot_compl⟩
        · simp at hdom
    · rintro ⟨c, hc⟩
      have hjump_sig : Sigma0Fin (n + 1) (iterJump (n + 1)) :=
        (ih (iterJump (n + 1))).mpr (turingJump_reIn (iterJump n))
      obtain ⟨A₀, hA₀, hjump_eq⟩ := hjump_sig
      let R₁ : Set ℕ := {p : ℕ |
        (Code.evaln p.unpair.2.unpair.2.unpair.1 c
          (Nat.pair p.unpair.1 p.unpair.2.unpair.1)).isSome = true}
      let R₂ : Set ℕ := {p : ℕ |
        ∀ q < p.unpair.2.unpair.1.unpair.1,
          p.unpair.2.unpair.1.unpair.1.testBit q = true →
            Nat.pair q (getNth p.unpair.2.unpair.2.unpair.2 q) ∈ A₀}
      let R₃ : Set ℕ := {p : ℕ |
        ∀ q < p.unpair.2.unpair.1.unpair.2, ∀ y : ℕ,
          p.unpair.2.unpair.1.unpair.2.testBit q = true → Nat.pair q y ∉ A₀}
      have hR₁c : Sigma0Fin (n + 1) R₁ᶜ := by
        have hcomp : ComputableSet R₁ := by
          have hev : Primrec (fun p : ℕ =>
              (Code.evaln p.unpair.2.unpair.2.unpair.1 c
                (Nat.pair p.unpair.1 p.unpair.2.unpair.1)).isSome) :=
            Primrec.option_isSome.comp (Code.primrec_evaln.comp
              ((Primrec.pair (Primrec.fst.comp (primrec_nat_unpair.comp (Primrec.snd.comp
                (primrec_nat_unpair.comp (Primrec.snd.comp primrec_nat_unpair)))))
                (Primrec.const c)).pair
                (primrec_nat_pair2.comp (Primrec.fst.comp primrec_nat_unpair)
                  (Primrec.fst.comp (primrec_nat_unpair.comp (Primrec.snd.comp primrec_nat_unpair))))))
          exact computableSet_of_computable hev.to_comp (fun p => by simp [R₁])
        exact (sigma0Fin_mono n).2 (sigma0Fin_mono_zero_fin n hcomp)
      have hR₂c : Sigma0Fin (n + 1) R₂ᶜ := by
        have hR₂c_n : Sigma0Fin n R₂ᶜ := by
          have heq : R₂ᶜ = {p : ℕ | ∃ q < p.unpair.2.unpair.1.unpair.1,
              Nat.pair p q ∈ {z : ℕ |
                z.unpair.1.unpair.2.unpair.1.unpair.1.testBit z.unpair.2 = true ∧
                Nat.pair z.unpair.2 (getNth z.unpair.1.unpair.2.unpair.2.unpair.2 z.unpair.2) ∈ A₀ᶜ}} := by
            ext p; simp [R₂]
          rw [heq]
          have hbit : Sigma0Fin n {z : ℕ |
              z.unpair.1.unpair.2.unpair.1.unpair.1.testBit z.unpair.2 = true} :=
            sigma0Fin_mono_zero_fin n (computableSet_of_computable
              (computable₂_testBit.comp
                (Computable.fst.comp (computable_nat_unpair.comp
                  (Computable.fst.comp (computable_nat_unpair.comp
                    (Computable.snd.comp (computable_nat_unpair.comp
                      (Computable.fst.comp computable_nat_unpair)))))))
                (Computable.snd.comp computable_nat_unpair))
              (fun z => by simp))
          have hmem : Sigma0Fin n {z : ℕ |
              Nat.pair z.unpair.2 (getNth z.unpair.1.unpair.2.unpair.2.unpair.2 z.unpair.2) ∈ A₀ᶜ} :=
            sigma0Fin_preimage n hA₀ (computable_nat_pair2.comp
              (Computable.snd.comp computable_nat_unpair)
              (computable_getNth.comp
                (Computable.snd.comp (computable_nat_unpair.comp
                  (Computable.snd.comp (computable_nat_unpair.comp
                    (Computable.snd.comp (computable_nat_unpair.comp
                      (Computable.fst.comp computable_nat_unpair)))))))
                (Computable.snd.comp computable_nat_unpair)))
          exact (sigma0Fin_bAll_bExists n).2 (sigma0Fin_inter hbit hmem)
            (Computable.fst.comp (computable_nat_unpair.comp
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.snd.comp computable_nat_unpair)))))
        exact (sigma0Fin_mono n).1 hR₂c_n
      have hR₃c : Sigma0Fin (n + 1) R₃ᶜ := by
        let Q : Set ℕ := {z : ℕ | ∃ q < z.unpair.1.unpair.2.unpair.1.unpair.2,
          z.unpair.1.unpair.2.unpair.1.unpair.2.testBit q = true ∧
          Nat.pair q z.unpair.2 ∈ A₀}
        have hQc : Sigma0Fin n Qᶜ := by
          have heq : Qᶜ = {z : ℕ | ∀ q < z.unpair.1.unpair.2.unpair.1.unpair.2,
              Nat.pair z q ∈ {w : ℕ |
                w.unpair.1.unpair.1.unpair.2.unpair.1.unpair.2.testBit w.unpair.2 = false ∨
                Nat.pair w.unpair.2 w.unpair.1.unpair.2 ∈ A₀ᶜ}} := by
            ext z
            simp only [Q, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Nat.unpair_pair]
            constructor
            · intro h q hq
              by_cases hbit : z.unpair.1.unpair.2.unpair.1.unpair.2.testBit q = true
              · exact Or.inr (h q hq hbit)
              · exact Or.inl (Bool.eq_false_iff.mpr hbit)
            · intro h q hq hbit
              rcases h q hq with hfalse | hmem
              · simp [hbit] at hfalse
              · exact hmem
          rw [heq]
          have hbit : Sigma0Fin n {w : ℕ |
              w.unpair.1.unpair.1.unpair.2.unpair.1.unpair.2.testBit w.unpair.2 = false} :=
            sigma0Fin_mono_zero_fin n (computableSet_of_computable
              (computable_bool_not (computable₂_testBit.comp
                (Computable.snd.comp (computable_nat_unpair.comp
                  (Computable.fst.comp (computable_nat_unpair.comp
                    (Computable.snd.comp (computable_nat_unpair.comp
                      (Computable.fst.comp (computable_nat_unpair.comp
                        (Computable.fst.comp computable_nat_unpair)))))))))
                (Computable.snd.comp computable_nat_unpair)))
              (fun w => by simp))
          have hmem : Sigma0Fin n {w : ℕ | Nat.pair w.unpair.2 w.unpair.1.unpair.2 ∈ A₀ᶜ} :=
            sigma0Fin_preimage n hA₀ (computable_nat_pair2.comp
              (Computable.snd.comp computable_nat_unpair)
              (Computable.snd.comp (computable_nat_unpair.comp
                (Computable.fst.comp computable_nat_unpair))))
          exact (sigma0Fin_bAll_bExists n).1 (sigma0Fin_union hbit hmem)
            (Computable.snd.comp (computable_nat_unpair.comp
              (Computable.fst.comp (computable_nat_unpair.comp
                (Computable.snd.comp (computable_nat_unpair.comp
                  (Computable.fst.comp computable_nat_unpair)))))))
        refine ⟨Q, hQc, fun p => ?_⟩
        simp only [R₃, Q, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not, Nat.unpair_pair]
        constructor
        · rintro ⟨q, hq, y, hbit, hy⟩
          exact ⟨y, q, hq, hbit, hy⟩
        · rintro ⟨y, q, hq, hbit, hy⟩
          exact ⟨q, hq, y, hbit, hy⟩
      refine ⟨R₁ ∩ R₂ ∩ R₃, ?_, fun x => ?_⟩
      · have heq : (R₁ ∩ R₂ ∩ R₃)ᶜ = (R₁ᶜ ∪ R₂ᶜ) ∪ R₃ᶜ := by
          ext p
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]
          tauto
        rw [heq]
        exact sigma0Fin_union (sigma0Fin_union hR₁c hR₂c) hR₃c
      · rw [hc x]
        constructor
        · rintro ⟨t, ht, hdom⟩
          obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
          obtain ⟨k, hk⟩ := Code.evaln_complete.mp hv
          rw [oracleValid_bound] at ht
          have hpos : ∀ q < t.unpair.1, ∃ y, t.unpair.1.testBit q = true → Nat.pair q y ∈ A₀ := by
            intro q hq
            by_cases hbit : t.unpair.1.testBit q = true
            · obtain ⟨y, hy⟩ := (hjump_eq q).mp (ht.1 q hq hbit)
              exact ⟨y, fun _ => hy⟩
            · exact ⟨0, fun h => absurd h hbit⟩
          choose f hf using hpos
          obtain ⟨w, hw⟩ := exists_encode_list (fun q => if hq : q < t.unpair.1 then f q hq else 0) t.unpair.1
          refine ⟨Nat.pair t (Nat.pair k w), ?_⟩
          simp only [Set.mem_inter_iff, R₁, R₂, R₃, Set.mem_ofPred_eq, Nat.unpair_pair]
          refine ⟨⟨Option.isSome_iff_exists.mpr ⟨v, hk⟩, fun q hq hbit => ?_⟩,
            fun q hq y hbit hy => ?_⟩
          · rw [hw q hq, dif_pos hq]
            exact hf q hq hbit
          · exact ht.2 q hq hbit ((hjump_eq q).mpr ⟨y, hy⟩)
        · rintro ⟨u, ⟨hsome, hpos⟩, hneg⟩
          simp only [R₁, R₂, R₃, Set.mem_ofPred_eq, Nat.unpair_pair] at hsome hpos hneg
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
          refine ⟨u.unpair.1, ?_, Part.dom_iff_mem.mpr ⟨v, Code.evaln_sound hv⟩⟩
          rw [oracleValid_bound]
          refine ⟨fun q hq hbit => (hjump_eq q).mpr ⟨getNth u.unpair.2.unpair.2 q, hpos q hq hbit⟩,
            fun q hq hbit hq_mem => ?_⟩
          obtain ⟨y, hy⟩ := (hjump_eq q).mp hq_mem
          exact hneg q hq y hbit hy
where
  sigma0Fin_mono_zero_fin : ∀ (m : ℕ) {S : Set ℕ}, ComputableSet S → Sigma0Fin m S
    | 0, _, hS => hS
    | m + 1, _, hS => (sigma0Fin_mono m).1 (sigma0Fin_mono_zero_fin m hS)

private lemma transJump_ofNat : ∀ n : ℕ, transJump (OrdNot.ofNat n) = iterJump n
  | 0 => rfl
  | n + 1 => by simp [OrdNot.ofNat, transJump, iterJump, transJump_ofNat n]

private lemma compl_reIn (O : Set ℕ) : REIn O Oᶜ := by
  have hpart : Nat.Partrec (fun p : ℕ =>
      if p.unpair.2 = Nat.pair 0 (2 ^ p.unpair.1) then Part.some 0 else Part.none) := by
    have hcomp : ComputableSet {p : ℕ | p.unpair.2 = Nat.pair 0 (2 ^ p.unpair.1)} :=
      computableSet_of_computable
        (computable_beq (Computable.snd.comp computable_nat_unpair)
          (computable_nat_pair2.comp (Computable.const 0)
            (primrec_two_pow.to_comp.comp (Computable.fst.comp computable_nat_unpair))))
        (fun p => by simp)
    obtain ⟨f, hf, hf_eq⟩ := computableSet_iff.mp hcomp
    have hpart' : Nat.Partrec (fun p : ℕ => Nat.rfind (fun _ => Part.some (f p))) := by
      have hcomp' : Computable (fun q : ℕ => f q.unpair.1) :=
        hf.comp (Computable.fst.comp computable_nat_unpair)
      have hr := partrec_rfind_bool hcomp'
      refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hr).of_eq fun p => ?_)
      congr 1; ext _; simp
    refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hpart').of_eq fun p => ?_)
    ext v
    have hiff := hf_eq p
    simp only [Set.mem_ofPred_eq] at hiff
    by_cases hp : p.unpair.2 = Nat.pair 0 (2 ^ p.unpair.1)
    · have hfp : f p = true := hiff.mp hp
      rw [if_pos hp, Part.mem_some_iff, @Nat.mem_rfind (fun _ => Part.some (f p)) v]
      simp only [Part.mem_some_iff, hfp]
      constructor
      · rintro ⟨_, hm⟩
        cases v with
        | zero => rfl
        | succ v => exact absurd (hm (Nat.zero_lt_succ v)) Bool.false_ne_true
      · rintro rfl
        exact ⟨trivial, fun hm => absurd hm (Nat.not_lt_zero _)⟩
    · have hfp : f p = false := by
        cases h : f p
        · rfl
        · exact absurd (hiff.mpr h) hp
      rw [if_neg hp, @Nat.mem_rfind (fun _ => Part.some (f p)) v]
      simp only [Part.mem_some_iff, hfp]
      constructor <;> simp
  obtain ⟨c, hc⟩ := Code.exists_code.mp hpart
  refine ⟨c, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨Nat.pair 0 (2 ^ x), (oracleValid_neg_singleton O x).mpr hx, ?_⟩
    rw [hc]
    simp only [Nat.unpair_pair, ↓reduceIte]
    exact Part.dom_iff_mem.mpr ⟨0, Part.mem_some_iff.mpr rfl⟩
  · rintro ⟨t, ht, hdom⟩
    rw [hc] at hdom
    simp only [Nat.unpair_pair] at hdom
    split_ifs at hdom with hcond
    · rw [hcond, oracleValid_neg_singleton] at ht
      exact ht
    · simp at hdom

private lemma compl_jump_not_reIn (O : Set ℕ) : ¬ REIn O (turingJump O)ᶜ := by
  rintro ⟨c, hc⟩
  have hg : Nat.Partrec (fun p : ℕ => c.eval (Nat.pair (Nat.pair p.unpair.1 p.unpair.1) p.unpair.2)) := by
    have hev : Partrec c.eval := Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c, rfl⟩)
    have harg : Computable (fun p : ℕ => Nat.pair (Nat.pair p.unpair.1 p.unpair.1) p.unpair.2) :=
      computable_nat_pair2.comp
        (computable_nat_pair2.comp (Computable.fst.comp computable_nat_unpair)
          (Computable.fst.comp computable_nat_unpair))
        (Computable.snd.comp computable_nat_unpair)
    exact Partrec.nat_iff.mp (hev.comp harg)
  obtain ⟨d, hd⟩ := Code.exists_code.mp hg
  let x := Nat.pair (Code.encodeCode d) (Code.encodeCode d)
  have h1 : x ∈ turingJump O ↔ ∃ t : ℕ, OracleValid O t ∧ (c.eval (Nat.pair x t)).Dom := by
    simp only [x, turingJump, Set.mem_ofPred_eq, Nat.unpair_pair, code_ofNat_encode, hd]
  have h2 : x ∉ turingJump O ↔ ∃ t : ℕ, OracleValid O t ∧ (c.eval (Nat.pair x t)).Dom := hc x
  exact iff_not_self (h1.trans h2.symm)

private lemma primrec_omega_seq :
    Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 1 ih) n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => Nat.pair 1 p.2) :=
    primrec_nat_pair2.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec (Primrec.const 0) hstep).comp Primrec.id Primrec.id

private noncomputable def ωNot : OrdNot :=
  let c : Code := Classical.choose (Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_omega_seq.to_comp.partrec))
  OrdNot.lim (Code.encodeCode c) OrdNot.ofNat

private lemma ωNot_valid : ωNot.Valid := by
  dsimp [ωNot, OrdNot.Valid]
  intro n
  have hspec := Classical.choose_spec (Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_omega_seq.to_comp.partrec))
  rw [code_ofNat_encode, hspec]
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => simp [OrdNot.ofNat, OrdNot.code]
    | succ n ih =>
      simp only [OrdNot.ofNat, OrdNot.code]
      change Part.some (Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 1 ih) (n + 1)) =
        Part.some (Nat.pair 1 (OrdNot.ofNat n).code)
      have hrec : Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 1 ih) (n + 1) =
          Nat.pair 1 (Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 1 ih) n) := rfl
      rw [hrec]
      have ih' : Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 1 ih) n = (OrdNot.ofNat n).code :=
        Part.some_inj.mp ih
      rw [ih']
  · induction n with
    | zero => trivial
    | succ n ih => exact ih

private lemma primrec_addOmega_fn :
    Primrec (fun p : ℕ => Nat.rec (motive := fun _ => ℕ) p.unpair.1 (fun _ ih => Nat.pair 1 ih) p.unpair.2) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => Nat.pair 1 p.2) :=
    primrec_nat_pair2.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  exact Primrec.comp (Primrec.nat_rec (Primrec.fst.comp primrec_nat_unpair) hstep)
    (Primrec.id.pair (Primrec.snd.comp primrec_nat_unpair))

private noncomputable def addOmegaBaseCode : Code :=
  Classical.choose (Code.exists_code.mp (Partrec.nat_iff.mp primrec_addOmega_fn.to_comp.partrec))

private lemma addOmegaBaseCode_spec (p : ℕ) :
    addOmegaBaseCode.eval p =
      Part.some (p.unpair.2.rec p.unpair.1 (fun _ ih => Nat.pair 1 ih)) :=
  congrFun (Classical.choose_spec (Code.exists_code.mp
    (Partrec.nat_iff.mp primrec_addOmega_fn.to_comp.partrec))) p

private noncomputable def addOmegaCode (m : ℕ) : ℕ :=
  Code.encodeCode (Code.curry addOmegaBaseCode m)

private lemma computable_addOmegaCode : Computable addOmegaCode :=
  (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const addOmegaBaseCode) Primrec.id)).to_comp

private lemma addOmegaCode_spec (m n : ℕ) :
    (Code.ofNatCode (addOmegaCode m)).eval n = Part.some (Nat.iterate (Nat.pair 1) n m) := by
  change (Code.ofNatCode (Code.encodeCode (Code.curry addOmegaBaseCode m))).eval n = _
  rw [code_ofNat_encode, Code.eval_curry, addOmegaBaseCode_spec, Nat.unpair_pair]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih]

private noncomputable def addOmega (a : OrdNot) : OrdNot :=
  OrdNot.lim (addOmegaCode a.code) (fun n => Nat.iterate OrdNot.succ n a)

private lemma addOmega_valid {a : OrdNot} (ha : a.Valid) : (addOmega a).Valid := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [addOmegaCode_spec]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih]
      rfl
  · induction n with
    | zero => exact ha
    | succ n ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      exact ih

private noncomputable def sqSeqFn (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 2 (addOmegaCode ih)) (n + 1)

private lemma computable_sqSeqFn : Computable sqSeqFn := by
  have h : sqSeqFn = fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => Nat.pair 2 (addOmegaCode ih)) (Nat.succ n) := rfl
  rw [h]
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => Nat.pair 2 (addOmegaCode p.2)) :=
    computable_nat_pair2.comp (Computable.const 2)
      (computable_addOmegaCode.comp (Computable.snd.comp Computable.snd))
  exact Computable.nat_rec (Computable.succ.comp (Computable.id : Computable (fun n : ℕ => n)))
    (Computable.const 0) hstep

private noncomputable def ωSqNot : OrdNot :=
  let c : Code := Classical.choose (Code.exists_code.mp
    (Partrec.nat_iff.mp computable_sqSeqFn.partrec))
  OrdNot.lim (Code.encodeCode c) (fun n => Nat.iterate addOmega (n + 1) OrdNot.zero)

private lemma ωSqNot_valid : ωSqNot.Valid := by
  dsimp [ωSqNot, OrdNot.Valid]
  intro n
  have hspec := Classical.choose_spec (Code.exists_code.mp
    (Partrec.nat_iff.mp computable_sqSeqFn.partrec))
  rw [code_ofNat_encode, hspec]
  refine ⟨?_, ?_⟩
  · change Part.some (sqSeqFn n) = Part.some (Nat.iterate addOmega (n + 1) OrdNot.zero).code
    congr 1
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      change Nat.pair 2 (addOmegaCode (sqSeqFn n)) =
        Nat.pair 2 (addOmegaCode (addOmega (addOmega^[n] OrdNot.zero)).code)
      rw [show sqSeqFn n = (addOmega (addOmega^[n] OrdNot.zero)).code by simpa [Function.iterate_succ_apply'] using ih]
  · suffices h : ∀ k : ℕ, (Nat.iterate addOmega k OrdNot.zero).Valid from h (n + 1)
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact addOmega_valid ih

private theorem main_proof : type_of% @OMA.S_mo_450921.main := by
  refine ⟨finite_post, transJump_ofNat, ?_, ?_⟩
  · intro a
    exact ⟨turingJump_reIn (transJump a), reIn_iff_one_red (transJump a),
      compl_reIn (transJump (.succ a)), compl_jump_not_reIn (transJump a)⟩
  · refine ⟨ωNot, ωSqNot, ωNot_valid, ωSqNot_valid, ?_, ?_⟩
    · dsimp [ωNot]; exact ⟨_, OrdNot.ofNat, rfl, fun _ => rfl⟩
    · exact ⟨_, _, rfl⟩

end OMA.P_mo_450921

theorem OMA.solution : type_of% @OMA.S_mo_450921.main :=
  OMA.P_mo_450921.main_proof
