import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124881__k13

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def TARGET : Nat := 9129941932
def ALL36 : Nat := 68719476735
def rawWires : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def op (d : Bool) (a b : Nat) : Nat := bif d then a ||| b else a &&& b

theorem op_comm (d : Bool) (a b : Nat) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

theorem op_bit (d : Bool) (a b i : Nat) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]

theorem op_self (d : Bool) (a : Nat) : op d a a = a := by
  cases d <;> simp [op]

def Sol (m T : Nat) : Nat → Nat → Set Nat → Prop
  | 0, _, S => T ∈ S
  | q + 1, n, S => Sol m T q n S ∨
    (∃ n', n = n' + 1 ∧ ∃ a ∈ S, Sol m T q n' (insert (a ^^^ m) S)) ∨
    (∃ d : Bool, ∃ a ∈ S, ∃ b ∈ S, Sol m T q n (insert (op d a b) S))

theorem Sol_done {m T : Nat} {S : Set Nat} (h : T ∈ S) : ∀ q n, Sol m T q n S
  | 0, _ => h
  | q + 1, n => Or.inl (Sol_done h q n)

theorem Sol_mono {m T : Nat} : ∀ {q q' n n' : Nat} {S S' : Set Nat},
    Sol m T q n S → q ≤ q' → n ≤ n' → S ⊆ S' → Sol m T q' n' S'
  | 0, q', _, n', _, _, h, _, _, hs => Sol_done (hs h) q' n'
  | q + 1, q', n, n', S, S', h, hq, hn, hs => by
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    rcases h with h1 | ⟨m0, rfl, a, ha, h2⟩ | ⟨d, a, ha, b, hb, h3⟩
    · exact Or.inl (Sol_mono h1 (by omega) hn hs)
    · obtain ⟨m1, rfl⟩ : ∃ m1, n' = m1 + 1 := ⟨n' - 1, by omega⟩
      exact Or.inr (Or.inl ⟨m1, rfl, a, hs ha, Sol_mono h2 (by omega) (by omega) (Set.insert_subset_insert hs)⟩)
    · exact Or.inr (Or.inr ⟨d, a, hs ha, b, hs hb, Sol_mono h3 (by omega) hn (Set.insert_subset_insert hs)⟩)

def Live (m T : Nat) : Nat → Nat → Finset Nat → Prop
  | 0, t, S => t = 0 ∧ S = {T}
  | k + 1, t, S =>
    (∃ t', t = t' + 1 ∧ ∃ a U, S = insert a U ∧ Live m T k t' (insert (a ^^^ m) U)) ∨
    (∃ d : Bool, ∃ a b U, a ≠ b ∧ S = insert a (insert b U) ∧ Live m T k t (insert (op d a b) U))

theorem Live_t_le {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat}, Live m T k t S → t ≤ k
  | 0, _, _, ⟨ht, _⟩ => by omega
  | k + 1, _, _, Or.inl ⟨t', rfl, _, _, _, hl⟩ => by have := Live_t_le hl; omega
  | k + 1, _, _, Or.inr ⟨_, _, _, _, _, _, hl⟩ => by have := Live_t_le hl; omega

theorem Live_sol {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat}, Live m T k t S → Sol m T k t (S : Set Nat)
  | 0, _, _, ⟨_, rfl⟩ => by simp [Sol]
  | k + 1, _, _, Or.inl ⟨t', rfl, a, U, rfl, hl⟩ => by
    refine Or.inr (Or.inl ⟨t', rfl, a, by simp, Sol_mono (Live_sol hl) le_rfl le_rfl ?_⟩)
    intro x hx; simp at hx ⊢; tauto
  | k + 1, _, _, Or.inr ⟨d, a, b, U, _, rfl, hl⟩ => by
    refine Or.inr (Or.inr ⟨d, a, by simp, b, by simp, Sol_mono (Live_sol hl) le_rfl le_rfl ?_⟩)
    intro x hx; simp at hx ⊢; tauto

theorem Sol_live {m T : Nat} : ∀ {q n : Nat} {S : Set Nat},
    Sol m T q n S → ∃ k ≤ q, ∃ t ≤ n, ∃ S0 : Finset Nat, (S0 : Set Nat) ⊆ S ∧ Live m T k t S0
  | 0, n, S, h => ⟨0, le_rfl, 0, Nat.zero_le n, {T}, by simpa [Sol] using h, rfl, rfl⟩
  | q + 1, n, S, h => by
    rcases h with h1 | ⟨n', rfl, a, ha, h2⟩ | ⟨d, a, ha, b, hb, h3⟩
    · obtain ⟨k, hk, t, ht, S0, hs, hl⟩ := Sol_live h1
      exact ⟨k, by omega, t, ht, S0, hs, hl⟩
    · obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := Sol_live h2
      by_cases hg : a ^^^ m ∈ S1
      · refine ⟨k + 1, by omega, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, Or.inl ⟨t, rfl, a, S1.erase (a ^^^ m), rfl, by rwa [Finset.insert_erase hg]⟩⟩
        intro x hx; simp at hx
        rcases hx with rfl | ⟨h1, h2⟩
        · exact ha
        · exact (hs h1).resolve_left h2
      · exact ⟨k, by omega, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
    · obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := Sol_live h3
      by_cases hg : op d a b ∈ S1
      · by_cases hab : a = b
        · subst hab; rw [op_self] at hs
          exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
        · refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, Or.inr ⟨d, a, b, S1.erase (op d a b), hab, rfl, by rwa [Finset.insert_erase hg]⟩⟩
          intro x hx; simp at hx
          rcases hx with rfl | rfl | ⟨h1, h2⟩
          · exact ha
          · exact hb
          · exact (hs h1).resolve_left h2
      · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩

def C (m : Nat) (S : Set Nat) : Set Nat := S ∪ {0, m}
theorem sub_C (m : Nat) (S : Set Nat) : S ⊆ C m S := Set.subset_union_left
abbrev Cst (n x : Nat) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : Nat) (S : Finset Nat) : Set Nat := (fun x => x &&& n) '' (S : Set Nat)

def Un (m a : Nat) (S S' : Finset Nat) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (d : Bool) (a b : Nat) (S S' : Finset Nat) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U

theorem Un_live {m T a k t : Nat} {S S' : Finset Nat} (h : Un m a S S') (hl : Live m T k t S') :
    Live m T (k + 1) (t + 1) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact Or.inl ⟨t, rfl, a, U, rfl, hl⟩

theorem Bi_live {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : Live m T k t S') :
    Live m T (k + 1) t S := by
  obtain ⟨hab, U, rfl, rfl⟩ := h
  exact Or.inr ⟨d, a, b, U, hab, rfl, hl⟩

theorem Un_sub {m a : Nat} {S S' : Finset Nat} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩

theorem Bi_sub {a b : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]

def Min (m T k t : Nat) (S : Finset Nat) : Prop :=
  Live m T k t S ∧ ∀ q < k, ¬ Sol m T q t (C m S)

theorem Un_sol {m T a q n : Nat} {S S' : Finset Nat} (h : Un m a S S') (hs : Sol m T q n (C m S')) :
    Sol m T (q + 1) (n + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := Un_sub h
  refine Or.inr (Or.inl ⟨n, rfl, a, sub_C _ _ (by simpa using ha), Sol_mono hs le_rfl le_rfl ?_⟩)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)

theorem Bi_sol {m T a b q n : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hs : Sol m T q n (C m S')) :
    Sol m T (q + 1) n (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := Bi_sub h
  refine Or.inr (Or.inr ⟨d, a, sub_C _ _ (by simpa using ha), b, sub_C _ _ (by simpa using hb), Sol_mono hs le_rfl le_rfl ?_⟩)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)

theorem Un_min {m T a k t : Nat} {S S' : Finset Nat} (h : Un m a S S') (hl : Live m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (t + 1) (C m S)) : Min m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (Un_sol h hs)⟩

theorem Bi_min {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : Live m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q t (C m S)) : Min m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (Bi_sol h hs)⟩

theorem Un_fresh {m T a k t : Nat} {S S' : Finset Nat} (h : Un m a S S') (hl : Live m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q (t + 1) (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine Sol_mono (Live_sol hl) le_rfl (by omega) fun x hx => ?_
  have := (Un_sub h).2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'

theorem Bi_fresh {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : Live m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol m T q t (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine Sol_mono (Live_sol hl) le_rfl le_rfl fun x hx => ?_
  have := (Bi_sub h).2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'

theorem Sol_min_live {m T n : Nat} {A : Set Nat} : ∀ {q : Nat},
    Sol m T q n (C m A) → ∃ k ≤ q, ∃ t ≤ n, ∃ S0 : Finset Nat, (S0 : Set Nat) ⊆ C m A ∧ Min m T k t S0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro h
    by_cases hlt : ∃ q' < q, Sol m T q' n (C m A)
    · obtain ⟨q', hq', hs'⟩ := hlt
      obtain ⟨k, hk, t, ht, S0, hsub, hmin⟩ := ih q' hq' hs'
      exact ⟨k, by omega, t, ht, S0, hsub, hmin⟩
    · push Not at hlt
      obtain ⟨k, hk, t, ht, S0, hsub, hl⟩ := Sol_live h
      have hmin : ∀ r < k, ¬ Sol m T r t (C m (S0 : Set Nat)) := by
        intro r hr hrs
        apply hlt r (by omega)
        refine Sol_mono hrs le_rfl ht ?_
        rintro x (hx | hx)
        · exact hsub hx
        · exact Or.inr hx
      exact ⟨k, hk, t, ht, S0, hsub, hl, hmin⟩

theorem Min_size {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
    Min m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨⟨ht, hS⟩, _⟩; subst ht; subst hS; simp
  | succ k ih =>
    intro t S ⟨hl, hm⟩
    rcases hl with ⟨t', rfl, a, U, rfl, hl⟩ | ⟨d, a, b, U, hab, rfl, hl⟩
    · have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
      have hih := ih (Un_min hu hl hm)
      have hf : a ^^^ m ∉ U := fun h => Un_fresh hu hl hm (sub_C _ _ (by simp [h]))
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem hf] at hih
      omega
    · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl⟩
      have hih := ih (Bi_min hu hl hm)
      have hf : op d a b ∉ U := fun h => Bi_fresh hu hl hm (sub_C _ _ (by simp [h]))
      have h1 := Finset.card_insert_le a (insert b U)
      have h2 := Finset.card_insert_le b U
      rw [Finset.card_insert_of_notMem hf] at hih
      omega

theorem Min_card_one {m T k t x : Nat} (hx : x &&& m = x) (hT0 : T ≠ 0) (hTm : T ≠ m)
    (h : Min m T k t {x}) : (k = 0 ∧ t = 0 ∧ x = T) ∨ (k = 1 ∧ t = 1 ∧ x ^^^ m = T) := by
  have hx_or_m : x ||| m = m := by
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun z => z.testBit i) hx
    simp only [Nat.testBit_and, Nat.testBit_or] at this ⊢; grind
  have hmx_and : m &&& x = x := by rw [Nat.and_comm]; exact hx
  have hmx_or : m ||| x = m := by rw [Nat.or_comm]; exact hx_or_m
  have hcl0 : ∀ q S', S' ⊆ ({0, m, x} : Set Nat) → Sol m T q 0 S' → T ∈ ({0, m, x} : Set Nat) := by
    intro q; induction q with
    | zero => intro S' hsub hs; exact hsub hs
    | succ q ih =>
      intro S' hsub hs
      rcases hs with h1 | ⟨n', hn', _⟩ | ⟨d, u, hu, v, hv, h3⟩
      · exact ih S' hsub h1
      · omega
      · refine ih _ (Set.insert_subset ?_ hsub) h3
        have hu' := hsub hu; have hv' := hsub hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' hv' ⊢
        rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> cases d <;>
          simp [op, hx, hx_or_m, hmx_and, hmx_or]
  have hcl : ∀ q n S', S' ⊆ ({0, m, x, x ^^^ m} : Set Nat) → Sol m T q n S' → T ∈ ({0, m, x, x ^^^ m} : Set Nat) := by
    intro q; induction q with
    | zero => intro n S' hsub hs; exact hsub hs
    | succ q ih =>
      intro n S' hsub hs
      rcases hs with h1 | ⟨n', rfl, u, hu, h2⟩ | ⟨d, u, hu, v, hv, h3⟩
      · exact ih n S' hsub h1
      · refine ih n' _ (Set.insert_subset ?_ hsub) h2
        have hu' := hsub hu
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' ⊢
        rcases hu' with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (by simp)))
      · refine ih n _ (Set.insert_subset ?_ hsub) h3
        have hu' := hsub hu; have hv' := hsub hv
        have hxm_and : (x ^^^ m) &&& m = x ^^^ m := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun z => z.testBit i) hx
          simp only [Nat.testBit_and, Nat.testBit_xor] at this ⊢; grind
        have hxm_or_m : (x ^^^ m) ||| m = m := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun z => z.testBit i) hx
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at this ⊢; grind
        have hx_and_xm : x &&& (x ^^^ m) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun z => z.testBit i) hx
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at this ⊢; grind
        have hx_or_xm : x ||| (x ^^^ m) = m := by
          apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun z => z.testBit i) hx
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at this ⊢; grind
        have hmxm_and : m &&& (x ^^^ m) = x ^^^ m := by rw [Nat.and_comm]; exact hxm_and
        have hmxm_or : m ||| (x ^^^ m) = m := by rw [Nat.or_comm]; exact hxm_or_m
        have hxmx_and : (x ^^^ m) &&& x = 0 := by rw [Nat.and_comm]; exact hx_and_xm
        have hxmx_or : (x ^^^ m) ||| x = m := by rw [Nat.or_comm]; exact hx_or_xm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' hv' ⊢
        rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;> cases d <;>
          simp [op, hx, hxm_and, hxm_or_m, hx_or_m, hx_and_xm, hx_or_xm, hmx_and, hmxm_and, hmx_or, hmxm_or, hxmx_and, hxmx_or]
  have hTmem : T ∈ ({0, m, x, x ^^^ m} : Set Nat) := by
    refine hcl k t (C m (({x} : Finset Nat) : Set Nat)) ?_ (Sol_mono (Live_sol h.1) le_rfl le_rfl (sub_C _ _))
    rintro y (hy | (hy | hy))
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy; subst hy; simp
    · rw [hy]; simp
    · rw [hy]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hTmem
  rcases hTmem with h0 | hm | hTx | hTxm
  · exact False.elim (hT0 h0)
  · exact False.elim (hTm hm)
  · rcases k with _ | k
    · exact Or.inl ⟨rfl, h.1.1, hTx.symm⟩
    · exfalso; exact h.2 0 (by omega) (Or.inl (by simp [hTx]))
  · cases t with
    | zero =>
      have hT0m : T ∈ ({0, m, x} : Set Nat) := by
        refine hcl0 k (C m (({x} : Finset Nat) : Set Nat)) ?_ (Sol_mono (Live_sol h.1) le_rfl le_rfl (sub_C _ _))
        rintro y (hy | (hy | hy))
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy; subst hy; simp
        · rw [hy]; simp
        · rw [hy]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT0m
      rcases hT0m with h0 | hm | hTx
      · exact False.elim (hT0 h0)
      · exact False.elim (hTm hm)
      · rcases k with _ | k
        · exact Or.inl ⟨rfl, rfl, hTx.symm⟩
        · exfalso; exact h.2 0 (by omega) (Or.inl (by simp [hTx]))
    | succ t' =>
      rcases k with _ | k
      · rcases h.1 with ⟨ht, _⟩; omega
      · rcases k with _ | k
        · rcases h.1 with ⟨t0, ht0, a, U, hS, hl⟩ | ⟨d, a, b, U, hab, hS, _⟩
          · exact Or.inr ⟨rfl, by rcases hl with ⟨rfl, _⟩; omega, hTxm.symm⟩
          · exfalso
            have ha' : a ∈ ({x} : Finset Nat) := by rw [hS]; simp
            have hb' : b ∈ ({x} : Finset Nat) := by rw [hS]; simp
            have ha : a = x := by simpa using ha'
            have hb : b = x := by simpa using hb'
            exact hab (ha.trans hb.symm)
        · exfalso
          refine h.2 1 (by omega) (Or.inr (Or.inl ⟨t', rfl, x, Or.inl (by simp), ?_⟩))
          simp [Sol, hTxm]

def phi (a n : Nat) (X : Finset Nat) : Finset Nat := insert a (X.erase n)

theorem phi_bi {a n b c : Nat} {d : Bool} {X X' : Finset Nat} (h : Bi d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind

theorem phi_back {m a : Nat} {X : Finset Nat} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩

theorem phi_start {m a : Nat} {S S' : Finset Nat} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]

theorem bi_keep {b c n : Nat} {d : Bool} {X X' : Finset Nat} (h : Bi d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h

theorem and_op (d : Bool) (a b n : Nat) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind

theorem and_neg {m n : Nat} (hn : n &&& m = n) (a : Nat) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢; grind

theorem Im_mem {n x : Nat} {S : Finset Nat} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
theorem Cst_mem {n x : Nat} {S : Set Nat} (h : Cst n x) : x &&& n ∈ C n S := by rcases h with h | h <;> simp [C, h]

theorem Cst_neg {m n a : Nat} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]

theorem op_cst {n a b : Nat} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]

theorem op_cst2 {n a b : Nat} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb

theorem op_cst_mem {n a b : Nat} {S : Finset Nat} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha

theorem C_Im_sub {n g : Nat} {S S' : Finset Nat} {Q : Set Nat} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)

theorem Un_im {m T n a q r : Nat} {S S' : Finset Nat} (hn : n &&& m = n) (h : Un m a S S')
    (hs : Sol n (T &&& n) q r (C n (Im n S'))) : Sol n (T &&& n) (q + 1) (r + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := Un_sub h
  refine Or.inr (Or.inl ⟨r, rfl, a &&& n, Im_mem ha, Sol_mono hs le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _))⟩)
  rw [and_neg hn]; exact Or.inl rfl

theorem Bi_im {T n a b q r : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S')
    (hs : Sol n (T &&& n) q r (C n (Im n S'))) : Sol n (T &&& n) (q + 1) r (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := Bi_sub h
  refine Or.inr (Or.inr ⟨d, a &&& n, Im_mem ha, b &&& n, Im_mem hb, Sol_mono hs le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _))⟩)
  rw [and_op]; exact Or.inl rfl

theorem Un_kill {m T n a q r : Nat} {S S' : Finset Nat} (hn : n &&& m = n) (h : Un m a S S') (hc : Cst n a)
    (hs : Sol n (T &&& n) q r (C n (Im n S'))) : Sol n (T &&& n) q (r + 1) (C n (Im n S)) :=
  Sol_mono hs le_rfl (by omega) (C_Im_sub (Un_sub h).2 (Cst_mem ((Cst_neg hn).mpr hc)) subset_rfl)

theorem Bi_kill {T n a b q r : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol n (T &&& n) q r (C n (Im n S'))) : Sol n (T &&& n) q r (C n (Im n S)) :=
  Sol_mono hs le_rfl le_rfl (C_Im_sub (Bi_sub h).2.2 (op_cst_mem d hc (Bi_sub h).1 (Bi_sub h).2.1) subset_rfl)

theorem Min_const_gen {m T n : Nat} (hn : n &&& m = n) (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) :
    ∀ {k t : Nat} {S : Finset Nat}, Min m T k t S →
      ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol n (T &&& n) q t (C n (Im n S)) := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨⟨ht, hS⟩, _⟩
    subst ht; subst hS
    refine ⟨0, ?_, Im_mem (by simp)⟩
    rw [Finset.filter_eq_empty_iff.mpr]
    · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | succ k ih =>
    intro t S ⟨hl, hm⟩
    classical
    rcases hl with ⟨t', rfl, a, U, rfl, hl⟩ | ⟨d, a, b, U, hab, rfl, hl⟩
    · have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
      obtain ⟨q, hq, hs⟩ := ih (Un_min hu hl hm)
      have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      by_cases hc : Cst n a
      · refine ⟨q, ?_, Un_kill hn hu hc hs⟩
        rw [Finset.filter_insert, if_pos hc]
        have := Finset.card_insert_le a (U.filter (Cst n)); omega
      · refine ⟨q + 1, ?_, Un_im hn hu hs⟩
        rw [Finset.filter_insert, if_neg hc]; omega
    · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl⟩
      obtain ⟨q, hq, hs⟩ := ih (Bi_min hu hl hm)
      have hf : op d a b ∉ U := fun h => Bi_fresh hu hl hm (sub_C _ _ (by simp [h]))
      have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      have ca := Finset.card_insert_le a (U.filter (Cst n))
      have cb := Finset.card_insert_le b (U.filter (Cst n))
      by_cases hca : Cst n a
      · refine ⟨q, ?_, Bi_kill hu (Or.inl hca) hs⟩
        rw [Finset.filter_insert, if_pos hca, Finset.filter_insert]
        by_cases hcb : Cst n b
        · rw [if_pos hcb]
          rw [Finset.filter_insert, if_pos (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
          have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
        · rw [if_neg hcb]; omega
      · rw [Finset.filter_insert, if_neg hca, Finset.filter_insert]
        by_cases hcb : Cst n b
        · refine ⟨q, ?_, Bi_kill hu (Or.inr hcb) hs⟩
          rw [if_pos hcb]; omega
        · refine ⟨q + 1, ?_, Bi_im hu hs⟩
          rw [if_neg hcb]; omega

theorem Min_proper {m T k t : Nat} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset Nat}
    (hS : ∀ x ∈ S, x &&& m = x) (h : Min m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := Min_const_gen (Nat.and_self m) (by rwa [hT]) (by rwa [hT]) h
  have hi : Im m S = (S : Set Nat) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simp only; rw [hS y hy]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.mpr ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩

def sepb (N : Nat) (d : Bool) (w i : Nat) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)

def pos' (t : Nat) : Bool := decide (0 < t)

theorem sepb_weak {N w i : Nat} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp

theorem Live_cov {N m T i : Nat} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
    (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false) :
    ∀ {k t : Nat} {S : Finset Nat}, Live m T k t S → ∃ w ∈ S, sepb N (pos' t) w i = true := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨ht, hS⟩; subst ht; subst hS
    exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | succ k ih =>
    intro t S hl
    rcases hl with ⟨t', rfl, a, U, rfl, hl⟩ | ⟨d, a, b, U, _, rfl, hl⟩
    · obtain ⟨w, hw, hs⟩ := ih hl
      have weak : sepb N true w i = true := sepb_weak _ hs
      simp at hw
      rcases hw with rfl | hw
      · refine ⟨a, by simp, ?_⟩
        revert weak; simp [sepb, pos', m1, m2]
      · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
    · obtain ⟨w, hw, hs⟩ := ih hl
      simp at hw
      rcases hw with rfl | hw
      · by_cases ha : sepb N (pos' t) a i = true
        · exact ⟨a, by simp, ha⟩
        · refine ⟨b, by simp, ?_⟩
          revert hs ha
          unfold sepb; simp only [op_bit]
          cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
            cases b.testBit (N + i) <;> simp
      · exact ⟨w, by simp [hw], hs⟩

def Uq (N : Nat) (e : Bool) (S : Finset Nat) (a i : Nat) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false

def Lg (N m T i : Nat) : Prop :=
  m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false

theorem bi_uq {N m T a b k t c i : Nat} {d e : Bool} {U : Finset Nat}
    (he : e = true ∨ e = pos' t) (hl : Live m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := Live_cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hl
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [if_pos hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [if_neg hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
        cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne

theorem un_uq {N m T a c i : Nat} {U : Finset Nat} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [if_pos hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [if_neg hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne

theorem phi_mem {x y g c : Nat} {U : Finset Nat} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto

theorem phi_ne {x y g a b : Nat} {U : Finset Nat} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab

theorem bi_tight {m T a b k t : Nat} {d : Bool} {U : Finset Nat} (hab : a ≠ b) (hl : Live m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q t (C m ((insert a (insert b U) : Finset Nat) : Set Nat)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min m T k t (insert (op d a b) U) := by
  have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl⟩
  have hf : op d a b ∉ U := fun h => Bi_fresh hu hl hm (sub_C _ _ (by simp [h]))
  have hmin := Bi_min hu hl hm
  have hs := (Min_size hmin).1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩

theorem un_tight {m T a k t : Nat} {U : Finset Nat} (hl : Live m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol m T q (t + 1) (C m ((insert a U : Finset Nat) : Set Nat)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => Un_fresh hu hl hm (sub_C _ _ (by simp [h]))
  have hmin := Un_min hu hl hm
  have hs := (Min_size hmin).1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩

theorem rect0 {N m T : Nat} : ∀ {k : Nat} {S : Finset Nat},
    Live m T k 0 S → (∀ q < k, ¬ Sol m T q 0 (C m (S : Set Nat))) →
    S.card = k + 1 → ∀ {i1 i2 j1 j2 : Nat}, Lg N m T i1 → Lg N m T i2 → Lg N m T j1 → Lg N m T j2 →
    ∀ {a b : Nat}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  intro k
  induction k with
  | zero =>
    intro S ⟨_, hS⟩ _ _ _ _ _ _ _ _ _ _ a b ha hb hab _ _ _ _ _ _
    subst hS; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | succ k ih =>
    intro S hl hm hc i1 i2 j1 j2 h1 h2 h3 h4 a b ha hb hab r1 r2 u1 u2 u3 u4
    rcases hl with ⟨t', ht', _⟩ | ⟨d, x, y, U, hxy, rfl, hl⟩
    · omega
    · obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hl hm (by simpa using hc)
      have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
          Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
        fun hi hcm h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hcm h
      by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
      · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
        rw [if_pos hab'.1] at v1 v3; rw [if_pos hab'.2] at v2 v4
        have hop : op d x y = op d a b := by
          rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl hab
          · rfl
          · exact op_comm _ _ _
          · exact absurd rfl hab
        rw [hop] at v1 v2 v3 v4
        have e1 := r1 b hb; have e2 := r2 b hb
        have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
        have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
        revert e1 e2 n1 n3 s1 s3 s2 s4
        unfold sepb; simp only [op_bit]
        cases d <;> simp <;> grind
      · refine ih hl hmin.2 (by simpa using hc') h1 h2 h3 h4 (phi_mem ha) (phi_mem hb) (phi_ne hg ha hb hab hab') ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
        · intro w hw; simp at hw
          rcases hw with rfl | hw
          · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
          · exact r1 w (by simp [hw])
        · intro w hw; simp at hw
          rcases hw with rfl | hw
          · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
          · exact r2 w (by simp [hw])

theorem polar {N m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
    Live m T k t S → (∀ q < k, ¬ Sol m T q t (C m (S : Set Nat))) →
    S.card + t = k + 1 → ∀ {i j : Nat}, Lg N m T i → Lg N m T j →
    ∀ {a : Nat}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨_, hS⟩ _ _ i j h1 h2 a ha _ _
    subst hS; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | succ k ih =>
    intro t S hl hm hc i j h1 h2 a ha u1 u2
    rcases hl with ⟨t', rfl, x, U, rfl, hl⟩ | ⟨d, x, y, U, hxy, rfl, hl⟩
    · obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
      have := ih hl hmin.2 hc' h1 h2 (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
        (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
      split_ifs at this with h
      · subst h; simpa [h1.1, h2.1] using this
      · exact this
    · obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hl hm (by omega)
      have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
      have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
      have := ih hl hmin.2 hc' h1 h2 (phi_mem ha) v1 v2
      split_ifs at this v1 v2 with h
      · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
          rcases h with rfl | rfl
          · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
          · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
        rw [hop] at this v1 v2
        have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
        have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
        revert this n1 n2 s1 s2 p1 p2
        unfold sepb; simp only [op_bit]
        cases d <;> simp <;> grind
      · exact this

theorem rect1 {N m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
    Live m T k t S → (∀ q < k, ¬ Sol m T q t (C m (S : Set Nat))) →
    S.card + t = k + 1 → ∀ {i1 i2 j1 j2 : Nat}, Lg N m T i1 → Lg N m T i2 → Lg N m T j1 → Lg N m T j2 →
    ∀ {a b : Nat}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨_, hS⟩ _ _ _ _ _ _ _ _ _ _ a b ha hb hab _ _ _ _ _ _
    subst hS; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | succ k ih =>
    intro t S hl hm hc i1 i2 j1 j2 h1 h2 h3 h4 a b ha hb hab r1 r2 u1 u2 u3 u4
    rcases hl with ⟨t', rfl, x, U, rfl, hl⟩ | ⟨d, x, y, U, hxy, rfl, hl⟩
    · obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
      refine ih hl hmin.2 hc' h1 h2 h3 h4 ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
      · split_ifs with h <;> simp at ha ⊢; tauto
      · split_ifs with h <;> simp at hb ⊢; tauto
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) hab
        · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
          · exact q (by rw [← e, h])
          · exact hg h
        · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
          · exact p (by rw [e, h])
          · exact hg h
        · exact hab
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp [r1 x (by simp), h1.1, h2.1]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp [r2 x (by simp), h3.2.1, h4.2.1]
        · exact r2 w (by simp [hw])
    · obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hl hm (by omega)
      have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
          Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
        fun hi hcm h => bi_uq (Or.inl rfl) hl hx hy hi hcm h
      by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
      · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
        rw [if_pos hab'.1] at v1 v3; rw [if_pos hab'.2] at v2 v4
        have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
        have hop : op d x y = op d a b := by
          rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
          · exact absurd rfl hab
          · rfl
          · exact op_comm _ _ _
          · exact absurd rfl hab
        rw [hop] at v1 v2 v3 v4 hpol
        have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
        have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
        have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
        have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
        have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
        revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
        unfold sepb; simp only [op_bit]
        cases d <;> simp <;> grind
      · refine ih hl hmin.2 hc' h1 h2 h3 h4 (phi_mem ha) (phi_mem hb) (phi_ne hg ha hb hab hab') ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
        · intro w hw; simp at hw
          rcases hw with rfl | hw
          · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
          · exact r1 w (by simp [hw])
        · intro w hw; simp at hw
          rcases hw with rfl | hw
          · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
          · exact r2 w (by simp [hw])

def Ht (N m T : Nat) (e : Bool) (S : Finset Nat) (a b : Nat) : Prop :=
  ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
    Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧
    a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2

theorem Ht_symm {N m T : Nat} {e : Bool} {S : Finset Nat} {a b : Nat} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩

theorem bi_uq2 {N m T a b k t c i : Nat} {d e : Bool} {U : Finset Nat}
    (he : e = true ∨ e = pos' t) (hl : Live m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := Live_cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hl
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [if_pos hcc]
    have hcU : c ∉ U := by rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [if_neg hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
        cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne

theorem pol_op {N a b i : Nat} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp

theorem pol_phi {N a b c i : Nat} {d e : Bool} {U : Finset Nat} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [if_pos hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [if_neg hcc]

theorem ht_bi {N m T a b k t c1 c2 : Nat} {d e : Bool} {U : Finset Nat}
    (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]

theorem ht_merge {N m T a b k t : Nat} {d e : Bool} {U : Finset Nat}
    (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind

theorem chrom {N m T : Nat} {e : Bool} : ∀ {k t : Nat} {S : Finset Nat},
    Live m T k t S → (∀ q < k, ¬ Sol m T q t (C m (S : Set Nat))) → (e = true ∨ t = 0) →
    ∃ (x : Nat) (f : Nat → Nat), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  intro k
  induction k with
  | zero =>
    intro t S ⟨ht, hS⟩ _ _
    subst ht; subst hS
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | succ k ih =>
    intro t S hl hm he
    rcases hl with ⟨t, rfl, a, U, rfl, hl⟩ | ⟨d, a, b, U, hab, rfl, hl⟩
    · have he1 : e = true := he.resolve_right (by omega)
      subst he1
      have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
      have hf : a ^^^ m ∉ U := fun h => Un_fresh hu hl hm (sub_C _ _ (by simp [h]))
      have hmin := Un_min hu hl hm
      obtain ⟨x, f, hx, hfx, hc⟩ := ih hl hmin.2 (Or.inl rfl)
      rw [Finset.card_insert_of_notMem hf] at hx
      have sm : ∀ {i1 i2 : Nat}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
          ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
        intro i1 i2 m1 m2 r w hw
        simp at hw
        rcases hw with rfl | hw
        · simp [r a (by simp), m1, m2]
        · exact r w (by simp [hw])
      by_cases ha : a ∈ U
      · have eS : insert a U = U := Finset.insert_eq_of_mem ha
        refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS; rw [eS] at hcS
          by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false]; have := hfx c (by simp [hcS]); omega
        · intro c1 h1 c2 h2 h12 hh; rw [eS] at h1 h2
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            have := hfx c2 (by simp [h2]); simp only [q1, q2, if_true, if_false]; omega
          · by_cases q2 : c2 = a
            · have := hfx c1 (by simp [h1]); simp only [q1, q2, if_true, if_false]; omega
            · simp only [q1, q2, if_false]
              refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
              obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
              have tr : ∀ {c i : Nat}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
                intro c i hca hi h
                refine ⟨h.1, fun y hy hne => ?_⟩
                simp at hy
                rcases hy with rfl | hy
                · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                  rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
                · exact h.2 y (by simp [hy]) hne
              exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
      · rw [Finset.card_insert_of_notMem ha]
        have mem : ∀ {c : Nat}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
          intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
        refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
        intro c1 h1 c2 h2 h12 hh
        refine hc _ (mem h1) _ (mem h2) ?_ ?_
        · split_ifs with p q q
          · exact absurd (p.trans q.symm) h12
          · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
            · exact q (by rw [← e, h])
            · exact hf h
          · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
            · exact p (by rw [e, h])
            · exact hf h
          · exact h12
        · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
          have pp : ∀ {c i j : Nat}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
              (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
            intro c i j m1 m2 p
            split_ifs with h
            · subst h; simp [m1, m2, p]
            · exact p
          exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
            pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
    · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl⟩
      have hfS : op d a b ∉ insert a (insert b U) := fun h => Bi_fresh hu hl hm (sub_C _ _ (by simpa using h))
      have hf : op d a b ∉ U := fun h => hfS (by simp [h])
      have hmin := Bi_min hu hl hm
      have he2 : e = true ∨ e = pos' t := by
        rcases he with h | h
        · exact Or.inl h
        · subst h; cases e <;> simp [pos']
      obtain ⟨x, f, hx, hfx, hc⟩ := ih hl hmin.2 he
      rw [Finset.card_insert_of_notMem hf] at hx
      have mem : ∀ {c : Nat}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
          refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
          · intro c hcS; rw [eS] at hcS; have := hfx c (by simp [hcS]); dsimp only; split_ifs <;> omega
          · intro c1 h1 c2 h2 h12 hh; have k1 := h1; have k2 := h2; rw [eS] at h1 h2
            have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
            by_cases q1 : c1 = a
            · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm); simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q2 : c2 = a
              · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
              · by_cases q3 : c1 = b
                · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm); simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · by_cases q4 : c2 = b
                  · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                  · simp only [q1, q2, q3, q4, if_false]
                    have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                    simp only [q1, q2, q3, q4, or_self, if_false] at this
                    exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
        · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
          refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
          · rw [eS, Finset.card_insert_of_notMem hb]; omega
          · intro c hcS; have := hfx _ (mem hcS); dsimp only
            by_cases hca : c = a
            · simp [hca]
            · simp only [hca, if_false, false_or] at this ⊢; omega
          · intro c1 h1 c2 h2 h12 hh
            have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
            by_cases q1 : c1 = a
            · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm); simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
            · by_cases q2 : c2 = a
              · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
              · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
                simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
                refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
                have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
                have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
                split_ifs with p q q
                · exact absurd (p.trans q.symm) h12
                · intro e; exact hf (e ▸ h2'.resolve_left q)
                · intro e; exact hf (e ▸ h1'.resolve_left p)
                · exact h12
      · by_cases hb : b ∈ U
        · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
          refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
          · rw [eS, Finset.card_insert_of_notMem ha]; omega
          · intro c hcS; have := hfx _ (mem hcS); dsimp only
            by_cases hca : c = b
            · simp [hca]
            · simp only [hca, if_false, or_false] at this ⊢; omega
          · intro c1 h1 c2 h2 h12 hh
            have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
            by_cases q1 : c1 = b
            · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm); simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
            · by_cases q2 : c2 = b
              · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
              · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
                simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
                refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
                have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
                have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
                split_ifs with p q q
                · exact absurd (p.trans q.symm) h12
                · intro e; exact hf (e ▸ h2'.resolve_left q)
                · intro e; exact hf (e ▸ h1'.resolve_left p)
                · exact h12
        · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
          · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
          · intro c1 h1 c2 h2 h12 hh
            by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
            · exfalso
              have : Ht N m T e (insert a (insert b U)) a b := by
                rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
                · exact absurd rfl h12
                · exact hh
                · exact Ht_symm hh
                · exact absurd rfl h12
              exact ht_merge hab he2 hl ha hb this
            · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
                (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)

def pack (NN : Nat) (w : Nat × Nat) : Nat := w.1 ||| (w.2 <<< NN)

theorem pack_testBit (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) (i : Nat) :
    (pack NN w).testBit i = if i < NN then w.1.testBit i else w.2.testBit (i - NN) := by
  simp only [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < NN
  · simp [hi, show ¬ (NN ≤ i) by omega]
  · have hlt : w.1.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, hlt, show NN ≤ i by omega]

theorem pack_testBit_lo (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) {i : Nat} (hi : i < NN) :
    (pack NN w).testBit i = w.1.testBit i := by
  rw [pack_testBit NN w h1 i, if_pos hi]

theorem pack_testBit_hi (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) (i : Nat) :
    (pack NN w).testBit (NN + i) = w.2.testBit i := by
  rw [pack_testBit NN w h1 (NN + i), if_neg (by omega), show NN + i - NN = i by omega]

theorem pack_inj (NN : Nat) {a b : Nat × Nat} (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN)
    (h : pack NN a = pack NN b) : a = b := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < NN
    · have := congrArg (fun z => z.testBit i) h
      rwa [pack_testBit_lo NN a ha hi, pack_testBit_lo NN b hb hi] at this
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun z => z.testBit (NN + i)) h
    rwa [pack_testBit_hi NN a ha i, pack_testBit_hi NN b hb i] at this

theorem lt_of_and_eq {x AA NN : Nat} (hA : AA < 2 ^ NN) (h : x &&& AA = x) : x < 2 ^ NN := by
  have : x &&& AA ≤ AA := Nat.and_le_right
  omega

theorem pack_and (NN : Nat) (a b : Nat × Nat) (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN) :
    pack NN (a.1 &&& b.1, a.2 &&& b.2) = pack NN a &&& pack NN b := by
  have hab : a.1 &&& b.1 < 2 ^ NN := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq; intro i
  simp only [pack_testBit NN (a.1 &&& b.1, a.2 &&& b.2) hab i, pack_testBit NN a ha i, pack_testBit NN b hb i, Nat.testBit_and]
  split_ifs <;> rfl

theorem pack_or (NN : Nat) (a b : Nat × Nat) : pack NN (a.1 ||| b.1, a.2 ||| b.2) = pack NN a ||| pack NN b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : NN ≤ i
  · simp [hi]; cases a.1.testBit i <;> cases b.1.testBit i <;> cases a.2.testBit (i - NN) <;> cases b.2.testBit (i - NN) <;> rfl
  · simp [hi]

theorem pack_xor (NN : Nat) (a b : Nat × Nat) (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN) :
    pack NN (a.1 ^^^ b.1, a.2 ^^^ b.2) = pack NN a ^^^ pack NN b := by
  have hx : a.1 ^^^ b.1 < 2 ^ NN := Nat.xor_lt_two_pow ha hb
  apply Nat.eq_of_testBit_eq; intro i
  simp only [pack_testBit NN (a.1 ^^^ b.1, a.2 ^^^ b.2) hx i, pack_testBit NN a ha i, pack_testBit NN b hb i, Nat.testBit_xor]
  split_ifs <;> rfl

theorem pack_AA_and (NN AA : Nat) (hA : AA < 2 ^ NN) : AA &&& pack NN (AA, AA) = AA := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, pack_testBit NN (AA, AA) hA i]
  by_cases hi : i < NN
  · simp [hi]
  · have h0 : AA.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hi, h0]

theorem pack_AA_ne (NN AA : Nat) (hA : AA < 2 ^ NN) (hA0 : AA ≠ 0) : AA ≠ pack NN (AA, AA) := by
  intro heq
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hA0
  have := congrArg (fun z => z.testBit (NN + i)) heq
  rw [pack_testBit_hi NN (AA, AA) hA i, hi] at this
  have hlt : AA.testBit (NN + i) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [hlt] at this; exact Bool.noConfusion this

theorem pack_zero (NN : Nat) : pack NN (0, 0) = 0 := by simp [pack]
theorem pack_AA0 (NN AA : Nat) : pack NN (AA, 0) = AA := by simp [pack]

def isStrictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictInc (b :: t)

theorem isStrictInc_lt_all : ∀ {a : Nat} {l : List Nat}, isStrictInc (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, _, hx => by simp at hx
  | a, b :: t, h, x, hx => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (isStrictInc_lt_all h.2 x hx)

theorem isStrictInc_nodup : ∀ {l : List Nat}, isStrictInc l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: t, h => by
    have hlt := isStrictInc_lt_all h
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hlt a hm), isStrictInc_nodup h.2⟩

def encLH (bps : List (Nat × Nat × Nat)) (w : Nat) : Nat × Nat :=
  bps.foldl (fun acc t =>
    (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
     bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) (0, 0)

def encP (NN : Nat) (bps : List (Nat × Nat × Nat)) (w : Nat) : Nat := pack NN (encLH bps w)

def bpsValid (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) : Bool :=
  bps.all (fun t => decide (t.1 < NN) && AA.testBit t.1 && dom.testBit t.2.1 && dom.testBit t.2.2 && T.testBit t.2.1 && !T.testBit t.2.2) &&
  Nat.beq (bps.foldl (fun acc t => acc ||| (1 <<< t.1)) 0) AA

theorem encLH_foldl_bit (bps : List (Nat × Nat × Nat)) (w : Nat) (a0 : Nat × Nat) (i : Nat) :
    ((bps.foldl (fun acc t =>
      (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
       bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) a0).1.testBit i =
      (a0.1.testBit i || bps.any (fun t => decide (t.1 = i) && w.testBit t.2.1))) ∧
    ((bps.foldl (fun acc t =>
      (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
       bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) a0).2.testBit i =
      (a0.2.testBit i || bps.any (fun t => decide (t.1 = i) && w.testBit t.2.2))) := by
  induction bps generalizing a0 with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.any_cons]
    obtain ⟨h1, h2⟩ := ih (bif w.testBit t.2.1 then a0.1 ||| (1 <<< t.1) else a0.1,
                          bif w.testBit t.2.2 then a0.2 ||| (1 <<< t.1) else a0.2)
    constructor
    · rw [h1]; cases hb : w.testBit t.2.1
      · simp [Bool.or_assoc]
      · simp only [Bool.cond_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hti : t.1 = i
        · subst hti; simp [Bool.or_assoc]
        · simp only [hti, decide_false, Bool.false_or]
          by_cases hle : t.1 ≤ i
          · have h1 : (1 : Nat).testBit (i - t.1) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
            simp [hle, h1]
          · simp [hle]
    · rw [h2]; cases hb : w.testBit t.2.2
      · simp [Bool.or_assoc]
      · simp only [Bool.cond_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hti : t.1 = i
        · subst hti; simp [Bool.or_assoc]
        · simp only [hti, decide_false, Bool.false_or]
          by_cases hle : t.1 ≤ i
          · have h1 : (1 : Nat).testBit (i - t.1) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
            simp [hle, h1]
          · simp [hle]

theorem foldl_or_bit (bps : List (Nat × Nat × Nat)) (a0 i : Nat) :
    (bps.foldl (fun acc t => acc ||| (1 <<< t.1)) a0).testBit i =
      (a0.testBit i || bps.any (fun t => decide (t.1 = i))) := by
  induction bps generalizing a0 with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hti : t.1 = i
    · subst hti; simp
    · simp only [hti, decide_false, Bool.false_or]
      by_cases hle : t.1 ≤ i
      · have h1 : (1 : Nat).testBit (i - t.1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
        simp [hle, h1]
      · simp [hle]

theorem encLH_bit (bps : List (Nat × Nat × Nat)) (w i : Nat) :
    (encLH bps w).1.testBit i = bps.any (fun t => decide (t.1 = i) && w.testBit t.2.1) ∧
    (encLH bps w).2.testBit i = bps.any (fun t => decide (t.1 = i) && w.testBit t.2.2) := by
  have := encLH_foldl_bit bps w (0, 0) i
  simpa [encLH] using this

theorem bpsValid_bits {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (h : bpsValid dom T NN AA bps = true) :
    ∀ t ∈ bps, t.1 < NN ∧ AA.testBit t.1 = true ∧ dom.testBit t.2.1 = true ∧ dom.testBit t.2.2 = true ∧ T.testBit t.2.1 = true ∧ T.testBit t.2.2 = false := by
  simp only [bpsValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  intro t ht
  have ht' := h.1 t ht
  exact ⟨ht'.1.1.1.1.1, ht'.1.1.1.1.2, ht'.1.1.1.2, ht'.1.1.2, ht'.1.2, ht'.2⟩

theorem bpsValid_cover {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (h : bpsValid dom T NN AA bps = true) (i : Nat) :
    AA.testBit i = bps.any (fun t => decide (t.1 = i)) := by
  simp only [bpsValid, Bool.and_eq_true] at h
  have heq := Nat.eq_of_beq_eq_true h.2
  rw [← heq, foldl_or_bit]; simp

theorem encLH_sub {NN AA : Nat} {bps : List (Nat × Nat × Nat)}
    (hb : ∀ t ∈ bps, t.1 < NN ∧ AA.testBit t.1 = true ∧ True) (w : Nat) :
    (encLH bps w).1 &&& AA = (encLH bps w).1 ∧ (encLH bps w).2 &&& AA = (encLH bps w).2 := by
  constructor <;> (apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and])
  · rw [(encLH_bit bps w i).1]
    cases h : bps.any (fun t => decide (t.1 = i) && w.testBit t.2.1)
    · simp
    · simp only [Bool.true_and]
      obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hti
      rw [← hti.1]; exact (hb t ht).2.1
  · rw [(encLH_bit bps w i).2]
    cases h : bps.any (fun t => decide (t.1 = i) && w.testBit t.2.2)
    · simp
    · simp only [Bool.true_and]
      obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hti
      rw [← hti.1]; exact (hb t ht).2.1

theorem encP_sub (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
    (hb : ∀ t ∈ bps, t.1 < NN ∧ AA.testBit t.1 = true ∧ dom.testBit t.2.1 = true ∧ dom.testBit t.2.2 = true ∧ T.testBit t.2.1 = true ∧ T.testBit t.2.2 = false) (w : Nat) :
    encP NN bps w &&& pack NN (AA, AA) = encP NN bps w := by
  have hsub := encLH_sub (NN := NN) (AA := AA) (fun t ht => ⟨(hb t ht).1, (hb t ht).2.1, trivial⟩) w
  have hw1 : (encLH bps w).1 < 2 ^ NN := lt_of_and_eq hA hsub.1
  rw [encP, ← pack_and NN (encLH bps w) (AA, AA) hw1 hA, hsub.1, hsub.2]

theorem encP_zero (NN : Nat) (bps : List (Nat × Nat × Nat)) : encP NN bps 0 = 0 := by
  rw [encP]
  have hz : encLH bps 0 = (0, 0) := by
    apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
    · rw [(encLH_bit bps 0 i).1]; simp
    · rw [(encLH_bit bps 0 i).2]; simp
  rw [hz, pack_zero]

theorem encP_dom {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hv : bpsValid dom T NN AA bps = true) :
    encP NN bps dom = pack NN (AA, AA) := by
  simp only [encP]; congr 1
  have hb := bpsValid_bits hv
  apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
  · rw [(encLH_bit bps dom i).1, bpsValid_cover hv i]
    cases h : bps.any (fun t => decide (t.1 = i))
    · simp only [List.any_eq_false] at h ⊢; intro t ht; simp [h t ht]
    · obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨t, ht, by simp [hti, (hb t ht).2.2.1]⟩
  · rw [(encLH_bit bps dom i).2, bpsValid_cover hv i]
    cases h : bps.any (fun t => decide (t.1 = i))
    · simp only [List.any_eq_false] at h ⊢; intro t ht; simp [h t ht]
    · obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨t, ht, by simp [hti, (hb t ht).2.2.2.1]⟩

theorem encP_T {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hv : bpsValid dom T NN AA bps = true) :
    encP NN bps T = AA := by
  rw [← pack_AA0 NN AA]; simp only [encP]; congr 1
  have hb := bpsValid_bits hv
  apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
  · rw [(encLH_bit bps T i).1, bpsValid_cover hv i]
    cases h : bps.any (fun t => decide (t.1 = i))
    · simp only [List.any_eq_false] at h ⊢; intro t ht; simp [h t ht]
    · obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨t, ht, by simp [hti, (hb t ht).2.2.2.2.1]⟩
  · rw [(encLH_bit bps T i).2]; simp only [Nat.zero_testBit, List.any_eq_false]
    intro t ht; simp [(hb t ht).2.2.2.2.2]

theorem bps_nodup_same {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup)
    {t1 t2 : Nat × Nat × Nat} (h1 : t1 ∈ bps) (h2 : t2 ∈ bps) (he : t1.1 = t2.1) : t1 = t2 :=
  List.inj_on_of_nodup_map hnd h1 h2 he

theorem any_and_of_nodup {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup) (i : Nat)
    (f g : Nat × Nat × Nat → Bool) :
    bps.any (fun t => decide (t.1 = i) && (f t && g t)) =
      (bps.any (fun t => decide (t.1 = i) && f t) && bps.any (fun t => decide (t.1 = i) && g t)) := by
  cases h : bps.any (fun t => decide (t.1 = i) && (f t && g t))
  · symm; rw [Bool.and_eq_false_iff]
    by_contra hc; push Not at hc
    simp only [ne_eq, Bool.not_eq_false] at hc
    obtain ⟨t1, ht1, e1⟩ := List.any_eq_true.mp hc.1
    obtain ⟨t2, ht2, e2⟩ := List.any_eq_true.mp hc.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e1 e2
    have heq := bps_nodup_same hnd ht1 ht2 (e1.1.trans e2.1.symm)
    subst heq
    have : bps.any (fun t => decide (t.1 = i) && (f t && g t)) = true :=
      List.any_eq_true.mpr ⟨t1, ht1, by simp [e1.1, e1.2, e2.2]⟩
    rw [this] at h; exact Bool.noConfusion h
  · obtain ⟨t, ht, e⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    symm; rw [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨t, ht, by simp [e.1, e.2.1]⟩, List.any_eq_true.mpr ⟨t, ht, by simp [e.1, e.2.2]⟩⟩

theorem any_or (bps : List (Nat × Nat × Nat)) (i : Nat) (f g : Nat × Nat × Nat → Bool) :
    bps.any (fun t => decide (t.1 = i) && (f t || g t)) =
      (bps.any (fun t => decide (t.1 = i) && f t) || bps.any (fun t => decide (t.1 = i) && g t)) := by
  induction bps with
  | nil => simp
  | cons t ts ih =>
    simp only [List.any_cons, ih]
    cases decide (t.1 = i) <;> cases f t <;> cases g t <;> cases ts.any (fun t => decide (t.1 = i) && f t) <;> cases ts.any (fun t => decide (t.1 = i) && g t) <;> rfl

theorem any_not_of_nodup {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup) (i : Nat)
    (f : Nat × Nat × Nat → Bool) :
    bps.any (fun t => decide (t.1 = i) && !(f t)) =
      xor (bps.any (fun t => decide (t.1 = i) && f t)) (bps.any (fun t => decide (t.1 = i))) := by
  cases ha : bps.any (fun t => decide (t.1 = i))
  · have h1 : bps.any (fun t => decide (t.1 = i) && !(f t)) = false := by
      simp only [List.any_eq_false] at ha ⊢; intro t ht; simp [ha t ht]
    have h2 : bps.any (fun t => decide (t.1 = i) && f t) = false := by
      simp only [List.any_eq_false] at ha ⊢; intro t ht; simp [ha t ht]
    rw [h1, h2]; rfl
  · obtain ⟨t0, ht0, hti0⟩ := List.any_eq_true.mp ha
    simp only [decide_eq_true_eq] at hti0
    have hval : ∀ g : Nat × Nat × Nat → Bool, bps.any (fun t => decide (t.1 = i) && g t) = g t0 := by
      intro g
      cases hg : g t0
      · simp only [List.any_eq_false]; intro t ht
        by_cases e : t.1 = i
        · have := bps_nodup_same hnd ht ht0 (e.trans hti0.symm); subst this; simp [hg]
        · simp [e]
      · exact List.any_eq_true.mpr ⟨t0, ht0, by simp [hti0, hg]⟩
    rw [hval (fun t => !(f t)), hval f]
    cases f t0 <;> rfl

theorem encP_op {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hA : AA < 2 ^ NN)
    (hv : bpsValid dom T NN AA bps = true) (hnd : (bps.map Prod.fst).Nodup)
    (d : Bool) (a b : Nat) : encP NN bps (op d a b) = op d (encP NN bps a) (encP NN bps b) := by
  have hb := bpsValid_bits hv
  have ha1 : (encLH bps a).1 < 2 ^ NN := lt_of_and_eq hA (encLH_sub (NN := NN) (AA := AA) (fun t ht => ⟨(hb t ht).1, (hb t ht).2.1, trivial⟩) a).1
  have hb1 : (encLH bps b).1 < 2 ^ NN := lt_of_and_eq hA (encLH_sub (NN := NN) (AA := AA) (fun t ht => ⟨(hb t ht).1, (hb t ht).2.1, trivial⟩) b).1
  cases d
  · simp only [op, Bool.cond_false, encP, ← pack_and NN (encLH bps a) (encLH bps b) ha1 hb1]
    congr 1; apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
    · rw [(encLH_bit bps (a &&& b) i).1, Nat.testBit_and, (encLH_bit bps a i).1, (encLH_bit bps b i).1]
      simpa only [Nat.testBit_and] using any_and_of_nodup hnd i (fun t => a.testBit t.2.1) (fun t => b.testBit t.2.1)
    · rw [(encLH_bit bps (a &&& b) i).2, Nat.testBit_and, (encLH_bit bps a i).2, (encLH_bit bps b i).2]
      simpa only [Nat.testBit_and] using any_and_of_nodup hnd i (fun t => a.testBit t.2.2) (fun t => b.testBit t.2.2)
  · simp only [op, Bool.cond_true, encP, ← pack_or]
    congr 1; apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
    · rw [(encLH_bit bps (a ||| b) i).1, Nat.testBit_or, (encLH_bit bps a i).1, (encLH_bit bps b i).1]
      simpa only [Nat.testBit_or] using any_or bps i (fun t => a.testBit t.2.1) (fun t => b.testBit t.2.1)
    · rw [(encLH_bit bps (a ||| b) i).2, Nat.testBit_or, (encLH_bit bps a i).2, (encLH_bit bps b i).2]
      simpa only [Nat.testBit_or] using any_or bps i (fun t => a.testBit t.2.2) (fun t => b.testBit t.2.2)

theorem encP_neg {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hA : AA < 2 ^ NN)
    (hv : bpsValid dom T NN AA bps = true) (hnd : (bps.map Prod.fst).Nodup) (a : Nat) :
    encP NN bps (a ^^^ dom) = encP NN bps a ^^^ pack NN (AA, AA) := by
  have hb := bpsValid_bits hv
  have hsub := encLH_sub (NN := NN) (AA := AA) (fun t ht => ⟨(hb t ht).1, (hb t ht).2.1, trivial⟩) a
  have ha1 : (encLH bps a).1 < 2 ^ NN := lt_of_and_eq hA hsub.1
  simp only [encP, ← pack_xor NN (encLH bps a) (AA, AA) ha1 hA]
  congr 1; apply Prod.ext <;> (apply Nat.eq_of_testBit_eq; intro i)
  · rw [(encLH_bit bps (a ^^^ dom) i).1, Nat.testBit_xor, (encLH_bit bps a i).1, bpsValid_cover hv i]
    have hcongr : bps.any (fun t => decide (t.1 = i) && (a ^^^ dom).testBit t.2.1) =
        bps.any (fun t => decide (t.1 = i) && !(a.testBit t.2.1)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> (rintro ⟨t, ht, h1, h2⟩; refine ⟨t, ht, h1, ?_⟩; rw [Nat.testBit_xor, (hb t ht).2.2.1] at *; cases h : a.testBit t.2.1 <;> simp [h] at h2 ⊢)
    rw [hcongr]; exact any_not_of_nodup hnd i (fun t => a.testBit t.2.1)
  · rw [(encLH_bit bps (a ^^^ dom) i).2, Nat.testBit_xor, (encLH_bit bps a i).2, bpsValid_cover hv i]
    have hcongr : bps.any (fun t => decide (t.1 = i) && (a ^^^ dom).testBit t.2.2) =
        bps.any (fun t => decide (t.1 = i) && !(a.testBit t.2.2)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> (rintro ⟨t, ht, h1, h2⟩; refine ⟨t, ht, h1, ?_⟩; rw [Nat.testBit_xor, (hb t ht).2.2.2.1] at *; cases h : a.testBit t.2.2 <;> simp [h] at h2 ⊢)
    rw [hcongr]; exact any_not_of_nodup hnd i (fun t => a.testBit t.2.2)

theorem Sol_map_encP_aux (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
    (hv : bpsValid dom T NN AA bps = true) (hnd : (bps.map Prod.fst).Nodup) :
    ∀ {q n : Nat} {S : Set Nat}, Sol dom T q n S →
      Sol (pack NN (AA, AA)) AA q n (encP NN bps '' S) := by
  intro q; induction q with
  | zero =>
    intro n S h; exact ⟨T, h, encP_T hv⟩
  | succ q ih =>
    intro n S h
    rcases h with h1 | ⟨n', rfl, a, ha, h2⟩ | ⟨d, a, ha, b, hb, h3⟩
    · exact Or.inl (ih h1)
    · refine Or.inr (Or.inl ⟨n', rfl, encP NN bps a, ⟨a, ha, rfl⟩, Sol_mono (ih h2) le_rfl le_rfl ?_⟩)
      rintro y ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact Or.inl (encP_neg hA hv hnd a)
      · exact Or.inr ⟨x, hx, rfl⟩
    · refine Or.inr (Or.inr ⟨d, encP NN bps a, ⟨a, ha, rfl⟩, encP NN bps b, ⟨b, hb, rfl⟩, Sol_mono (ih h3) le_rfl le_rfl ?_⟩)
      rintro y ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact Or.inl (encP_op hA hv hnd d a b)
      · exact Or.inr ⟨x, hx, rfl⟩

theorem Sol_map_encP (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
    (hv : bpsValid dom T NN AA bps = true) (hnd : (bps.map Prod.fst).Nodup) (avail : List Nat) {q n : Nat}
    (h : Sol dom T q n (C dom (avail.toFinset : Set Nat))) :
    Sol (pack NN (AA, AA)) AA q n (C (pack NN (AA, AA)) ((avail.map (encP NN bps)).toFinset : Set Nat)) := by
  refine Sol_mono (Sol_map_encP_aux dom T NN AA bps hA hv hnd h) le_rfl le_rfl ?_
  rintro y ⟨x, hx, rfl⟩
  rcases hx with hx | (hx | hx)
  · exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, rfl⟩))
  · rw [hx, encP_zero]; exact Or.inr (Or.inl rfl)
  · rw [hx, encP_dom hv]; exact Or.inr (Or.inr rfl)

def decP (dmap : List (Nat × Nat)) (y : Nat) : Nat :=
  dmap.foldl (fun acc t => bif y.testBit t.2 then acc ||| (1 <<< t.1) else acc) 0

def decValid (dom T NN AAr : Nat) (dmap : List (Nat × Nat)) : Bool :=
  dmap.all (fun t => (pack NN (AAr, AAr)).testBit t.2 && (AAr.testBit t.2 == T.testBit t.1)) &&
  Nat.beq (dmap.foldl (fun acc t => acc ||| (1 <<< t.1)) 0) dom

theorem decP_foldl_bit (dmap : List (Nat × Nat)) (y a0 i : Nat) :
    (dmap.foldl (fun acc t => bif y.testBit t.2 then acc ||| (1 <<< t.1) else acc) a0).testBit i =
      (a0.testBit i || dmap.any (fun t => decide (t.1 = i) && y.testBit t.2)) := by
  induction dmap generalizing a0 with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    cases hb : y.testBit t.2
    · simp [Bool.or_assoc]
    · simp only [Bool.cond_true, Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hti : t.1 = i
      · subst hti; simp [Bool.or_assoc]
      · simp only [hti, decide_false, Bool.false_or]
        by_cases hle : t.1 ≤ i
        · have h1 : (1 : Nat).testBit (i - t.1) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
          simp [hle, h1]
        · simp [hle]

theorem decP_bit (dmap : List (Nat × Nat)) (y i : Nat) :
    (decP dmap y).testBit i = dmap.any (fun t => decide (t.1 = i) && y.testBit t.2) := by
  have := decP_foldl_bit dmap y 0 i
  simpa [decP] using this

theorem foldl_or_bit2 (dmap : List (Nat × Nat)) (a0 i : Nat) :
    (dmap.foldl (fun acc t => acc ||| (1 <<< t.1)) a0).testBit i =
      (a0.testBit i || dmap.any (fun t => decide (t.1 = i))) := by
  induction dmap generalizing a0 with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hti : t.1 = i
    · subst hti; simp
    · simp only [hti, decide_false, Bool.false_or]
      by_cases hle : t.1 ≤ i
      · have h1 : (1 : Nat).testBit (i - t.1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
        simp [hle, h1]
      · simp [hle]

theorem any_and_of_nodup2 {l : List (Nat × Nat)} (hnd : (l.map Prod.fst).Nodup) (i : Nat)
    (f g : Nat × Nat → Bool) :
    l.any (fun t => decide (t.1 = i) && (f t && g t)) =
      (l.any (fun t => decide (t.1 = i) && f t) && l.any (fun t => decide (t.1 = i) && g t)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, h1, h2, h3⟩; exact ⟨⟨t, ht, h1, h2⟩, ⟨t, ht, h1, h3⟩⟩
  · rintro ⟨⟨t1, ht1, h11, h12⟩, ⟨t2, ht2, h21, h22⟩⟩
    have heq : t1 = t2 := List.inj_on_of_nodup_map hnd ht1 ht2 (h11.trans h21.symm)
    subst heq; exact ⟨t1, ht1, h11, h12, h22⟩

theorem any_or2 (l : List (Nat × Nat)) (i : Nat) (f g : Nat × Nat → Bool) :
    l.any (fun t => decide (t.1 = i) && (f t || g t)) =
      (l.any (fun t => decide (t.1 = i) && f t) || l.any (fun t => decide (t.1 = i) && g t)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, h1, h2 | h2⟩
    · exact Or.inl ⟨t, ht, h1, h2⟩
    · exact Or.inr ⟨t, ht, h1, h2⟩
  · rintro (⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩)
    · exact ⟨t, ht, h1, Or.inl h2⟩
    · exact ⟨t, ht, h1, Or.inr h2⟩

theorem any_not_of_nodup2 {l : List (Nat × Nat)} (hnd : (l.map Prod.fst).Nodup) (i : Nat)
    (f : Nat × Nat → Bool) :
    l.any (fun t => decide (t.1 = i) && !(f t)) =
      (l.any (fun t => decide (t.1 = i) && f t) ^^ l.any (fun t => decide (t.1 = i))) := by
  by_cases hex : ∃ t ∈ l, t.1 = i
  · obtain ⟨t0, ht0, hti0⟩ := hex
    have huniq : ∀ t ∈ l, t.1 = i → t = t0 := fun t ht hti => List.inj_on_of_nodup_map hnd ht ht0 (hti.trans hti0.symm)
    have hall : l.any (fun t => decide (t.1 = i)) = true := List.any_eq_true.mpr ⟨t0, ht0, by simp [hti0]⟩
    rw [hall]
    have hval : ∀ g : Nat × Nat → Bool, l.any (fun t => decide (t.1 = i) && g t) = g t0 := by
      intro g; cases hg : g t0
      · rw [Bool.eq_false_iff]; intro h
        obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have e := huniq t ht h1.1; subst e; rw [hg] at h1; exact Bool.noConfusion h1.2
      · exact List.any_eq_true.mpr ⟨t0, ht0, by simp [hti0, hg]⟩
    rw [hval (fun t => !(f t)), hval f]
    cases f t0 <;> rfl
  · push Not at hex
    have h0 : ∀ g : Nat × Nat → Bool, l.any (fun t => decide (t.1 = i) && g t) = false := by
      intro g; rw [Bool.eq_false_iff]; intro h
      obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact hex t ht h1.1
    have h1 : l.any (fun t => decide (t.1 = i)) = false := by
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨t, ht, h2⟩ := List.any_eq_true.mp h
      exact hex t ht (of_decide_eq_true h2)
    rw [h0, h0, h1]; rfl

theorem decValid_bits {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : decValid dom T NN AAr dmap = true) :
    (∀ t ∈ dmap, (pack NN (AAr, AAr)).testBit t.2 = true ∧ AAr.testBit t.2 = T.testBit t.1) ∧
    (∀ i, dom.testBit i = dmap.any (fun t => decide (t.1 = i))) := by
  simp only [decValid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
  refine ⟨hv.1, fun i => ?_⟩
  have heq := Nat.eq_of_beq_eq_true hv.2
  rw [← heq, foldl_or_bit2]; simp

theorem decP_zero (dmap : List (Nat × Nat)) : decP dmap 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [decP_bit]; simp

theorem decP_dom {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : decValid dom T NN AAr dmap = true) :
    decP dmap (pack NN (AAr, AAr)) = dom := by
  obtain ⟨hb, hcov⟩ := decValid_bits hv
  apply Nat.eq_of_testBit_eq; intro i
  rw [decP_bit, hcov i]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, h1, _⟩; exact ⟨t, ht, h1⟩
  · rintro ⟨t, ht, h1⟩; exact ⟨t, ht, h1, (hb t ht).1⟩

theorem decP_T {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : decValid dom T NN AAr dmap = true)
    (hTd : T &&& dom = T) : decP dmap AAr = T := by
  obtain ⟨hb, hcov⟩ := decValid_bits hv
  apply Nat.eq_of_testBit_eq; intro i
  rw [decP_bit]
  cases hTi : T.testBit i
  · rw [Bool.eq_false_iff]; intro h
    obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have := (hb t ht).2; rw [h1.1, hTi] at this; rw [this] at h1; exact Bool.noConfusion h1.2
  · have hdi : dom.testBit i = true := by
      have := congrArg (fun z => z.testBit i) hTd
      simp only [Nat.testBit_and, hTi, Bool.true_and] at this; exact this
    rw [hcov i] at hdi
    obtain ⟨t, ht, hti⟩ := List.any_eq_true.mp hdi
    have hti' : t.1 = i := of_decide_eq_true hti
    refine List.any_eq_true.mpr ⟨t, ht, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hti', by rw [(hb t ht).2, hti', hTi]⟩

theorem decP_op {dmap : List (Nat × Nat)} (hnd : (dmap.map Prod.fst).Nodup) (d : Bool) (a b : Nat) :
    decP dmap (op d a b) = op d (decP dmap a) (decP dmap b) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d
  · simp only [op, Bool.cond_false, decP_bit, Nat.testBit_and]
    exact any_and_of_nodup2 hnd i (fun t => a.testBit t.2) (fun t => b.testBit t.2)
  · simp only [op, Bool.cond_true, decP_bit, Nat.testBit_or]
    exact any_or2 dmap i (fun t => a.testBit t.2) (fun t => b.testBit t.2)

theorem decP_neg {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : decValid dom T NN AAr dmap = true)
    (hnd : (dmap.map Prod.fst).Nodup) (a : Nat) :
    decP dmap (a ^^^ pack NN (AAr, AAr)) = decP dmap a ^^^ dom := by
  obtain ⟨hb, hcov⟩ := decValid_bits hv
  apply Nat.eq_of_testBit_eq; intro i
  rw [decP_bit, Nat.testBit_xor, decP_bit, hcov i]
  have hcongr : dmap.any (fun t => decide (t.1 = i) && (a ^^^ pack NN (AAr, AAr)).testBit t.2) =
      dmap.any (fun t => decide (t.1 = i) && !(a.testBit t.2)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> (rintro ⟨t, ht, h1, h2⟩; refine ⟨t, ht, h1, ?_⟩; rw [Nat.testBit_xor, (hb t ht).1] at *; cases h : a.testBit t.2 <;> simp [h] at h2 ⊢)
  rw [hcongr]; exact any_not_of_nodup2 hnd i (fun t => a.testBit t.2)

theorem Sol_map_decP_aux {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : decValid dom T NN AAr dmap = true)
    (hnd : (dmap.map Prod.fst).Nodup) (hTd : T &&& dom = T) :
    ∀ {q n : Nat} {S : Set Nat}, Sol (pack NN (AAr, AAr)) AAr q n S →
      Sol dom T q n (decP dmap '' S) := by
  intro q; induction q with
  | zero =>
    intro n S h; exact ⟨AAr, h, decP_T hv hTd⟩
  | succ q ih =>
    intro n S h
    rcases h with h1 | ⟨n', rfl, a, ha, h2⟩ | ⟨d, a, ha, b, hb, h3⟩
    · exact Or.inl (ih h1)
    · refine Or.inr (Or.inl ⟨n', rfl, decP dmap a, ⟨a, ha, rfl⟩, Sol_mono (ih h2) le_rfl le_rfl ?_⟩)
      rintro y ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact Or.inl (decP_neg hv hnd a)
      · exact Or.inr ⟨x, hx, rfl⟩
    · refine Or.inr (Or.inr ⟨d, decP dmap a, ⟨a, ha, rfl⟩, decP dmap b, ⟨b, hb, rfl⟩, Sol_mono (ih h3) le_rfl le_rfl ?_⟩)
      rintro y ⟨x, hx, rfl⟩
      rcases hx with rfl | hx
      · exact Or.inl (decP_op hnd d a b)
      · exact Or.inr ⟨x, hx, rfl⟩

def pk (n : Nat) (f : Nat → Nat) : Nat := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)

theorem pk_succ (n : Nat) (f : Nat → Nat) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring

theorem pk_lt {n : Nat} {f : Nat → Nat} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega

theorem pk_add (n : Nat) (f g : Nat → Nat) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]

theorem pk_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

theorem pk_sub {n : Nat} {f g : Nat → Nat} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega

theorem pk_guard {n : Nat} {f : Nat → Nat} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]

def isPk (n x : Nat) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n

theorem pk_one_bit (n i : Nat) : (pk n (fun _ => 1)).testBit i = true → i % 5 = 0 ∧ i / 5 < n := by
  induction n generalizing i with
  | zero => simp [pk]
  | succ n ih =>
    intro h
    rw [pk_succ] at h
    have hlt : pk n (fun _ => 1) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    rw [Nat.testBit_two_pow_mul_add _ hlt] at h
    split_ifs at h with hi
    · have := ih i h; exact ⟨this.1, by omega⟩
    · have h0 : i - 5 * n = 0 := by
        by_contra hne
        have : (1 : Nat).testBit (i - 5 * n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at h; exact Bool.noConfusion h
      omega

theorem isPk_of_and_one {n x : Nat} (h : x &&& pk n (fun _ => 1) = x) : isPk n x := by
  intro i hi
  have := congrArg (fun z => z.testBit i) h
  rw [Nat.testBit_and, hi, Bool.true_and] at this
  exact pk_one_bit n i this

theorem pk_of {n : Nat} : ∀ {x : Nat}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm

theorem isPk_and {n x y : Nat} (hx : isPk n x) : isPk n (x &&& y) :=
  fun i hi => hx i (by simp at hi; exact hi.1)

theorem isPk_or {n x y : Nat} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) :=
  fun i hi => by simp at hi; exact hi.elim (hx i) (hy i)

def pL (L : List Nat) : Nat :=
  L.foldr (fun x acc => x + acc * 32) 0

theorem pL_pk (L : List Nat) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons a L ih =>
    change a + pL L * 32 = pk (L.length + 1) (fun j => (a :: L).getD j 0)
    rw [ih]
    unfold pk
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, List.getD_cons_zero, List.getD_cons_succ]
    rw [Nat.add_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : 2 ^ (5 * (j + 1)) = 2 ^ (5 * j) * 32 := by rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; norm_num
    rw [this]; ring

theorem pL_replicate (n c : Nat) : pL (List.replicate n c) = pk n (fun _ => c) := by
  rw [pL_pk, List.length_replicate]
  refine pk_congr fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hj]

abbrev W := ((Nat × Nat) × Nat) × ((Nat × Nat × Nat) × (Bool × Nat))

def fl (w : W) (j : Nat) : Nat := (w.2.1.2.2.testBit (5 * j)).toNat
theorem fl_le (w : W) (j : Nat) : fl w j ≤ 1 := by unfold fl; cases w.2.1.2.2.testBit (5 * j) <;> simp

def cnt (v : List W) (j : Nat) : Nat := (v.map (fun w => fl w j)).sum
theorem cnt_cons (w : W) (v : List W) (j : Nat) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
theorem cnt_perm {v v' : List W} (h : v.Perm v') (j : Nat) : cnt v j = cnt v' j := (h.map _).sum_eq
theorem cnt_nil (j : Nat) : cnt [] j = 0 := rfl

def WOk (NN : Nat) (P : List Nat) (w : W) : Prop :=
  isPk P.length w.2.1.1 ∧
  isPk P.length w.2.1.2.1 ∧
  w.2.1.2.2 = (w.2.1.1 ||| w.2.1.2.1) ∧
  (∀ j < P.length, w.2.1.1.testBit (5 * j) = true → pack NN w.1.1 &&& P.getD j 0 = 0) ∧
  (∀ j < P.length, w.2.1.2.1.testBit (5 * j) = true → pack NN w.1.1 &&& P.getD j 0 = P.getD j 0)

theorem WOk_pc {NN : Nat} {P : List Nat} {w : W} (h : WOk NN P w) : isPk P.length w.2.1.2.2 := by
  rw [h.2.2.1]; exact isPk_or h.1 h.2.1

theorem WOk_cst {NN : Nat} {P : List Nat} {w : W} (h : WOk NN P w) {j : Nat} (hj : j < P.length)
    (hf : w.2.1.2.2.testBit (5 * j) = true) : Cst (P.getD j 0) (pack NN w.1.1) := by
  rw [h.2.2.1, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.2.2.2.1 j hj h1)) (fun h1 => Or.inr (h.2.2.2.2 j hj h1))

theorem fl_and {NN : Nat} {P : List Nat} {a c : W} (ha : WOk NN P a) :
    a.2.1.2.2 &&& c.2.1.2.2 = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.2.1.2.2) (WOk_pc ha))]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.2.1.2.2.testBit (5 * j) <;> cases c.2.1.2.2.testBit (5 * j) <;> rfl

theorem fl_pk {NN : Nat} {P : List Nat} {a : W} (ha : WOk NN P a) :
    a.2.1.2.2 = pk P.length (fl a) := pk_of (WOk_pc ha)

theorem WOk_and {NN : Nat} {P : List Nat} {a c : W} (ha1 : a.1.1.1 < 2 ^ NN) (hc1 : c.1.1.1 < 2 ^ NN)
    (ha : WOk NN P a) (hc : WOk NN P c) (s : Nat) (fr : Bool) (idx : Nat) :
    let fa := a.2.1.1 ||| c.2.1.1
    let fb := a.2.1.2.1 &&& c.2.1.2.1
    WOk NN P (((a.1.1.1 &&& c.1.1.1, a.1.1.2 &&& c.1.1.2), s), ((fa, fb, fa ||| fb), (fr, idx))) := by
  refine ⟨isPk_or ha.1 hc.1, isPk_and ha.2.1, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have h' : (a.2.1.1 ||| c.2.1.1).testBit (5 * j) = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rw [pack_and NN a.1.1 c.1.1 ha1 hc1]
    have e : pack NN a.1.1 &&& pack NN c.1.1 &&& P.getD j 0 = (pack NN a.1.1 &&& P.getD j 0) &&& (pack NN c.1.1 &&& P.getD j 0) :=
      and_op false _ _ _
    rw [e]
    rcases h' with h1 | h1
    · rw [ha.2.2.2.1 j hj h1]; simp
    · rw [hc.2.2.2.1 j hj h1]; simp
  · have h' : (a.2.1.2.1 &&& c.2.1.2.1).testBit (5 * j) = true := h
    rw [Nat.testBit_and, Bool.and_eq_true] at h'
    rw [pack_and NN a.1.1 c.1.1 ha1 hc1]
    have e : pack NN a.1.1 &&& pack NN c.1.1 &&& P.getD j 0 = (pack NN a.1.1 &&& P.getD j 0) &&& (pack NN c.1.1 &&& P.getD j 0) :=
      and_op false _ _ _
    rw [e, ha.2.2.2.2 j hj h'.1, hc.2.2.2.2 j hj h'.2, Nat.and_self]

theorem WOk_or {NN : Nat} {P : List Nat} {a c : W}
    (ha : WOk NN P a) (hc : WOk NN P c) (s : Nat) (fr : Bool) (idx : Nat) :
    let fa := a.2.1.1 &&& c.2.1.1
    let fb := a.2.1.2.1 ||| c.2.1.2.1
    WOk NN P (((a.1.1.1 ||| c.1.1.1, a.1.1.2 ||| c.1.1.2), s), ((fa, fb, fa ||| fb), (fr, idx))) := by
  refine ⟨isPk_and ha.1, isPk_or ha.2.1 hc.2.1, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have h' : (a.2.1.1 &&& c.2.1.1).testBit (5 * j) = true := h
    rw [Nat.testBit_and, Bool.and_eq_true] at h'
    rw [pack_or NN a.1.1 c.1.1]
    have e : (pack NN a.1.1 ||| pack NN c.1.1) &&& P.getD j 0 = (pack NN a.1.1 &&& P.getD j 0) ||| (pack NN c.1.1 &&& P.getD j 0) :=
      and_op true _ _ _
    rw [e, ha.2.2.2.1 j hj h'.1, hc.2.2.2.1 j hj h'.2]; simp
  · have h' : (a.2.1.2.1 ||| c.2.1.2.1).testBit (5 * j) = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rw [pack_or NN a.1.1 c.1.1]
    have e : (pack NN a.1.1 ||| pack NN c.1.1) &&& P.getD j 0 = (pack NN a.1.1 &&& P.getD j 0) ||| (pack NN c.1.1 &&& P.getD j 0) :=
      and_op true _ _ _
    rw [e]
    rcases h' with h1 | h1
    · rw [ha.2.2.2.2 j hj h1]; apply Nat.eq_of_testBit_eq; intro i; simp
    · rw [hc.2.2.2.2 j hj h1]; apply Nat.eq_of_testBit_eq; intro i; simp

theorem WOk_not {NN AA : Nat} {P : List Nat} (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0)
    {a : W} (ha1 : a.1.1.1 < 2 ^ NN) (ha : WOk NN P a) (s : Nat) (fr : Bool) (idx : Nat) :
    WOk NN P (((a.1.1.1 ^^^ AA, a.1.1.2 ^^^ AA), s), ((a.2.1.2.1, a.2.1.1, a.2.1.2.2), (fr, idx))) := by
  refine ⟨ha.2.1, ha.1, by rw [ha.2.2.1, Nat.or_comm], fun j hj h => ?_, fun j hj h => ?_⟩
  · rw [pack_xor NN a.1.1 (AA, AA) ha1 hA, and_neg (hP j hj), ha.2.2.2.2 j hj h]; simp
  · rw [pack_xor NN a.1.1 (AA, AA) ha1 hA, and_neg (hP j hj), ha.2.2.2.1 j hj h]; simp

def Cl (P : List Nat) (T k n : Nat) (b : Nat → Nat) (S : Finset Nat) : Prop :=
  ∀ j < P.length, ∀ q, q + b j < k → ¬ Sol (P.getD j 0) (T &&& P.getD j 0) q n (C (P.getD j 0) (Im (P.getD j 0) S))

theorem cnt_le {NN AA : Nat} {P : List Nat}
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    {k k' t n : Nat} {ws : List W} {S : Finset Nat} {b : Nat → Nat}
    (hnd : (ws.map (fun w => pack NN w.1.1)).Nodup)
    (hmem : ∀ x, x ∈ S ↔ ∃ w ∈ ws, pack NN w.1.1 = x)
    (hw : ∀ w ∈ ws, WOk NN P w) (hcl : Cl P AA k n b S)
    (hm : Min (pack NN (AA, AA)) AA k' t S) (hk : k' ≤ k) (htn : t ≤ n) :
    ∀ j < P.length, cnt ws j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := hP j hj
  obtain ⟨q, hq, hs⟩ := Min_const_gen p1 p2 p3 hm
  have hqb : ¬ q + b j < k := fun h => hcl j hj q h (Sol_mono hs le_rfl htn subset_rfl)
  have hle : cnt ws j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt ws j = (ws.filter (fun w => w.2.1.2.2.testBit (5 * j))).length := by
      clear hnd hmem hw
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.2.1.2.2.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map (fun w : W => pack NN w.1.1),
        ← List.toFinset_card_of_nodup (hnd.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨(hmem _).mpr ⟨w, h1, rfl⟩, WOk_cst (hw w h1) hj h2⟩
  omega

def okPList (NN : Nat) (P : List Nat) (ws : List W) : Bool :=
  let m1 := pL (List.replicate P.length 1)
  ws.all (fun w =>
    Nat.beq (Nat.land w.2.1.1 m1) w.2.1.1 &&
    Nat.beq (Nat.land w.2.1.2.1 m1) w.2.1.2.1 &&
    Nat.beq w.2.1.2.2 (Nat.lor w.2.1.1 w.2.1.2.1) &&
    (List.range P.length).all (fun j =>
      (!(w.2.1.1.testBit (5 * j)) || Nat.beq (Nat.land (pack NN w.1.1) (P.getD j 0)) 0) &&
      (!(w.2.1.2.1.testBit (5 * j)) || Nat.beq (Nat.land (pack NN w.1.1) (P.getD j 0)) (P.getD j 0))))

theorem okPList_spec {NN : Nat} {P : List Nat} {ws : List W} (h : okPList NN P ws = true) :
    ∀ w ∈ ws, WOk NN P w := by
  simp only [okPList, List.all_eq_true, Bool.and_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  intro w hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h w hw
  have hm1 : pL (List.replicate P.length 1) = pk P.length (fun _ => 1) := pL_replicate P.length 1
  refine ⟨isPk_of_and_one (by rw [← hm1]; exact Nat.eq_of_beq_eq_true h1),
          isPk_of_and_one (by rw [← hm1]; exact Nat.eq_of_beq_eq_true h2),
          Nat.eq_of_beq_eq_true h3, fun j hj hbit => ?_, fun j hj hbit => ?_⟩
  · rcases (h4 j hj).1 with h0 | heq
    · rw [h0] at hbit; exact Bool.noConfusion hbit
    · exact Nat.eq_of_beq_eq_true heq
  · rcases (h4 j hj).2 with h0 | heq
    · rw [h0] at hbit; exact Bool.noConfusion hbit
    · exact Nat.eq_of_beq_eq_true heq

def biKey (d : Bool) (i j : Nat) : Nat :=
  let lo := bif Nat.ble i j then i else j
  let hi := bif Nat.ble i j then j else i
  1 + lo * 32 + hi * 2 + (bif d then 1 else 0)

theorem biKey_pos (d : Bool) (i j : Nat) : 0 < biKey d i j := by unfold biKey; dsimp only; omega

theorem biKey_symm (d : Bool) (i j : Nat) : biKey d i j = biKey d j i := by
  unfold biKey
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := by omega
      subst this; rfl
    · rw [Nat.ble_eq_true_of_le h1, Bool.eq_false_iff.mpr (fun h => h2 (Nat.le_of_ble_eq_true h))]; simp
  · have h2 : j ≤ i := by omega
    rw [Nat.ble_eq_true_of_le h2, Bool.eq_false_iff.mpr (fun h => h1 (Nat.le_of_ble_eq_true h))]; simp

theorem biKey_inj {d1 d2 : Bool} {i1 j1 i2 j2 : Nat}
    (hi1 : i1 < 16) (hj1 : j1 < 16) (hi2 : i2 < 16) (hj2 : j2 < 16)
    (heq : biKey d1 i1 j1 = biKey d2 i2 j2) :
    d1 = d2 ∧ ((i1 = i2 ∧ j1 = j2) ∨ (i1 = j2 ∧ j1 = i2)) := by
  unfold biKey at heq
  cases h1 : Nat.ble i1 j1 <;> cases h2 : Nat.ble i2 j2 <;> cases d1 <;> cases d2 <;>
    simp only [h1, h2, Bool.cond_true, Bool.cond_false] at heq
  all_goals first
    | (have := Nat.le_of_ble_eq_true h1; omega)
    | (have := Nat.le_of_ble_eq_true h2; omega)
    | omega
    | (exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
    | (exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩)

def AllGt (keyOf : Bool → Nat → Nat → Nat) (pkey m T : Nat) : Nat → Nat → Finset Nat → Finset Nat → Prop
  | 0, t, S, _ => t = 0 ∧ S = {T}
  | k + 1, t, S, St =>
      (∃ t', t = t' + 1 ∧ ∃ a U, S = insert a U ∧ AllGt keyOf pkey m T k t' (insert (a ^^^ m) U) (St ∩ U)) ∨
      (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧ (a ∈ St → b ∈ St → pkey < keyOf d a b) ∧
        AllGt keyOf pkey m T k t (insert (op d a b) U) (St ∩ U))

def LiveQ (keyOf : Bool → Nat → Nat → Nat) (m T : Nat) : Nat → Nat → Finset Nat → Finset Nat → Bool → Nat → Prop
  | 0, t, S, _, _, _ => t = 0 ∧ S = {T}
  | k + 1, t, S, St, phase, pkey =>
      (∃ t', t = t' + 1 ∧ ∃ a U, S = insert a U ∧ LiveQ keyOf m T k t' (insert (a ^^^ m) U) (St ∩ U) true 0) ∨
      (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧
        ((a ∈ St ∧ b ∈ St ∧ phase = false ∧ pkey < keyOf d a b ∧
          LiveQ keyOf m T k t (insert (op d a b) U) (St ∩ U) false (keyOf d a b)) ∨
         (¬(a ∈ St ∧ b ∈ St) ∧ LiveQ keyOf m T k t (insert (op d a b) U) (St ∩ U) true 0)))

theorem AllGt_live {keyOf : Bool → Nat → Nat → Nat} {pkey m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat},
    AllGt keyOf pkey m T k t S St → Live m T k t S := by
  intro k; induction k with
  | zero => intro t S St h; exact h
  | succ k ih =>
    intro t S St h
    rcases h with ⟨t', rfl, a, U, rfl, h1⟩ | ⟨d, a, b, U, hab, rfl, _, h1⟩
    · exact Or.inl ⟨t', rfl, a, U, rfl, ih h1⟩
    · exact Or.inr ⟨d, a, b, U, hab, rfl, ih h1⟩

theorem LiveQ_live {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat} {ph : Bool} {pk0 : Nat},
    LiveQ keyOf m T k t S St ph pk0 → Live m T k t S := by
  intro k; induction k with
  | zero => intro t S St ph pk0 h; exact h
  | succ k ih =>
    intro t S St ph pk0 h
    rcases h with ⟨t', rfl, a, U, rfl, h1⟩ | ⟨d, a, b, U, hab, rfl, ⟨_, _, _, _, h1⟩ | ⟨_, h1⟩⟩
    · exact Or.inl ⟨t', rfl, a, U, rfl, ih h1⟩
    · exact Or.inr ⟨d, a, b, U, hab, rfl, ih h1⟩
    · exact Or.inr ⟨d, a, b, U, hab, rfl, ih h1⟩

theorem LiveQ_to_AllGt {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat} {ph : Bool} {pk0 : Nat},
    LiveQ keyOf m T k t S St ph pk0 → ∀ pk1, (ph = false → pk1 ≤ pk0) → AllGt keyOf pk1 m T k t S St := by
  intro k; induction k with
  | zero => intro t S St ph pk0 h _ _; exact h
  | succ k ih =>
    intro t S St ph pk0 h pk1 hle
    rcases h with ⟨t', rfl, a, U, rfl, h1⟩ | ⟨d, a, b, U, hab, rfl, ⟨ha, hb, hph, hlt, h1⟩ | ⟨hns, h1⟩⟩
    · exact Or.inl ⟨t', rfl, a, U, rfl, ih h1 pk1 (fun hf => Bool.noConfusion hf)⟩
    · have hle' := hle hph
      refine Or.inr ⟨d, a, b, U, hab, rfl, fun _ _ => by omega, ih h1 pk1 (fun _ => by omega)⟩
    · refine Or.inr ⟨d, a, b, U, hab, rfl, fun ha hb => absurd ⟨ha, hb⟩ hns, ih h1 pk1 (fun hf => Bool.noConfusion hf)⟩

theorem AllGt_of_Live {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} (hpos : ∀ d a b, 0 < keyOf d a b) :
    ∀ {k t : Nat} {S St : Finset Nat}, Live m T k t S → AllGt keyOf 0 m T k t S St := by
  intro k; induction k with
  | zero => intro t S St h; exact h
  | succ k ih =>
    intro t S St h
    rcases h with ⟨t', rfl, a, U, rfl, h1⟩ | ⟨d, a, b, U, hab, rfl, h1⟩
    · exact Or.inl ⟨t', rfl, a, U, rfl, ih h1⟩
    · exact Or.inr ⟨d, a, b, U, hab, rfl, fun _ _ => hpos d a b, ih h1⟩

theorem AllGt_st_eq {keyOf : Bool → Nat → Nat → Nat} {pkey m T : Nat} {k t : Nat} {S St1 St2 : Finset Nat}
    (h : St1 = St2) (ha : AllGt keyOf pkey m T k t S St1) : AllGt keyOf pkey m T k t S St2 := by
  subst h; exact ha

set_option maxHeartbeats 800000 in
theorem AllGt_to_LiveQ {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} :
    ∀ (k : Nat) (t pkey : Nat) (S St : Finset Nat),
      (∀ d1 d2 a1 b1 a2 b2, a1 ∈ St → b1 ∈ St → a2 ∈ St → b2 ∈ St → a1 ≠ b1 → a2 ≠ b2 →
        keyOf d1 a1 b1 = keyOf d2 a2 b2 → op d1 a1 b1 = op d2 a2 b2) →
      Min m T k t S → St ⊆ S → AllGt keyOf pkey m T k t S St →
      LiveQ keyOf m T k t S St false pkey := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t pkey S St hkey_inj hmin hStS hgt
  have hkey_sub : ∀ {St' : Finset Nat}, St' ⊆ St →
      ∀ d1 d2 a1 b1 a2 b2, a1 ∈ St' → b1 ∈ St' → a2 ∈ St' → b2 ∈ St' → a1 ≠ b1 → a2 ≠ b2 →
        keyOf d1 a1 b1 = keyOf d2 a2 b2 → op d1 a1 b1 = op d2 a2 b2 :=
    fun hs d1 d2 a1 b1 a2 b2 ha1 hb1 ha2 hb2 => hkey_inj d1 d2 a1 b1 a2 b2 (hs ha1) (hs hb1) (hs ha2) (hs hb2)
  rcases k with _ | k
  · exact hgt
  · rcases hgt with ⟨t', rfl, c, U0, rfl, hgt1⟩ | ⟨d0, x, y, U0, hxy, rfl, hgt0, hgt1⟩
    · have hu : Un m c (insert c U0) (insert (c ^^^ m) U0) := ⟨U0, rfl, rfl⟩
      have hl1 := AllGt_live hgt1
      have hmin1 := Un_min hu hl1 hmin.2
      have hSt1 : St ∩ U0 ⊆ insert (c ^^^ m) U0 := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
      have hq1 := ih k (by omega) t' pkey (insert (c ^^^ m) U0) (St ∩ U0) (hkey_sub Finset.inter_subset_left) hmin1 hSt1 hgt1
      cases k with
      | zero => exact Or.inl ⟨t', rfl, c, U0, rfl, hq1⟩
      | succ k' =>
        rcases hq1 with ⟨t'', rfl, a1, U1, hS1, hq2⟩ | ⟨d, a, b, U1, hab, hS1, ⟨ha, hb, _, hlt, hq2⟩ | ⟨hns, hq2⟩⟩
        · exact Or.inl ⟨t'' + 1, rfl, c, U0, rfl, Or.inl ⟨t'', rfl, a1, U1, hS1, hq2⟩⟩
        · have haSt : a ∈ St := (Finset.mem_inter.mp ha).1
          have hbSt : b ∈ St := (Finset.mem_inter.mp hb).1
          have haU0 : a ∈ U0 := (Finset.mem_inter.mp ha).2
          have hbU0 : b ∈ U0 := (Finset.mem_inter.mp hb).2
          have hcm_notS : c ^^^ m ∉ insert c U0 := fun h => Un_fresh hu hl1 hmin.2 (sub_C _ _ (by simpa using h))
          have hcm_ne_a : c ^^^ m ≠ a := fun e => hcm_notS (by rw [e]; exact Finset.mem_insert_of_mem haU0)
          have hcm_ne_b : c ^^^ m ≠ b := fun e => hcm_notS (by rw [e]; exact Finset.mem_insert_of_mem hbU0)
          have hcm_U1 : c ^^^ m ∈ U1 := by
            have h1 : c ^^^ m ∈ insert a (insert b U1) := by rw [← hS1]; simp
            simp only [Finset.mem_insert] at h1
            exact (h1.resolve_left hcm_ne_a).resolve_left hcm_ne_b
          have hg_notS1 : op d a b ∉ insert (c ^^^ m) U0 := by
            have hb_step : Bi d a b (insert (c ^^^ m) U0) (insert (op d a b) U1) := ⟨hab, U1, hS1, rfl⟩
            exact fun h => Bi_fresh hb_step (LiveQ_live hq2) hmin1.2 (sub_C _ _ (by simpa using h))
          have hg_ne_c : op d a b ≠ c := by
            intro e
            apply hmin.2 (k' + 1) (by omega)
            refine Or.inr (Or.inl ⟨t', rfl, c, sub_C _ _ (by simp), Sol_mono (Live_sol (LiveQ_live hq2)) le_rfl le_rfl fun z hz => ?_⟩)
            simp only [Finset.mem_coe, Finset.mem_insert] at hz
            rcases hz with rfl | hz
            · rw [e]; exact Or.inr (sub_C _ _ (by simp))
            · have h1 : z ∈ insert (c ^^^ m) U0 := by rw [hS1]; simp [hz]
              simp only [Finset.mem_insert] at h1
              rcases h1 with rfl | h1
              · exact Or.inl rfl
              · exact Or.inr (sub_C _ _ (by simp [h1]))
          set Umid : Finset Nat := insert c (U1.erase (c ^^^ m))
          have hS_eq : insert c U0 = insert a (insert b Umid) := by
            ext z; simp only [Umid, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | hz)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · by_cases hza : z = a
                · exact Or.inl hza
                · by_cases hzb : z = b
                  · exact Or.inr (Or.inl hzb)
                  · have h1 : z ∈ insert a (insert b U1) := by rw [← hS1]; exact Finset.mem_insert_of_mem hz
                    simp only [Finset.mem_insert] at h1
                    have hU1 : z ∈ U1 := (h1.resolve_left hza).resolve_left hzb
                    have hne : z ≠ c ^^^ m := fun e => hcm_notS (by rw [← e]; exact Finset.mem_insert_of_mem hz)
                    exact Or.inr (Or.inr (Or.inr ⟨hne, hU1⟩))
            · rintro (rfl | rfl | rfl | ⟨hne, hz⟩)
              · exact Or.inr haU0
              · exact Or.inr hbU0
              · exact Or.inl rfl
              · have h1 : z ∈ insert (c ^^^ m) U0 := by rw [hS1]; simp [hz]
                simp only [Finset.mem_insert] at h1
                exact Or.inr (h1.resolve_left hne)
          set U2 : Finset Nat := insert (op d a b) (U1.erase (c ^^^ m))
          have hS'_eq : insert (op d a b) Umid = insert c U2 := by
            ext z; simp only [Umid, U2, Finset.mem_insert]; tauto
          have hS2_eq : insert (c ^^^ m) U2 = insert (op d a b) U1 := by
            ext z; simp only [U2, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | rfl | ⟨_, hz⟩); exact Or.inr hcm_U1; exact Or.inl rfl; exact Or.inr hz
            · rintro (rfl | hz)
              · exact Or.inr (Or.inl rfl)
              · by_cases hzc : z = c ^^^ m
                · exact Or.inl hzc
                · exact Or.inr (Or.inr ⟨hzc, hz⟩)
          have hSt_mid : St ∩ Umid ∩ U2 = St ∩ U0 ∩ U1 := by
            ext z; simp only [Umid, U2, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hzSt, _⟩, (rfl | ⟨hne, hzU1⟩)⟩
              · have hzS : op d a b ∈ insert c U0 := hStS hzSt
                simp only [Finset.mem_insert] at hzS
                rcases hzS with h1 | h1
                · exact absurd h1 hg_ne_c
                · exact absurd (Finset.mem_insert_of_mem h1) hg_notS1
              · have h1 : z ∈ insert (c ^^^ m) U0 := by rw [hS1]; simp [hzU1]
                simp only [Finset.mem_insert] at h1
                exact ⟨⟨hzSt, h1.resolve_left hne⟩, hzU1⟩
            · rintro ⟨⟨hzSt, hzU0⟩, hzU1⟩
              have hne : z ≠ c ^^^ m := fun e => hcm_notS (by rw [← e]; exact Finset.mem_insert_of_mem hzU0)
              exact ⟨⟨hzSt, Or.inr ⟨hne, hzU1⟩⟩, Or.inr ⟨hne, hzU1⟩⟩
          have hgt_tail : AllGt keyOf (keyOf d a b) m T (k' + 1) (t' + 1) (insert (op d a b) Umid) (St ∩ Umid) := by
            rw [hS'_eq]
            refine Or.inl ⟨t', rfl, c, U2, rfl, ?_⟩
            rw [hS2_eq]
            exact AllGt_st_eq hSt_mid.symm (LiveQ_to_AllGt hq2 (keyOf d a b) (fun _ => le_rfl))
          have hmin_mid : Min m T (k' + 1) (t' + 1) (insert (op d a b) Umid) :=
            Bi_min ⟨hab, Umid, hS_eq, rfl⟩ (AllGt_live hgt_tail) hmin.2
          have hSt_sub : St ∩ Umid ⊆ insert (op d a b) Umid := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
          have hq_mid := ih (k' + 1) (by omega) (t' + 1) (keyOf d a b) (insert (op d a b) Umid) (St ∩ Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
          exact Or.inr ⟨d, a, b, Umid, hab, hS_eq, Or.inl ⟨haSt, hbSt, rfl, hlt, hq_mid⟩⟩
        · exact Or.inl ⟨t', rfl, c, U0, rfl, Or.inr ⟨d, a, b, U1, hab, hS1, Or.inr ⟨hns, hq2⟩⟩⟩
    · have hb0 : Bi d0 x y (insert x (insert y U0)) (insert (op d0 x y) U0) := ⟨hxy, U0, rfl, rfl⟩
      have hl1 := AllGt_live hgt1
      have hmin1 := Bi_min hb0 hl1 hmin.2
      have hSt1 : St ∩ U0 ⊆ insert (op d0 x y) U0 := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
      have hq1 := ih k (by omega) t pkey (insert (op d0 x y) U0) (St ∩ U0) (hkey_sub Finset.inter_subset_left) hmin1 hSt1 hgt1
      by_cases hxySt : x ∈ St ∧ y ∈ St
      · cases k with
        | zero => exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inl ⟨hxySt.1, hxySt.2, rfl, hgt0 hxySt.1 hxySt.2, hq1⟩⟩
        | succ k' =>
          rcases hq1 with ⟨t'', rfl, a1, U1, hS1, hq2⟩ | ⟨d, a, b, U1, hab, hS1, ⟨ha, hb, _, hlt, hq2⟩ | ⟨hns, hq2⟩⟩
          · exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inl ⟨hxySt.1, hxySt.2, rfl, hgt0 hxySt.1 hxySt.2, Or.inl ⟨t'', rfl, a1, U1, hS1, hq2⟩⟩⟩
          · by_cases hord : keyOf d0 x y < keyOf d a b
            · have hq1' : LiveQ keyOf m T (k' + 1) t (insert (op d0 x y) U0) (St ∩ U0) false (keyOf d0 x y) :=
                Or.inr ⟨d, a, b, U1, hab, hS1, Or.inl ⟨ha, hb, rfl, hord, hq2⟩⟩
              exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inl ⟨hxySt.1, hxySt.2, rfl, hgt0 hxySt.1 hxySt.2, hq1'⟩⟩
            · have haSt : a ∈ St := (Finset.mem_inter.mp ha).1
              have hbSt : b ∈ St := (Finset.mem_inter.mp hb).1
              have haU0 : a ∈ U0 := (Finset.mem_inter.mp ha).2
              have hbU0 : b ∈ U0 := (Finset.mem_inter.mp hb).2
              have hg0_notS : op d0 x y ∉ insert x (insert y U0) := fun h => Bi_fresh hb0 hl1 hmin.2 (sub_C _ _ (by simpa using h))
              have hg_notS1 : op d a b ∉ insert (op d0 x y) U0 := by
                have hb_step : Bi d a b (insert (op d0 x y) U0) (insert (op d a b) U1) := ⟨hab, U1, hS1, rfl⟩
                exact fun h => Bi_fresh hb_step (LiveQ_live hq2) hmin1.2 (sub_C _ _ (by simpa using h))
              have hkey_ne : keyOf d0 x y ≠ keyOf d a b := by
                intro e
                have heq := hkey_inj d0 d x y a b hxySt.1 hxySt.2 haSt hbSt hxy hab e
                exact hg_notS1 (by rw [← heq]; simp)
              have hlt_swap : keyOf d a b < keyOf d0 x y := by omega
              have hg0_ne_a : op d0 x y ≠ a := fun e => hg0_notS (by rw [e]; simp [haU0])
              have hg0_ne_b : op d0 x y ≠ b := fun e => hg0_notS (by rw [e]; simp [hbU0])
              have hg0_U1 : op d0 x y ∈ U1 := by
                have h1 : op d0 x y ∈ insert a (insert b U1) := by rw [← hS1]; simp
                simp only [Finset.mem_insert] at h1
                exact (h1.resolve_left hg0_ne_a).resolve_left hg0_ne_b
              have hg_notS : op d a b ∉ insert x (insert y U0) := by
                intro hmem
                apply hmin.2 (k' + 1) (by omega)
                refine Or.inr (Or.inr ⟨d0, x, sub_C _ _ (by simp), y, sub_C _ _ (by simp),
                  Sol_mono (Live_sol (LiveQ_live hq2)) le_rfl le_rfl fun z hz => ?_⟩)
                simp only [Finset.mem_coe, Finset.mem_insert] at hz
                rcases hz with rfl | hz
                · exact Or.inr (sub_C _ _ (by simpa using hmem))
                · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hz]
                  simp only [Finset.mem_insert] at h1
                  rcases h1 with rfl | h1
                  · exact Or.inl rfl
                  · exact Or.inr (sub_C _ _ (by simp [h1]))
              set Umid : Finset Nat := insert x (insert y (U1.erase (op d0 x y)))
              have hS_eq : insert x (insert y U0) = insert a (insert b Umid) := by
                ext z; simp only [Umid, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | hz)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · by_cases hza : z = a
                    · exact Or.inl hza
                    · by_cases hzb : z = b
                      · exact Or.inr (Or.inl hzb)
                      · have h1 : z ∈ insert a (insert b U1) := by rw [← hS1]; exact Finset.mem_insert_of_mem hz
                        simp only [Finset.mem_insert] at h1
                        have hU1 : z ∈ U1 := (h1.resolve_left hza).resolve_left hzb
                        have hne : z ≠ op d0 x y := fun e => hg0_notS (by rw [← e]; simp [hz])
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne, hU1⟩)))
                · rintro (rfl | rfl | rfl | rfl | ⟨hne, hz⟩)
                  · exact Or.inr (Or.inr haU0)
                  · exact Or.inr (Or.inr hbU0)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hz]
                    simp only [Finset.mem_insert] at h1
                    exact Or.inr (Or.inr (h1.resolve_left hne))
              set U2 : Finset Nat := insert (op d a b) (U1.erase (op d0 x y))
              have hS'_eq : insert (op d a b) Umid = insert x (insert y U2) := by
                ext z; simp only [Umid, U2, Finset.mem_insert]; tauto
              have hS2_eq : insert (op d0 x y) U2 = insert (op d a b) U1 := by
                ext z; simp only [U2, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | ⟨_, hz⟩); exact Or.inr hg0_U1; exact Or.inl rfl; exact Or.inr hz
                · rintro (rfl | hz)
                  · exact Or.inr (Or.inl rfl)
                  · by_cases hzg : z = op d0 x y
                    · exact Or.inl hzg
                    · exact Or.inr (Or.inr ⟨hzg, hz⟩)
              have hSt_mid : St ∩ Umid ∩ U2 = St ∩ U0 ∩ U1 := by
                ext z; simp only [Umid, U2, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro ⟨⟨hzSt, _⟩, (rfl | ⟨hne, hzU1⟩)⟩
                  · exact absurd (hStS hzSt) hg_notS
                  · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hzU1]
                    simp only [Finset.mem_insert] at h1
                    exact ⟨⟨hzSt, h1.resolve_left hne⟩, hzU1⟩
                · rintro ⟨⟨hzSt, hzU0⟩, hzU1⟩
                  have hne : z ≠ op d0 x y := fun e => hg0_notS (by rw [← e]; simp [hzU0])
                  exact ⟨⟨hzSt, Or.inr (Or.inr ⟨hne, hzU1⟩)⟩, Or.inr ⟨hne, hzU1⟩⟩
              have hgt_tail : AllGt keyOf (keyOf d a b) m T (k' + 1) t (insert (op d a b) Umid) (St ∩ Umid) := by
                rw [hS'_eq]
                refine Or.inr ⟨d0, x, y, U2, hxy, rfl, fun _ _ => hlt_swap, ?_⟩
                rw [hS2_eq]
                exact AllGt_st_eq hSt_mid.symm (LiveQ_to_AllGt hq2 (keyOf d a b) (fun _ => le_rfl))
              have hmin_mid : Min m T (k' + 1) t (insert (op d a b) Umid) :=
                Bi_min ⟨hab, Umid, hS_eq, rfl⟩ (AllGt_live hgt_tail) hmin.2
              have hSt_sub : St ∩ Umid ⊆ insert (op d a b) Umid := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
              have hq_mid := ih (k' + 1) (by omega) t (keyOf d a b) (insert (op d a b) Umid) (St ∩ Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
              exact Or.inr ⟨d, a, b, Umid, hab, hS_eq, Or.inl ⟨haSt, hbSt, rfl, hlt, hq_mid⟩⟩
          · exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inl ⟨hxySt.1, hxySt.2, rfl, hgt0 hxySt.1 hxySt.2,
              Or.inr ⟨d, a, b, U1, hab, hS1, Or.inr ⟨hns, hq2⟩⟩⟩⟩
      · cases k with
        | zero => exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inr ⟨hxySt, hq1⟩⟩
        | succ k' =>
          rcases hq1 with ⟨t'', rfl, a1, U1, hS1, hq2⟩ | ⟨d, a, b, U1, hab, hS1, ⟨ha, hb, _, hlt, hq2⟩ | ⟨hns, hq2⟩⟩
          · exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inr ⟨hxySt, Or.inl ⟨t'', rfl, a1, U1, hS1, hq2⟩⟩⟩
          · have haSt : a ∈ St := (Finset.mem_inter.mp ha).1
            have hbSt : b ∈ St := (Finset.mem_inter.mp hb).1
            have haU0 : a ∈ U0 := (Finset.mem_inter.mp ha).2
            have hbU0 : b ∈ U0 := (Finset.mem_inter.mp hb).2
            have hg0_notS : op d0 x y ∉ insert x (insert y U0) := fun h => Bi_fresh hb0 hl1 hmin.2 (sub_C _ _ (by simpa using h))
            have hg0_ne_a : op d0 x y ≠ a := fun e => hg0_notS (by rw [e]; simp [haU0])
            have hg0_ne_b : op d0 x y ≠ b := fun e => hg0_notS (by rw [e]; simp [hbU0])
            have hg0_U1 : op d0 x y ∈ U1 := by
              have h1 : op d0 x y ∈ insert a (insert b U1) := by rw [← hS1]; simp
              simp only [Finset.mem_insert] at h1
              exact (h1.resolve_left hg0_ne_a).resolve_left hg0_ne_b
            have hg_notS : op d a b ∉ insert x (insert y U0) := by
              intro hmem
              apply hmin.2 (k' + 1) (by omega)
              refine Or.inr (Or.inr ⟨d0, x, sub_C _ _ (by simp), y, sub_C _ _ (by simp),
                Sol_mono (Live_sol (LiveQ_live hq2)) le_rfl le_rfl fun z hz => ?_⟩)
              simp only [Finset.mem_coe, Finset.mem_insert] at hz
              rcases hz with rfl | hz
              · exact Or.inr (sub_C _ _ (by simpa using hmem))
              · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hz]
                simp only [Finset.mem_insert] at h1
                rcases h1 with rfl | h1
                · exact Or.inl rfl
                · exact Or.inr (sub_C _ _ (by simp [h1]))
            set Umid : Finset Nat := insert x (insert y (U1.erase (op d0 x y)))
            have hS_eq : insert x (insert y U0) = insert a (insert b Umid) := by
              ext z; simp only [Umid, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | hz)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · by_cases hza : z = a
                  · exact Or.inl hza
                  · by_cases hzb : z = b
                    · exact Or.inr (Or.inl hzb)
                    · have h1 : z ∈ insert a (insert b U1) := by rw [← hS1]; exact Finset.mem_insert_of_mem hz
                      simp only [Finset.mem_insert] at h1
                      have hU1 : z ∈ U1 := (h1.resolve_left hza).resolve_left hzb
                      have hne : z ≠ op d0 x y := fun e => hg0_notS (by rw [← e]; simp [hz])
                      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne, hU1⟩)))
              · rintro (rfl | rfl | rfl | rfl | ⟨hne, hz⟩)
                · exact Or.inr (Or.inr haU0)
                · exact Or.inr (Or.inr hbU0)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hz]
                  simp only [Finset.mem_insert] at h1
                  exact Or.inr (Or.inr (h1.resolve_left hne))
            set U2 : Finset Nat := insert (op d a b) (U1.erase (op d0 x y))
            have hS'_eq : insert (op d a b) Umid = insert x (insert y U2) := by
              ext z; simp only [Umid, U2, Finset.mem_insert]; tauto
            have hS2_eq : insert (op d0 x y) U2 = insert (op d a b) U1 := by
              ext z; simp only [U2, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro (rfl | rfl | ⟨_, hz⟩); exact Or.inr hg0_U1; exact Or.inl rfl; exact Or.inr hz
              · rintro (rfl | hz)
                · exact Or.inr (Or.inl rfl)
                · by_cases hzg : z = op d0 x y
                  · exact Or.inl hzg
                  · exact Or.inr (Or.inr ⟨hzg, hz⟩)
            have hSt_mid : St ∩ Umid ∩ U2 = St ∩ U0 ∩ U1 := by
              ext z; simp only [Umid, U2, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hzSt, _⟩, (rfl | ⟨hne, hzU1⟩)⟩
                · exact absurd (hStS hzSt) hg_notS
                · have h1 : z ∈ insert (op d0 x y) U0 := by rw [hS1]; simp [hzU1]
                  simp only [Finset.mem_insert] at h1
                  exact ⟨⟨hzSt, h1.resolve_left hne⟩, hzU1⟩
              · rintro ⟨⟨hzSt, hzU0⟩, hzU1⟩
                have hne : z ≠ op d0 x y := fun e => hg0_notS (by rw [← e]; simp [hzU0])
                exact ⟨⟨hzSt, Or.inr (Or.inr ⟨hne, hzU1⟩)⟩, Or.inr ⟨hne, hzU1⟩⟩
            have hgt_tail : AllGt keyOf (keyOf d a b) m T (k' + 1) t (insert (op d a b) Umid) (St ∩ Umid) := by
              rw [hS'_eq]
              refine Or.inr ⟨d0, x, y, U2, hxy, rfl, fun hx hy => absurd ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩ hxySt, ?_⟩
              rw [hS2_eq]
              exact AllGt_st_eq hSt_mid.symm (LiveQ_to_AllGt hq2 (keyOf d a b) (fun _ => le_rfl))
            have hmin_mid : Min m T (k' + 1) t (insert (op d a b) Umid) :=
              Bi_min ⟨hab, Umid, hS_eq, rfl⟩ (AllGt_live hgt_tail) hmin.2
            have hSt_sub : St ∩ Umid ⊆ insert (op d a b) Umid := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
            have hq_mid := ih (k' + 1) (by omega) t (keyOf d a b) (insert (op d a b) Umid) (St ∩ Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
            exact Or.inr ⟨d, a, b, Umid, hab, hS_eq, Or.inl ⟨haSt, hbSt, rfl, hlt, hq_mid⟩⟩
          · exact Or.inr ⟨d0, x, y, U0, hxy, rfl, Or.inr ⟨hxySt, Or.inr ⟨d, a, b, U1, hab, hS1, Or.inr ⟨hns, hq2⟩⟩⟩⟩

theorem LiveQ_true_mono_st {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St1 St2 : Finset Nat},
    St2 ⊆ St1 → LiveQ keyOf m T k t S St1 true 0 → LiveQ keyOf m T k t S St2 true 0 := by
  intro k; induction k with
  | zero => intro t S St1 St2 _ h; exact h
  | succ k ih =>
    intro t S St1 St2 hsub h
    rcases h with ⟨t', rfl, a, U, rfl, h1⟩ | ⟨d, a, b, U, hab, rfl, ⟨_, _, hph, _, _⟩ | ⟨hns, h1⟩⟩
    · exact Or.inl ⟨t', rfl, a, U, rfl, ih (Finset.inter_subset_inter_right hsub) h1⟩
    · exact Bool.noConfusion hph
    · exact Or.inr ⟨d, a, b, U, hab, rfl, Or.inr ⟨fun ⟨ha, hb⟩ => hns ⟨hsub ha, hsub hb⟩, ih (Finset.inter_subset_inter_right hsub) h1⟩⟩

theorem first_move_Q1 {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} :
    ∀ (k t : Nat) (S St : Finset Nat),
      t ≤ 1 → Min m T k t S → St ⊆ S → 2 ≤ S.card → LiveQ keyOf m T k t S St true 0 →
      (∃ k0 d a b U, k = k0 + 1 ∧ a ≠ b ∧ S = insert a (insert b U) ∧ ¬(a ∈ St ∧ b ∈ St) ∧
        LiveQ keyOf m T k0 t (insert (op d a b) U) (St ∩ U) true 0) ∨
      (∃ k0 a U1 d c U2, k = k0 + 2 ∧ t = 1 ∧ S = insert a U1 ∧
        a ^^^ m ≠ c ∧ insert (a ^^^ m) U1 = insert (a ^^^ m) (insert c U2) ∧
        LiveQ keyOf m T k0 0 (insert (op d (a ^^^ m) c) U2) (St ∩ U1 ∩ U2) true 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S St ht1 hmin hStS hc hq
  rcases k with _ | k
  · rcases hq with ⟨_, rfl⟩; simp at hc
  · rcases hq with ⟨t0, rfl, a, U, rfl, hq1⟩ | ⟨d, a, b, U, hab, rfl, ⟨_, _, hph, _, _⟩ | ⟨hns, hq1⟩⟩
    · have ht0 : t0 = 0 := by omega
      subst ht0
      have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
      have hl1 := LiveQ_live hq1
      have hf := Un_fresh hu hl1 hmin.2
      have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
      have hmin1 := Un_min hu hl1 hmin.2
      have hSt1 : St ∩ U ⊆ insert (a ^^^ m) U := fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
      have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
        have h1 := Finset.card_insert_le a U
        rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
      have hnS1 : a ^^^ m ∈ insert (a ^^^ m) U := by simp
      have hst := phi_start hu hn
      have hmem_st : ∀ {z : Nat}, z ∈ insert (a ^^^ m) U → (z ∈ St ∩ U ↔ z ∈ St) := by
        intro z hz
        simp only [Finset.mem_inter, and_iff_left_iff_imp]
        intro hzSt
        simp only [Finset.mem_insert] at hz
        exact hz.resolve_left (fun e => hn (e ▸ hStS hzSt))
      rcases ih k (by omega) 0 (insert (a ^^^ m) U) (St ∩ U) (by omega) hmin1 hSt1 hc' hq1 with
        ⟨k0, d, x, y, U2, rfl, hxy, hS1, hns2, hq2⟩ | ⟨_, _, _, _, _, _, _, ht01, _⟩
      · have hb : Bi d x y (insert (a ^^^ m) U) (insert (op d x y) U2) := ⟨hxy, U2, hS1, rfl⟩
        by_cases hx : x = a ^^^ m
        · subst hx
          exact Or.inr ⟨k0, a, U, d, y, U2, rfl, rfl, rfl, hxy, hS1, hq2⟩
        by_cases hy : y = a ^^^ m
        · subst hy
          have hS1' : insert (a ^^^ m) U = insert (a ^^^ m) (insert x U2) := by rw [hS1]; ext z; simp; tauto
          rw [op_comm] at hq2
          exact Or.inr ⟨k0, a, U, d, x, U2, rfl, rfl, rfl, Ne.symm hxy, hS1', hq2⟩
        have hg : op d x y ≠ a ^^^ m := fun e => Bi_fresh hb (LiveQ_live hq2) hmin1.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
        have hns' : ¬(x ∈ St ∧ y ∈ St) := by
          intro ⟨hxSt, hySt⟩
          have hxS1 : x ∈ insert (a ^^^ m) U := by rw [hS1]; simp
          have hyS1 : y ∈ insert (a ^^^ m) U := by rw [hS1]; simp
          exact hns2 ⟨(hmem_st hxS1).mpr hxSt, (hmem_st hyS1).mpr hySt⟩
        have hbi_p := phi_bi (a := a) hb hx hy hg
        rw [hst] at hbi_p
        obtain ⟨_, Up, hSp, hS2p⟩ := hbi_p
        have hkeep := bi_keep hb hnS1 hx hy
        have hback := phi_back hkeep
        obtain ⟨Ub, hUb1, hUb2⟩ := hback
        have hSt_sub : St ∩ Up ∩ Ub ⊆ St ∩ U ∩ U2 := by
          intro z hz
          have hzSt := (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1
          have hzUb := (Finset.mem_inter.mp hz).2
          have hzS2 : z ∈ insert (op d x y) U2 := by rw [hUb2]; exact Finset.mem_insert_of_mem hzUb
          have hz_ne_g : z ≠ op d x y := fun e => Bi_fresh hb (LiveQ_live hq2) hmin1.2 (sub_C _ _ (by
            rw [← e]
            have h1 : z ∈ insert a U := hStS hzSt
            simp only [Finset.mem_insert] at h1
            have : z ∈ insert (a ^^^ m) U := by
              rcases h1 with hza | h1
              · exfalso
                have ha_not_S2 : op d x y ≠ a := fun e' => by
                  apply hmin.2 (k0 + 1) (by omega)
                  refine Or.inr (Or.inl ⟨0, rfl, a, sub_C _ _ (by simp), Sol_mono (Live_sol (LiveQ_live hq2)) le_rfl le_rfl fun w hw => ?_⟩)
                  simp only [Finset.mem_coe, Finset.mem_insert] at hw
                  rcases hw with rfl | hw
                  · rw [e']; exact Or.inr (sub_C _ _ (by simp))
                  · have h3 : w ∈ insert (a ^^^ m) U := by rw [hS1]; simp [hw]
                    simp only [Finset.mem_insert] at h3
                    rcases h3 with rfl | h3
                    · exact Or.inl rfl
                    · exact Or.inr (sub_C _ _ (by simp [h3]))
                exact ha_not_S2 (e.symm.trans hza)
              · exact Finset.mem_insert_of_mem h1
            simpa using this))
          have hzU2 : z ∈ U2 := (Finset.mem_insert.mp hzS2).resolve_left hz_ne_g
          have hzS1 : z ∈ insert (a ^^^ m) U := by rw [hS1]; simp [hzU2]
          exact Finset.mem_inter.mpr ⟨(hmem_st hzS1).mpr hzSt, hzU2⟩
        refine Or.inl ⟨k0 + 1, d, x, y, Up, rfl, hxy, hSp, hns', ?_⟩
        rw [← hS2p]
        exact Or.inl ⟨0, rfl, a, Ub, hUb1, by rw [← hUb2]; exact LiveQ_true_mono_st hSt_sub hq2⟩
      · omega
    · exact Bool.noConfusion hph
    · exact Or.inl ⟨k, d, a, b, U, rfl, hab, rfl, hns, hq1⟩

def st (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n

theorem st_eq (n : Nat) (f : Nat → Bool) : st n f = f n := by cases n <;> rfl
theorem bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
theorem nl (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem no (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nx (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nsub (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nadd (a b : Nat) : Nat.add a b = a + b := rfl

def segOk (AA : Nat) (s : Nat × Nat) : Bool :=
  decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2

def bitsOf (L : List (Nat × Nat)) : Nat := L.foldr (fun s x => 2 ^ s.2 ||| x) 0

theorem bitsOf_bit {L : List (Nat × Nat)} {h : Nat} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩

theorem carry {u A p h : Nat} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega

def Same (L : List (Nat × Nat)) (i j : Nat) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2

def Good (segsX segsY : List (Nat × Nat)) (NN AA : Nat) (w : Nat × Nat) : Prop :=
  (w.1 &&& AA = w.1 ∧ w.2 &&& AA = w.2) ∧
  (∀ i j, Same segsX i j → AA.testBit i = true → AA.testBit j = true → w.1.testBit i = w.1.testBit j) ∧
  (∀ i j, Same segsY i j → AA.testBit i = true → AA.testBit j = true → w.2.testBit i = w.2.testBit j)

def segConst (AA v : Nat) (s : Nat × Nat) : Bool :=
  (List.range (s.2 - s.1 - 1)).all (fun d =>
    let i := s.1 + 1 + d
    !AA.testBit i || (v.testBit i == v.testBit (s.1 + 1)))

def goodWord (AA : Nat) (segsX segsY : List (Nat × Nat)) (w : Nat × Nat) : Bool :=
  Nat.beq (Nat.land w.1 AA) w.1 && Nat.beq (Nat.land w.2 AA) w.2 &&
  segsX.all (segConst AA w.1) && segsY.all (segConst AA w.2)

theorem segConst_spec {AA v : Nat} {s : Nat × Nat} (h : segConst AA v s = true)
    {i j : Nat} (hi1 : s.1 < i) (hi2 : i < s.2) (hj1 : s.1 < j) (hj2 : j < s.2)
    (hAi : AA.testBit i = true) (hAj : AA.testBit j = true) : v.testBit i = v.testBit j := by
  simp only [segConst, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have h1 := (h (i - (s.1 + 1)) (by omega)).resolve_left (by rw [show s.1 + 1 + (i - (s.1 + 1)) = i by omega, hAi]; simp)
  have h2 := (h (j - (s.1 + 1)) (by omega)).resolve_left (by rw [show s.1 + 1 + (j - (s.1 + 1)) = j by omega, hAj]; simp)
  rw [show s.1 + 1 + (i - (s.1 + 1)) = i by omega] at h1
  rw [show s.1 + 1 + (j - (s.1 + 1)) = j by omega] at h2
  exact h1.trans h2.symm

theorem goodWord_spec {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {w : Nat × Nat}
    (h : goodWord AA segsX segsY w = true) : Good segsX segsY NN AA w := by
  simp only [goodWord, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨⟨Nat.eq_of_beq_eq_true h.1.1.1, Nat.eq_of_beq_eq_true h.1.1.2⟩, ?_, ?_⟩
  · intro i j ⟨s, hs, a1, a2, b1, b2⟩ hAi hAj
    exact segConst_spec (h.1.2 s hs) a1 a2 b1 b2 hAi hAj
  · intro i j ⟨s, hs, a1, a2, b1, b2⟩ hAi hAj
    exact segConst_spec (h.2 s hs) a1 a2 b1 b2 hAi hAj

theorem Good_and {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a b : Nat × Nat}
    (ha : Good segsX segsY NN AA a) (hb : Good segsX segsY NN AA b) :
    Good segsX segsY NN AA (a.1 &&& b.1, a.2 &&& b.2) := by
  refine ⟨⟨by rw [Nat.and_assoc, hb.1.1], by rw [Nat.and_assoc, hb.1.2]⟩, ?_, ?_⟩
  · intro i j hs hAi hAj; simp only [Nat.testBit_and, ha.2.1 i j hs hAi hAj, hb.2.1 i j hs hAi hAj]
  · intro i j hs hAi hAj; simp only [Nat.testBit_and, ha.2.2 i j hs hAi hAj, hb.2.2 i j hs hAi hAj]

theorem Good_or {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a b : Nat × Nat}
    (ha : Good segsX segsY NN AA a) (hb : Good segsX segsY NN AA b) :
    Good segsX segsY NN AA (a.1 ||| b.1, a.2 ||| b.2) := by
  refine ⟨⟨by rw [Nat.and_or_distrib_right, ha.1.1, hb.1.1], by rw [Nat.and_or_distrib_right, ha.1.2, hb.1.2]⟩, ?_, ?_⟩
  · intro i j hs hAi hAj; simp only [Nat.testBit_or, ha.2.1 i j hs hAi hAj, hb.2.1 i j hs hAi hAj]
  · intro i j hs hAi hAj; simp only [Nat.testBit_or, ha.2.2 i j hs hAi hAj, hb.2.2 i j hs hAi hAj]

theorem Good_not {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a : Nat × Nat}
    (ha : Good segsX segsY NN AA a) :
    Good segsX segsY NN AA (a.1 ^^^ AA, a.2 ^^^ AA) := by
  refine ⟨⟨by rw [and_neg (Nat.and_self AA), ha.1.1], by rw [and_neg (Nat.and_self AA), ha.1.2]⟩, ?_, ?_⟩
  · intro i j hs hAi hAj; simp only [Nat.testBit_xor, ha.2.1 i j hs hAi hAj, hAi, hAj]
  · intro i j hs hAi hAj; simp only [Nat.testBit_xor, ha.2.2 i j hs hAi hAj, hAi, hAj]

theorem flag_seg {AA : Nat} {L : List (Nat × Nat)} (hL : L.all (segOk AA) = true) {u : Nat}
    (hu : ∀ i, u.testBit i = true → AA.testBit i = true) {s : Nat × Nat} (hs : s ∈ L)
    (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.mp hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this

def hit (HX HY f e : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0))
    false (Nat.beq (Nat.land (Nat.land f e) HX) 0)

def hit4 (HX HY : Nat) (f e : Nat × Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (hit HX HY f.2 e.2) true (hit HX HY f.2 e.1))
      true (hit HX HY f.1 e.2))
    true (hit HX HY f.1 e.1)

def hitsE {α : Type} (edge : α → α → Bool) (f : α) (m : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih => Bool.rec (motive := fun _ => Bool) ih true (edge f e)) m

theorem hit_spec {HX HY : Nat} {segsX segsY : List (Nat × Nat)} (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY)
    {f e : Nat} (h : hit HX HY f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧
    (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [hX] at a3; rw [hY] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩

theorem hitsE_false {α : Type} {edge : α → α → Bool} {f : α} {m : List α} (h : ∀ e ∈ m, edge f e = false) :
    hitsE edge f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hitsE edge f m) true (edge f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl

theorem hitsE_true {α : Type} {edge : α → α → Bool} {f : α} {m : List α} (h : hitsE edge f m = true) :
    ∃ e ∈ m, edge f e = true := by
  by_contra hc; push Not at hc
  rw [hitsE_false fun e he => by simpa using hc e he] at h; simp at h

def msepLH (AA : Nat) (a : Nat × Nat) : Nat := Nat.land a.1 (Nat.xor a.2 AA)
def nsepLH (AA : Nat) (a : Nat × Nat) : Nat := Nat.land (Nat.xor a.1 AA) a.2
def sepLH (a : Nat × Nat) : Nat := Nat.xor a.1 a.2
def spLH (isNot : Bool) (AA : Nat) (a : Nat × Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (msepLH AA a) (sepLH a) isNot

theorem spLH_bit {NN AA : Nat} (hA : AA < 2 ^ NN) (isNot : Bool) {a : Nat × Nat}
    (ha1 : a.1 &&& AA = a.1) (ha2 : a.2 &&& AA = a.2) (i : Nat) :
    (spLH isNot AA a).testBit i = (AA.testBit i && sepb NN isNot (pack NN a) i) := by
  have h1lt : a.1 < 2 ^ NN := lt_of_and_eq hA ha1
  by_cases hAi : AA.testBit i = true
  · have hi : i < NN := by
      by_contra hge
      have hge' : NN ≤ i := by omega
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) hge'))
      rw [this] at hAi; exact Bool.noConfusion hAi
    cases isNot
    · simp only [spLH, msepLH, nl, nx, Nat.testBit_and, Nat.testBit_xor, hAi, Bool.true_and, sepb, Bool.cond_false,
        pack_testBit_lo NN a h1lt hi, pack_testBit_hi NN a h1lt i]
      cases a.1.testBit i <;> cases a.2.testBit i <;> rfl
    · simp only [spLH, sepLH, nx, Nat.testBit_xor, hAi, Bool.true_and, sepb, Bool.cond_true,
        pack_testBit_lo NN a h1lt hi, pack_testBit_hi NN a h1lt i]
  · simp only [Bool.not_eq_true] at hAi
    have hb1 : a.1.testBit i = false := by
      have := congrArg (fun z => z.testBit i) ha1; simp [hAi] at this; exact this
    have hb2 : a.2.testBit i = false := by
      have := congrArg (fun z => z.testBit i) ha2; simp [hAi] at this; exact this
    cases isNot <;> simp [spLH, msepLH, sepLH, nl, nx, hb1, hb2, hAi]

theorem nsepLH_bit {NN AA : Nat} (hA : AA < 2 ^ NN) {a : Nat × Nat}
    (ha1 : a.1 &&& AA = a.1) (ha2 : a.2 &&& AA = a.2) (i : Nat) :
    (nsepLH AA a).testBit i = (AA.testBit i && !(pack NN a).testBit i && (pack NN a).testBit (NN + i)) := by
  have h1lt : a.1 < 2 ^ NN := lt_of_and_eq hA ha1
  by_cases hAi : AA.testBit i = true
  · have hi : i < NN := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ i)))
      rw [this] at hAi; exact Bool.noConfusion hAi
    simp only [nsepLH, nl, nx, Nat.testBit_and, Nat.testBit_xor, hAi, Bool.true_and,
      pack_testBit_lo NN a h1lt hi, pack_testBit_hi NN a h1lt i]
    cases a.1.testBit i <;> cases a.2.testBit i <;> rfl
  · simp only [Bool.not_eq_true] at hAi
    have hb2 : a.2.testBit i = false := by
      have := congrArg (fun z => z.testBit i) ha2; simp [hAi] at this; exact this
    simp [nsepLH, nl, nx, hb2, hAi]

def covW (ws : List ((Nat × Nat) × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor w.2 ih) ws

def twiceW (ws : List ((Nat × Nat) × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land w.2 (covW t)) ih) ws

theorem covW_bit (i : Nat) (ws : List ((Nat × Nat) × Nat)) :
    (covW ws).testBit i = true ↔ ∃ w ∈ ws, w.2.testBit i = true := by
  induction ws with
  | nil => simp [covW]
  | cons w t ih => change (Nat.lor w.2 (covW t)).testBit i = true ↔ _; simp [no, ih]

theorem twiceW_bit (i : Nat) (ws : List ((Nat × Nat) × Nat)) (h : (twiceW ws).testBit i = false) :
    ws.Pairwise (fun a b => ¬ (a.2.testBit i = true ∧ b.2.testBit i = true)) := by
  induction ws with
  | nil => simp
  | cons w t ih =>
    change (Nat.lor (Nat.land w.2 (covW t)) (twiceW t)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.mpr ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (covW_bit i t).mpr ⟨w', hw', h2⟩
    simp [h1, this] at h

def RepLH (NN AA : Nat) (segsX segsY : List (Nat × Nat)) (isNot : Bool)
    (ws : List ((Nat × Nat) × Nat)) (S : Finset Nat) : Prop :=
  (ws.map (fun p => pack NN p.1)).Nodup ∧
  (ws.map (fun p => pack NN p.1)).toFinset = S ∧
  (∀ p ∈ ws, Good segsX segsY NN AA p.1 ∧ p.2 = spLH isNot AA p.1)

theorem RepLH_card {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
    {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat} (h : RepLH NN AA segsX segsY isNot ws S) :
    S.card = ws.length := by
  rw [← h.2.1, List.toFinset_card_of_nodup h.1, List.length_map]

theorem RepLH_mem {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
    {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat} (h : RepLH NN AA segsX segsY isNot ws S) {x : Nat} :
    x ∈ S ↔ ∃ p ∈ ws, pack NN p.1 = x := by
  rw [← h.2.1]; simp

theorem RepLH_lg {NN AA : Nat} (hA : AA < 2 ^ NN) {i : Nat} (hAi : AA.testBit i = true) :
    Lg NN (pack NN (AA, AA)) AA i := by
  have hi : i < NN := by
    by_contra hge
    have hge' : NN ≤ i := by omega
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) hge'))
    rw [this] at hAi; exact Bool.noConfusion hAi
  refine ⟨?_, ?_, hAi, ?_⟩
  · rw [pack_testBit_lo NN (AA, AA) hA hi]; exact hAi
  · rw [pack_testBit_hi NN (AA, AA) hA i]; exact hAi
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ NN + i)))

theorem uq_of_lh {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
    (hA : AA < 2 ^ NN) {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
    (hr : RepLH NN AA segsX segsY isNot ws S) {p : (Nat × Nat) × Nat} (hp : p ∈ ws) {i : Nat}
    (hu : (p.2 &&& (AA ^^^ twiceW ws)).testBit i = true) :
    AA.testBit i = true ∧ Uq NN isNot S (pack NN p.1) i := by
  simp only [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hu
  have hpg := hr.2.2 p hp
  rw [hpg.2, spLH_bit hA isNot hpg.1.1.1 hpg.1.1.2] at hu
  simp only [Bool.and_eq_true] at hu
  have hAi : AA.testBit i = true := hu.1.1
  have ht : (twiceW ws).testBit i = false := by simpa [hAi] using hu.2
  refine ⟨hAi, hu.1.2, fun c hc hne => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (RepLH_mem hr).mp hc
  have hpw := twiceW_bit i ws ht
  have hsym : Std.Symm (fun a b : (Nat × Nat) × Nat => ¬ (a.2.testBit i = true ∧ b.2.testBit i = true)) :=
    ⟨fun a b h h' => h ⟨h'.2, h'.1⟩⟩
  have hpq : p ≠ q := fun e => hne (by rw [e])
  have hnot := hpw.forall hp hq hpq
  have hqg := hr.2.2 q hq
  rw [hpg.2, spLH_bit hA isNot hpg.1.1.1 hpg.1.1.2, hqg.2, spLH_bit hA isNot hqg.1.1.1 hqg.1.1.2] at hnot
  simp only [hAi, Bool.true_and, hu.1.2, true_and, Bool.not_eq_true] at hnot
  exact hnot

def rectCheck (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m =>
      st (Nat.add (Nat.land w.2 o) AA) (fun f =>
        Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hitsE (hit HX HY) f m))) ws

def polarBad (AA o : Nat) (ws : List ((Nat × Nat) × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w _ ih =>
      st (Nat.land w.2 o) (fun u =>
        st (Nat.land u (msepLH AA w.1)) (fun up =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) true ih (Nat.beq up u))
            ih (Nat.beq up 0)))) ws

def appE {α : Type} (x y : List α) : List α :=
  List.rec (motive := fun _ => List α) y (fun e _ ih => e :: ih) x

def joinBE {α : Type} (edge : α → α → Bool) (k : List (List α × List α) → Bool) (f : α)
    (cs : List (List α × List α)) : List α → List α → List (List α × List α) → Bool :=
  List.rec (motive := fun _ => List α → List α → List (List α × List α) → Bool)
    (fun S O R => k ((S, O) :: R))
    (fun c _ ih S O R =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (appE c.1 S) (appE c.2 O) R) (hitsE edge f c.2))
        (Bool.rec (motive := fun _ => Bool) (ih (appE c.2 S) (appE c.1 O) R) true (hitsE edge f c.2))
        (hitsE edge f c.1)) cs

def bipCheck0 (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List (List Nat × List Nat) → Bool :=
  List.rec (motive := fun _ => List (List Nat × List Nat) → Bool) (fun _ => false)
    (fun w _ ih cs =>
      st (Nat.add (Nat.land w.2 o) AA) (fun f =>
        joinBE (hit HX HY) ih f cs [f] [] [])) ws

def bipCheck1 (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List (List (Nat × Nat) × List (Nat × Nat)) → Bool :=
  List.rec (motive := fun _ => List (List (Nat × Nat) × List (Nat × Nat)) → Bool) (fun _ => false)
    (fun w _ ih cs =>
      st (Nat.add (Nat.land (msepLH AA w.1) o) AA) (fun fp =>
        st (Nat.add (Nat.land (nsepLH AA w.1) o) AA) (fun fn =>
          joinBE (hit4 HX HY) ih (fp, fn) cs [(fp, fn)] [] []))) ws

def pruned (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List ((Nat × Nat) × Nat)) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (st (Nat.xor AA (twiceW ws)) (fun o =>
      Bool.rec (motive := fun _ => Bool)
        (rectCheck AA HX HY o ws [])
        (Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o ws []) true (polarBad AA o ws))
        isNot))
    (fun ex' _ =>
      Nat.rec (motive := fun _ => Bool)
        (st (Nat.xor AA (twiceW ws)) (fun o =>
          Bool.rec (motive := fun _ => Bool) (bipCheck0 AA HX HY o ws []) (bipCheck1 AA HX HY o ws []) isNot))
        (fun _ _ => false) ex')
    ex

theorem rectCheck_false {AA HX HY o : Nat} {ws : List ((Nat × Nat) × Nat)} :
    ∀ {m : List Nat}, ws.Pairwise (fun a b => hit HX HY ((b.2 &&& o) + AA) ((a.2 &&& o) + AA) = false) →
      (∀ w ∈ ws, ∀ e ∈ m, hit HX HY ((w.2 &&& o) + AA) e = false) → rectCheck AA HX HY o ws m = false := by
  induction ws with
  | nil => intros; rfl
  | cons w t ih =>
    intro m hp hm
    change st (Nat.add (Nat.land w.2 o) AA) (fun f => Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o t (f :: m)) true (hitsE (hit HX HY) f m)) = false
    rw [List.pairwise_cons] at hp
    rw [st_eq, bR, nl, show Nat.add (w.2 &&& o) AA = (w.2 &&& o) + AA from rfl, hitsE_false (hm w (by simp)), Bool.cond_false]
    refine ih hp.2 fun w' hw' e he => ?_
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he

theorem polarBad_false {AA o : Nat} {ws : List ((Nat × Nat) × Nat)}
    (h : ∀ w ∈ ws, (w.2 &&& o) &&& msepLH AA w.1 = 0 ∨ (w.2 &&& o) &&& msepLH AA w.1 = w.2 &&& o) :
    polarBad AA o ws = false := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change st (Nat.land w.2 o) (fun u => st (Nat.land u (msepLH AA w.1)) (fun up =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true (polarBad AA o t) (Nat.beq up u))
        (polarBad AA o t) (Nat.beq up 0))) = false
    rw [st_eq, st_eq, bR, bR]
    have hih := ih (fun x hx => h x (by simp [hx]))
    rcases h w (by simp) with h0 | he
    · rw [nl, nl, h0, Nat.beq_refl]; exact hih
    · rw [nl, nl, he, Nat.beq_refl]; cases Nat.beq (w.2 &&& o) 0 <;> exact hih

theorem appE_mem {α : Type} {x y : List α} {e : α} : e ∈ appE x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [appE]
  | cons a x ih => change e ∈ a :: appE x y ↔ _; simp only [List.mem_cons, ih, or_assoc]

def CmOk {α : Type} (NN : Nat) (F : (Nat × Nat) × Nat → α) (r : List ((Nat × Nat) × Nat)) (col : Nat → Nat)
    (c : List α × List α) : Prop :=
  ∃ κ ≤ 1, (∀ e ∈ c.1, ∃ w ∈ r, F w = e ∧ col (pack NN w.1) = κ) ∧
    ∀ e ∈ c.2, ∃ w ∈ r, F w = e ∧ col (pack NN w.1) = 1 - κ

theorem joinBE_false {α : Type} {NN : Nat} {edge : α → α → Bool} {F : (Nat × Nat) × Nat → α}
    {r : List ((Nat × Nat) × Nat)} {col : Nat → Nat} {k : List (List α × List α) → Bool}
    {w : (Nat × Nat) × Nat} (hw1 : col (pack NN w.1) ≤ 1)
    (hh : ∀ w' ∈ r, edge (F w) (F w') = true → col (pack NN w.1) ≠ col (pack NN w'.1))
    (hk : ∀ cs, (∀ c ∈ cs, CmOk NN F (w :: r) col c) → k cs = false) :
    ∀ (cs : List (List α × List α)) (S O : List α) (Q : List (List α × List α)),
    (∀ c ∈ cs, CmOk NN F r col c) → (∀ c ∈ Q, CmOk NN F (w :: r) col c) →
    (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col (pack NN w'.1) = col (pack NN w.1)) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col (pack NN w'.1) = 1 - col (pack NN w.1)) →
    joinBE edge k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col (pack NN w.1), hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c' ∈ cs, CmOk NN F r col c' := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : joinBE edge k (F w) (c :: cs) S O Q =
        bif hitsE edge (F w) c.1 then (bif hitsE edge (F w) c.2 then true else joinBE edge k (F w) cs (appE c.2 S) (appE c.1 O) Q)
        else (bif hitsE edge (F w) c.2 then joinBE edge k (F w) cs (appE c.1 S) (appE c.2 O) Q else joinBE edge k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (joinBE edge k (F w) cs S O (c :: Q)) (joinBE edge k (F w) cs (appE c.1 S) (appE c.2 O) Q) (hitsE edge (F w) c.2))
        (Bool.rec (motive := fun _ => Bool) (joinBE edge k (F w) cs (appE c.2 S) (appE c.1 O) Q) true (hitsE edge (F w) c.2)) (hitsE edge (F w) c.1) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hitsE edge (F w) c.1 = true → κ = 1 - col (pack NN w.1) := by
      intro h; obtain ⟨x, hx, hhx⟩ := hitsE_true h; obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx); omega
    have hB : hitsE edge (F w) c.2 = true → κ = col (pack NN w.1) := by
      intro h; obtain ⟨x, hx, hhx⟩ := hitsE_true h; obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx); omega
    have up : ∀ {κ' : Nat} {L : List α}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col (pack NN w'.1) = κ') →
        ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col (pack NN w'.1) = κ' := by
      intro κ' L h e he; obtain ⟨w', h1, h2⟩ := h e he; exact ⟨w', by simp [h1], h2⟩
    cases h1 : hitsE edge (F w) c.1 with
    | true =>
      have k1 := hA h1
      cases h2 : hitsE edge (F w) c.2 with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he; rcases appE_mem.mp he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he; rcases appE_mem.mp he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hitsE edge (F w) c.2 with
      | true =>
        have k2 := hB h2
        simp only [Bool.cond_true, Bool.cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he; rcases appE_mem.mp he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he; rcases appE_mem.mp he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [Bool.cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'; simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'

theorem bipCheck0_aux {NN AA HX HY o : Nat} {col : Nat → Nat} :
    ∀ (v r : List ((Nat × Nat) × Nat)) (cs : List (List Nat × List Nat)),
    let F := fun w : (Nat × Nat) × Nat => (w.2 &&& o) + AA
    (∀ w ∈ v, col (pack NN w.1) ≤ 1) → (∀ c ∈ cs, CmOk NN F r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit HX HY (F w) (F w') = true → col (pack NN w.1) ≠ col (pack NN w'.1)) →
    v.Pairwise (fun a b => hit HX HY (F b) (F a) = true → col (pack NN b.1) ≠ col (pack NN a.1)) →
    bipCheck0 AA HX HY o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs F h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change st (Nat.add (Nat.land w.2 o) AA) (fun f => joinBE (hit HX HY) (bipCheck0 AA HX HY o v) f cs [f] [] []) = false
    rw [st_eq]
    refine joinBE_false (NN := NN) (edge := hit HX HY) (F := F) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he; simp only [List.mem_singleton] at he; exact ⟨w, by simp, he.symm, rfl⟩

theorem bipCheck1_aux {NN AA HX HY o : Nat} {col : Nat → Nat} :
    ∀ (v r : List ((Nat × Nat) × Nat)) (cs : List (List (Nat × Nat) × List (Nat × Nat))),
    let F := fun w : (Nat × Nat) × Nat => ((msepLH AA w.1 &&& o) + AA, (nsepLH AA w.1 &&& o) + AA)
    (∀ w ∈ v, col (pack NN w.1) ≤ 1) → (∀ c ∈ cs, CmOk NN F r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit4 HX HY (F w) (F w') = true → col (pack NN w.1) ≠ col (pack NN w'.1)) →
    v.Pairwise (fun a b => hit4 HX HY (F b) (F a) = true → col (pack NN b.1) ≠ col (pack NN a.1)) →
    bipCheck1 AA HX HY o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs F h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change st (Nat.add (Nat.land (msepLH AA w.1) o) AA) (fun fp =>
      st (Nat.add (Nat.land (nsepLH AA w.1) o) AA) (fun fn =>
        joinBE (hit4 HX HY) (bipCheck1 AA HX HY o v) (fp, fn) cs [(fp, fn)] [] [])) = false
    rw [st_eq, st_eq]
    refine joinBE_false (NN := NN) (edge := hit4 HX HY) (F := F) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he; simp only [List.mem_singleton] at he; exact ⟨w, by simp, he.symm, rfl⟩

theorem pruned_sound {NN AA HX HY : Nat} {segsX segsY : List (Nat × Nat)}
    (hSX : segsX.all (segOk AA) = true) (hSY : segsY.all (segOk AA) = true)
    (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY) (hA : AA < 2 ^ NN)
    {k k' t ex : Nat} {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
    (hr : RepLH NN AA segsX segsY (pos' t) ws S)
    (hm : Min (pack NN (AA, AA)) AA k' t S) (hk : k' ≤ k) (hex : S.card + t + ex = k + 1) :
    pruned AA HX HY (pos' t) ex ws = false := by
  have hsz := (Min_size hm).1
  have hcard := RepLH_card hr
  have hGoodPack : ∀ {w : Nat}, w ∈ S →
      (∀ i j, Same segsX i j → AA.testBit i = true → AA.testBit j = true → w.testBit i = w.testBit j) ∧
      (∀ i j, Same segsY i j → AA.testBit i = true → AA.testBit j = true → w.testBit (NN + i) = w.testBit (NN + j)) := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := (RepLH_mem hr).mp hw
    have hg := (hr.2.2 p hp).1
    have hlt := lt_of_and_eq hA hg.1.1
    constructor
    · intro i j hs hAi hAj
      have hi : i < NN := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ i)))
        rw [this] at hAi; exact Bool.noConfusion hAi
      have hj : j < NN := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ j)))
        rw [this] at hAj; exact Bool.noConfusion hAj
      rw [pack_testBit_lo NN p.1 hlt hi, pack_testBit_lo NN p.1 hlt hj]
      exact hg.2.1 i j hs hAi hAj
    · intro i j hs hAi hAj
      rw [pack_testBit_hi NN p.1 hlt i, pack_testBit_hi NN p.1 hlt j]
      exact hg.2.2 i j hs hAi hAj
  cases ex with
  | zero =>
    change st (Nat.xor AA (twiceW ws)) (fun o =>
      Bool.rec (motive := fun _ => Bool)
        (rectCheck AA HX HY o ws [])
        (Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o ws []) true (polarBad AA o ws))
        (pos' t)) = false
    rw [st_eq, bR, nx]
    have hkt : S.card + t = k' + 1 := by omega
    have hrect : rectCheck AA HX HY (AA ^^^ twiceW ws) ws [] = false := by
      refine rectCheck_false ?_ (by simp)
      refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab => ?_
      by_contra hh; rw [Bool.not_eq_false] at hh
      have ha : a ∈ ws := hab.subset (by simp)
      have hb : b ∈ ws := hab.subset (by simp)
      have hne : pack NN a.1 ≠ pack NN b.1 := by
        have hnd := hr.1.sublist (hab.map (fun p => pack NN p.1))
        simp at hnd; exact hnd
      have huA : ∀ x ∈ ws, ∀ i, (x.2 &&& (AA ^^^ twiceW ws)).testBit i = true → AA.testBit i = true := by
        intro x hx i hi
        have hxg := hr.2.2 x hx
        simp only [Nat.testBit_and, Bool.and_eq_true] at hi
        rw [hxg.2, spLH_bit hA (pos' t) hxg.1.1.1 hxg.1.1.2] at hi
        exact (Bool.and_eq_true _ _ |>.mp hi.1).1
      obtain ⟨⟨s1, hs1, bx1, ax1⟩, ⟨s2, hs2, by1, ay1⟩⟩ := hit_spec hX hY hh
      obtain ⟨i1, a1, a2, a3⟩ := flag_seg hSX (huA a ha) hs1 ax1
      obtain ⟨i2, b1, b2, b3⟩ := flag_seg hSX (huA b hb) hs1 bx1
      obtain ⟨j1, c1, c2, c3⟩ := flag_seg hSY (huA a ha) hs2 ay1
      obtain ⟨j2, d1, d2, d3⟩ := flag_seg hSY (huA b hb) hs2 by1
      obtain ⟨l1, u1⟩ := uq_of_lh hA hr ha a3
      obtain ⟨l2, u2⟩ := uq_of_lh hA hr hb b3
      obtain ⟨l3, u3⟩ := uq_of_lh hA hr ha c3
      obtain ⟨l4, u4⟩ := uq_of_lh hA hr hb d3
      have haS := (RepLH_mem hr).mpr ⟨a, ha, rfl⟩
      have hbS := (RepLH_mem hr).mpr ⟨b, hb, rfl⟩
      have hr1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1, hs1, a1, a2, b1, b2⟩ l1 l2
      have hr2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2, hs2, c1, c2, d1, d2⟩ l3 l4
      cases ht : pos' t
      · rw [ht] at u1 u2 u3 u4
        have ht0 : t = 0 := by simp [pos'] at ht; exact ht
        subst ht0
        exact rect0 hm.1 hm.2 (by omega) (RepLH_lg hA l1) (RepLH_lg hA l2) (RepLH_lg hA l3) (RepLH_lg hA l4) haS hbS hne hr1 hr2 u1 u2 u3 u4
      · rw [ht] at u1 u2 u3 u4
        exact rect1 hm.1 hm.2 hkt (RepLH_lg hA l1) (RepLH_lg hA l2) (RepLH_lg hA l3) (RepLH_lg hA l4) haS hbS hne hr1 hr2 u1 u2 u3 u4
    cases ht : pos' t
    · simp [hrect]
    · simp only [Bool.cond_true, bR]
      have hpol : polarBad AA (AA ^^^ twiceW ws) ws = false := by
        refine polarBad_false fun w hw => ?_
        by_contra hne; push Not at hne
        obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne.1
        have hdiff : ∃ j, ((w.2 &&& (AA ^^^ twiceW ws)) &&& msepLH AA w.1).testBit j ≠ (w.2 &&& (AA ^^^ twiceW ws)).testBit j := by
          by_contra hall; push Not at hall; exact hne.2 (Nat.eq_of_testBit_eq hall)
        obtain ⟨j, hj⟩ := hdiff
        have hwg := hr.2.2 w hw
        have hi_u : (w.2 &&& (AA ^^^ twiceW ws)).testBit i = true := by
          simp only [Nat.testBit_and, Bool.and_eq_true] at hi ⊢; exact hi.1
        have hi_m : (msepLH AA w.1).testBit i = true := by
          simp only [Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
        have hj_u : (w.2 &&& (AA ^^^ twiceW ws)).testBit j = true := by
          cases hju : (w.2 &&& (AA ^^^ twiceW ws)).testBit j
          · simp [Nat.testBit_and, hju] at hj
          · rfl
        have hj_m : (msepLH AA w.1).testBit j = false := by
          simp only [Nat.testBit_and, hj_u, Bool.true_and] at hj; simpa using hj
        obtain ⟨l1, u1⟩ := uq_of_lh hA hr hw hi_u
        obtain ⟨l2, u2⟩ := uq_of_lh hA hr hw hj_u
        rw [ht] at u1 u2
        have hp := polar hm.1 hm.2 hkt (RepLH_lg hA l1) (RepLH_lg hA l2) ((RepLH_mem hr).mpr ⟨w, hw, rfl⟩) u1 u2
        have hm1 : (msepLH AA w.1).testBit i = (AA.testBit i && sepb NN false (pack NN w.1) i) :=
          spLH_bit hA false hwg.1.1.1 hwg.1.1.2 i
        have hm2 : (msepLH AA w.1).testBit j = (AA.testBit j && sepb NN false (pack NN w.1) j) :=
          spLH_bit hA false hwg.1.1.1 hwg.1.1.2 j
        rw [hm1, l1, Bool.true_and] at hi_m
        rw [hm2, l2, Bool.true_and] at hj_m
        have hbi : (pack NN w.1).testBit i = true := by
          unfold sepb at hi_m; simp at hi_m; exact hi_m.1
        have hbj : (pack NN w.1).testBit j = false := by
          have h1 := u2.1; unfold sepb at h1 hj_m; simp at h1 hj_m
          cases hbt : (pack NN w.1).testBit j
          · rfl
          · cases hbt2 : (pack NN w.1).testBit (NN + j) <;> simp [hbt, hbt2] at h1 hj_m
        rw [hbi, hbj] at hp; exact Bool.noConfusion hp
      rw [hpol, Bool.cond_false]; exact hrect
  | succ ex' =>
    cases ex' with
    | succ _ => rfl
    | zero =>
      change st (Nat.xor AA (twiceW ws)) (fun o =>
        Bool.rec (motive := fun _ => Bool) (bipCheck0 AA HX HY o ws []) (bipCheck1 AA HX HY o ws []) (pos' t)) = false
      rw [st_eq, nx, bR]
      have he : pos' t = true ∨ t = 0 := by cases t <;> simp [pos']
      obtain ⟨x, col, hx, hcol, hht⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 he
      have hx1 : x ≤ 1 := by omega
      cases ht : pos' t
      · rw [Bool.cond_false]
        refine bipCheck0_aux (NN := NN) (col := col) ws [] [] (fun w hw => le_trans (hcol _ ((RepLH_mem hr).mpr ⟨w, hw, rfl⟩)) hx1) (by simp) (by simp) ?_
        refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab hh => ?_
        have ha : a ∈ ws := hab.subset (by simp)
        have hb : b ∈ ws := hab.subset (by simp)
        have hne : pack NN b.1 ≠ pack NN a.1 := by
          have hnd := hr.1.sublist (hab.map (fun p => pack NN p.1))
          simp at hnd; exact Ne.symm hnd
        refine hht _ ((RepLH_mem hr).mpr ⟨b, hb, rfl⟩) _ ((RepLH_mem hr).mpr ⟨a, ha, rfl⟩) hne ?_
        rw [ht]
        have hu0 : ∀ x ∈ ws, ∀ i, (x.2 &&& (AA ^^^ twiceW ws)).testBit i = true →
            AA.testBit i = true ∧ Uq NN false S (pack NN x.1) i ∧ (pack NN x.1).testBit i = true := by
          intro x hx i hi
          obtain ⟨hAi, uq⟩ := uq_of_lh hA hr hx hi
          rw [ht] at uq
          have hbit : (pack NN x.1).testBit i = true := by
            have := uq.1; unfold sepb at this; simp at this; exact this.1
          exact ⟨hAi, uq, hbit⟩
        obtain ⟨⟨s1, hs1, bx1, ax1⟩, ⟨s2, hs2, by1, ay1⟩⟩ := hit_spec hX hY hh
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg hSX (fun i hi => (hu0 b hb i hi).1) hs1 bx1
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg hSX (fun i hi => (hu0 a ha i hi).1) hs1 ax1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg hSY (fun i hi => (hu0 b hb i hi).1) hs2 by1
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg hSY (fun i hi => (hu0 a ha i hi).1) hs2 ay1
        obtain ⟨l1, u1, p1⟩ := hu0 b hb i1 a3
        obtain ⟨l2, u2, p2⟩ := hu0 a ha i2 b3
        obtain ⟨l3, u3, p3⟩ := hu0 b hb j1 c3
        obtain ⟨l4, u4, p4⟩ := hu0 a ha j2 d3
        exact ⟨i1, i2, j1, j2, RepLH_lg hA l1, RepLH_lg hA l2, RepLH_lg hA l3, RepLH_lg hA l4,
          fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1, hs1, a1, a2, b1, b2⟩ l1 l2,
          fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2, hs2, c1, c2, d1, d2⟩ l3 l4,
          u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
      · rw [Bool.cond_true]
        refine bipCheck1_aux (NN := NN) (col := col) ws [] [] (fun w hw => le_trans (hcol _ ((RepLH_mem hr).mpr ⟨w, hw, rfl⟩)) hx1) (by simp) (by simp) ?_
        refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab hh => ?_
        have ha : a ∈ ws := hab.subset (by simp)
        have hb : b ∈ ws := hab.subset (by simp)
        have hne : pack NN b.1 ≠ pack NN a.1 := by
          have hnd := hr.1.sublist (hab.map (fun p => pack NN p.1))
          simp at hnd; exact Ne.symm hnd
        refine hht _ ((RepLH_mem hr).mpr ⟨b, hb, rfl⟩) _ ((RepLH_mem hr).mpr ⟨a, ha, rfl⟩) hne ?_
        rw [ht]
        have huPol : ∀ (pol : Bool), ∀ x ∈ ws, ∀ i,
            ((bif pol then msepLH AA x.1 else nsepLH AA x.1) &&& (AA ^^^ twiceW ws)).testBit i = true →
            AA.testBit i = true ∧ Uq NN true S (pack NN x.1) i ∧ (pack NN x.1).testBit i = pol := by
          intro pol x hx i hi
          have hxg := hr.2.2 x hx
          simp only [Nat.testBit_and, Bool.and_eq_true] at hi
          cases pol
          · simp only [Bool.cond_false] at hi
            rw [nsepLH_bit hA hxg.1.1.1 hxg.1.1.2 i, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi
            have hAi := hi.1.1.1
            have hbit : (pack NN x.1).testBit i = false := hi.1.1.2
            have hhi : (pack NN x.1).testBit (NN + i) = true := hi.1.2
            have hsb : sepb NN true (pack NN x.1) i = true := by simp [sepb, hbit, hhi]
            have hu1 : (x.2 &&& (AA ^^^ twiceW ws)).testBit i = true := by
              rw [Nat.testBit_and, hxg.2, ht, spLH_bit hA true hxg.1.1.1 hxg.1.1.2 i]
              simp [hAi, hsb, hi.2]
            obtain ⟨_, uq⟩ := uq_of_lh hA hr hx hu1
            rw [ht] at uq
            exact ⟨hAi, uq, hbit⟩
          · simp only [Bool.cond_true] at hi
            have hmbit := spLH_bit hA false hxg.1.1.1 hxg.1.1.2 i
            change (msepLH AA x.1).testBit i = _ at hmbit
            rw [hmbit, Bool.and_eq_true] at hi
            have hAi := hi.1.1
            have hsb : sepb NN true (pack NN x.1) i = true := sepb_weak false hi.1.2
            have hu1 : (x.2 &&& (AA ^^^ twiceW ws)).testBit i = true := by
              rw [Nat.testBit_and, hxg.2, ht, spLH_bit hA true hxg.1.1.1 hxg.1.1.2 i]
              simp [hAi, hsb, hi.2]
            obtain ⟨_, uq⟩ := uq_of_lh hA hr hx hu1
            rw [ht] at uq
            have hbit : (pack NN x.1).testBit i = true := by
              have := hi.1.2; unfold sepb at this; simp at this; exact this.1
            exact ⟨hAi, uq, hbit⟩
        have mkHt : ∀ (pb pa : Bool),
            hit HX HY (((bif pb then msepLH AA b.1 else nsepLH AA b.1) &&& (AA ^^^ twiceW ws)) + AA)
                      (((bif pa then msepLH AA a.1 else nsepLH AA a.1) &&& (AA ^^^ twiceW ws)) + AA) = true →
            Ht NN (pack NN (AA, AA)) AA true S (pack NN b.1) (pack NN a.1) := by
          intro pb pa hhit
          obtain ⟨⟨s1, hs1, bx1, ax1⟩, ⟨s2, hs2, by1, ay1⟩⟩ := hit_spec hX hY hhit
          obtain ⟨i1, a1, a2, a3⟩ := flag_seg hSX (fun i hi => (huPol pb b hb i hi).1) hs1 bx1
          obtain ⟨i2, b1, b2, b3⟩ := flag_seg hSX (fun i hi => (huPol pa a ha i hi).1) hs1 ax1
          obtain ⟨j1, c1, c2, c3⟩ := flag_seg hSY (fun i hi => (huPol pb b hb i hi).1) hs2 by1
          obtain ⟨j2, d1, d2, d3⟩ := flag_seg hSY (fun i hi => (huPol pa a ha i hi).1) hs2 ay1
          obtain ⟨l1, u1, p1⟩ := huPol pb b hb i1 a3
          obtain ⟨l2, u2, p2⟩ := huPol pa a ha i2 b3
          obtain ⟨l3, u3, p3⟩ := huPol pb b hb j1 c3
          obtain ⟨l4, u4, p4⟩ := huPol pa a ha j2 d3
          exact ⟨i1, i2, j1, j2, RepLH_lg hA l1, RepLH_lg hA l2, RepLH_lg hA l3, RepLH_lg hA l4,
            fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1, hs1, a1, a2, b1, b2⟩ l1 l2,
            fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2, hs2, c1, c2, d1, d2⟩ l3 l4,
            u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
        simp only [hit4, bR] at hh
        cases h11 : hit HX HY ((msepLH AA b.1 &&& (AA ^^^ twiceW ws)) + AA) ((msepLH AA a.1 &&& (AA ^^^ twiceW ws)) + AA)
        · rw [h11] at hh; simp only [Bool.cond_false] at hh
          cases h12 : hit HX HY ((msepLH AA b.1 &&& (AA ^^^ twiceW ws)) + AA) ((nsepLH AA a.1 &&& (AA ^^^ twiceW ws)) + AA)
          · rw [h12] at hh; simp only [Bool.cond_false] at hh
            cases h21 : hit HX HY ((nsepLH AA b.1 &&& (AA ^^^ twiceW ws)) + AA) ((msepLH AA a.1 &&& (AA ^^^ twiceW ws)) + AA)
            · rw [h21] at hh; simp only [Bool.cond_false] at hh
              exact mkHt false false hh
            · exact mkHt false true h21
          · exact mkHt true false h12
        · exact mkHt true true h11

def posN (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) n
theorem posN_eq (n : Nat) : posN n = pos' n := by cases n <;> simp [posN, pos']

theorem covW_eq_AA {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
    (hA : AA < 2 ^ NN) {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
    (hr : RepLH NN AA segsX segsY isNot ws S) {k t : Nat} (hl : Live (pack NN (AA, AA)) AA k t S)
    (he : isNot = pos' t) : covW ws = AA := by
  apply Nat.eq_of_testBit_eq; intro i
  cases hAi : AA.testBit i
  · rw [Bool.eq_false_iff]; intro hc
    obtain ⟨p, hp, hpi⟩ := (covW_bit i ws).mp hc
    have hpg := hr.2.2 p hp
    rw [hpg.2, spLH_bit hA isNot hpg.1.1.1 hpg.1.1.2 i, hAi] at hpi
    simp at hpi
  · obtain ⟨w, hw, hs⟩ := Live_cov (RepLH_lg hA hAi).1 (RepLH_lg hA hAi).2.1 (RepLH_lg hA hAi).2.2.1 (RepLH_lg hA hAi).2.2.2 hl
    obtain ⟨p, hp, rfl⟩ := (RepLH_mem hr).mp hw
    have hpg := hr.2.2 p hp
    refine (covW_bit i ws).mpr ⟨p, hp, ?_⟩
    rw [hpg.2, spLH_bit hA isNot hpg.1.1.1 hpg.1.1.2 i, hAi, Bool.true_and, he]; exact hs

theorem RepLH_perm {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
    {xs ys : List ((Nat × Nat) × Nat)} {S : Finset Nat}
    (hp : xs.Perm ys) (hr : RepLH NN AA segsX segsY isNot ys S) :
    RepLH NN AA segsX segsY isNot xs S := by
  refine ⟨(hp.map _).nodup_iff.mpr hr.1, ?_, fun p hpm => hr.2.2 p (hp.subset hpm)⟩
  rw [← hr.2.1]; ext z; simp [(hp.map _).mem_iff]

theorem RepLH_reMsep {NN AA : Nat} {segsX segsY : List (Nat × Nat)}
    {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
    (hr : RepLH NN AA segsX segsY true ws S) :
    RepLH NN AA segsX segsY false (ws.map (fun p => (p.1, msepLH AA p.1))) S := by
  refine ⟨by simpa [List.map_map, Function.comp_def] using hr.1, by simpa [List.map_map, Function.comp_def] using hr.2.1, ?_⟩
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact ⟨(hr.2.2 q hq).1, rfl⟩

def covWQ (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor w.1.2 ih) ws

def twiceWQ (ws : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land w.1.2 (covWQ t)) ih) ws

def rectCheckQ (AA HX HY o : Nat) (ws : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m =>
      st (Nat.add (Nat.land w.1.2 o) AA) (fun f =>
        Bool.rec (motive := fun _ => Bool) (ih (f :: m)) true (hitsE (hit HX HY) f m))) ws

def polarBadQ (AA o : Nat) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w _ ih =>
      st (Nat.land w.1.2 o) (fun u =>
        st (Nat.land u (msepLH AA w.1.1)) (fun up =>
          Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) true ih (Nat.beq up u))
            ih (Nat.beq up 0)))) ws

def bipCheck0Q (AA HX HY o : Nat) (ws : List W) : List (List Nat × List Nat) → Bool :=
  List.rec (motive := fun _ => List (List Nat × List Nat) → Bool) (fun _ => false)
    (fun w _ ih cs =>
      st (Nat.add (Nat.land w.1.2 o) AA) (fun f =>
        joinBE (hit HX HY) ih f cs [f] [] [])) ws

def bipCheck1Q (AA HX HY o : Nat) (ws : List W) : List (List (Nat × Nat) × List (Nat × Nat)) → Bool :=
  List.rec (motive := fun _ => List (List (Nat × Nat) × List (Nat × Nat)) → Bool) (fun _ => false)
    (fun w _ ih cs =>
      st (Nat.add (Nat.land (msepLH AA w.1.1) o) AA) (fun fp =>
        st (Nat.add (Nat.land (nsepLH AA w.1.1) o) AA) (fun fn =>
          joinBE (hit4 HX HY) ih (fp, fn) cs [(fp, fn)] [] []))) ws

def prunedQ (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List W) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (st (Nat.xor AA (twiceWQ ws)) (fun o =>
      Bool.rec (motive := fun _ => Bool)
        (rectCheckQ AA HX HY o ws [])
        (Bool.rec (motive := fun _ => Bool) (rectCheckQ AA HX HY o ws []) true (polarBadQ AA o ws))
        isNot))
    (fun ex' _ =>
      Nat.rec (motive := fun _ => Bool)
        (st (Nat.xor AA (twiceWQ ws)) (fun o =>
          Bool.rec (motive := fun _ => Bool) (bipCheck0Q AA HX HY o ws []) (bipCheck1Q AA HX HY o ws []) isNot))
        (fun _ _ => false) ex')
    ex

theorem covWQ_eq (ws : List W) : covWQ ws = covW (ws.map Prod.fst) := by
  induction ws with
  | nil => rfl
  | cons w t ih => change Nat.lor w.1.2 (covWQ t) = Nat.lor w.1.2 (covW (t.map Prod.fst)); rw [ih]

theorem twiceWQ_eq (ws : List W) : twiceWQ ws = twiceW (ws.map Prod.fst) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Nat.lor (Nat.land w.1.2 (covWQ t)) (twiceWQ t) = Nat.lor (Nat.land w.1.2 (covW (t.map Prod.fst))) (twiceW (t.map Prod.fst))
    rw [covWQ_eq, ih]

theorem rectCheckQ_eq (AA HX HY o : Nat) (ws : List W) (m : List Nat) :
    rectCheckQ AA HX HY o ws m = rectCheck AA HX HY o (ws.map Prod.fst) m := by
  induction ws generalizing m with
  | nil => rfl
  | cons w t ih =>
    change st (Nat.add (Nat.land w.1.2 o) AA) (fun f => Bool.rec (motive := fun _ => Bool) (rectCheckQ AA HX HY o t (f :: m)) true (hitsE (hit HX HY) f m)) =
      st (Nat.add (Nat.land w.1.2 o) AA) (fun f => Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o (t.map Prod.fst) (f :: m)) true (hitsE (hit HX HY) f m))
    rw [st_eq, st_eq, ih]

theorem polarBadQ_eq (AA o : Nat) (ws : List W) : polarBadQ AA o ws = polarBad AA o (ws.map Prod.fst) := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change st (Nat.land w.1.2 o) (fun u => st (Nat.land u (msepLH AA w.1.1)) (fun up =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true (polarBadQ AA o t) (Nat.beq up u)) (polarBadQ AA o t) (Nat.beq up 0))) =
      st (Nat.land w.1.2 o) (fun u => st (Nat.land u (msepLH AA w.1.1)) (fun up =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true (polarBad AA o (t.map Prod.fst)) (Nat.beq up u)) (polarBad AA o (t.map Prod.fst)) (Nat.beq up 0)))
    rw [st_eq, st_eq, st_eq, st_eq, ih]

theorem bipCheck0Q_eq (AA HX HY o : Nat) (ws : List W) (cs : List (List Nat × List Nat)) :
    bipCheck0Q AA HX HY o ws cs = bipCheck0 AA HX HY o (ws.map Prod.fst) cs := by
  induction ws generalizing cs with
  | nil => rfl
  | cons w t ih =>
    change st (Nat.add (Nat.land w.1.2 o) AA) (fun f => joinBE (hit HX HY) (bipCheck0Q AA HX HY o t) f cs [f] [] []) =
      st (Nat.add (Nat.land w.1.2 o) AA) (fun f => joinBE (hit HX HY) (bipCheck0 AA HX HY o (t.map Prod.fst)) f cs [f] [] [])
    rw [st_eq, st_eq, show bipCheck0Q AA HX HY o t = bipCheck0 AA HX HY o (t.map Prod.fst) from funext ih]

theorem bipCheck1Q_eq (AA HX HY o : Nat) (ws : List W) (cs : List (List (Nat × Nat) × List (Nat × Nat))) :
    bipCheck1Q AA HX HY o ws cs = bipCheck1 AA HX HY o (ws.map Prod.fst) cs := by
  induction ws generalizing cs with
  | nil => rfl
  | cons w t ih =>
    change st (Nat.add (Nat.land (msepLH AA w.1.1) o) AA) (fun fp =>
      st (Nat.add (Nat.land (nsepLH AA w.1.1) o) AA) (fun fn =>
        joinBE (hit4 HX HY) (bipCheck1Q AA HX HY o t) (fp, fn) cs [(fp, fn)] [] [])) =
      st (Nat.add (Nat.land (msepLH AA w.1.1) o) AA) (fun fp =>
      st (Nat.add (Nat.land (nsepLH AA w.1.1) o) AA) (fun fn =>
        joinBE (hit4 HX HY) (bipCheck1 AA HX HY o (t.map Prod.fst)) (fp, fn) cs [(fp, fn)] [] []))
    rw [st_eq, st_eq, st_eq, st_eq, show bipCheck1Q AA HX HY o t = bipCheck1 AA HX HY o (t.map Prod.fst) from funext ih]

theorem prunedQ_eq (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List W) :
    prunedQ AA HX HY isNot ex ws = pruned AA HX HY isNot ex (ws.map Prod.fst) := by
  cases ex with
  | zero =>
    change st (Nat.xor AA (twiceWQ ws)) (fun o => Bool.rec (motive := fun _ => Bool) (rectCheckQ AA HX HY o ws [])
      (Bool.rec (motive := fun _ => Bool) (rectCheckQ AA HX HY o ws []) true (polarBadQ AA o ws)) isNot) =
      st (Nat.xor AA (twiceW (ws.map Prod.fst))) (fun o => Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o (ws.map Prod.fst) [])
      (Bool.rec (motive := fun _ => Bool) (rectCheck AA HX HY o (ws.map Prod.fst) []) true (polarBad AA o (ws.map Prod.fst))) isNot)
    rw [twiceWQ_eq, st_eq, st_eq, rectCheckQ_eq, polarBadQ_eq]
  | succ ex' =>
    cases ex' with
    | zero =>
      change st (Nat.xor AA (twiceWQ ws)) (fun o => Bool.rec (motive := fun _ => Bool) (bipCheck0Q AA HX HY o ws []) (bipCheck1Q AA HX HY o ws []) isNot) =
        st (Nat.xor AA (twiceW (ws.map Prod.fst))) (fun o => Bool.rec (motive := fun _ => Bool) (bipCheck0 AA HX HY o (ws.map Prod.fst) []) (bipCheck1 AA HX HY o (ws.map Prod.fst) []) isNot)
      rw [twiceWQ_eq, st_eq, st_eq, bipCheck0Q_eq, bipCheck1Q_eq]
    | succ _ => rfl

def memWQ (lo hi : Nat) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih => Bool.rec (motive := fun _ => Bool) ih true
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 hi) (Nat.beq p.1.1.1 lo))) ws

def revAppWQ (xs ys : List W) : List W :=
  List.rec (motive := fun _ => List W → List W) (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) xs ys

def reMsepKQ (AA : Nat) (ws : List W) : (List W → Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Nat → Bool) → Bool)
    (fun k => k [] 0)
    (fun w _ ih k =>
      st (msepLH AA w.1.1) (fun sm =>
        ih (fun rs acc => st (Nat.lor sm acc) (fun acc' => k (((w.1.1, sm), w.2) :: rs) acc')))) ws

def tryBiQ (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
    (ws r : List W) (a b : W) (base : Nat) (wlo whi wfa wfb : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (st wfa (fun wfa => st wfb (fun wfb =>
          st (Nat.lor wfa wfb) (fun wfc =>
            st (Nat.sub (Nat.add z (Nat.land a.2.1.2.2 b.2.1.2.2)) wfc) (fun z0 =>
              Bool.rec (motive := fun _ => Bool) false
                (st (spLH isNot AA (wlo, whi)) (fun sw =>
                  st (Nat.lor sw base) (fun v =>
                    let nw : W := (((wlo, whi), sw), ((wfa, wfb, wfc), (true, 15)))
                    Bool.rec (motive := fun _ => Bool)
                      (Nat.rec (motive := fun _ => Bool) false (fun ex1 _ =>
                        Bool.rec (motive := fun _ => Bool)
                          (Bool.rec (motive := fun _ => Bool)
                            (Nat.rec (motive := fun _ => Bool) false (fun ex2 _ =>
                              Bool.rec (motive := fun _ => Bool) false
                                (st (Nat.sub (Nat.sub z0 a.2.1.2.2) b.2.1.2.2) (fun z2 =>
                                  Bool.rec (motive := fun _ => Bool) false (next ex2 z2 (nw :: a :: b :: r)) (Nat.beq (Nat.land z2 g) g)))
                                (Nat.beq (Nat.lor (Nat.lor v a.1.2) b.1.2) AA)) ex1)
                            true
                            (Bool.rec (motive := fun _ => Bool) false
                              (st (Nat.sub z0 b.2.1.2.2) (fun z1 =>
                                Bool.rec (motive := fun _ => Bool) false (next ex1 z1 (nw :: b :: r)) (Nat.beq (Nat.land z1 g) g)))
                              (Nat.beq (Nat.lor v b.1.2) AA)))
                          true
                          (Bool.rec (motive := fun _ => Bool) false
                            (st (Nat.sub z0 a.2.1.2.2) (fun z1 =>
                              Bool.rec (motive := fun _ => Bool) false (next ex1 z1 (nw :: a :: r)) (Nat.beq (Nat.land z1 g) g)))
                            (Nat.beq (Nat.lor v a.1.2) AA))) ex)
                      true
                      (Bool.rec (motive := fun _ => Bool) false
                        (next ex z0 (nw :: r))
                        (Nat.beq v AA)))))
                (Nat.beq (Nat.land z0 g) g))))))
        false (memWQ wlo whi ws))
      false (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA)))
    false (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0))

def tryPairQ (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
    (ws r : List W) (a b : W) (base : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
      tryBiQ AA g isNot next ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
    true
    (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
      tryBiQ AA g isNot next ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))

def tryPairStaleQ (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
    (ws r : List W) (a b : W) (base : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (st (biKey true a.2.2.2 b.2.2.2) (fun k1 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
          tryBiQ AA g isNot (nextK k1) ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
        false (Nat.ble k1 pkey)))
    true
    (st (biKey false a.2.2.2 b.2.2.2) (fun k0 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
          tryBiQ AA g isNot (nextK k0) ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))
        false (Nat.ble k0 pkey)))

def loopJStaleQ (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
    (ws : List W) (a : W) (pre : List W) (preC : Nat) (rem : List W) : List W → Nat → Bool :=
  List.rec (motive := fun _ => List W → Nat → Bool) (fun _ _ => false)
    (fun b tail ih mid midC =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
        true
        (Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor (Nat.lor preC midC) (covWQ tail)) (fun base =>
            tryPairStaleQ AA g isNot nextK ex z pkey ws (revAppWQ pre (revAppWQ mid tail)) a b base))
          false b.2.2.1)) rem

def loopIStaleQ (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
    (ws cur : List W) : List W → Nat → Bool :=
  List.rec (motive := fun _ => List W → Nat → Bool) (fun _ _ => false)
    (fun a rest ih pre preC =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor preC a.1.2) (fun preC' => ih (a :: pre) preC'))
        true
        (Bool.rec (motive := fun _ => Bool)
          (loopJStaleQ AA g isNot nextK ex z pkey ws a pre preC rest [] 0)
          false a.2.2.1)) cur

def loopJFreshQ (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
    (ws : List W) (a : W) (pre : List W) (preC : Nat) (rem : List W) : List W → Nat → Bool :=
  List.rec (motive := fun _ => List W → Nat → Bool) (fun _ _ => false)
    (fun b tail ih mid midC =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
        true
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.lor (Nat.lor preC midC) (covWQ tail)) (fun base =>
            tryPairQ AA g isNot next ex z ws (revAppWQ pre (revAppWQ mid tail)) a b base))
          (Bool.rec (motive := fun _ => Bool) b.2.2.1 true a.2.2.1))) rem

def loopIFreshQ (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
    (ws cur : List W) : List W → Nat → Bool :=
  List.rec (motive := fun _ => List W → Nat → Bool) (fun _ _ => false)
    (fun a rest ih pre preC =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor preC a.1.2) (fun preC' => ih (a :: pre) preC'))
        true
        (loopJFreshQ AA g isNot next ex z ws a pre preC rest [] 0)) cur

def loopOneQ (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
    (ws : List W) (a : W) (cur : List W) : List W → Nat → Bool :=
  List.rec (motive := fun _ => List W → Nat → Bool) (fun _ _ => false)
    (fun b tail ih mid midC =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
        true
        (st (Nat.lor midC (covWQ tail)) (fun base =>
          tryPairQ AA g isNot next ex z ws (revAppWQ mid tail) a b base))) cur

def tryNot1Q (AA HX HY g : Nat) (next2 : Nat → Nat → List W → Bool)
    (ex z : Nat) (ws cur : List W) : List W → Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun _ => false)
    (fun a rest ih pre =>
      Bool.rec (motive := fun _ => Bool)
        (ih (a :: pre))
        true
        (st (Nat.xor a.1.1.1 AA) (fun nlo => st (Nat.xor a.1.1.2 AA) (fun nhi =>
          Bool.rec (motive := fun _ => Bool)
            (st (Nat.sub z a.2.1.2.2) (fun zu =>
              Bool.rec (motive := fun _ => Bool) false
                (let naBase : W := (((nlo, nhi), a.1.2), ((a.2.1.2.1, a.2.1.1, a.2.1.2.2), (true, 15)))
                 let doState (ex1 z1 : Nat) (s1rest : List W) : Bool :=
                   st (msepLH AA (nlo, nhi)) (fun sna =>
                     let naM : W := (((nlo, nhi), sna), naBase.2)
                     reMsepKQ AA s1rest (fun rs acc =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool)
                           (loopOneQ AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                           false (prunedQ AA HX HY false ex1 (naM :: rs)))
                         (Nat.beq (Nat.lor sna acc) AA)))
                 Bool.rec (motive := fun _ => Bool)
                   (Nat.rec (motive := fun _ => Bool) false (fun ex1 _ =>
                     st (Nat.sub zu a.2.1.2.2) (fun zk =>
                       Bool.rec (motive := fun _ => Bool) false (doState ex1 zk (a :: revAppWQ pre rest)) (Nat.beq (Nat.land zk g) g))) ex)
                   true (doState ex zu (revAppWQ pre rest)))
                (Nat.beq (Nat.land zu g) g)))
            false (memWQ nlo nhi ws))))) cur

def goExactQ (AA HX HY g : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → Nat → List W → Bool
  | 0, _, _, _, _, _, _, ws =>
      List.rec (motive := fun _ => Bool) false
        (fun p t _ =>
          List.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
            (fun _ _ _ => false) t) ws
  | Nat.succ fuel, k, kn, ex, z, phase, pkey, ws =>
      List.rec (motive := fun _ => Bool) false
        (fun p t _ =>
          List.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
              (Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 AA) (Nat.beq p.1.1.1 0))
                true
                (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA)))
              (posN kn))
            (fun q t' _ =>
              Nat.rec (motive := fun _ => Bool) false (fun k1 _ =>
                Bool.rec (motive := fun _ => Bool)
                  (let ws0 := p :: q :: t'
                   let isNot := posN kn
                   let tryStale : Bool :=
                     Bool.rec (motive := fun _ => Bool)
                       (Bool.rec (motive := fun _ => Bool) false
                         (loopIStaleQ AA g isNot (fun pk' ex' z' ws' => goExactQ AA HX HY g fuel k1 kn ex' z' false pk' ws') ex z pkey ws0 ws0 [] 0)
                         (Nat.ble kn k1))
                       false phase
                   let tryFresh : Bool :=
                     Bool.rec (motive := fun _ => Bool) false
                       (loopIFreshQ AA g isNot (fun ex' z' ws' => goExactQ AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
                       (Nat.ble kn k1)
                   let tryNot : Bool :=
                     Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
                       Nat.rec (motive := fun _ => Bool) false (fun k2 _ =>
                         tryNot1Q AA HX HY g
                           (fun ex' z' ws' => goExactQ AA HX HY g fuel k2 0 ex' z' true 0 ws')
                           ex z ws0 ws0 []) k1) kn
                   Bool.rec (motive := fun _ => Bool)
                     (Bool.rec (motive := fun _ => Bool) tryNot true tryFresh)
                     true tryStale)
                  false (prunedQ AA HX HY (posN kn) ex (p :: q :: t'))) k) t) ws

def searchSubAuxQ (AA HX HY g q kn : Nat) : List W → Nat → Nat → Nat → List W → Bool
  | [], ex, acc, z, ws =>
      Bool.rec (motive := fun _ => Bool) false (goExactQ AA HX HY g q q kn ex z false 0 ws) (Nat.beq acc AA)
  | w :: tail, ex, acc, z, ws =>
      Bool.rec (motive := fun _ => Bool)
        (Nat.rec (motive := fun _ => Bool) false (fun ex' _ =>
          st (Nat.sub z w.2.1.2.2) (fun z' =>
            Bool.rec (motive := fun _ => Bool) false
              (searchSubAuxQ AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
              (Nat.beq (Nat.land z' g) g))) ex)
        true (searchSubAuxQ AA HX HY g q kn tail ex acc z ws)

def searchSubQ (AA HX HY g B q kn : Nat) (avail : List W) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (searchSubAuxQ AA HX HY g q kn avail (q + 1 - kn) 0 B [])
    (fun _ _ => false) (kn - q)

theorem revAppWQ_eq (xs ys : List W) : revAppWQ xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    change revAppWQ xs (x :: ys) = _
    rw [ih]; simp [List.reverse_cons, List.append_assoc]

theorem covWQ_append (xs ys : List W) : covWQ (xs ++ ys) = Nat.lor (covWQ xs) (covWQ ys) := by
  induction xs with
  | nil => change covWQ ys = Nat.lor 0 (covWQ ys); simp [no]
  | cons x xs ih =>
    change Nat.lor x.1.2 (covWQ (xs ++ ys)) = Nat.lor (Nat.lor x.1.2 (covWQ xs)) (covWQ ys)
    rw [ih]; simp [no, Nat.or_assoc]

theorem covWQ_reverse (xs : List W) : covWQ xs.reverse = covWQ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, covWQ_append, ih]
    change Nat.lor (covWQ xs) (Nat.lor x.1.2 0) = Nat.lor x.1.2 (covWQ xs)
    simp [no, Nat.or_comm]

theorem memWQ_iff (lo hi : Nat) (ws : List W) : memWQ lo hi ws = true ↔ ∃ w ∈ ws, w.1.1 = (lo, hi) := by
  induction ws with
  | nil => simp [memWQ]
  | cons p t ih =>
    change (Bool.rec (motive := fun _ => Bool) (memWQ lo hi t) true
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 hi) (Nat.beq p.1.1.1 lo)) : Bool) = true ↔ _
    rw [bR, bR]
    cases h1 : Nat.beq p.1.1.1 lo
    · simp only [Bool.cond_false, ih, List.mem_cons]
      constructor
      · rintro ⟨w, hw, heq⟩; exact ⟨w, Or.inr hw, heq⟩
      · rintro ⟨w, rfl | hw, heq⟩
        · have := congrArg Prod.fst heq; rw [this, Nat.beq_refl] at h1; exact Bool.noConfusion h1
        · exact ⟨w, hw, heq⟩
    · cases h2 : Nat.beq p.1.1.2 hi
      · simp only [Bool.cond_true, Bool.cond_false, ih, List.mem_cons]
        constructor
        · rintro ⟨w, hw, heq⟩; exact ⟨w, Or.inr hw, heq⟩
        · rintro ⟨w, rfl | hw, heq⟩
          · have := congrArg Prod.snd heq; rw [this, Nat.beq_refl] at h2; exact Bool.noConfusion h2
          · exact ⟨w, hw, heq⟩
      · simp only [Bool.cond_true, true_iff, List.mem_cons]
        exact ⟨p, Or.inl rfl, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)⟩

theorem reMsepKQ_eq (AA : Nat) (ws : List W) (k : List W → Nat → Bool) :
    reMsepKQ AA ws k = k (ws.map (fun p => ((p.1.1, msepLH AA p.1.1), p.2))) (covWQ (ws.map (fun p => ((p.1.1, msepLH AA p.1.1), p.2)))) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    change st (msepLH AA w.1.1) (fun sm => reMsepKQ AA t (fun rs acc => st (Nat.lor sm acc) (fun acc' => k (((w.1.1, sm), w.2) :: rs) acc'))) = _
    rw [st_eq, ih, st_eq]; rfl

theorem bif_or_trueQ {a b : Bool} (h : a = true ∨ b = true) :
    (Bool.rec (motive := fun _ => Bool) b true a : Bool) = true := by
  rw [bR]; rcases h with rfl | rfl
  · rfl
  · cases a <;> rfl

def StOkQ (NN AA : Nat) (segsX segsY : List (Nat × Nat)) (P : List Nat) (idxOf : Nat → Nat)
    (isNot : Bool) (k n z : Nat) (ws : List W) (S St : Finset Nat) : Prop :=
  RepLH NN AA segsX segsY isNot (ws.map Prod.fst) S ∧
  (∀ w ∈ ws, WOk NN P w) ∧
  (∀ w ∈ ws, w.2.2.1 = false ↔ pack NN w.1.1 ∈ St) ∧
  (∀ w ∈ ws, w.2.2.1 = false → w.2.2.2 = idxOf (pack NN w.1.1)) ∧
  (∃ b : Nat → Nat, (∀ j < P.length, b j ≤ 15) ∧ Cl P AA k n b S ∧ z = pk P.length (fun j => 16 + b j - cnt ws j))

theorem cnt_two_Q {NN : Nat} {ws : List W} {a c : W} (ha : a ∈ ws) (hc : c ∈ ws)
    (hnd : (ws.map (fun w => pack NN w.1.1)).Nodup) (hac : pack NN a.1.1 ≠ pack NN c.1.1) (j : Nat) :
    fl a j + fl c j ≤ cnt ws j := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  have h1 : (l1 ++ a :: l2).Perm (a :: (l1 ++ l2)) := List.perm_middle
  have hnd1 := (h1.map (fun w => pack NN w.1.1)).nodup_iff.mp hnd
  simp only [List.map_cons, List.nodup_cons] at hnd1
  have hc1 : c ∈ l1 ++ l2 := by
    have := h1.subset hc; simp only [List.mem_cons] at this
    exact this.resolve_left (fun e => hac (by rw [e]))
  obtain ⟨m1, m2, hm⟩ := List.append_of_mem hc1
  have h2 : (l1 ++ l2).Perm (c :: (m1 ++ m2)) := by rw [hm]; exact List.perm_middle
  have h3 := h1.trans (h2.cons a)
  rw [cnt_perm h3 j, cnt_cons, cnt_cons]; omega

theorem cnt_one_Q {ws : List W} {a : W} (ha : a ∈ ws) (j : Nat) : fl a j ≤ cnt ws j := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  rw [cnt_perm List.perm_middle j, cnt_cons]; omega

theorem bi_z_step {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
    {a b nw : W} {d : Bool} {ka kb : Bool} {ws1 : List W}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hperm : ws.Perm (a :: b :: r))
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k)
    (hab : pack NN a.1.1 ≠ pack NN b.1.1)
    (hSU : S = insert (pack NN a.1.1) (insert (pack NN b.1.1) U))
    (hS1U : S1 = insert (op d (pack NN a.1.1) (pack NN b.1.1)) U)
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1)
    (_hnw_pack : pack NN nw.1.1 = op d (pack NN a.1.1) (pack NN b.1.1))
    (hnw_wok : WOk NN P nw)
    (hrep1 : RepLH NN AA segsX segsY isNot (ws1.map Prod.fst) S1)
    (hcnt_eq : ∀ j, cnt ws1 j + (bif ka then 0 else fl a j) + (bif kb then 0 else fl b j) = fl nw j + cnt ws j)
    (hwok1 : ∀ w ∈ ws1, WOk NN P w)
    (hst1 : ∀ w ∈ ws1, w.2.2.1 = false ↔ pack NN w.1.1 ∈ St ∩ U)
    (hidx1 : ∀ w ∈ ws1, w.2.2.1 = false → w.2.2.2 = idxOf (pack NN w.1.1)) :
    let z0 := z + (a.2.1.2.2 &&& b.2.1.2.2) - nw.2.1.2.2
    let z1 := z0 - (bif ka then a.2.1.2.2 else 0)
    let z2 := z1 - (bif kb then b.2.1.2.2 else 0)
    Nat.beq (Nat.land z0 g) g = true ∧
    (ka = true → Nat.beq (Nat.land z1 g) g = true) ∧
    (kb = true → Nat.beq (Nat.land (z0 - b.2.1.2.2) g) g = true) ∧
    Nat.beq (Nat.land z2 g) g = true ∧
    StOkQ NN AA segsX segsY P idxOf isNot k t z2 ws1 S1 (St ∩ U) := by
  intro z0 z1 z2
  have hb : Bi d (pack NN a.1.1) (pack NN b.1.1) S S1 := ⟨hab, U, hSU, hS1U⟩
  obtain ⟨hrep, hwok, _, _, bud, hb15, hcl, hz⟩ := hs
  have ha_ws : a ∈ ws := hperm.symm.subset (by simp)
  have hb_ws : b ∈ ws := hperm.symm.subset (by simp)
  have wa := hwok a ha_ws; have wb := hwok b hb_ws
  have hnd_ws : (ws.map (fun w => pack NN w.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep.1
  have hmem_ws : ∀ x, x ∈ S ↔ ∃ w ∈ ws, pack NN w.1.1 = x := by
    intro x; rw [RepLH_mem hrep]; simp only [List.mem_map]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
  have hle := cnt_le hP hnd_ws hmem_ws hwok hcl hm (by omega) le_rfl
  let bud' : Nat → Nat := fun j => bud j - max (fl a j) (fl b j)
  have hcl' : Cl P AA k t bud' S1 := by
    intro j hj q hq hsol
    simp only [bud'] at hq
    by_cases hkill : a.2.1.2.2.testBit (5 * j) = true ∨ b.2.1.2.2.testBit (5 * j) = true
    · refine hcl j hj q ?_ (Bi_kill hb (hkill.imp (WOk_cst wa hj) (WOk_cst wb hj)) hsol)
      have : 1 ≤ max (fl a j) (fl b j) := by rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le b j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (Bi_im hb hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl b j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin1 := Bi_min hb hl1 hm.2
  have hnd1 : (ws1.map (fun w => pack NN w.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep1.1
  have hmem1 : ∀ x, x ∈ S1 ↔ ∃ w ∈ ws1, pack NN w.1.1 = x := by
    intro x; rw [RepLH_mem hrep1]; simp only [List.mem_map]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
  have hle' := cnt_le hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
  have num : ∀ j < P.length,
      let v0 := 16 + bud j - cnt ws j + fl a j * fl b j - fl nw j
      fl nw j ≤ 16 + bud j - cnt ws j + fl a j * fl b j ∧
      16 ≤ v0 ∧ v0 < 32 ∧
      (ka = true → 16 ≤ v0 - fl a j ∧ v0 - fl a j < 32 ∧ fl a j ≤ v0) ∧
      (kb = true → 16 ≤ v0 - fl b j ∧ v0 - fl b j < 32 ∧ fl b j ≤ v0) ∧
      (bif ka then fl a j else 0) ≤ v0 ∧
      (bif kb then fl b j else 0) ≤ v0 - (bif ka then fl a j else 0) ∧
      16 ≤ 16 + bud' j - cnt ws1 j ∧ 16 + bud' j - cnt ws1 j < 32 ∧
      v0 - (bif ka then fl a j else 0) - (bif kb then fl b j else 0) = 16 + bud' j - cnt ws1 j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two_Q ha_ws hb_ws hnd_ws hb.1 j; have q4 := hb15 j hj
    have q5 := hcnt_eq j; have q6 := fl_le a j; have q7 := fl_le b j; have q8 := fl_le nw j
    simp only [bud'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl b j = fb at *; generalize fl nw j = fo at *
    interval_cases fa <;> interval_cases fb <;> cases ka <;> cases kb <;> simp at q2 q3 q5 ⊢ <;> omega
  have ez0 : z0 = pk P.length (fun j => 16 + bud j - cnt ws j + fl a j * fl b j - fl nw j) := by
    simp only [z0]; rw [hz, fl_and wa, fl_pk hnw_wok, pk_add, pk_sub]
    intro j hj; exact (num j hj).1
  have ez0_ok : Nat.beq (Nat.land z0 g) g = true := by
    rw [ez0, nl, hg, pk_guard (fun j hj => ⟨(num j hj).2.1, (num j hj).2.2.1⟩)]; simp
  have eka : (bif ka then a.2.1.2.2 else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
    cases ka
    · simp [pk]
    · exact fl_pk wa
  have ekb : (bif kb then b.2.1.2.2 else 0) = pk P.length (fun j => bif kb then fl b j else 0) := by
    cases kb
    · simp [pk]
    · exact fl_pk wb
  have ez2 : z2 = pk P.length (fun j => 16 + bud' j - cnt ws1 j) := by
    simp only [z2, z1]; rw [ez0, eka, ekb, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2.2.2.2.2.2
    · intro j hj; exact (num j hj).2.2.2.2.2.2.1
    · intro j hj; exact (num j hj).2.2.2.2.2.1
  refine ⟨ez0_ok, ?_, ?_, ?_, hrep1, hwok1, hst1, hidx1, bud', fun j hj => by have := hb15 j hj; simp only [bud']; omega, hcl', ez2⟩
  · intro hka; subst hka; simp only [z1, Bool.cond_true]; rw [ez0, fl_pk wa, pk_sub]
    · rw [nl, hg, pk_guard (fun j hj => ⟨((num j hj).2.2.2.1 rfl).1, ((num j hj).2.2.2.1 rfl).2.1⟩)]; simp
    · intro j hj; exact ((num j hj).2.2.2.1 rfl).2.2
  · intro hkb; subst hkb; rw [ez0, fl_pk wb, pk_sub]
    · rw [nl, hg, pk_guard (fun j hj => ⟨((num j hj).2.2.2.2.1 rfl).1, ((num j hj).2.2.2.2.1 rfl).2.1⟩)]; simp
    · intro j hj; exact ((num j hj).2.2.2.2.1 rfl).2.2
  · rw [ez2, nl, hg, pk_guard (fun j hj => ⟨(num j hj).2.2.2.2.2.2.2.1, (num j hj).2.2.2.2.2.2.2.2.1⟩)]; simp

theorem un_z_step {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {k k1 z : Nat} {ws rest : List W} {S S1 St : Finset Nat}
    {a : W} {U : Finset Nat}
    (hs : StOkQ NN AA segsX segsY P idxOf true (k + 1) 1 z ws S St)
    (hperm : ws.Perm (a :: rest))
    (hm : Min (pack NN (AA, AA)) AA (k1 + 1) 1 S) (hk : k1 ≤ k)
    (hSU : S = insert (pack NN a.1.1) U)
    (hS1U : S1 = insert (pack NN a.1.1 ^^^ pack NN (AA, AA)) U)
    (hl1 : Live (pack NN (AA, AA)) AA k1 0 S1) :
    let naLH := (a.1.1.1 ^^^ AA, a.1.1.2 ^^^ AA)
    let naW : W := ((naLH, a.1.2), ((a.2.1.2.1, a.2.1.1, a.2.1.2.2), (true, 15)))
    let zu := z - a.2.1.2.2
    memWQ naLH.1 naLH.2 ws = false ∧
    Nat.beq (Nat.land zu g) g = true ∧
    ((pack NN a.1.1 ∉ U ∧ StOkQ NN AA segsX segsY P idxOf true k 0 zu (naW :: rest) S1 (St ∩ U)) ∨
     (pack NN a.1.1 ∈ U ∧ Nat.beq (Nat.land (zu - a.2.1.2.2) g) g = true ∧
      StOkQ NN AA segsX segsY P idxOf true k 0 (zu - a.2.1.2.2) (naW :: a :: rest) S1 (St ∩ U))) := by
  intro naLH naW zu
  obtain ⟨hrep, hwok, hst, hidx, bud, hb15, hcl, hz⟩ := hs
  have hu : Un (pack NN (AA, AA)) (pack NN a.1.1) S S1 := ⟨U, hSU, hS1U⟩
  have ha_ws : a ∈ ws := hperm.symm.subset (by simp)
  have haG := (hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).1
  have ha_lt := lt_of_and_eq hA haG.1.1
  have hnaG : Good segsX segsY NN AA naLH := Good_not haG
  have hna_pack : pack NN naLH = pack NN a.1.1 ^^^ pack NN (AA, AA) := pack_xor NN a.1.1 (AA, AA) ha_lt hA
  have hfr : pack NN naLH ∉ C (pack NN (AA, AA)) (S : Set Nat) := by rw [hna_pack]; exact Un_fresh hu hl1 hm.2
  have hmem : memWQ naLH.1 naLH.2 ws = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨w, hw, heq⟩ := (memWQ_iff naLH.1 naLH.2 ws).mp h
    exact hfr (sub_C _ _ ((RepLH_mem hrep).mpr ⟨w.1, List.mem_map_of_mem hw, by rw [heq]⟩))
  have wa := hwok a ha_ws
  have hna_wok : WOk NN P naW := WOk_not hA (fun j hj => (hP j hj).1) ha_lt wa a.1.2 true 15
  have hsa_eq : a.1.2 = spLH true AA naLH := by
    have h1 : a.1.2 = spLH true AA a.1.1 := (hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).2
    rw [h1]; change Nat.xor a.1.1.1 a.1.1.2 = Nat.xor (a.1.1.1 ^^^ AA) (a.1.1.2 ^^^ AA)
    apply Nat.eq_of_testBit_eq; intro i; simp only [nx, Nat.testBit_xor]
    cases a.1.1.1.testBit i <;> cases a.1.1.2.testBit i <;> cases AA.testBit i <;> rfl
  have hrep_p := RepLH_perm (hperm.symm.map Prod.fst) hrep
  have hnd_p := hrep_p.1
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd_p
  have ha_not_r : ∀ w ∈ rest, pack NN w.1.1 ≠ pack NN a.1.1 := fun w hw e => hnd_p.1 w.1 ⟨w, hw, rfl⟩ e
  have hna_not_ws : ∀ w ∈ ws, pack NN w.1.1 ≠ pack NN naLH := fun w hw e => hfr (sub_C _ _ ((RepLH_mem hrep).mpr ⟨w.1, List.mem_map_of_mem hw, e⟩))
  have hUsub : ∀ w ∈ rest, pack NN w.1.1 ∈ U := by
    intro w hw
    have : pack NN w.1.1 ∈ S := (RepLH_mem hrep).mpr ⟨w.1, List.mem_map_of_mem (hperm.symm.subset (by simp [hw])), rfl⟩
    rw [hSU] at this; simp at this; exact this.resolve_left (ha_not_r w hw)
  have hUmem : ∀ x ∈ U, x = pack NN a.1.1 ∨ ∃ w ∈ rest, pack NN w.1.1 = x := by
    intro x hx
    have : x ∈ S := by rw [hSU]; simp [hx]
    obtain ⟨p, hp, rfl⟩ := (RepLH_mem hrep_p).mp this
    simp only [List.map_cons, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨w, hw, rfl⟩; exact Or.inl rfl; exact Or.inr ⟨w, hw, rfl⟩
  have hnd_ws : (ws.map (fun w => pack NN w.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep.1
  have hmem_ws : ∀ x, x ∈ S ↔ ∃ w ∈ ws, pack NN w.1.1 = x := by
    intro x; rw [RepLH_mem hrep]; simp only [List.mem_map]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
  have hle := cnt_le hP hnd_ws hmem_ws hwok hcl hm (by omega) le_rfl
  let bud' : Nat → Nat := fun j => bud j - fl a j
  have hcl' : Cl P AA k 0 bud' S1 := by
    intro j hj q hq hsol
    simp only [bud'] at hq
    by_cases hkill : a.2.1.2.2.testBit (5 * j) = true
    · refine hcl j hj q ?_ (Un_kill (hP j hj).1 hu (WOk_cst wa hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (Un_im (hP j hj).1 hu hsol)
      have : fl a j = 0 := by simp [fl, hkill]
      omega
  have hmin1 := Un_min hu hl1 hm.2
  by_cases haU : pack NN a.1.1 ∈ U
  · have hrep1 : RepLH NN AA segsX segsY true ((naW :: a :: rest).map Prod.fst) S1 := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        refine ⟨⟨hna_not_ws a ha_ws ∘ Eq.symm, fun p hp e => by
          obtain ⟨w, hw, rfl⟩ := hp; exact hna_not_ws w (hperm.symm.subset (by simp [hw])) e⟩, hnd_p⟩
      · ext x; rw [hS1U, ← hna_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨_, ⟨w, rfl | rfl | hw, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr haU; exact Or.inr (hUsub w hw)
        · rintro (rfl | hx)
          · exact ⟨naW.1, ⟨naW, Or.inl rfl, rfl⟩, rfl⟩
          · rcases hUmem x hx with rfl | ⟨w, hw, rfl⟩
            · exact ⟨a.1, ⟨a, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
            · exact ⟨w.1, ⟨w, Or.inr (Or.inr hw), rfl⟩, rfl⟩
      · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact ⟨hnaG, hsa_eq⟩
        · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
          exact hrep.2.2 w.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hw])))
    have hwok1 : ∀ w ∈ naW :: a :: rest, WOk NN P w := by
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact hna_wok
      · exact wa
      · exact hwok w (hperm.symm.subset (by simp [hw]))
    have hnd1 : ((naW :: a :: rest).map (fun w => pack NN w.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep1.1
    have hmem1 : ∀ x, x ∈ S1 ↔ ∃ w ∈ naW :: a :: rest, pack NN w.1.1 = x := by
      intro x; rw [RepLH_mem hrep1]; simp only [List.mem_map]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
    have hle' := cnt_le hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
    have hcnt1 : ∀ j, cnt (naW :: a :: rest) j = fl a j + cnt ws j := by
      intro j; rw [cnt_cons, cnt_perm hperm j, cnt_cons]; rfl
    have hnum : ∀ j < P.length,
        fl a j ≤ 16 + bud j - cnt ws j ∧
        16 ≤ 16 + bud j - cnt ws j - fl a j ∧ 16 + bud j - cnt ws j - fl a j < 32 ∧
        fl a j ≤ 16 + bud j - cnt ws j - fl a j ∧
        16 ≤ 16 + bud' j - cnt (naW :: a :: rest) j ∧ 16 + bud' j - cnt (naW :: a :: rest) j < 32 ∧
        16 + bud j - cnt ws j - fl a j - fl a j = 16 + bud' j - cnt (naW :: a :: rest) j := by
      intro j hj
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one_Q ha_ws j; have q4 := hb15 j hj
      have q5 := hcnt1 j; have q6 := fl_le a j
      simp only [bud'] at q2 ⊢; omega
    have ezu : zu = pk P.length (fun j => 16 + bud j - cnt ws j - fl a j) := by
      simp only [zu]; rw [hz, fl_pk wa, pk_sub]; intro j hj; exact (hnum j hj).1
    have ezu_ok : Nat.beq (Nat.land zu g) g = true := by
      rw [ezu, nl, hg, pk_guard (fun j hj => ⟨(hnum j hj).2.1, (hnum j hj).2.2.1⟩)]; simp
    have ezk : zu - a.2.1.2.2 = pk P.length (fun j => 16 + bud' j - cnt (naW :: a :: rest) j) := by
      rw [ezu, fl_pk wa, pk_sub]
      · exact pk_congr fun j hj => (hnum j hj).2.2.2.2.2.2
      · intro j hj; exact (hnum j hj).2.2.2.1
    have ezk_ok : Nat.beq (Nat.land (zu - a.2.1.2.2) g) g = true := by
      rw [ezk, nl, hg, pk_guard (fun j hj => ⟨(hnum j hj).2.2.2.2.1, (hnum j hj).2.2.2.2.2.1⟩)]; simp
    refine ⟨hmem, ezu_ok, Or.inr ⟨haU, ezk_ok, hrep1, hwok1, ?_, ?_, bud', fun j hj => by have := hb15 j hj; simp only [bud']; omega, hcl', ezk⟩⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · simp only [naW, Bool.true_eq_false, false_iff, Finset.mem_inter]
        intro ⟨_, hnaU⟩; exact hfr (sub_C _ _ (by rw [hSU]; exact Finset.mem_insert_of_mem hnaU))
      · rw [hst _ ha_ws]; simp [haU]
      · rw [hst w (hperm.symm.subset (by simp [hw]))]; simp [hUsub w hw]
    · intro w hw hfrw; simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact Bool.noConfusion hfrw
      · exact hidx _ ha_ws hfrw
      · exact hidx w (hperm.symm.subset (by simp [hw])) hfrw
  · have hrep1 : RepLH NN AA segsX segsY true ((naW :: rest).map Prod.fst) S1 := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
        refine ⟨fun p hp e => by obtain ⟨w, hw, rfl⟩ := hp; exact hna_not_ws w (hperm.symm.subset (by simp [hw])) e, hnd_p.2⟩
      · ext x; rw [hS1U, ← hna_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨_, ⟨w, rfl | hw, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr (hUsub w hw)
        · rintro (rfl | hx)
          · exact ⟨naW.1, ⟨naW, Or.inl rfl, rfl⟩, rfl⟩
          · rcases hUmem x hx with rfl | ⟨w, hw, rfl⟩
            · exact absurd hx haU
            · exact ⟨w.1, ⟨w, Or.inr hw, rfl⟩, rfl⟩
      · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨hnaG, hsa_eq⟩
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
          exact hrep.2.2 w.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hw])))
    have hwok1 : ∀ w ∈ naW :: rest, WOk NN P w := by
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hna_wok
      · exact hwok w (hperm.symm.subset (by simp [hw]))
    have hnd1 : ((naW :: rest).map (fun w => pack NN w.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep1.1
    have hmem1 : ∀ x, x ∈ S1 ↔ ∃ w ∈ naW :: rest, pack NN w.1.1 = x := by
      intro x; rw [RepLH_mem hrep1]; simp only [List.mem_map]; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
    have hle' := cnt_le hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
    have hcnt1 : ∀ j, cnt (naW :: rest) j = cnt ws j := by
      intro j; rw [cnt_cons, cnt_perm hperm j, cnt_cons]; rfl
    have hnum : ∀ j < P.length,
        fl a j ≤ 16 + bud j - cnt ws j ∧
        16 ≤ 16 + bud' j - cnt (naW :: rest) j ∧ 16 + bud' j - cnt (naW :: rest) j < 32 ∧
        16 + bud j - cnt ws j - fl a j = 16 + bud' j - cnt (naW :: rest) j := by
      intro j hj
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one_Q ha_ws j; have q4 := hb15 j hj
      have q5 := hcnt1 j; have q6 := fl_le a j
      simp only [bud'] at q2 ⊢; omega
    have ezu : zu = pk P.length (fun j => 16 + bud' j - cnt (naW :: rest) j) := by
      simp only [zu]; rw [hz, fl_pk wa, pk_sub]
      · exact pk_congr fun j hj => (hnum j hj).2.2.2
      · intro j hj; exact (hnum j hj).1
    have ezu_ok : Nat.beq (Nat.land zu g) g = true := by
      rw [ezu, nl, hg, pk_guard (fun j hj => ⟨(hnum j hj).2.1, (hnum j hj).2.2.1⟩)]; simp
    refine ⟨hmem, ezu_ok, Or.inl ⟨haU, hrep1, hwok1, ?_, ?_, bud', fun j hj => by have := hb15 j hj; simp only [bud']; omega, hcl', ezu⟩⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp only [naW, Bool.true_eq_false, false_iff, Finset.mem_inter]
        intro ⟨_, hnaU⟩; exact hfr (sub_C _ _ (by rw [hSU]; exact Finset.mem_insert_of_mem hnaU))
      · rw [hst w (hperm.symm.subset (by simp [hw]))]; simp [hUsub w hw]
    · intro w hw hfrw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Bool.noConfusion hfrw
      · exact hidx w (hperm.symm.subset (by simp [hw])) hfrw

theorem tryBiQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
    {a b : W} {base : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hperm : ws.Perm (a :: b :: r)) (hbase : base = covWQ r)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hab : pack NN a.1.1 ≠ pack NN b.1.1)
    (hSU : S = insert (pack NN a.1.1) (insert (pack NN b.1.1) U))
    (hS1U : S1 = insert (op d (pack NN a.1.1) (pack NN b.1.1)) U)
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 → next ex' z' ws' = true) :
    let wlo := op d a.1.1.1 b.1.1.1
    let whi := op d a.1.1.2 b.1.1.2
    let wfa := bif d then a.2.1.1 &&& b.2.1.1 else a.2.1.1 ||| b.2.1.1
    let wfb := bif d then a.2.1.2.1 ||| b.2.1.2.1 else a.2.1.2.1 &&& b.2.1.2.1
    tryBiQ AA g isNot next ex z ws r a b base wlo whi wfa wfb = true := by
  intro wlo whi wfa wfb
  have ⟨hrep, hwok, hst, hidx, _, _, _, _⟩ := hs
  have ha_ws : a ∈ ws := hperm.symm.subset (by simp)
  have hb_ws : b ∈ ws := hperm.symm.subset (by simp)
  have haG := (hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).1
  have hbG := (hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)).1
  have ha_lt := lt_of_and_eq hA haG.1.1
  have hb_lt := lt_of_and_eq hA hbG.1.1
  set w : Nat × Nat := (wlo, whi)
  have hwG : Good segsX segsY NN AA w := by cases d; exact Good_and haG hbG; exact Good_or haG hbG
  have hw_pack : pack NN w = op d (pack NN a.1.1) (pack NN b.1.1) := by
    cases d
    · exact pack_and NN a.1.1 b.1.1 ha_lt hb_lt
    · exact pack_or NN a.1.1 b.1.1
  have hbi : Bi d (pack NN a.1.1) (pack NN b.1.1) S S1 := ⟨hab, U, hSU, hS1U⟩
  have hsz1 := (Min_size (Bi_min hbi hl1 hm.2)).1
  have hfr : pack NN w ∉ C (pack NN (AA, AA)) (S : Set Nat) := by rw [hw_pack]; exact Bi_fresh hbi hl1 hm.2
  have hw_ne0 : w ≠ (0, 0) := fun e => hfr (Or.inr (Or.inl (by rw [e, pack_zero])))
  have hw_neA : w ≠ (AA, AA) := fun e => hfr (Or.inr (Or.inr (by rw [e]; rfl)))
  have hw_not_mem : memWQ wlo whi ws = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨q, hq, hqw⟩ := (memWQ_iff wlo whi ws).mp h
    exact hfr (sub_C _ _ ((RepLH_mem hrep).mpr ⟨q.1, List.mem_map_of_mem hq, by rw [hqw]⟩))
  have hbe0 : (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0) : Bool) = false := by
    rw [bR]; cases h1 : Nat.beq wlo 0
    · rfl
    · cases h2 : Nat.beq whi 0
      · rfl
      · exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) hw_ne0
  have hbeA : (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA) : Bool) = false := by
    rw [bR]; cases h1 : Nat.beq wlo AA
    · rfl
    · cases h2 : Nat.beq whi AA
      · rfl
      · exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) hw_neA
  set wfc : Nat := wfa ||| wfb
  set sw : Nat := spLH isNot AA w
  set v : Nat := Nat.lor sw base
  set nw : W := ((w, sw), ((wfa, wfb, wfc), (true, 15)))
  have hnw_wok : WOk NN P nw := by
    cases d
    · exact WOk_and ha_lt hb_lt (hwok _ ha_ws) (hwok _ hb_ws) sw true 15
    · exact WOk_or (hwok _ ha_ws) (hwok _ hb_ws) sw true 15
  have hrep_p := RepLH_perm (hperm.symm.map Prod.fst) hrep
  have hnd_p := hrep_p.1
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and] at hnd_p
  have ha_not_r : ∀ q ∈ r, pack NN q.1.1 ≠ pack NN a.1.1 := fun q hq e => hnd_p.1.2 q.1 ⟨q, hq, rfl⟩ e
  have hb_not_r : ∀ q ∈ r, pack NN q.1.1 ≠ pack NN b.1.1 := fun q hq e => hnd_p.2.1 q.1 ⟨q, hq, rfl⟩ e
  have hw_not_ws : ∀ q ∈ ws, pack NN q.1.1 ≠ pack NN w := fun q hq e => hfr (sub_C _ _ ((RepLH_mem hrep).mpr ⟨q.1, List.mem_map_of_mem hq, e⟩))
  have hUsub : ∀ q ∈ r, pack NN q.1.1 ∈ U := by
    intro q hq
    have : pack NN q.1.1 ∈ S := (RepLH_mem hrep).mpr ⟨q.1, List.mem_map_of_mem (hperm.symm.subset (by simp [hq])), rfl⟩
    rw [hSU] at this; simp at this
    exact (this.resolve_left (ha_not_r q hq)).resolve_left (hb_not_r q hq)
  have hUmem : ∀ x ∈ U, x = pack NN a.1.1 ∨ x = pack NN b.1.1 ∨ ∃ q ∈ r, pack NN q.1.1 = x := by
    intro x hx
    have : x ∈ S := by rw [hSU]; simp [hx]
    obtain ⟨p, hp, rfl⟩ := (RepLH_mem hrep_p).mp this
    simp only [List.map_cons, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  have hcard_ws : S.card = r.length + 2 := by have := RepLH_card hrep_p; simp at this; exact this
  have hnw_not_U : pack NN w ∉ U := fun h => hfr (sub_C _ _ (by rw [hSU]; simp [h]))
  change (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (st wfa (fun wfa' => st wfb (fun wfb' =>
          st (Nat.lor wfa' wfb') (fun wfc' =>
            st (Nat.sub (Nat.add z (Nat.land a.2.1.2.2 b.2.1.2.2)) wfc') (fun z0' =>
              Bool.rec (motive := fun _ => Bool) false
                (st (spLH isNot AA w) (fun sw' =>
                  st (Nat.lor sw' base) (fun v' =>
                    let nw' : W := ((w, sw'), ((wfa', wfb', wfc'), (true, 15)))
                    Bool.rec (motive := fun _ => Bool)
                      (Nat.rec (motive := fun _ => Bool) false (fun ex1 _ =>
                        Bool.rec (motive := fun _ => Bool)
                          (Bool.rec (motive := fun _ => Bool)
                            (Nat.rec (motive := fun _ => Bool) false (fun ex2 _ =>
                              Bool.rec (motive := fun _ => Bool) false
                                (st (Nat.sub (Nat.sub z0' a.2.1.2.2) b.2.1.2.2) (fun z2 =>
                                  Bool.rec (motive := fun _ => Bool) false (next ex2 z2 (nw' :: a :: b :: r)) (Nat.beq (Nat.land z2 g) g)))
                                (Nat.beq (Nat.lor (Nat.lor v' a.1.2) b.1.2) AA)) ex1)
                            true
                            (Bool.rec (motive := fun _ => Bool) false
                              (st (Nat.sub z0' b.2.1.2.2) (fun z1 =>
                                Bool.rec (motive := fun _ => Bool) false (next ex1 z1 (nw' :: b :: r)) (Nat.beq (Nat.land z1 g) g)))
                              (Nat.beq (Nat.lor v' b.1.2) AA)))
                          true
                          (Bool.rec (motive := fun _ => Bool) false
                            (st (Nat.sub z0' a.2.1.2.2) (fun z1 =>
                              Bool.rec (motive := fun _ => Bool) false (next ex1 z1 (nw' :: a :: r)) (Nat.beq (Nat.land z1 g) g)))
                            (Nat.beq (Nat.lor v' a.1.2) AA))) ex)
                      true
                      (Bool.rec (motive := fun _ => Bool) false
                        (next ex z0' (nw' :: r))
                        (Nat.beq v' AA)))))
                (Nat.beq (Nat.land z0' g) g))))))
        false (memWQ wlo whi ws))
      false (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA)))
    false (Bool.rec (motive := fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0)) : Bool) = true
  rw [bR, hbe0, Bool.cond_false, bR, hbeA, Bool.cond_false, bR, hw_not_mem, Bool.cond_false, st_eq, st_eq, st_eq, st_eq]
  by_cases haU : pack NN a.1.1 ∈ U
  · by_cases hbU : pack NN b.1.1 ∈ U
    · have hrep1 : RepLH NN AA segsX segsY isNot ((nw :: a :: b :: r).map Prod.fst) S1 := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          refine ⟨⟨hw_not_ws a ha_ws ∘ Eq.symm, hw_not_ws b hb_ws ∘ Eq.symm,
            fun p hp e => by obtain ⟨q, hq, rfl⟩ := hp; exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩, hnd_p⟩
        · ext x; rw [hS1U, ← hw_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨_, ⟨q, rfl | rfl | rfl | hq, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr haU; exact Or.inr hbU; exact Or.inr (hUsub q hq)
          · rintro (rfl | hx)
            · exact ⟨nw.1, ⟨nw, Or.inl rfl, rfl⟩, rfl⟩
            · rcases hUmem x hx with rfl | rfl | ⟨q, hq, rfl⟩
              · exact ⟨a.1, ⟨a, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
              · exact ⟨b.1, ⟨b, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
              · exact ⟨q.1, ⟨q, Or.inr (Or.inr (Or.inr hq)), rfl⟩, rfl⟩
        · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | hp
          · exact ⟨hwG, rfl⟩
          · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
          · exact hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
      have hwok1 : ∀ p ∈ nw :: a :: b :: r, WOk NN P p := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp; exact hnw_wok; exact hwok _ ha_ws; exact hwok _ hb_ws; exact hwok p (hperm.symm.subset (by simp [hp]))
      have hst1 : ∀ p ∈ nw :: a :: b :: r, p.2.2.1 = false ↔ pack NN p.1.1 ∈ St ∩ U := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp
        · simp [nw, hnw_not_U]
        · rw [hst _ ha_ws]; simp [haU]
        · rw [hst _ hb_ws]; simp [hbU]
        · rw [hst p (hperm.symm.subset (by simp [hp]))]; simp [hUsub p hp]
      have hidx1 : ∀ p ∈ nw :: a :: b :: r, p.2.2.1 = false → p.2.2.2 = idxOf (pack NN p.1.1) := by
        intro p hp hf; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | hp
        · exact Bool.noConfusion hf
        · exact hidx _ ha_ws hf
        · exact hidx _ hb_ws hf
        · exact hidx p (hperm.symm.subset (by simp [hp])) hf
      have hcnt : ∀ j, cnt (nw :: a :: b :: r) j + 0 + 0 = fl nw j + cnt ws j := by
        intro j; rw [cnt_cons, cnt_perm hperm j]; simp [cnt_cons]
      have hzstep := bi_z_step (ka := true) (kb := true) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
      rw [no wfa wfb]; simp only [nadd, nl, nsub]
      rw [bR, show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.1, Bool.cond_true, st_eq, st_eq]
      have hcard1 : S1.card = r.length + 3 := by have := RepLH_card hrep1; simp at this; exact this
      obtain ⟨ex1, rfl⟩ : ∃ e1, ex = e1 + 1 := ⟨ex - 1, by omega⟩
      obtain ⟨ex2, rfl⟩ : ∃ e2, ex1 = e2 + 1 := ⟨ex1 - 1, by omega⟩
      have hcov := covW_eq_AA hA hrep1 hl1 he
      have hvab : Nat.lor (Nat.lor v a.1.2) b.1.2 = AA := by
        rw [← hcov]; simp only [v, hbase, covWQ_eq]
        change Nat.lor (Nat.lor (Nat.lor sw (covW (r.map Prod.fst))) a.1.2) b.1.2 =
          Nat.lor sw (Nat.lor a.1.2 (Nat.lor b.1.2 (covW (r.map Prod.fst))))
        simp only [no]; grind
      refine bif_or_trueQ (Or.inr (bif_or_trueQ (Or.inr (bif_or_trueQ (Or.inr ?_)))))
      dsimp only
      rw [bR, hvab, Nat.beq_refl, Bool.cond_true, st_eq, bR,
        show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - a.2.1.2.2 - b.2.1.2.2) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.2.2.2.1, Bool.cond_true]
      exact hnext ex2 _ (nw :: a :: b :: r) (by simpa [nw, wfc] using hzstep.2.2.2.2) (by omega)
    · have hrep1 : RepLH NN AA segsX segsY isNot ((nw :: a :: r).map Prod.fst) S1 := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          refine ⟨⟨hw_not_ws a ha_ws ∘ Eq.symm,
            fun p hp e => by obtain ⟨q, hq, rfl⟩ := hp; exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩,
            fun p hp e => by obtain ⟨q, hq, rfl⟩ := hp; exact ha_not_r q hq e, hnd_p.2.2⟩
        · ext x; rw [hS1U, ← hw_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨_, ⟨q, rfl | rfl | hq, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr haU; exact Or.inr (hUsub q hq)
          · rintro (rfl | hx)
            · exact ⟨nw.1, ⟨nw, Or.inl rfl, rfl⟩, rfl⟩
            · rcases hUmem x hx with rfl | rfl | ⟨q, hq, rfl⟩
              · exact ⟨a.1, ⟨a, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
              · exact absurd hx hbU
              · exact ⟨q.1, ⟨q, Or.inr (Or.inr hq), rfl⟩, rfl⟩
        · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact ⟨hwG, rfl⟩
          · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
      have hwok1 : ∀ p ∈ nw :: a :: r, WOk NN P p := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp; exact hnw_wok; exact hwok _ ha_ws; exact hwok p (hperm.symm.subset (by simp [hp]))
      have hst1 : ∀ p ∈ nw :: a :: r, p.2.2.1 = false ↔ pack NN p.1.1 ∈ St ∩ U := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp [nw, hnw_not_U]
        · rw [hst _ ha_ws]; simp [haU]
        · rw [hst p (hperm.symm.subset (by simp [hp]))]; simp [hUsub p hp]
      have hidx1 : ∀ p ∈ nw :: a :: r, p.2.2.1 = false → p.2.2.2 = idxOf (pack NN p.1.1) := by
        intro p hp hf; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact Bool.noConfusion hf
        · exact hidx _ ha_ws hf
        · exact hidx p (hperm.symm.subset (by simp [hp])) hf
      have hcnt : ∀ j, cnt (nw :: a :: r) j + 0 + fl b j = fl nw j + cnt ws j := by
        intro j; rw [cnt_cons, cnt_cons, cnt_perm hperm j, cnt_cons, cnt_cons]; omega
      have hzstep := bi_z_step (ka := true) (kb := false) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
      rw [no wfa wfb]; simp only [nadd, nl, nsub]
      rw [bR, show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.1, Bool.cond_true, st_eq, st_eq]
      have hcard1 : S1.card = r.length + 2 := by have := RepLH_card hrep1; simp at this; exact this
      obtain ⟨ex1, rfl⟩ : ∃ e1, ex = e1 + 1 := ⟨ex - 1, by omega⟩
      have hcov := covW_eq_AA hA hrep1 hl1 he
      have hva : Nat.lor v a.1.2 = AA := by
        rw [← hcov]; simp only [v, hbase, covWQ_eq]
        change Nat.lor (Nat.lor sw (covW (r.map Prod.fst))) a.1.2 = Nat.lor sw (Nat.lor a.1.2 (covW (r.map Prod.fst)))
        simp only [no]; grind
      refine bif_or_trueQ (Or.inr (bif_or_trueQ (Or.inl ?_)))
      rw [bR, hva, Nat.beq_refl, Bool.cond_true, st_eq, bR,
        show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - a.2.1.2.2) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.2.1 rfl, Bool.cond_true]
      exact hnext ex1 _ (nw :: a :: r) (by simpa [nw, wfc] using hzstep.2.2.2.2) (by omega)
  · by_cases hbU : pack NN b.1.1 ∈ U
    · have hrep1 : RepLH NN AA segsX segsY isNot ((nw :: b :: r).map Prod.fst) S1 := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
          refine ⟨⟨hw_not_ws b hb_ws ∘ Eq.symm,
            fun p hp e => by obtain ⟨q, hq, rfl⟩ := hp; exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩,
            hnd_p.2.1, hnd_p.2.2⟩
        · ext x; rw [hS1U, ← hw_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨_, ⟨q, rfl | rfl | hq, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr hbU; exact Or.inr (hUsub q hq)
          · rintro (rfl | hx)
            · exact ⟨nw.1, ⟨nw, Or.inl rfl, rfl⟩, rfl⟩
            · rcases hUmem x hx with rfl | rfl | ⟨q, hq, rfl⟩
              · exact absurd hx haU
              · exact ⟨b.1, ⟨b, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
              · exact ⟨q.1, ⟨q, Or.inr (Or.inr hq), rfl⟩, rfl⟩
        · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | rfl | hp
          · exact ⟨hwG, rfl⟩
          · exact hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
      have hwok1 : ∀ p ∈ nw :: b :: r, WOk NN P p := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp; exact hnw_wok; exact hwok _ hb_ws; exact hwok p (hperm.symm.subset (by simp [hp]))
      have hst1 : ∀ p ∈ nw :: b :: r, p.2.2.1 = false ↔ pack NN p.1.1 ∈ St ∩ U := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · simp [nw, hnw_not_U]
        · rw [hst _ hb_ws]; simp [hbU]
        · rw [hst p (hperm.symm.subset (by simp [hp]))]; simp [hUsub p hp]
      have hidx1 : ∀ p ∈ nw :: b :: r, p.2.2.1 = false → p.2.2.2 = idxOf (pack NN p.1.1) := by
        intro p hp hf; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact Bool.noConfusion hf
        · exact hidx _ hb_ws hf
        · exact hidx p (hperm.symm.subset (by simp [hp])) hf
      have hcnt : ∀ j, cnt (nw :: b :: r) j + fl a j + 0 = fl nw j + cnt ws j := by
        intro j; rw [cnt_cons, cnt_cons, cnt_perm hperm j, cnt_cons, cnt_cons]; omega
      have hzstep := bi_z_step (ka := false) (kb := true) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
      rw [no wfa wfb]; simp only [nadd, nl, nsub]
      rw [bR, show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.1, Bool.cond_true, st_eq, st_eq]
      have hcard1 : S1.card = r.length + 2 := by have := RepLH_card hrep1; simp at this; exact this
      obtain ⟨ex1, rfl⟩ : ∃ e1, ex = e1 + 1 := ⟨ex - 1, by omega⟩
      have hcov := covW_eq_AA hA hrep1 hl1 he
      have hvb : Nat.lor v b.1.2 = AA := by
        rw [← hcov]; simp only [v, hbase, covWQ_eq]
        change Nat.lor (Nat.lor sw (covW (r.map Prod.fst))) b.1.2 = Nat.lor sw (Nat.lor b.1.2 (covW (r.map Prod.fst)))
        simp only [no]; grind
      refine bif_or_trueQ (Or.inr (bif_or_trueQ (Or.inr (bif_or_trueQ (Or.inl ?_)))))
      rw [bR, hvb, Nat.beq_refl, Bool.cond_true, st_eq, bR,
        show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - b.2.1.2.2) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.2.2.1 rfl, Bool.cond_true]
      exact hnext ex1 _ (nw :: b :: r) (by simpa [nw, wfc] using hzstep.2.2.2.2) (by omega)
    · have hrep1 : RepLH NN AA segsX segsY isNot ((nw :: r).map Prod.fst) S1 := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
          exact ⟨fun p hp e => by obtain ⟨q, hq, rfl⟩ := hp; exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e, hnd_p.2.2⟩
        · ext x; rw [hS1U, ← hw_pack]; simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨_, ⟨q, rfl | hq, rfl⟩, rfl⟩; exact Or.inl rfl; exact Or.inr (hUsub q hq)
          · rintro (rfl | hx)
            · exact ⟨nw.1, ⟨nw, Or.inl rfl, rfl⟩, rfl⟩
            · rcases hUmem x hx with rfl | rfl | ⟨q, hq, rfl⟩
              · exact absurd hx haU
              · exact absurd hx hbU
              · exact ⟨q.1, ⟨q, Or.inr hq, rfl⟩, rfl⟩
        · intro p hp; simp only [List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨hwG, rfl⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
      have hwok1 : ∀ p ∈ nw :: r, WOk NN P p := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp; exact hnw_wok; exact hwok p (hperm.symm.subset (by simp [hp]))
      have hst1 : ∀ p ∈ nw :: r, p.2.2.1 = false ↔ pack NN p.1.1 ∈ St ∩ U := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp [nw, hnw_not_U]
        · rw [hst p (hperm.symm.subset (by simp [hp]))]; simp [hUsub p hp]
      have hidx1 : ∀ p ∈ nw :: r, p.2.2.1 = false → p.2.2.2 = idxOf (pack NN p.1.1) := by
        intro p hp hf; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Bool.noConfusion hf
        · exact hidx p (hperm.symm.subset (by simp [hp])) hf
      have hcnt : ∀ j, cnt (nw :: r) j + fl a j + fl b j = fl nw j + cnt ws j := by
        intro j; rw [cnt_cons, cnt_perm hperm j, cnt_cons, cnt_cons]; omega
      have hzstep := bi_z_step (ka := false) (kb := false) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
      rw [no wfa wfb]; simp only [nadd, nl, nsub]
      rw [bR, show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g = true from by simpa [nl, nw, wfc] using hzstep.1, Bool.cond_true, st_eq, st_eq]
      have hcard1 : S1.card = r.length + 1 := by have := RepLH_card hrep1; simp at this; exact this
      have hcov := covW_eq_AA hA hrep1 hl1 he
      have hv0 : v = AA := by rw [← hcov]; simp only [v, hbase, covWQ_eq]; rfl
      refine bif_or_trueQ (Or.inl ?_)
      rw [bR, show Nat.lor (spLH isNot AA w) base = AA from hv0, Nat.beq_refl, Bool.cond_true]
      exact hnext ex _ (nw :: r) (by simpa [nw, wfc] using hzstep.2.2.2.2) (by omega)

theorem tryPairQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
    {a b : W} {base : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hperm : ws.Perm (a :: b :: r)) (hbase : base = covWQ r)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hab : pack NN a.1.1 ≠ pack NN b.1.1)
    (hSU : S = insert (pack NN a.1.1) (insert (pack NN b.1.1) U))
    (hS1U : S1 = insert (op d (pack NN a.1.1) (pack NN b.1.1)) U)
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 → next ex' z' ws' = true) :
    tryPairQ AA g isNot next ex z ws r a b base = true := by
  have h := tryBiQ_complete hA hP hg hs hperm hbase hm hk he hab hSU hS1U hl1 hsize hnext
  change (Bool.rec (motive := fun _ => Bool)
    (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
      tryBiQ AA g isNot next ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
    true
    (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
      tryBiQ AA g isNot next ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1)))) : Bool) = true
  cases d
  · exact bif_or_trueQ (Or.inl (by rw [st_eq, st_eq]; exact h))
  · exact bif_or_trueQ (Or.inr (by rw [st_eq, st_eq]; exact h))

theorem tryPairStaleQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
    {ex k k0 t z pkey : Nat} {ws r : List W} {S S1 St U : Finset Nat}
    {a b : W} {base : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hperm : ws.Perm (a :: b :: r)) (hbase : base = covWQ r)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hab : pack NN a.1.1 ≠ pack NN b.1.1)
    (hSU : S = insert (pack NN a.1.1) (insert (pack NN b.1.1) U))
    (hS1U : S1 = insert (op d (pack NN a.1.1) (pack NN b.1.1)) U)
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hkey_gt : pkey < biKey d a.2.2.2 b.2.2.2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 →
      nextK (biKey d a.2.2.2 b.2.2.2) ex' z' ws' = true) :
    tryPairStaleQ AA g isNot nextK ex z pkey ws r a b base = true := by
  have h := tryBiQ_complete (next := nextK (biKey d a.2.2.2 b.2.2.2)) hA hP hg hs hperm hbase hm hk he hab hSU hS1U hl1 hsize hnext
  have hble : Nat.ble (biKey d a.2.2.2 b.2.2.2) pkey = false := by
    rw [Bool.eq_false_iff]; intro h1; have := Nat.le_of_ble_eq_true h1; omega
  change (Bool.rec (motive := fun _ => Bool)
    (st (biKey true a.2.2.2 b.2.2.2) (fun k1 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
          tryBiQ AA g isNot (nextK k1) ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
        false (Nat.ble k1 pkey)))
    true
    (st (biKey false a.2.2.2 b.2.2.2) (fun k0 =>
      Bool.rec (motive := fun _ => Bool)
        (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
          tryBiQ AA g isNot (nextK k0) ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))
        false (Nat.ble k0 pkey))) : Bool) = true
  cases d
  · refine bif_or_trueQ (Or.inl ?_); rw [st_eq, bR, hble, Bool.cond_false, st_eq, st_eq]; exact h
  · refine bif_or_trueQ (Or.inr ?_); rw [st_eq, bR, hble, Bool.cond_false, st_eq, st_eq]; exact h

theorem loopJStaleQ_true {AA g : Nat} {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
    {ex z pkey : Nat} {ws : List W} {a : W} {pre : List W} {preC : Nat} (hpre : preC = covWQ pre) :
    ∀ (rem mid : List W) (midC : Nat), midC = covWQ mid →
      ∀ (q : W) (l1 l2 : List W), rem = l1 ++ q :: l2 → q.2.2.1 = false →
      tryPairStaleQ AA g isNot nextK ex z pkey ws (revAppWQ pre (revAppWQ (l1.reverse ++ mid) l2)) a q
        (Nat.lor (Nat.lor preC (covWQ (l1.reverse ++ mid))) (covWQ l2)) = true →
      loopJStaleQ AA g isNot nextK ex z pkey ws a pre preC rem mid midC = true := by
  intro rem; induction rem with
  | nil => intro _ _ _ _ l1 _ heq; cases l1 <;> simp at heq
  | cons x tail ih =>
    intro mid midC hmid q l1 l2 heq hqfr htry
    change (Bool.rec (motive := fun _ => Bool)
      (st (Nat.lor midC x.1.2) (fun midC' => loopJStaleQ AA g isNot nextK ex z pkey ws a pre preC tail (x :: mid) midC'))
      true
      (Bool.rec (motive := fun _ => Bool)
        (st (Nat.lor (Nat.lor preC midC) (covWQ tail)) (fun base =>
          tryPairStaleQ AA g isNot nextK ex z pkey ws (revAppWQ pre (revAppWQ mid tail)) a x base))
        false x.2.2.1) : Bool) = true
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inl ?_); rw [bR, hqfr, Bool.cond_false, st_eq, hmid]; simpa using htry
    | cons y l1' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_); rw [st_eq]
      refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid]; change Nat.lor (covWQ mid) x.1.2 = Nat.lor x.1.2 (covWQ mid); simp [no, Nat.or_comm]) q l1' l2 rfl hqfr ?_
      simpa [List.reverse_cons, List.append_assoc] using htry

theorem loopIStaleQ_true {AA g : Nat} {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
    {ex z pkey : Nat} {ws : List W} :
    ∀ (cur pre : List W) (preC : Nat), preC = covWQ pre →
      ∀ (p q : W) (l0 l1 l2 : List W), cur = l0 ++ p :: l1 ++ q :: l2 → p.2.2.1 = false → q.2.2.1 = false →
      tryPairStaleQ AA g isNot nextK ex z pkey ws (revAppWQ (l0.reverse ++ pre) (revAppWQ l1.reverse l2)) p q
        (covWQ (revAppWQ (l0.reverse ++ pre) (revAppWQ l1.reverse l2))) = true →
      loopIStaleQ AA g isNot nextK ex z pkey ws cur pre preC = true := by
  intro cur; induction cur with
  | nil => intro _ _ _ _ _ l0 _ _ heq; cases l0 <;> simp at heq
  | cons x rest ih =>
    intro pre preC hpre p q l0 l1 l2 heq hpfr hqfr htry
    change (Bool.rec (motive := fun _ => Bool)
      (st (Nat.lor preC x.1.2) (fun preC' => loopIStaleQ AA g isNot nextK ex z pkey ws rest (x :: pre) preC'))
      true
      (Bool.rec (motive := fun _ => Bool)
        (loopJStaleQ AA g isNot nextK ex z pkey ws x pre preC rest [] 0)
        false x.2.2.1) : Bool) = true
    cases l0 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inl ?_); rw [bR, hpfr, Bool.cond_false]
      refine loopJStaleQ_true hpre (l1 ++ q :: l2) [] 0 rfl q l1 l2 rfl hqfr ?_
      have hr : covWQ (revAppWQ pre (revAppWQ (l1.reverse ++ []) l2)) = Nat.lor (Nat.lor preC (covWQ (l1.reverse ++ []))) (covWQ l2) := by
        rw [revAppWQ_eq, revAppWQ_eq, covWQ_append, covWQ_append, covWQ_reverse, covWQ_reverse, hpre]; simp [no, Nat.or_assoc]
      rw [← hr]; simpa using htry
    | cons y l0' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_); rw [st_eq]
      refine ih (x :: pre) (Nat.lor preC x.1.2) (by rw [hpre]; change Nat.lor (covWQ pre) x.1.2 = Nat.lor x.1.2 (covWQ pre); simp [no, Nat.or_comm]) p q l0' l1 l2 rfl hpfr hqfr ?_
      simpa [List.reverse_cons, List.append_assoc] using htry

theorem loopJFreshQ_true {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex z : Nat} {ws : List W} {a : W} {pre : List W} {preC : Nat} (hpre : preC = covWQ pre) :
    ∀ (rem mid : List W) (midC : Nat), midC = covWQ mid →
      ∀ (q : W) (l1 l2 : List W), rem = l1 ++ q :: l2 → (a.2.2.1 = true ∨ q.2.2.1 = true) →
      tryPairQ AA g isNot next ex z ws (revAppWQ pre (revAppWQ (l1.reverse ++ mid) l2)) a q
        (Nat.lor (Nat.lor preC (covWQ (l1.reverse ++ mid))) (covWQ l2)) = true →
      loopJFreshQ AA g isNot next ex z ws a pre preC rem mid midC = true := by
  intro rem; induction rem with
  | nil => intro _ _ _ _ l1 _ heq; cases l1 <;> simp at heq
  | cons x tail ih =>
    intro mid midC hmid q l1 l2 heq hfr htry
    change (Bool.rec (motive := fun _ => Bool)
      (st (Nat.lor midC x.1.2) (fun midC' => loopJFreshQ AA g isNot next ex z ws a pre preC tail (x :: mid) midC'))
      true
      (Bool.rec (motive := fun _ => Bool) false
        (st (Nat.lor (Nat.lor preC midC) (covWQ tail)) (fun base =>
          tryPairQ AA g isNot next ex z ws (revAppWQ pre (revAppWQ mid tail)) a x base))
        (Bool.rec (motive := fun _ => Bool) x.2.2.1 true a.2.2.1)) : Bool) = true
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inl ?_)
      have hcond : (Bool.rec (motive := fun _ => Bool) x.2.2.1 true a.2.2.1 : Bool) = true := by
        rw [bR]; rcases hfr with h | h
        · rw [h]; rfl
        · rw [h]; cases a.2.2.1 <;> rfl
      rw [bR, hcond, Bool.cond_true, st_eq, hmid]; simpa using htry
    | cons y l1' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_); rw [st_eq]
      refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid]; change Nat.lor (covWQ mid) x.1.2 = Nat.lor x.1.2 (covWQ mid); simp [no, Nat.or_comm]) q l1' l2 rfl hfr ?_
      simpa [List.reverse_cons, List.append_assoc] using htry

theorem loopIFreshQ_true {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex z : Nat} {ws : List W} :
    ∀ (cur pre : List W) (preC : Nat), preC = covWQ pre →
      ∀ (p q : W) (l0 l1 l2 : List W), cur = l0 ++ p :: l1 ++ q :: l2 → (p.2.2.1 = true ∨ q.2.2.1 = true) →
      tryPairQ AA g isNot next ex z ws (revAppWQ (l0.reverse ++ pre) (revAppWQ l1.reverse l2)) p q
        (covWQ (revAppWQ (l0.reverse ++ pre) (revAppWQ l1.reverse l2))) = true →
      loopIFreshQ AA g isNot next ex z ws cur pre preC = true := by
  intro cur; induction cur with
  | nil => intro _ _ _ _ _ l0 _ _ heq; cases l0 <;> simp at heq
  | cons x rest ih =>
    intro pre preC hpre p q l0 l1 l2 heq hfr htry
    change (Bool.rec (motive := fun _ => Bool)
      (st (Nat.lor preC x.1.2) (fun preC' => loopIFreshQ AA g isNot next ex z ws rest (x :: pre) preC'))
      true
      (loopJFreshQ AA g isNot next ex z ws x pre preC rest [] 0) : Bool) = true
    cases l0 with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inl ?_)
      refine loopJFreshQ_true hpre (l1 ++ q :: l2) [] 0 rfl q l1 l2 rfl hfr ?_
      have hr : covWQ (revAppWQ pre (revAppWQ (l1.reverse ++ []) l2)) = Nat.lor (Nat.lor preC (covWQ (l1.reverse ++ []))) (covWQ l2) := by
        rw [revAppWQ_eq, revAppWQ_eq, covWQ_append, covWQ_append, covWQ_reverse, covWQ_reverse, hpre]; simp [no, Nat.or_assoc]
      rw [← hr]; simpa using htry
    | cons y l0' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_); rw [st_eq]
      refine ih (x :: pre) (Nat.lor preC x.1.2) (by rw [hpre]; change Nat.lor (covWQ pre) x.1.2 = Nat.lor x.1.2 (covWQ pre); simp [no, Nat.or_comm]) p q l0' l1 l2 rfl hfr ?_
      simpa [List.reverse_cons, List.append_assoc] using htry

theorem loopOneQ_true {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex z : Nat} {ws : List W} {a : W} :
    ∀ (cur mid : List W) (midC : Nat), midC = covWQ mid →
      ∀ (q : W) (l1 l2 : List W), cur = l1 ++ q :: l2 →
      tryPairQ AA g isNot next ex z ws (revAppWQ (l1.reverse ++ mid) l2) a q
        (covWQ (revAppWQ (l1.reverse ++ mid) l2)) = true →
      loopOneQ AA g isNot next ex z ws a cur mid midC = true := by
  intro cur; induction cur with
  | nil => intro _ _ _ _ l1 _ heq; cases l1 <;> simp at heq
  | cons x tail ih =>
    intro mid midC hmid q l1 l2 heq htry
    change (Bool.rec (motive := fun _ => Bool)
      (st (Nat.lor midC x.1.2) (fun midC' => loopOneQ AA g isNot next ex z ws a tail (x :: mid) midC'))
      true
      (st (Nat.lor midC (covWQ tail)) (fun base =>
        tryPairQ AA g isNot next ex z ws (revAppWQ mid tail) a x base)) : Bool) = true
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inl ?_); rw [st_eq]
      have hr : covWQ (revAppWQ mid tail) = Nat.lor midC (covWQ tail) := by rw [revAppWQ_eq, covWQ_append, covWQ_reverse, hmid]
      rw [← hr]; simpa using htry
    | cons y l1' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_); rw [st_eq]
      refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid]; change Nat.lor (covWQ mid) x.1.2 = Nat.lor x.1.2 (covWQ mid); simp [no, Nat.or_comm]) q l1' l2 rfl ?_
      simpa [List.reverse_cons, List.append_assoc] using htry

theorem split_twoW {xs : List W} {x y : W} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    (∃ l0 l1 l2, xs = l0 ++ x :: l1 ++ y :: l2) ∨ (∃ l0 l1 l2, xs = l0 ++ y :: l1 ++ x :: l2) := by
  obtain ⟨l0, r, rfl⟩ := List.append_of_mem hx
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hy | rfl | hy
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy; exact Or.inr ⟨a, b, r, by simp [List.append_assoc]⟩
  · exact absurd rfl hne.symm
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hy; exact Or.inl ⟨l0, a, b, by simp [List.append_assoc]⟩

theorem perm_split2W (l0 l1 l2 : List W) (x y : W) :
    (l0 ++ x :: l1 ++ y :: l2).Perm (x :: y :: (l0.reverse ++ l1.reverse ++ l2)) := by
  have h1 : (l0 ++ x :: l1 ++ y :: l2).Perm (x :: (l0 ++ l1 ++ y :: l2)) := by
    simpa [List.append_assoc] using List.perm_middle (l₁ := l0) (l₂ := l1 ++ y :: l2) (a := x)
  have h2 : (l0 ++ l1 ++ y :: l2).Perm (y :: (l0 ++ l1 ++ l2)) := by
    simpa [List.append_assoc] using List.perm_middle (l₁ := l0 ++ l1) (l₂ := l2) (a := y)
  have h3 : (l0 ++ l1 ++ l2).Perm (l0.reverse ++ l1.reverse ++ l2) :=
    ((List.reverse_perm l0).symm.append (List.reverse_perm l1).symm).append_right l2
  exact h1.trans ((h2.trans (h3.cons y)).cons x)

theorem loopIStaleQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
    {ex k k0 t z pkey : Nat} {ws : List W} {S S1 St U : Finset Nat}
    {x y : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hxy : x ≠ y) (hSU : S = insert x (insert y U)) (hS1U : S1 = insert (op d x y) U)
    (hxSt : x ∈ St) (hySt : y ∈ St) (hkey_gt : pkey < biKey d (idxOf x) (idxOf y))
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 →
      nextK (biKey d (idxOf x) (idxOf y)) ex' z' ws' = true) :
    loopIStaleQ AA g isNot nextK ex z pkey ws ws [] 0 = true := by
  have hxS : x ∈ S := by rw [hSU]; simp
  have hyS : y ∈ S := by rw [hSU]; simp
  obtain ⟨_, hp', rfl⟩ := (RepLH_mem hs.1).mp hxS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨_, hq', rfl⟩ := (RepLH_mem hs.1).mp hyS
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  have hpq : p ≠ q := fun e => hxy (by rw [e])
  have hpfr : p.2.2.1 = false := (hs.2.2.1 p hp).mpr hxSt
  have hqfr : q.2.2.1 = false := (hs.2.2.1 q hq).mpr hySt
  have hpidx : p.2.2.2 = idxOf (pack NN p.1.1) := hs.2.2.2.1 p hp hpfr
  have hqidx : q.2.2.2 = idxOf (pack NN q.1.1) := hs.2.2.2.1 q hq hqfr
  rcases split_twoW hp hq hpq with ⟨l0, l1, l2, hws⟩ | ⟨l0, l1, l2, hws⟩
  · refine loopIStaleQ_true ws [] 0 rfl p q l0 l1 l2 hws hpfr hqfr ?_
    have hperm : ws.Perm (p :: q :: revAppWQ (l0.reverse ++ []) (revAppWQ l1.reverse l2)) := by
      rw [hws, revAppWQ_eq, revAppWQ_eq, List.append_nil, List.reverse_reverse, List.reverse_reverse]
      have h1 : (l0 ++ p :: l1 ++ q :: l2).Perm (p :: q :: (l0 ++ l1 ++ l2)) :=
        (perm_split2W l0 l1 l2 p q).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons q |>.cons p)
      simpa [List.append_assoc] using h1
    rw [← hpidx, ← hqidx] at hkey_gt hnext
    exact tryPairStaleQ_complete hA hP hg hs hperm rfl hm hk he hxy hSU hS1U hl1 hsize hkey_gt hnext
  · refine loopIStaleQ_true ws [] 0 rfl q p l0 l1 l2 hws hqfr hpfr ?_
    have hperm : ws.Perm (q :: p :: revAppWQ (l0.reverse ++ []) (revAppWQ l1.reverse l2)) := by
      rw [hws, revAppWQ_eq, revAppWQ_eq, List.append_nil, List.reverse_reverse, List.reverse_reverse]
      have h1 : (l0 ++ q :: l1 ++ p :: l2).Perm (q :: p :: (l0 ++ l1 ++ l2)) :=
        (perm_split2W l0 l1 l2 q p).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons p |>.cons q)
      simpa [List.append_assoc] using h1
    have hSU' : S = insert (pack NN q.1.1) (insert (pack NN p.1.1) U) := by rw [hSU]; ext w; simp; tauto
    have hS1U' : S1 = insert (op d (pack NN q.1.1) (pack NN p.1.1)) U := by rw [hS1U, op_comm]
    rw [← hpidx, ← hqidx, biKey_symm d p.2.2.2 q.2.2.2] at hkey_gt hnext
    exact tryPairStaleQ_complete hA hP hg hs hperm rfl hm hk he (Ne.symm hxy) hSU' hS1U' hl1 hsize hkey_gt hnext

theorem loopIFreshQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex k k0 t z : Nat} {ws : List W} {S S1 St U : Finset Nat}
    {x y : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hxy : x ≠ y) (hSU : S = insert x (insert y U)) (hS1U : S1 = insert (op d x y) U)
    (hns : ¬(x ∈ St ∧ y ∈ St))
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 → next ex' z' ws' = true) :
    loopIFreshQ AA g isNot next ex z ws ws [] 0 = true := by
  have hxS : x ∈ S := by rw [hSU]; simp
  have hyS : y ∈ S := by rw [hSU]; simp
  obtain ⟨_, hp', rfl⟩ := (RepLH_mem hs.1).mp hxS
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨_, hq', rfl⟩ := (RepLH_mem hs.1).mp hyS
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  have hpq : p ≠ q := fun e => hxy (by rw [e])
  have hfr : p.2.2.1 = true ∨ q.2.2.1 = true := by
    by_contra hc; push Not at hc
    have h1 : p.2.2.1 = false := by cases h : p.2.2.1; rfl; exact absurd h hc.1
    have h2 : q.2.2.1 = false := by cases h : q.2.2.1; rfl; exact absurd h hc.2
    exact hns ⟨(hs.2.2.1 p hp).mp h1, (hs.2.2.1 q hq).mp h2⟩
  rcases split_twoW hp hq hpq with ⟨l0, l1, l2, hws⟩ | ⟨l0, l1, l2, hws⟩
  · refine loopIFreshQ_true ws [] 0 rfl p q l0 l1 l2 hws hfr ?_
    have hperm : ws.Perm (p :: q :: revAppWQ (l0.reverse ++ []) (revAppWQ l1.reverse l2)) := by
      rw [hws, revAppWQ_eq, revAppWQ_eq, List.append_nil, List.reverse_reverse, List.reverse_reverse]
      have h1 : (l0 ++ p :: l1 ++ q :: l2).Perm (p :: q :: (l0 ++ l1 ++ l2)) :=
        (perm_split2W l0 l1 l2 p q).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons q |>.cons p)
      simpa [List.append_assoc] using h1
    exact tryPairQ_complete hA hP hg hs hperm rfl hm hk he hxy hSU hS1U hl1 hsize hnext
  · refine loopIFreshQ_true ws [] 0 rfl q p l0 l1 l2 hws hfr.symm ?_
    have hperm : ws.Perm (q :: p :: revAppWQ (l0.reverse ++ []) (revAppWQ l1.reverse l2)) := by
      rw [hws, revAppWQ_eq, revAppWQ_eq, List.append_nil, List.reverse_reverse, List.reverse_reverse]
      have h1 : (l0 ++ q :: l1 ++ p :: l2).Perm (q :: p :: (l0 ++ l1 ++ l2)) :=
        (perm_split2W l0 l1 l2 q p).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons p |>.cons q)
      simpa [List.append_assoc] using h1
    have hSU' : S = insert (pack NN q.1.1) (insert (pack NN p.1.1) U) := by rw [hSU]; ext w; simp; tauto
    have hS1U' : S1 = insert (op d (pack NN q.1.1) (pack NN p.1.1)) U := by rw [hS1U, op_comm]
    exact tryPairQ_complete hA hP hg hs hperm rfl hm hk he (Ne.symm hxy) hSU' hS1U' hl1 hsize hnext

theorem loopOneQ_complete {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {isNot : Bool} {next : Nat → Nat → List W → Bool}
    {ex k k0 t z : Nat} {a : W} {rest : List W} {S S1 St U : Finset Nat}
    {y : Nat} {d : Bool}
    (hs : StOkQ NN AA segsX segsY P idxOf isNot (k + 1) t z (a :: rest) S St)
    (hm : Min (pack NN (AA, AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot = pos' t)
    (hab : pack NN a.1.1 ≠ y) (hSU : S = insert (pack NN a.1.1) (insert y U)) (hS1U : S1 = insert (op d (pack NN a.1.1) y) U)
    (hl1 : Live (pack NN (AA, AA)) AA k0 t S1) (hsize : S.card + t + ex = k + 2)
    (hnext : ∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St ∩ U) → S1.card + t + ex' = k + 1 → next ex' z' ws' = true) :
    loopOneQ AA g isNot next ex z (a :: rest) a rest [] 0 = true := by
  have hyS : y ∈ S := by rw [hSU]; simp
  obtain ⟨_, hq', rfl⟩ := (RepLH_mem hs.1).mp hyS
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  simp only [List.mem_cons] at hq
  have hqr : q ∈ rest := hq.resolve_left (fun e => hab (by rw [e]))
  obtain ⟨l1, l2, hrest⟩ := List.append_of_mem hqr
  refine loopOneQ_true rest [] 0 rfl q l1 l2 hrest ?_
  have hperm : (a :: rest).Perm (a :: q :: revAppWQ (l1.reverse ++ []) l2) := by
    rw [hrest, revAppWQ_eq, List.append_nil, List.reverse_reverse]
    exact (List.perm_middle (l₁ := l1) (l₂ := l2) (a := q)).cons a
  exact tryPairQ_complete hA hP hg hs hperm rfl hm hk he hab hSU hS1U hl1 hsize hnext

theorem StOkQ_reMsep {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    {k n z : Nat} {ws : List W} {S St : Finset Nat}
    (hs : StOkQ NN AA segsX segsY P idxOf true k n z ws S St) :
    StOkQ NN AA segsX segsY P idxOf false k n z (ws.map (fun p => ((p.1.1, msepLH AA p.1.1), p.2))) S St := by
  obtain ⟨hrep, hwok, hst, hidx, bud, hb15, hcl, hz⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, bud, hb15, hcl, ?_⟩
  · have h1 := RepLH_reMsep hrep
    simpa [List.map_map, Function.comp_def] using h1
  · intro w hw; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw; exact hwok q hq
  · intro w hw; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw; exact hst q hq
  · intro w hw; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw; exact hidx q hq
  · rw [hz]; exact pk_congr fun j _ => by
      congr 1; simp only [cnt, List.map_map, Function.comp_def, fl]

theorem tryNot1Q_true {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hSX : segsX.all (segOk AA) = true) (hSY : segsY.all (segOk AA) = true)
    (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY) (hA : AA < 2 ^ NN)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    {next2 : Nat → Nat → List W → Bool}
    {ex z k k0 : Nat} {ws : List W} {S St : Finset Nat} :
    ∀ cur pre, ws = pre.reverse ++ cur →
      ∀ (p : W) (l1 l2 : List W), cur = l1 ++ p :: l2 →
      StOkQ NN AA segsX segsY P idxOf true (k + 2) 1 z ws S St →
      ∀ (d : Bool) (c : Nat) (U1 U2 : Finset Nat),
        Min (pack NN (AA, AA)) AA (k0 + 2) 1 S → k0 ≤ k →
        S = insert (pack NN p.1.1) U1 →
        pack NN p.1.1 ^^^ pack NN (AA, AA) ≠ c →
        insert (pack NN p.1.1 ^^^ pack NN (AA, AA)) U1 = insert (pack NN p.1.1 ^^^ pack NN (AA, AA)) (insert c U2) →
        Live (pack NN (AA, AA)) AA k0 0 (insert (op d (pack NN p.1.1 ^^^ pack NN (AA, AA)) c) U2) →
        S.card + 1 + ex = k + 3 →
        (∀ ex' z' ws', StOkQ NN AA segsX segsY P idxOf false k 0 z' ws' (insert (op d (pack NN p.1.1 ^^^ pack NN (AA, AA)) c) U2) (St ∩ U1 ∩ U2) →
          (insert (op d (pack NN p.1.1 ^^^ pack NN (AA, AA)) c) U2).card + 0 + ex' = k + 1 → next2 ex' z' ws' = true) →
      tryNot1Q AA HX HY g next2 ex z ws cur pre = true := by
  intro cur; induction cur with
  | nil => intro _ _ _ l1 _ heq; cases l1 <;> simp at heq
  | cons x rest ih =>
    intro pre hws p l1 l2 heq hst d c U1 U2 hm hk hSU1 hne_c hS1U2 hl2 hsize hnext2
    change (Bool.rec (motive := fun _ => Bool)
      (tryNot1Q AA HX HY g next2 ex z ws rest (x :: pre))
      true
      (st (Nat.xor x.1.1.1 AA) (fun nlo => st (Nat.xor x.1.1.2 AA) (fun nhi =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.sub z x.2.1.2.2) (fun zu =>
            Bool.rec (motive := fun _ => Bool) false
              (let naBase : W := (((nlo, nhi), x.1.2), ((x.2.1.2.1, x.2.1.1, x.2.1.2.2), (true, 15)))
               let doState (ex1 z1 : Nat) (s1rest : List W) : Bool :=
                 st (msepLH AA (nlo, nhi)) (fun sna =>
                   let naM : W := (((nlo, nhi), sna), naBase.2)
                   reMsepKQ AA s1rest (fun rs acc =>
                     Bool.rec (motive := fun _ => Bool) false
                       (Bool.rec (motive := fun _ => Bool)
                         (loopOneQ AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                         false (prunedQ AA HX HY false ex1 (naM :: rs)))
                       (Nat.beq (Nat.lor sna acc) AA)))
               Bool.rec (motive := fun _ => Bool)
                 (Nat.rec (motive := fun _ => Bool) false (fun ex1 _ =>
                   st (Nat.sub zu x.2.1.2.2) (fun zk =>
                     Bool.rec (motive := fun _ => Bool) false (doState ex1 zk (x :: revAppWQ pre rest)) (Nat.beq (Nat.land zk g) g))) ex)
                 true (doState ex zu (revAppWQ pre rest)))
              (Nat.beq (Nat.land zu g) g)))
          false (memWQ nlo nhi ws)))) : Bool) = true
    cases l1 with
    | cons y l1' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      refine bif_or_trueQ (Or.inr ?_)
      exact ih (x :: pre) (by rw [hws]; simp [List.reverse_cons, List.append_assoc]) p l1' l2 rfl hst d c U1 U2 hm hk hSU1 hne_c hS1U2 hl2 hsize hnext2
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨hpx, hl2r⟩ := heq; subst hpx; subst hl2r
      refine bif_or_trueQ (Or.inl ?_)
      rw [st_eq, st_eq]
      have hperm : ws.Perm (x :: revAppWQ pre rest) := by rw [hws, revAppWQ_eq]; exact List.perm_middle
      set naLH : Nat × Nat := (x.1.1.1 ^^^ AA, x.1.1.2 ^^^ AA)
      set naBase : W := ((naLH, x.1.2), ((x.2.1.2.1, x.2.1.1, x.2.1.2.2), (true, 15)))
      have hxG := (hst.1.2.2 x.1 (List.mem_map_of_mem (hperm.symm.subset (by simp)))).1
      have hna_pack : pack NN naLH = pack NN x.1.1 ^^^ pack NN (AA, AA) := pack_xor NN x.1.1 (AA, AA) (lt_of_and_eq hA hxG.1.1) hA
      have hcard_ws : S.card = (revAppWQ pre rest).length + 1 := by
        have := RepLH_card (RepLH_perm (hperm.symm.map Prod.fst) hst.1); simp at this; exact this
      set S1 := insert (pack NN x.1.1 ^^^ pack NN (AA, AA)) U1
      set S2 := insert (op d (pack NN x.1.1 ^^^ pack NN (AA, AA)) c) U2
      have hb : Bi d (pack NN x.1.1 ^^^ pack NN (AA, AA)) c S1 S2 := ⟨hne_c, U2, hS1U2, rfl⟩
      have hl1 := Bi_live hb hl2
      have hu : Un (pack NN (AA, AA)) (pack NN x.1.1) S S1 := ⟨U1, hSU1, rfl⟩
      have hm1 := Un_min hu hl1 hm.2
      have hsz1 := (Min_size hm1).1
      obtain ⟨hmem_p, hzu_ok, hcases⟩ := un_z_step hA hP hg hst hperm hm (by omega) hSU1 rfl hl1
      change memWQ (x.1.1.1 ^^^ AA) (x.1.1.2 ^^^ AA) ws = false at hmem_p
      rw [nx, nx, bR, hmem_p, Bool.cond_false, st_eq, bR, nsub, hzu_ok, Bool.cond_true]
      have hdo : ∀ (ex1 z1 : Nat) (s1rest : List W),
          StOkQ NN AA segsX segsY P idxOf true (k + 1) 0 z1 (naBase :: s1rest) S1 (St ∩ U1) → S1.card + 0 + ex1 = k + 2 →
          st (msepLH AA naLH) (fun sna =>
            let naM : W := ((naLH, sna), naBase.2)
            reMsepKQ AA s1rest (fun rs acc =>
              Bool.rec (motive := fun _ => Bool) false
                (Bool.rec (motive := fun _ => Bool)
                  (loopOneQ AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                  false (prunedQ AA HX HY false ex1 (naM :: rs)))
                (Nat.beq (Nat.lor sna acc) AA))) = true := by
        intro ex1 z1 s1rest hst1 hs1
        rw [st_eq, reMsepKQ_eq]
        have hst1M := StOkQ_reMsep hst1; simp only [List.map_cons] at hst1M
        have hcov1 := covW_eq_AA hA hst1M.1 hl1 rfl
        have hpr1 : prunedQ AA HX HY false ex1 (((naLH, msepLH AA naLH), naBase.2) :: s1rest.map (fun p => ((p.1.1, msepLH AA p.1.1), p.2))) = false := by
          rw [prunedQ_eq]; exact pruned_sound hSX hSY hX hY hA (t := 0) hst1M.1 hm1 (by omega) hs1
        rw [bR, show Nat.lor (msepLH AA naLH) (covWQ (s1rest.map (fun p => ((p.1.1, msepLH AA p.1.1), p.2)))) = AA by
          rw [covWQ_eq]; exact hcov1, Nat.beq_refl, Bool.cond_true, bR, hpr1, Bool.cond_false]
        exact loopOneQ_complete hA hP hg hst1M hm1 hk rfl
          (by rw [← hna_pack] at hne_c; exact hne_c) (by rw [← hna_pack] at hS1U2; exact hS1U2) (by rw [hna_pack])
          hl2 hs1 hnext2
      rcases hcases with ⟨_, hst1⟩ | ⟨_, hzk_ok, hst1⟩
      · have hcard1 : S1.card = (revAppWQ pre rest).length + 1 := by have := RepLH_card hst1.1; simp at this; exact this
        exact bif_or_trueQ (Or.inl (hdo ex _ (revAppWQ pre rest) hst1 (by omega)))
      · have hcard1 : S1.card = (revAppWQ pre rest).length + 2 := by have := RepLH_card hst1.1; simp at this; exact this
        obtain ⟨ex1, rfl⟩ : ∃ e1, ex = e1 + 1 := ⟨ex - 1, by omega⟩
        refine bif_or_trueQ (Or.inr ?_)
        dsimp only; rw [st_eq, bR, nsub, hzk_ok, Bool.cond_true]
        exact hdo ex1 _ (x :: revAppWQ pre rest) hst1 (by omega)

theorem goExactQ_complete {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hSX : segsX.all (segOk AA) = true) (hSY : segsY.all (segOk AA) = true)
    (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY) (hA : AA < 2 ^ NN) (hA0 : AA ≠ 0)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16)) :
    ∀ (fuel k k' kn ex z : Nat) (phase : Bool) (pkey : Nat) (ws : List W) (S St : Finset Nat),
      k ≤ fuel → k' ≤ k → kn ≤ 1 → St ⊆ S →
      StOkQ NN AA segsX segsY P idxOf (pos' kn) k kn z ws S St →
      Min (pack NN (AA, AA)) AA k' kn S →
      LiveQ (fun d a b => biKey d (idxOf a) (idxOf b)) (pack NN (AA, AA)) AA k' kn S St phase pkey →
      S.card + kn + ex = k + 1 →
      goExactQ AA HX HY g fuel k kn ex z phase pkey ws = true := by
  intro fuel; induction fuel with
  | zero =>
    intro k k' kn ex z phase pkey ws S St hkf hk _ _ hst hm _ _
    have hk0 : k = 0 := by omega
    have hk'0 : k' = 0 := by omega
    subst hk0; subst hk'0
    rcases hm.1 with ⟨rfl, hS⟩
    have hcard := RepLH_card hst.1; rw [hS] at hcard; simp at hcard
    cases ws with
    | nil => simp at hcard
    | cons p t =>
      cases t with
      | cons _ _ => simp at hcard
      | nil =>
        have hpT : pack NN p.1.1 = AA := by
          have : pack NN p.1.1 ∈ ({AA} : Finset Nat) := by rw [← hS]; exact (RepLH_mem hst.1).mpr ⟨p.1, by simp, rfl⟩
          simpa using this
        have hpG := (hst.1.2.2 p.1 (by simp)).1
        have hp_eq : p.1.1 = (AA, 0) := pack_inj NN (lt_of_and_eq hA hpG.1.1) hA (by rw [hpT, pack_AA0])
        change (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA) : Bool) = true
        rw [hp_eq]; simp
  | succ fuel ih =>
    intro k k' kn ex z phase pkey ws S St hkf hk hkn1 hStS hst hm hlq hsize
    have hcard := RepLH_card hst.1
    cases ws with
    | nil =>
      have h0 : S.card = 0 := by simpa using hcard
      have hne : S.Nonempty := by
        rcases k' with _ | k''
        · rw [hm.1.2]; exact Finset.singleton_nonempty _
        · rcases hm.1 with ⟨_, _, a, U, rfl, _⟩ | ⟨_, a, b, U, _, rfl, _⟩ <;> exact Finset.insert_nonempty _ _
      exact absurd h0 (Finset.card_ne_zero.mpr hne)
    | cons p t =>
      cases t with
      | nil =>
        have hS1 : S = {pack NN p.1.1} := by rw [← hst.1.2.1]; simp
        have hpG := (hst.1.2.2 p.1 (by simp)).1
        have hp_sub : pack NN p.1.1 &&& pack NN (AA, AA) = pack NN p.1.1 := by
          rw [← pack_and NN p.1.1 (AA, AA) (lt_of_and_eq hA hpG.1.1) hA, hpG.1.1, hpG.1.2]
        have h1 := Min_card_one hp_sub hA0 (pack_AA_ne NN AA hA hA0) (by rw [← hS1]; exact hm)
        change (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 AA) (Nat.beq p.1.1.1 0))
            true
            (Bool.rec (motive := fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA)))
          (posN kn) : Bool) = true
        rcases h1 with ⟨_, rfl, hpT⟩ | ⟨_, rfl, hpNT⟩
        · have hp_eq : p.1.1 = (AA, 0) := pack_inj NN (lt_of_and_eq hA hpG.1.1) hA (by rw [hpT, pack_AA0])
          rw [hp_eq]; simp [posN]
        · have hlt_n := lt_of_and_eq hA hpG.1.1
          have hxor := pack_xor NN p.1.1 (AA, AA) hlt_n hA
          rw [hpNT] at hxor
          have h2 : (p.1.1.1 ^^^ AA, p.1.1.2 ^^^ AA) = (AA, 0) :=
            pack_inj NN (Nat.xor_lt_two_pow hlt_n hA) hA (by rw [hxor, pack_AA0])
          have h1eq : p.1.1.1 = 0 := by have := congrArg Prod.fst h2; simp at this; have := congrArg (· ^^^ AA) this; simpa using this
          have h2eq : p.1.1.2 = AA := by have := congrArg Prod.snd h2; simp at this; have := congrArg (· ^^^ AA) this; simpa using this
          rw [show p.1.1 = (0, AA) from Prod.ext h1eq h2eq]; simp [posN]
          cases (Bool.rec (motive := fun _ => Bool) false (Nat.beq AA 0) (Nat.beq 0 AA)) <;> rfl
      | cons q t' =>
        have hSc2 : 2 ≤ S.card := by rw [hcard]; simp
        have hk'_pos : 1 ≤ k' := by
          rcases k' with _ | k''
          · rw [hm.1.2] at hSc2; simp at hSc2
          · omega
        obtain ⟨k1, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hpr : prunedQ AA HX HY (posN kn) ex (p :: q :: t') = false := by
          rw [prunedQ_eq, posN_eq]; exact pruned_sound hSX hSY hX hY hA hst.1 hm hk hsize
        set ws0 := p :: q :: t'
        change (Bool.rec (motive := fun _ => Bool)
          (let isNot := posN kn
           let tryStale : Bool :=
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool) false
                 (loopIStaleQ AA g isNot (fun pk' ex' z' ws' => goExactQ AA HX HY g fuel k1 kn ex' z' false pk' ws') ex z pkey ws0 ws0 [] 0)
                 (Nat.ble kn k1))
               false phase
           let tryFresh : Bool :=
             Bool.rec (motive := fun _ => Bool) false
               (loopIFreshQ AA g isNot (fun ex' z' ws' => goExactQ AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
               (Nat.ble kn k1)
           let tryNot : Bool :=
             Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
               Nat.rec (motive := fun _ => Bool) false (fun k2 _ =>
                 tryNot1Q AA HX HY g
                   (fun ex' z' ws' => goExactQ AA HX HY g fuel k2 0 ex' z' true 0 ws')
                   ex z ws0 ws0 []) k1) kn
           Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) tryNot true tryFresh)
             true tryStale)
          false (prunedQ AA HX HY (posN kn) ex ws0) : Bool) = true
        rw [bR, hpr, Bool.cond_false]
        obtain ⟨k'1, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
        have h_true_case : LiveQ (fun d a b => biKey d (idxOf a) (idxOf b)) (pack NN (AA, AA)) AA (k'1 + 1) kn S St true 0 →
            (Bool.rec (motive := fun _ => Bool)
              (Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
                Nat.rec (motive := fun _ => Bool) false (fun k2 _ =>
                  tryNot1Q AA HX HY g
                    (fun ex' z' ws' => goExactQ AA HX HY g fuel k2 0 ex' z' true 0 ws')
                    ex z ws0 ws0 []) k1) kn)
              true
              (Bool.rec (motive := fun _ => Bool) false
                (loopIFreshQ AA g (posN kn) (fun ex' z' ws' => goExactQ AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
                (Nat.ble kn k1)) : Bool) = true := by
          intro hlqT
          rcases first_move_Q1 (k'1 + 1) kn S St hkn1 hm hStS hSc2 hlqT with
            ⟨k0, d, a, b, U, hk0, hab, hSU, hns, hq1⟩ |
            ⟨k0, a, U1, d, c, U2, hk0, rfl, hSU1, hne_c, hS1U2, hq2⟩
          · refine bif_or_trueQ (Or.inl ?_)
            have hk0_eq : k0 = k'1 := by omega
            subst hk0_eq
            have hl1 := LiveQ_live hq1
            have hm1 := Bi_min ⟨hab, U, hSU, rfl⟩ hl1 hm.2
            have htle := Live_t_le hl1
            rw [bR, Nat.ble_eq_true_of_le (by omega), Bool.cond_true, posN_eq]
            exact loopIFreshQ_complete hA hP hg hst hm (by omega) rfl hab hSU rfl hns hl1 hsize
              (fun ex' z' ws' hst1 hs1 => ih k1 k0 kn ex' z' true 0 ws' _ (St ∩ U) (by omega) (by omega) hkn1
                (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst1 hm1 hq1 hs1)
          · refine bif_or_trueQ (Or.inr ?_)
            obtain ⟨k2, rfl⟩ : ∃ j, k1 = j + 1 := ⟨k1 - 1, by omega⟩
            have haS : a ∈ S := by rw [hSU1]; simp
            obtain ⟨_, hp', rfl⟩ := (RepLH_mem hst.1).mp haS
            obtain ⟨pa, hpa, hpeq⟩ := List.mem_map.mp hp'
            rw [← hpeq] at hSU1 hne_c hS1U2 hq2
            obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hpa
            have hl2 := LiveQ_live hq2
            have hb : Bi d (pack NN pa.1.1 ^^^ pack NN (AA, AA)) c (insert (pack NN pa.1.1 ^^^ pack NN (AA, AA)) U1) (insert (op d (pack NN pa.1.1 ^^^ pack NN (AA, AA)) c) U2) := ⟨hne_c, U2, hS1U2, rfl⟩
            have hk'1_eq : k'1 = k0 + 1 := by omega
            subst hk'1_eq
            have hm1 := Un_min ⟨U1, hSU1, rfl⟩ (Bi_live hb hl2) hm.2
            have hm2 := Bi_min hb hl2 hm1.2
            exact tryNot1Q_true hSX hSY hX hY hA hP hg ws0 [] (by simp) pa l1 l2 hsplit hst
              d c U1 U2 hm (by omega) hSU1 hne_c hS1U2 hl2 hsize
              (fun ex' z' ws' hst2 hs2 => ih k2 k0 0 ex' z' true 0 ws' _ (St ∩ U1 ∩ U2) (by omega) (by omega) (by omega)
                (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst2 hm2 hq2 hs2)
        rcases hlq with ⟨t', rfl, a, U, hSU, hq1⟩ | ⟨d, a, b, U, hab, hSU, ⟨haSt, hbSt, hph, hlt, hq1⟩ | ⟨hns, hq1⟩⟩
        · exact bif_or_trueQ (Or.inr (h_true_case (Or.inl ⟨t', rfl, a, U, hSU, hq1⟩)))
        · refine bif_or_trueQ (Or.inl ?_)
          subst hph
          have hl1 := LiveQ_live hq1
          have hm1 := Bi_min ⟨hab, U, hSU, rfl⟩ hl1 hm.2
          have htle := Live_t_le hl1
          rw [bR, Nat.ble_eq_true_of_le (by omega), Bool.cond_true, posN_eq]
          exact loopIStaleQ_complete hA hP hg hst hm (by omega) rfl hab hSU rfl haSt hbSt hlt hl1 hsize
            (fun ex' z' ws' hst1 hs1 => ih k1 k'1 kn ex' z' false (biKey d (idxOf a) (idxOf b)) ws' _ (St ∩ U) (by omega) (by omega) hkn1
              (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst1 hm1 hq1 hs1)
        · exact bif_or_trueQ (Or.inr (h_true_case (Or.inr ⟨d, a, b, U, hab, hSU, Or.inr ⟨hns, hq1⟩⟩)))

theorem searchSubAuxQ_true {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
    (hSX : segsX.all (segOk AA) = true) (hSY : segsY.all (segOk AA) = true)
    (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY) (hA : AA < 2 ^ NN) (hA0 : AA ≠ 0)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    (q kn : Nat) (hkn1 : kn ≤ 1) (bud : Nat → Nat) (hb15 : ∀ j < P.length, bud j ≤ 15) :
    ∀ (avail : List W) (ex acc z : Nat) (ws sub : List W) (S : Finset Nat) (k' : Nat),
      sub.Sublist avail →
      acc = covWQ ws →
      z = pk P.length (fun j => 16 + bud j - cnt ws j) →
      (∀ j < P.length, cnt ws j ≤ bud j) →
      ex ≥ sub.length →
      RepLH NN AA segsX segsY (pos' kn) ((sub ++ ws).map Prod.fst) S →
      (∀ w ∈ sub ++ ws, WOk NN P w) →
      (∀ w ∈ sub ++ ws, w.2.2.1 = false ∧ w.2.2.2 = idxOf (pack NN w.1.1) ∧ w.2.2.2 < 16) →
      (∀ a ∈ sub ++ ws, ∀ b ∈ sub ++ ws, a.2.2.2 = b.2.2.2 → pack NN a.1.1 = pack NN b.1.1) →
      Cl P AA q kn bud S →
      Min (pack NN (AA, AA)) AA k' kn S → k' ≤ q →
      S.card + kn + (ex - sub.length) = q + 1 →
      searchSubAuxQ AA HX HY g q kn avail ex acc z ws = true := by
  intro avail; induction avail with
  | nil =>
    intro ex acc z ws sub S k' hsub hacc hz _ hex hrep hwok hfr hidx_inj hcl hm hk hsize
    have hnil : sub = [] := List.eq_nil_of_sublist_nil hsub
    subst hnil
    simp only [List.nil_append, List.length_nil, Nat.sub_zero] at hrep hwok hfr hidx_inj hsize
    change (Bool.rec (motive := fun _ => Bool) false (goExactQ AA HX HY g q q kn ex z false 0 ws) (Nat.beq acc AA) : Bool) = true
    have hcov := covW_eq_AA hA hrep hm.1 rfl
    rw [bR, hacc, covWQ_eq, hcov, Nat.beq_refl, Bool.cond_true]
    have hst : StOkQ NN AA segsX segsY P idxOf (pos' kn) q kn z ws S S :=
      ⟨hrep, hwok, fun w hw => ⟨fun _ => (RepLH_mem hrep).mpr ⟨w.1, List.mem_map_of_mem hw, rfl⟩, fun _ => (hfr w hw).1⟩,
       fun w hw _ => (hfr w hw).2.1, bud, hb15, hcl, hz⟩
    have hkey_inj : ∀ d1 d2 a1 b1 a2 b2, a1 ∈ S → b1 ∈ S → a2 ∈ S → b2 ∈ S → a1 ≠ b1 → a2 ≠ b2 →
        biKey d1 (idxOf a1) (idxOf b1) = biKey d2 (idxOf a2) (idxOf b2) → op d1 a1 b1 = op d2 a2 b2 := by
      intro d1 d2 a1 b1 a2 b2 ha1 hb1 ha2 hb2 _ _ heq
      obtain ⟨_, hp1', rfl⟩ := (RepLH_mem hrep).mp ha1; obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hp1'
      obtain ⟨_, hq1', rfl⟩ := (RepLH_mem hrep).mp hb1; obtain ⟨q1, hq1, rfl⟩ := List.mem_map.mp hq1'
      obtain ⟨_, hp2', rfl⟩ := (RepLH_mem hrep).mp ha2; obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hp2'
      obtain ⟨_, hq2', rfl⟩ := (RepLH_mem hrep).mp hb2; obtain ⟨q2, hq2, rfl⟩ := List.mem_map.mp hq2'
      rw [← (hfr p1 hp1).2.1, ← (hfr q1 hq1).2.1, ← (hfr p2 hp2).2.1, ← (hfr q2 hq2).2.1] at heq
      obtain ⟨rfl, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := biKey_inj (hfr p1 hp1).2.2 (hfr q1 hq1).2.2 (hfr p2 hp2).2.2 (hfr q2 hq2).2.2 heq
      · rw [hidx_inj p1 hp1 p2 hp2 e1, hidx_inj q1 hq1 q2 hq2 e2]
      · rw [hidx_inj p1 hp1 q2 hq2 e1, hidx_inj q1 hq1 p2 hp2 e2, op_comm]
    have hlq := AllGt_to_LiveQ (keyOf := fun d a b => biKey d (idxOf a) (idxOf b)) k' kn 0 S S hkey_inj hm subset_rfl
      (AllGt_of_Live (fun d a b => biKey_pos d (idxOf a) (idxOf b)) hm.1)
    exact goExactQ_complete hSX hSY hX hY hA hA0 hP hg q q k' kn ex z false 0 ws S S le_rfl hk hkn1 subset_rfl hst hm hlq hsize
  | cons w tail ih =>
    intro ex acc z ws sub S k' hsub hacc hz hle_ws hex hrep hwok hfr hidx_inj hcl hm hk hsize
    change (Bool.rec (motive := fun _ => Bool)
      (Nat.rec (motive := fun _ => Bool) false (fun ex' _ =>
        st (Nat.sub z w.2.1.2.2) (fun z' =>
          Bool.rec (motive := fun _ => Bool) false
            (searchSubAuxQ AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
            (Nat.beq (Nat.land z' g) g))) ex)
      true (searchSubAuxQ AA HX HY g q kn tail ex acc z ws) : Bool) = true
    cases hsub with
    | cons _ hsub' =>
      exact bif_or_trueQ (Or.inl (ih ex acc z ws sub S k' hsub' hacc hz hle_ws hex hrep hwok hfr hidx_inj hcl hm hk hsize))
    | cons_cons _ hsub' =>
      rename_i l1
      refine bif_or_trueQ (Or.inr ?_)
      simp only [List.length_cons] at hex hsize
      obtain ⟨ex', rfl⟩ : ∃ e', ex = e' + 1 := ⟨ex - 1, by omega⟩
      dsimp only; rw [st_eq]
      have hperm : (w :: l1 ++ ws).Perm (l1 ++ w :: ws) := List.perm_middle.symm
      have hrep' := RepLH_perm (hperm.symm.map Prod.fst) hrep
      have hwok' : ∀ x ∈ l1 ++ w :: ws, WOk NN P x := fun x hx => hwok x (hperm.symm.subset hx)
      have hfr' : ∀ x ∈ l1 ++ w :: ws, x.2.2.1 = false ∧ x.2.2.2 = idxOf (pack NN x.1.1) ∧ x.2.2.2 < 16 :=
        fun x hx => hfr x (hperm.symm.subset hx)
      have hidx' : ∀ a ∈ l1 ++ w :: ws, ∀ b ∈ l1 ++ w :: ws, a.2.2.2 = b.2.2.2 → pack NN a.1.1 = pack NN b.1.1 :=
        fun a ha b hb => hidx_inj a (hperm.symm.subset ha) b (hperm.symm.subset hb)
      have hnd_all : ((l1 ++ w :: ws).map (fun x => pack NN x.1.1)).Nodup := by simpa [List.map_map, Function.comp_def] using hrep'.1
      have hmem_all : ∀ x, x ∈ S ↔ ∃ u ∈ l1 ++ w :: ws, pack NN u.1.1 = x := by
        intro x; rw [RepLH_mem hrep']; simp only [List.mem_map]; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
      have hle_all := cnt_le hP hnd_all hmem_all hwok' hcl hm hk le_rfl
      have hle_wws : ∀ j < P.length, cnt (w :: ws) j ≤ bud j := by
        intro j hj
        have h1 : cnt (l1 ++ w :: ws) j = cnt l1 j + cnt (w :: ws) j := by simp [cnt, List.map_append, List.sum_append]
        have := hle_all j hj; omega
      have hww : WOk NN P w := hwok w (by simp)
      have hz' : z - w.2.1.2.2 = pk P.length (fun j => 16 + bud j - cnt (w :: ws) j) := by
        rw [hz, fl_pk hww, pk_sub]
        · refine pk_congr fun j hj => ?_; rw [cnt_cons]; have := hle_wws j hj; rw [cnt_cons] at this; omega
        · intro j hj; have := hle_wws j hj; rw [cnt_cons] at this; omega
      have hz'_ok : Nat.beq (Nat.land (Nat.sub z w.2.1.2.2) g) g = true := by
        change Nat.beq (Nat.land (z - w.2.1.2.2) g) g = true
        rw [hz', nl, hg, pk_guard (fun j hj => by have := hb15 j hj; have := hle_wws j hj; omega)]; simp
      rw [bR, hz'_ok, Bool.cond_true]
      have hacc' : Nat.lor acc w.1.2 = covWQ (w :: ws) := by
        rw [hacc]; change Nat.lor (covWQ ws) w.1.2 = Nat.lor w.1.2 (covWQ ws); simp [no, Nat.or_comm]
      exact ih ex' (Nat.lor acc w.1.2) (Nat.sub z w.2.1.2.2) (w :: ws) l1 S k' hsub' hacc' hz' hle_wws (by omega) hrep' hwok' hfr' hidx' hcl hm hk (by omega)

theorem searchSubAuxQ_split1 {AA HX HY g q kn ex acc z : Nat} {w : W} {tail ws : List W}
    (h0 : searchSubAuxQ AA HX HY g q kn tail ex acc z ws = false)
    (h1 : Nat.rec (motive := fun _ => Bool) false (fun ex' _ =>
      st (Nat.sub z w.2.1.2.2) (fun z' =>
        Bool.rec (motive := fun _ => Bool) false
          (searchSubAuxQ AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
          (Nat.beq (Nat.land z' g) g))) ex = false) :
    searchSubAuxQ AA HX HY g q kn (w :: tail) ex acc z ws = false := by
  change (Bool.rec (motive := fun _ => Bool) _ true (searchSubAuxQ AA HX HY g q kn tail ex acc z ws) : Bool) = false
  rw [bR, h0, Bool.cond_false, h1]

def okListQ (isNot : Bool) (AA : Nat) (ws : List W) : Bool :=
  ws.all (fun p =>
    Nat.beq (Nat.land p.1.1.1 AA) p.1.1.1 && Nat.beq (Nat.land p.1.1.2 AA) p.1.1.2 &&
    Nat.beq p.1.2 (spLH isNot AA p.1.1) && !p.2.2.1 && decide (p.2.2.2 < 16))

def goodListQ (AA : Nat) (segsX segsY : List (Nat × Nat)) (ws : List W) : Bool :=
  ws.all (fun p => goodWord AA segsX segsY p.1.1)

def toAvM (AA : Nat) (ws : List W) : List W :=
  ws.map (fun w => ((w.1.1, msepLH AA w.1.1), w.2))

theorem okListQ_toAvM {AA : Nat} {ws : List W} (h : okListQ true AA ws = true) :
    okListQ false AA (toAvM AA ws) = true := by
  simp only [okListQ, toAvM, List.all_map, List.all_eq_true, Bool.and_eq_true, Function.comp_def] at h ⊢
  intro p hp; obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, h4⟩, h5⟩ := h p hp
  exact ⟨⟨⟨⟨h1, h2⟩, Nat.beq_refl _⟩, h4⟩, h5⟩

theorem goodListQ_toAvM {AA : Nat} {sX sY : List (Nat × Nat)} {ws : List W} :
    goodListQ AA sX sY (toAvM AA ws) = goodListQ AA sX sY ws := by
  simp [goodListQ, toAvM, List.all_map, Function.comp_def]

theorem okPList_toAvM {NN AA : Nat} {P : List Nat} {ws : List W} :
    okPList NN P (toAvM AA ws) = okPList NN P ws := by
  simp [okPList, toAvM, List.all_map, Function.comp_def]

theorem map_pack_toAvM {NN AA : Nat} {ws : List W} :
    (toAvM AA ws).map (fun w => pack NN w.1.1) = ws.map (fun w => pack NN w.1.1) := by
  simp [toAvM, List.map_map, Function.comp_def]

theorem map_idx_toAvM {AA : Nat} {ws : List W} :
    (toAvM AA ws).map (fun w => w.2.2.2) = ws.map (fun w => w.2.2.2) := by
  simp [toAvM, List.map_map, Function.comp_def]

theorem searchSubQ_complete (NN AA HX HY g B : Nat) (segsX segsY : List (Nat × Nat)) (P : List Nat)
    (hSX : segsX.all (segOk AA) = true) (hSY : segsY.all (segOk AA) = true)
    (hX : HX = bitsOf segsX) (hY : HY = bitsOf segsY) (hA : AA < 2 ^ NN) (hA0 : AA ≠ 0)
    (hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0)
    (hg : g = pk P.length (fun _ => 16))
    (q kn : Nat) (hkn1 : kn ≤ 1) (bud : Nat → Nat) (hb15 : ∀ j < P.length, bud j ≤ 15)
    (hB : B = pk P.length (fun j => 16 + bud j))
    (avail : List W)
    (hav_ok : okListQ (pos' kn) AA avail = true)
    (hav_good : goodListQ AA segsX segsY avail = true)
    (hav_p : okPList NN P avail = true)
    (hav_nd : (avail.map (fun w => pack NN w.1.1)).Nodup)
    (hav_idx_nd : (avail.map (fun w => w.2.2.2)).Nodup)
    {k' : Nat} {S : Finset Nat}
    (hcl : Cl P AA q kn bud S)
    (hm : Min (pack NN (AA, AA)) AA k' kn S) (hk : k' ≤ q)
    (hSsub : S ⊆ (avail.map (fun w => pack NN w.1.1)).toFinset) :
    searchSubQ AA HX HY g B q kn avail = true := by
  have hsz := Min_size hm
  have hkn_le : kn ≤ q := by omega
  have hkn_sub : kn - q = 0 := by omega
  unfold searchSubQ; rw [hkn_sub]
  classical
  let idxOf : Nat → Nat := fun x =>
    match avail.find? (fun w => decide (pack NN w.1.1 = x)) with
    | some w => w.2.2.2
    | none => 0
  have hidx_eq : ∀ w ∈ avail, w.2.2.2 = idxOf (pack NN w.1.1) := by
    intro w hw
    simp only [idxOf]
    cases hf : avail.find? (fun u => decide (pack NN u.1.1 = pack NN w.1.1)) with
    | none =>
      have := List.find?_eq_none.mp hf w hw; simp at this
    | some u =>
      have hu_mem := List.mem_of_find?_eq_some hf
      have hu_eq : pack NN u.1.1 = pack NN w.1.1 :=
        of_decide_eq_true (@List.find?_some W (fun u : W => decide (pack NN u.1.1 = pack NN w.1.1)) _ _ hf)
      have huw : u = w := List.inj_on_of_nodup_map hav_nd hu_mem hw hu_eq
      rw [huw]
  have hidx_inj : ∀ a ∈ avail, ∀ b ∈ avail, a.2.2.2 = b.2.2.2 → pack NN a.1.1 = pack NN b.1.1 := by
    intro a ha b hb heq
    rw [List.inj_on_of_nodup_map hav_idx_nd ha hb heq]
  let sub := avail.filter (fun w => decide (pack NN w.1.1 ∈ S))
  have hsub : sub.Sublist avail := List.filter_sublist
  have hrep : RepLH NN AA segsX segsY (pos' kn) ((sub ++ []).map Prod.fst) S := by
    rw [List.append_nil]
    refine ⟨?_, ?_, ?_⟩
    · have hnd_sub := hav_nd.sublist (hsub.map _)
      simpa [List.map_map, Function.comp_def] using hnd_sub
    · ext x; simp only [List.map_map, Function.comp_def, List.mem_toFinset, List.mem_map, sub, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
      · intro hx
        have := List.mem_map.mp (List.mem_toFinset.mp (hSsub hx))
        obtain ⟨w, hw, rfl⟩ := this
        exact ⟨w, ⟨hw, hx⟩, rfl⟩
    · intro p hp
      simp only [List.mem_map, sub, List.mem_filter] at hp
      obtain ⟨w, ⟨hw, _⟩, rfl⟩ := hp
      simp only [okListQ, List.all_eq_true, Bool.and_eq_true] at hav_ok
      simp only [goodListQ, List.all_eq_true] at hav_good
      exact ⟨goodWord_spec (hav_good w hw), Nat.eq_of_beq_eq_true (hav_ok w hw).1.1.2⟩
  have hcard : S.card = sub.length := by have := RepLH_card hrep; simpa using this
  have hok_all := okPList_spec hav_p
  refine searchSubAuxQ_true hSX hSY hX hY hA hA0 hP hg q kn hkn1 bud hb15 avail (q + 1 - kn) 0 B [] sub S k' hsub rfl
    (by rw [hB]; exact pk_congr fun j _ => by simp [cnt_nil]) (fun _ _ => by simp [cnt_nil]) (by omega)
    hrep (fun w hw => hok_all w (hsub.subset (by simpa using hw)))
    (fun w hw => by
      have hwa : w ∈ avail := hsub.subset (by simpa using hw)
      simp only [okListQ, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hav_ok
      exact ⟨(hav_ok w hwa).1.2, hidx_eq w hwa, (hav_ok w hwa).2⟩)
    (fun a ha b hb => hidx_inj a (hsub.subset (by simpa using ha)) b (hsub.subset (by simpa using hb)))
    hcl hm hk (by omega)

def onesOf (dom T : Nat) : List Nat :=
  (List.range 36).filter (fun p => dom.testBit p && T.testBit p)

def zerosOf (dom T : Nat) : List Nat :=
  (List.range 36).filter (fun p => dom.testBit p && !T.testBit p)

def mkSegsXAux (zeros : List Nat) : List Nat → Nat → List (Nat × Nat) × List (Nat × Nat × Nat) × Nat
  | [], pos => ([], [], pos)
  | p :: ps, pos =>
      let s1 := pos
      let bps1 := (zeros.zipIdx (pos + 1)).map (fun t => (t.2, p, t.1))
      let pos' := pos + 1 + zeros.length
      let res := mkSegsXAux zeros ps pos'
      ((s1, pos') :: res.1, bps1 ++ res.2.1, res.2.2)

def mkSegsYAux (ones : List Nat) : List Nat → Nat → List (Nat × Nat) × List (Nat × Nat × Nat) × Nat
  | [], pos => ([], [], pos)
  | z :: zs, pos =>
      let s1 := pos
      let bps1 := (ones.zipIdx (pos + 1)).map (fun t => (t.2, t.1, z))
      let pos' := pos + 1 + ones.length
      let res := mkSegsYAux ones zs pos'
      ((s1, pos') :: res.1, bps1 ++ res.2.1, res.2.2)

def mkLayout (dom T : Nat) : Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat × Nat) :=
  let ones := onesOf dom T
  let zeros := zerosOf dom T
  let r1 := mkSegsXAux zeros ones 0
  let r2 := mkSegsYAux ones zeros r1.2.2
  (r2.2.2 + 1, r1.1, r2.1, r1.2.1 ++ r2.2.1)

def idxIn (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => bif Nat.beq x y then 0 else 1 + idxIn x ys

def mkSubInfo (dom T NN : Nat) (bps : List (Nat × Nat × Nat)) (dom_i : Nat) : Nat × List (Nat × Nat) :=
  let ones := onesOf dom T
  let zeros := zerosOf dom T
  let mZ := zeros.length
  let ones_i := ones.filter (fun p => dom_i.testBit p)
  let zeros_i := zeros.filter (fun z => dom_i.testBit z)
  let ip0 := idxIn (ones_i.headD 0) ones
  let iz0 := idxIn (zeros_i.headD 0) zeros
  let AAr := bps.foldl (fun acc t => bif dom_i.testBit t.2.1 && dom_i.testBit t.2.2 then acc ||| (1 <<< t.1) else acc) 0
  let dmap := (List.range 36).filterMap (fun p =>
    bif dom_i.testBit p then
      (bif T.testBit p then some (p, idxIn p ones * (mZ + 1) + 1 + iz0)
       else some (p, NN + ip0 * (mZ + 1) + 1 + idxIn p zeros))
    else none)
  (AAr, dmap)

def decAvailOkW (dom_i : Nat) (avail_i : List Nat) (NN AAr : Nat) (dmap : List (Nat × Nat)) (avS : List W) : Bool :=
  avS.all (fun w =>
    let v := decP dmap (Nat.land (pack NN w.1.1) (pack NN (AAr, AAr)))
    Nat.beq v 0 || Nat.beq v dom_i || avail_i.any (Nat.beq v))

def nodupNat (l : List Nat) : Bool :=
  match l with
  | [] => true
  | x :: xs => !(xs.any (Nat.beq x)) && nodupNat xs

theorem nodupNat_spec : ∀ {l : List Nat}, nodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, nodupNat_spec h.2⟩
    have := h.1 x hm; simp at this

def subCheck (dom T q NN AA : Nat) (bps : List (Nat × Nat × Nat)) (avS : List W)
    (s : Nat × Nat × Nat × List Nat) : Bool :=
  let dom_i := s.1
  let T_i := s.2.1
  let L_i := s.2.2.1
  let avail_i := s.2.2.2
  let info := mkSubInfo dom T NN bps dom_i
  let AAr := info.1
  let dmap := info.2
  decide (L_i ≤ q) && decide (q - L_i ≤ 15) &&
  Nat.beq (Nat.land T_i dom_i) T_i &&
  Nat.beq (Nat.land AAr AA) AAr && !Nat.beq AAr 0 &&
  decValid dom_i T_i NN AAr dmap &&
  isStrictInc (dmap.map Prod.fst) &&
  decAvailOkW dom_i avail_i NN AAr dmap avS

def nodeCheck (dom T q NN AA HX HY g B : Nat) (avail : List Nat)
    (subs : List (Nat × Nat × Nat × List Nat)) (avS : List W) : Bool :=
  let lay := mkLayout dom T
  let segsX := lay.2.1
  let segsY := lay.2.2.1
  let bps := lay.2.2.2
  let P := subs.map (fun s => let AAr := (mkSubInfo dom T NN bps s.1).1; pack NN (AAr, AAr))
  let bud := subs.map (fun s => q - s.2.2.1)
  Nat.beq lay.1 NN &&
  segsX.all (segOk AA) &&
  segsY.all (segOk AA) &&
  Nat.beq HX (bitsOf segsX) &&
  Nat.beq HY (bitsOf segsY) &&
  decide (AA < 2 ^ NN) && !Nat.beq AA 0 &&
  bpsValid dom T NN AA bps &&
  isStrictInc (bps.map Prod.fst) &&
  okListQ true AA avS &&
  goodListQ AA segsX segsY avS &&
  okPList NN P avS &&
  nodupNat (avS.map (fun w => pack NN w.1.1)) &&
  nodupNat (avS.map (fun w => w.2.2.2)) &&
  decide ((avS.map (fun w => pack NN w.1.1)) = avail.map (encP NN bps)) &&
  Nat.beq g (pL (List.replicate P.length 16)) &&
  Nat.beq B (pL (bud.map (16 + ·))) &&
  subs.all (subCheck dom T q NN AA bps avS)

theorem Sol_map_decP_avW {dom_i T_i NN AA AAr : Nat} {avail_i : List Nat} {avS : List W}
    {dmap : List (Nat × Nat)}
    (hA : AA < 2 ^ NN) (hAr : AAr &&& AA = AAr)
    (hv : decValid dom_i T_i NN AAr dmap = true) (hnd : (dmap.map Prod.fst).Nodup) (hTd : T_i &&& dom_i = T_i)
    (hok : decAvailOkW dom_i avail_i NN AAr dmap avS = true)
    {S : Finset Nat} (hS : S ⊆ (avS.map (fun w => pack NN w.1.1)).toFinset)
    {q n : Nat} (hsol : Sol (pack NN (AAr, AAr)) (AA &&& pack NN (AAr, AAr)) q n (C (pack NN (AAr, AAr)) (Im (pack NN (AAr, AAr)) S))) :
    Sol dom_i T_i q n (C dom_i (avail_i.toFinset : Set Nat)) := by
  have hAr_lt : AAr < 2 ^ NN := lt_of_and_eq hA hAr
  have hAA_Pr : AA &&& pack NN (AAr, AAr) = AAr := by
    rw [← pack_AA0 NN AA, ← pack_and NN (AA, 0) (AAr, AAr) hA hAr_lt]
    rw [Nat.and_comm AA AAr, hAr]; simp [pack]
  rw [hAA_Pr] at hsol
  refine Sol_mono (Sol_map_decP_aux hv hnd hTd hsol) le_rfl le_rfl ?_
  rintro y ⟨x, hx, rfl⟩
  rcases hx with ⟨z, hz, rfl⟩ | (rfl | rfl)
  · have hz' := hS hz
    rw [List.mem_toFinset, List.mem_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    simp only [decAvailOkW, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hok
    rcases hok w hw with (h0 | hd) | ⟨u, hu, huq⟩
    · rw [show decP dmap (pack NN w.1.1 &&& pack NN (AAr, AAr)) = 0 from Nat.eq_of_beq_eq_true h0]; exact Or.inr (Or.inl rfl)
    · rw [show decP dmap (pack NN w.1.1 &&& pack NN (AAr, AAr)) = dom_i from Nat.eq_of_beq_eq_true hd]; exact Or.inr (Or.inr rfl)
    · rw [show decP dmap (pack NN w.1.1 &&& pack NN (AAr, AAr)) = u from Nat.eq_of_beq_eq_true huq]; exact Or.inl (List.mem_toFinset.mpr hu)
  · rw [decP_zero]; exact Or.inr (Or.inl rfl)
  · rw [decP_dom hv]; exact Or.inr (Or.inr rfl)

theorem node_refute (dom T q NN AA HX HY g B : Nat) (avail : List Nat)
    (subs : List (Nat × Nat × Nat × List Nat)) (avS : List W)
    (hchk : nodeCheck dom T q NN AA HX HY g B avail subs avS = true)
    (hsubs : ∀ s ∈ subs, Sol s.1 s.2.1 (s.2.2.1 - 1) 1 (C s.1 (s.2.2.2.toFinset : Set Nat)) → False)
    (hkn0 : searchSubQ AA HX HY g B q 0 (toAvM AA avS) = false)
    (hkn1 : searchSubQ AA HX HY g B q 1 avS = false)
    (h : Sol dom T q 1 (C dom (avail.toFinset : Set Nat))) : False := by
  set lay := mkLayout dom T
  set segsX := lay.2.1
  set segsY := lay.2.2.1
  set bps := lay.2.2.2
  set P := subs.map (fun s => let AAr := (mkSubInfo dom T NN bps s.1).1; pack NN (AAr, AAr))
  set bud := subs.map (fun s => q - s.2.2.1)
  have hchk' :
      Nat.beq lay.1 NN = true ∧
      segsX.all (segOk AA) = true ∧
      segsY.all (segOk AA) = true ∧
      Nat.beq HX (bitsOf segsX) = true ∧
      Nat.beq HY (bitsOf segsY) = true ∧
      decide (AA < 2 ^ NN) = true ∧
      !Nat.beq AA 0 = true ∧
      bpsValid dom T NN AA bps = true ∧
      isStrictInc (bps.map Prod.fst) = true ∧
      okListQ true AA avS = true ∧
      goodListQ AA segsX segsY avS = true ∧
      okPList NN P avS = true ∧
      nodupNat (avS.map (fun w => pack NN w.1.1)) = true ∧
      nodupNat (avS.map (fun w => w.2.2.2)) = true ∧
      decide ((avS.map (fun w => pack NN w.1.1)) = avail.map (encP NN bps)) = true ∧
      Nat.beq g (pL (List.replicate P.length 16)) = true ∧
      Nat.beq B (pL (bud.map (16 + ·))) = true ∧
      subs.all (subCheck dom T q NN AA bps avS) = true := by
    unfold nodeCheck at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩, c18⟩ := hchk
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩
  obtain ⟨_, hSX, hSY, hHXb, hHYb, hAAb, hAA0b, hbps, hbpsInc, havSok, havSgood, havSp, havSndB, havSidxB, havSeqB, hgb, hBb, hsubAll⟩ := hchk'
  have hHX : HX = bitsOf segsX := Nat.eq_of_beq_eq_true hHXb
  have hHY : HY = bitsOf segsY := Nat.eq_of_beq_eq_true hHYb
  have hAA : AA < 2 ^ NN := of_decide_eq_true hAAb
  have hAA0 : AA ≠ 0 := fun h0 => by rw [h0] at hAA0b; simp at hAA0b
  have hbpsnd : (bps.map Prod.fst).Nodup := isStrictInc_nodup hbpsInc
  have havSnd : (avS.map (fun w => pack NN w.1.1)).Nodup := nodupNat_spec havSndB
  have havSidx : (avS.map (fun w => w.2.2.2)).Nodup := nodupNat_spec havSidxB
  have havSeq : (avS.map (fun w => pack NN w.1.1)) = avail.map (encP NN bps) := of_decide_eq_true havSeqB
  have hsubAll' := List.all_eq_true.mp hsubAll
  have hsubInfo : ∀ j (hj : j < subs.length),
      let s := subs[j]
      let info := mkSubInfo dom T NN bps s.1
      let AAr := info.1
      let dmap := info.2
      s.2.2.1 ≤ q ∧ q - s.2.2.1 ≤ 15 ∧
      s.2.1 &&& s.1 = s.2.1 ∧ AAr &&& AA = AAr ∧ AAr ≠ 0 ∧
      decValid s.1 s.2.1 NN AAr dmap = true ∧ (dmap.map Prod.fst).Nodup ∧
      decAvailOkW s.1 s.2.2.2 NN AAr dmap avS = true := by
    intro j hj
    have hsj := hsubAll' subs[j] (List.getElem_mem hj)
    unfold subCheck at hsj
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsj
    obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hsj
    exact ⟨a1, a2, Nat.eq_of_beq_eq_true a3, Nat.eq_of_beq_eq_true a4,
      fun h0 => by rw [h0, Nat.beq_refl] at a5; exact Bool.noConfusion a5,
      a6, isStrictInc_nodup a7, a8⟩
  have hP_len : P.length = subs.length := List.length_map _
  have hP_get : ∀ j (hj : j < P.length), P.getD j 0 = pack NN ((mkSubInfo dom T NN bps subs[j].1).1, (mkSubInfo dom T NN bps subs[j].1).1) := by
    intro j hj
    have hj' : j < subs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp [P]
  have hbud_get : ∀ j (hj : j < P.length), bud.getD j 0 = q - subs[j].2.2.1 := by
    intro j hj
    have hj' : j < subs.length := by omega
    have hbl : j < bud.length := by simp [bud]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl]
    simp [bud]
  have hP : ∀ j < P.length, P.getD j 0 &&& pack NN (AA, AA) = P.getD j 0 ∧ AA &&& P.getD j 0 ≠ 0 ∧ AA &&& P.getD j 0 ≠ P.getD j 0 := by
    intro j hj
    have hj' : j < subs.length := by omega
    rw [hP_get j hj]
    obtain ⟨_, _, _, hAr_sub, hAr0, _, _, _⟩ := hsubInfo j hj'
    set AAr := (mkSubInfo dom T NN bps subs[j].1).1
    have hAr_lt : AAr < 2 ^ NN := lt_of_and_eq hAA hAr_sub
    have hPsub : pack NN (AAr, AAr) &&& pack NN (AA, AA) = pack NN (AAr, AAr) := by
      rw [← pack_and NN _ _ hAr_lt hAA, hAr_sub]
    have hAA_P : AA &&& pack NN (AAr, AAr) = AAr := by
      rw [← pack_AA0 NN AA, ← pack_and NN (AA, 0) (AAr, AAr) hAA hAr_lt, Nat.and_comm AA AAr, hAr_sub]
      simp [pack]
    exact ⟨hPsub, by rw [hAA_P]; exact hAr0, by rw [hAA_P]; exact pack_AA_ne NN AAr hAr_lt hAr0⟩
  have hg : g = pk P.length (fun _ => 16) := by
    rw [Nat.eq_of_beq_eq_true hgb, pL_replicate]
  have hB : B = pk P.length (fun j => 16 + bud.getD j 0) := by
    rw [Nat.eq_of_beq_eq_true hBb, pL_pk, List.length_map, show bud.length = P.length by simp [bud, P]]
    refine pk_congr fun j hj => ?_
    have hbl : j < bud.length := by simp [bud]; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hbl]; rfl
  have hb15 : ∀ j < P.length, bud.getD j 0 ≤ 15 := by
    intro j hj
    have hj' : j < subs.length := by omega
    rw [hbud_get j hj]
    exact (hsubInfo j hj').2.1
  have hsolE : Sol (pack NN (AA, AA)) AA q 1
      (C (pack NN (AA, AA)) ((avail.map (encP NN bps)).toFinset : Set Nat)) :=
    Sol_map_encP dom T NN AA bps hAA hbps hbpsnd avail h
  obtain ⟨k', hk', t', ht1, S', hS'sub, hmin'⟩ := Sol_min_live hsolE
  have hS'm : ∀ x ∈ S', x &&& pack NN (AA, AA) = x := by
    intro x hx
    rcases hS'sub hx with h1 | h2
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
      exact encP_sub dom T NN AA bps hAA (bpsValid_bits hbps) w
    · rcases h2 with h20 | h2m
      · rw [h20]; simp
      · rw [h2m]; exact Nat.and_self _
  have hprop := Min_proper (pack_AA_and NN AA hAA) hAA0 (pack_AA_ne NN AA hAA hAA0) hS'm hmin'
  have hS'av : S' ⊆ (avS.map (fun w => pack NN w.1.1)).toFinset := by
    rw [havSeq]
    intro x hx
    rcases hS'sub hx with h1 | h2
    · exact h1
    · rcases h2 with h20 | h2m
      · rw [h20] at hx; exact False.elim (hprop.1 hx)
      · rw [h2m] at hx; exact False.elim (hprop.2 hx)
  have hcl : Cl P AA q t' (fun j => bud.getD j 0) S' := by
    intro j hj q' hq' hsol_sub
    have hj' : j < subs.length := by omega
    rw [hP_get j hj] at hsol_sub
    dsimp only at hq'; rw [hbud_get j hj] at hq'
    obtain ⟨hLq, _, hTd, hAr_sub, _, hdv, hdnd, hdav⟩ := hsubInfo j hj'
    have hsol_orig := Sol_map_decP_avW hAA hAr_sub hdv hdnd hTd hdav hS'av hsol_sub
    exact hsubs subs[j] (List.getElem_mem hj') (Sol_mono hsol_orig (by omega) ht1 subset_rfl)
  have hgo := searchSubQ_complete NN AA HX HY g B segsX segsY P hSX hSY hHX hHY hAA hAA0 hP hg q
  interval_cases t'
  · exact Bool.noConfusion (hkn0.symm.trans (hgo 0 (by omega) (fun j => bud.getD j 0) hb15 hB
      (toAvM AA avS) (okListQ_toAvM havSok) (by rw [goodListQ_toAvM]; exact havSgood)
      (by rw [okPList_toAvM]; exact havSp) (by rw [map_pack_toAvM]; exact havSnd)
      (by rw [map_idx_toAvM]; exact havSidx) hcl hmin' hk' (by rw [map_pack_toAvM]; exact hS'av)))
  · exact Bool.noConfusion (hkn1.symm.trans (hgo 1 (by omega) (fun j => bud.getD j 0) hb15 hB
      avS havSok havSgood havSp havSnd havSidx hcl hmin' hk' hS'av))

def gIsNot : Gate → Bool
  | ⟨.not, _⟩ => true
  | _ => false

theorem notCount_eq (C : Circuit) : PEqualNP.NotBracket.notCount C = (C.gates.filter gIsNot).length := by
  unfold PEqualNP.NotBracket.notCount
  congr 1; apply List.filter_congr; intro g _
  cases g with | mk op ins => cases op <;> rfl

section circuit
variable (m : Nat)

def gv (w : List Nat) (g : Gate) : Nat := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0

def ex (gs : List Gate) (w : List Nat) : List Nat := gs.foldl (fun w g => w ++ [gv m w g]) w

theorem getD_mem {S : Set Nat} {w : List Nat} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : Nat) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0

theorem ex_sol {T : Nat} (gs : List Gate) : ∀ (w : List Nat) (S : Set Nat), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol m T gs.length (gs.filter gIsNot).length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact Sol_done (getD_mem hw h0 i) 0 0
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : ∀ n', (gs.filter gIsNot).length ≤ n' → gv m w g ∈ S → Sol m T (g :: gs).length n' S := fun n' hn' h =>
      Sol_mono (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT) (by simp) hn' subset_rfl
    have go : Sol m T gs.length (gs.filter gIsNot).length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, _⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · have hfn : ((⟨GateOp.and, l⟩ :: gs).filter gIsNot).length = (gs.filter gIsNot).length := by simp [gIsNot]
      rw [hfn]
      match l with
      | [] => exact stay _ le_rfl hm
      | [i] => exact stay _ le_rfl (rd i)
      | i :: j :: _ => exact Or.inr (Or.inr ⟨false, _, rd i, _, rd j, go⟩)
    · have hfn : ((⟨GateOp.or, l⟩ :: gs).filter gIsNot).length = (gs.filter gIsNot).length := by simp [gIsNot]
      rw [hfn]
      match l with
      | [] => exact stay _ le_rfl h0
      | [i] => exact stay _ le_rfl (rd i)
      | i :: j :: _ => exact Or.inr (Or.inr ⟨true, _, rd i, _, rd j, go⟩)
    · have hfn : ((⟨GateOp.not, l⟩ :: gs).filter gIsNot).length = (gs.filter gIsNot).length + 1 := by simp [List.filter_cons, gIsNot]
      rw [hfn]
      match l with
      | [] => exact stay _ (by omega) hm
      | i :: _ => exact Or.inr (Or.inl ⟨(gs.filter gIsNot).length, rfl, _, rd i, go⟩)

theorem gv_sub {w : List Nat} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp

theorem ex_sub {gs : List Gate} : ∀ {w : List Nat}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g

theorem getD_map (w : List Nat) (b i : Nat) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem gv_bit {b : Nat} (hb : m.testBit b = true) (w : List Nat) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]

theorem ex_bit {b : Nat} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List Nat),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this

end circuit

theorem rawWires_sub : ∀ x ∈ rawWires, x &&& ALL36 = x := by decide
theorem rawWires_idx : ∀ x ∈ rawWires, ∃ i < 12, x = rawWires.getD i 0 := by decide

theorem rawWires_input (i j : Fin 6) :
    rawWires.map (fun x => x.testBit (6 * i.val + j.val)) =
      List.ofFn (fun r : Fin 6 => decide (r = i)) ++ List.ofFn (fun c : Fin 6 => decide (c = j)) := by
  revert i j; decide

theorem bridge (D : Circuit) (hD : FanInTwo D) (hN : PEqualNP.NotBracket.notCount D ≤ 1)
    (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) D) :
    Sol ALL36 TARGET D.size 1 (C ALL36 (rawWires.toFinset : Set Nat)) := by
  obtain ⟨gates, out⟩ := D
  have hout : (ex ALL36 gates rawWires).getD out 0 = TARGET := by
    have hsub := ex_sub ALL36 (gs := gates) rawWires_sub
    have hsub' := getD_mem (S := {x | x &&& ALL36 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 36
    · have hA : ALL36.testBit k = true := by revert k hk; decide
      rw [← getD_map, ex_bit ALL36 hA gates rawWires hD]
      have hi : k / 6 < 6 := by omega
      have hj : k % 6 < 6 := by omega
      have hdiv : 6 * (k / 6) + k % 6 = k := by omega
      have hrw := rawWires_input ⟨k / 6, hi⟩ ⟨k % 6, hj⟩
      simp only [hdiv] at hrw
      rw [hrw]
      have hval := hrep ⟨k / 6, hi⟩ ⟨k % 6, hj⟩
      simp only [hdiv] at hval
      exact hval
    · have hA : ALL36.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : ALL36 < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hT : TARGET.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : TARGET < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have e1 := congrArg (fun x => x.testBit k) hsub'
      simp only [Nat.testBit_and, hA, Bool.and_false] at e1
      rw [← e1, hT]
  have hnc : (gates.filter gIsNot).length ≤ 1 := by rw [← notCount_eq ⟨gates, out⟩]; exact hN
  exact Sol_mono (ex_sol ALL36 gates rawWires (C ALL36 (rawWires.toFinset : Set Nat))
    (fun x hx => Or.inl (List.mem_toFinset.mpr hx))
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩) le_rfl hnc subset_rfl

def peelCheck (d : Nat) (F : List Nat) (dom T_sub : Nat) (avail : List Nat) : Bool :=
  decide (d < 12) &&
  Nat.beq (Nat.land dom ALL36) dom &&
  Nat.beq (Nat.land TARGET dom) T_sub &&
  !Nat.beq T_sub 0 && !Nat.beq T_sub dom &&
  Nat.beq (Nat.land (rawWires.getD d 0) dom) 0 &&
  (List.range 12).all (fun j =>
    F.any (Nat.beq j) ||
    (let v := Nat.land (rawWires.getD j 0) dom
     Nat.beq v 0 || Nat.beq v dom || avail.any (Nat.beq v)))

theorem peel_wire {k t q : Nat} {S0 : Finset Nat}
    (hmin : Min ALL36 TARGET k t S0) (hk : k ≤ q) (ht : t ≤ 1) (hS0 : S0 ⊆ rawWires.toFinset)
    (F : List Nat) (hF : ∀ i ∈ F, rawWires.getD i 0 ∉ S0)
    (d dom T_sub : Nat) (avail : List Nat)
    (hchk : peelCheck d F dom T_sub avail = true)
    (href : Sol dom T_sub (q - 1) 1 (C dom (avail.toFinset : Set Nat)) → False) :
    rawWires.getD d 0 ∉ S0 := by
  intro hd
  unfold peelCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨_, hdmB⟩, hTdB⟩, hT0B⟩, hT1B⟩, hd0B⟩, hall⟩ := hchk
  have hdm : dom &&& ALL36 = dom := Nat.eq_of_beq_eq_true hdmB
  have hTd : TARGET &&& dom = T_sub := Nat.eq_of_beq_eq_true hTdB
  have hT0 : T_sub ≠ 0 := fun h0 => by rw [h0, Nat.beq_refl] at hT0B; exact Bool.noConfusion hT0B
  have hT1 : T_sub ≠ dom := fun h1 => by rw [h1, Nat.beq_refl] at hT1B; exact Bool.noConfusion hT1B
  have hd0 : rawWires.getD d 0 &&& dom = 0 := Nat.eq_of_beq_eq_true hd0B
  obtain ⟨q', hq', hsol⟩ := Min_const_gen hdm (by rw [hTd]; exact hT0) (by rw [hTd]; exact hT1) hmin
  rw [hTd] at hsol
  have hpos : 0 < (S0.filter (Cst dom)).card := Finset.card_pos.mpr ⟨rawWires.getD d 0, Finset.mem_filter.mpr ⟨hd, Or.inl hd0⟩⟩
  have him : C dom (Im dom S0) ⊆ C dom (avail.toFinset : Set Nat) := by
    rintro y (⟨x, hx, rfl⟩ | hy)
    · obtain ⟨j, hj, rfl⟩ := rawWires_idx x (List.mem_toFinset.mp (hS0 hx))
      dsimp only
      rcases hall j hj with ⟨f, hf, hfj⟩ | ((h0 | h1) | ⟨u, hu, huv⟩)
      · rw [← Nat.eq_of_beq_eq_true hfj] at hf
        exact False.elim (hF j hf hx)
      · rw [show rawWires.getD j 0 &&& dom = 0 from Nat.eq_of_beq_eq_true h0]; exact Or.inr (Or.inl rfl)
      · rw [show rawWires.getD j 0 &&& dom = dom from Nat.eq_of_beq_eq_true h1]; exact Or.inr (Or.inr rfl)
      · rw [show rawWires.getD j 0 &&& dom = u from Nat.eq_of_beq_eq_true huv]; exact Or.inl (List.mem_toFinset.mpr hu)
    · exact Or.inr hy
  exact href (Sol_mono hsol (by omega) ht him)

theorem Live_agree {m T p q : Nat} (hp : m.testBit p = true) (hq : m.testBit q = true) :
    ∀ {k t : Nat} {S : Finset Nat}, Live m T k t S → (∀ w ∈ S, w.testBit p = w.testBit q) → T.testBit p = T.testBit q := by
  intro k; induction k with
  | zero =>
    intro t S ⟨_, hS⟩ hag; subst hS; exact hag T (by simp)
  | succ k ih =>
    intro t S hl hag
    rcases hl with ⟨t', rfl, a, U, rfl, hl⟩ | ⟨d, a, b, U, _, rfl, hl⟩
    · refine ih hl fun w hw => ?_
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [hp, hq, hag a (by simp)]
      · exact hag w (by simp [hw])
    · refine ih hl fun w hw => ?_
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [op_bit, hag a (by simp), hag b (by simp)]
      · exact hag w (by simp [hw])

def unsepCheck (F : List Nat) (p q : Nat) : Bool :=
  ALL36.testBit p && ALL36.testBit q && TARGET.testBit p && !TARGET.testBit q &&
  (List.range 12).all (fun j =>
    F.any (Nat.beq j) || ((rawWires.getD j 0).testBit p == (rawWires.getD j 0).testBit q))

theorem unsep_false {k t : Nat} {S0 : Finset Nat}
    (hl : Live ALL36 TARGET k t S0) (hS0 : S0 ⊆ rawWires.toFinset)
    (F : List Nat) (hF : ∀ i ∈ F, rawWires.getD i 0 ∉ S0)
    (p q : Nat) (hchk : unsepCheck F p q = true) : False := by
  unfold unsepCheck at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hp, hq⟩, hTp⟩, hTq⟩, hall⟩ := hchk
  have hag := Live_agree hp hq hl fun w hw => by
    obtain ⟨j, hj, rfl⟩ := rawWires_idx w (List.mem_toFinset.mp (hS0 hw))
    rcases hall j hj with ⟨f, hf, hfj⟩ | heq
    · rw [← Nat.eq_of_beq_eq_true hfj] at hf
      exact False.elim (hF j hf hw)
    · exact heq
  rw [hTp, hTq] at hag; exact Bool.noConfusion hag

def n0_dom : Nat := 63265546240
def n0_T : Nat := 9129656320
def n0_av : List Nat := [237568, 15204352, 973078528, 62277025792, 2181570560, 8726282240, 17452564480, 34905128960]
def n0_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n0_HX : Nat := 0x401004010040100400
def n0_HY : Nat := 0x404040404040404040000000000000000000
def n0_g : Nat := 0
def n0_B : Nat := 0
def n0_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0xc0c0c0c0c0c0c0c0c000003feff80000000, 0x3fbf8000c0300c0300c0300c), 0xc0c0c0c0c0c33b38c00c033f2fc80c0300c), ((0, 0, 0), (false, 1))), (((0x101010101010101010000ff8000000000000, 0x3fbfbf8000000701c0701c0701c070), 0x1010102fafaf901010070e38701c0701c070), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4040404040404040400000000ff80000000, 0x3f80003f80003f892248922489224892), 0x4043b84043b84043b89224892db09224892), ((0, 0, 0), (false, 4))), (((0x28a8a8a8a8a8a8a8a8bfe003fe00000003fe, 0x3f80000000020080200802008020), 0x28a8a8a89728a8a8a8bde083de08020083de), ((0, 0, 0), (false, 5))), (((0x101010101010101010000000000000ff800, 0x3f803f8000003f80144511445114451144), 0x13e813e8101013e811445114451144ae944), ((0, 0, 0), (false, 6))), (((0x121212121212121212000ff800003fe00000, 0x3f80000000003f8000208822088220882208), 0x2d92121212122d92122087da08821f682208), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n0_chk : nodeCheck n0_dom n0_T 6 143 n0_AA n0_HX n0_HY n0_g n0_B n0_av [] n0_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n0_k0 : searchSubQ n0_AA n0_HX n0_HY n0_g n0_B 6 0 (toAvM n0_AA n0_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n0_k1 : searchSubQ n0_AA n0_HX n0_HY n0_g n0_B 6 1 n0_avS = false := by
  decide +kernel

theorem q0 : Sol n0_dom n0_T 6 1 (C n0_dom (n0_av.toFinset : Set Nat)) → False :=
  node_refute n0_dom n0_T 6 143 n0_AA n0_HX n0_HY n0_g n0_B n0_av [] n0_avS n0_chk (by simp) n0_k0 n0_k1

def n1_dom : Nat := 63265312384
def n1_T : Nat := 9129429632
def n1_av : List Nat := [3712, 15204352, 973078528, 62277025792, 2181562496, 8726249984, 17452499968, 34904999936]
def n1_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n1_HX : Nat := 0x401004010040100400
def n1_HY : Nat := 0x404040404040404040000000000000000000
def n1_g : Nat := 0
def n1_B : Nat := 0
def n1_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0xc0c0c0c0c0c0c0c0c000003feff80000000, 0x3fbf8000c0300c0300c0300c), 0xc0c0c0c0c0c33b38c00c033f2fc80c0300c), ((0, 0, 0), (false, 1))), (((0x101010101010101010000ff8000000000000, 0x3fbfbf8000000701c0701c0701c070), 0x1010102fafaf901010070e38701c0701c070), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4848484848484848480000000ff800003fe, 0x3f80003f800000090240902409024090), 0x484bb0484bb04848489024090db8902436e), ((0, 0, 0), (false, 4))), (((0x2929292929292929293fe003fe00000ff800, 0x3f80000000020080200802008020), 0x2929292916a92929293de083de08020f7820), ((0, 0, 0), (false, 5))), (((0, 0x3f803f8000003fbf946519465194651946), 0x3f803f8000003fbf946519465194651946), ((0, 0, 0), (false, 6))), (((0x121212121212121212000ff800003fe00000, 0x3f80000000003f8000208822088220882208), 0x2d92121212122d92122087da08821f682208), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n1_chk : nodeCheck n1_dom n1_T 7 143 n1_AA n1_HX n1_HY n1_g n1_B n1_av [] n1_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n1_k0 : searchSubQ n1_AA n1_HX n1_HY n1_g n1_B 7 0 (toAvM n1_AA n1_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n1_k1 : searchSubQ n1_AA n1_HX n1_HY n1_g n1_B 7 1 n1_avS = false := by
  decide +kernel

theorem q1 : Sol n1_dom n1_T 7 1 (C n1_dom (n1_av.toFinset : Set Nat)) → False :=
  node_refute n1_dom n1_T 7 143 n1_AA n1_HX n1_HY n1_g n1_B n1_av [] n1_avS n1_chk (by simp) n1_k0 n1_k1

def n2_dom : Nat := 63250345600
def n2_T : Nat := 9127037568
def n2_av : List Nat := [3712, 237568, 973078528, 62277025792, 2181046400, 8724185600, 17448371200, 34896742400]
def n2_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n2_HX : Nat := 0x1008040201008040200
def n2_HY : Nat := 0x1008040201008040200000000000000000000
def n2_g : Nat := 0
def n2_B : Nat := 0
def n2_avS : List W := [(((0x70381c0e070381c0e000000000007fbfdfe, 0x1fe010080402010080402), 0x70381c0e070381df0010080402017f3f9fc), ((0, 0, 0), (false, 0))), (((0x381c0e070381c0e07000003fdfeff0000000, 0x3fc00020100804020100804), 0x381c0e070381c31c7002013f5fafd0100804), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x100804020100804020000000000000001fe, 0x3fc00007fbfc0026130984c26130984c), 0x100bf802017f3f80226130984c2613099b2), ((0, 0, 0), (false, 4))), (((0x8a45229148a4522914ff0000000ff003fc00, 0xff0000000080402010080402010), 0x8a4522914754522914f70402010f7043dc10), ((0, 0, 0), (false, 5))), (((0x1008040201008040200000001fe000000000, 0x7f801fe0000001fe5128944a25128944a2), 0x1077841de1008041de51289455c5128944a2), ((0, 0, 0), (false, 6))), (((0x6432190c86432190c8007fbfc00007f80000, 0xff0000000000000000804020100804020100), 0x9b32190c86432190c8803f9fd00803fa0100), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n2_chk : nodeCheck n2_dom n2_T 7 145 n2_AA n2_HX n2_HY n2_g n2_B n2_av [] n2_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n2_k0 : searchSubQ n2_AA n2_HX n2_HY n2_g n2_B 7 0 (toAvM n2_AA n2_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n2_k1 : searchSubQ n2_AA n2_HX n2_HY n2_g n2_B 7 1 n2_avS = false := by
  decide +kernel

theorem q2 : Sol n2_dom n2_T 7 1 (C n2_dom (n2_av.toFinset : Set Nat)) → False :=
  node_refute n2_dom n2_T 7 145 n2_AA n2_HX n2_HY n2_g n2_B n2_av [] n2_avS n2_chk (by simp) n2_k0 n2_k1

def n3_dom : Nat := 62174760960
def n3_T : Nat := 9129398272
def n3_av : List Nat := [233472, 14942208, 956301312, 61203283968, 1090785280, 8726282240, 17452564480, 34905128960]
def n3_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n3_HX : Nat := 0x1008040201008040200
def n3_HY : Nat := 0x1008040201008040200000000000000000000
def n3_g : Nat := 0
def n3_B : Nat := 0
def n3_avS : List W := [(((0xf0783c1e0f0783c1e000000000ff7fbfdfe, 0), 0xf0783c1e0f0783c1e000000000ff7fbfdfe), ((0, 0, 0), (false, 0))), (((0x30180c06030180c06000003fdfe000000000, 0x3fdfe030180c06030180c06), 0x30180c060301833d9e0301bf1f8030180c06), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x1108844221108844220000001fe0000001fe, 0x3fc00007f80000241209048241209048), 0x1108bb8221177044222412091b62412091b6), ((0, 0, 0), (false, 4))), (((0xa25128944a25128944ff003fc0000003fc00, 0xff0000000080402010080402010), 0xa251289445d5128944f7043dc1008043dc10), ((0, 0, 0), (false, 5))), (((0x40201008040201008000000000007f80000, 0x7f801fe0000001fe5128944a25128944a2), 0x47d811f60402011f65128944a25157144a2), ((0, 0, 0), (false, 6))), (((0x482412090482412090007f80000ff0000000, 0xff000000000003fc00824120904824120904), 0xb7241209048242dc90823ea09047d4120904), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n3_chk : nodeCheck n3_dom n3_T 6 145 n3_AA n3_HX n3_HY n3_g n3_B n3_av [] n3_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n3_k0 : searchSubQ n3_AA n3_HX n3_HY n3_g n3_B 6 0 (toAvM n3_AA n3_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n3_k1 : searchSubQ n3_AA n3_HX n3_HY n3_g n3_B 6 1 n3_avS = false := by
  decide +kernel

theorem q3 : Sol n3_dom n3_T 6 1 (C n3_dom (n3_av.toFinset : Set Nat)) → False :=
  node_refute n3_dom n3_T 6 145 n3_AA n3_HX n3_HY n3_g n3_B n3_av [] n3_avS n3_chk (by simp) n3_k0 n3_k1

def n4_dom : Nat := 62174531136
def n4_T : Nat := 9129167360
def n4_av : List Nat := [3648, 14942208, 956301312, 61203283968, 1090781248, 8726249984, 17452499968, 34904999936]
def n4_AA : Nat := 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe
def n4_HX : Nat := 0x40080100200400800
def n4_HY : Nat := 0x10204081020408102000000000000000000
def n4_g : Nat := 0
def n4_B : Nat := 0
def n4_avS : List W := [(((0xc183060c183060c1800000000003ff7fe, 0xfdf80300600c01803006), 0xc183060c18306f1e00300600c01bfc7f8), ((0, 0, 0), (false, 0))), (((0x3060c183060c18306000000ffdff800000, 0x3f7e00000c0180300600c018), 0x3060c18306336630600c018fcdf980c018), ((0, 0, 0), (false, 1))), (((0x408102040810204080007fe00000000000, 0x7efdf80000000700e01c0380700e0), 0x408105ebd7902040807071e1c0380700e0), ((0, 0, 0), (false, 2))), (((0x810204081020408103ff00000000000000, 0xfdfbf000000000000380700e01c0380700), 0x7cf9f40810204081007f700e01c0380700), ((0, 0, 0), (false, 3))), (((0x10204081020408102000000001ff800000, 0x3f0001f800001f89112224448891122), 0x1023b0811d840811d891122245b7091122), ((0, 0, 0), (false, 4))), (((0xa54a952a54a952a54bff000ffc000007fe, 0xfc0000000002004008010020040), 0xa54a952594a952a54bdf040f7c100207be), ((0, 0, 0), (false, 5))), (((0, 0x1f807e000007efc014628c518a314628c), 0x1f807e000007efc014628c518a314628c), ((0, 0, 0), (false, 6))), (((0x489122448912244890007fe000003ff000, 0xfc000000003f0000020841082104208410), 0xb4912244892d244892083ee821041f7410), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n4_chk : nodeCheck n4_dom n4_T 6 137 n4_AA n4_HX n4_HY n4_g n4_B n4_av [] n4_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n4_k0 : searchSubQ n4_AA n4_HX n4_HY n4_g n4_B 6 0 (toAvM n4_AA n4_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n4_k1 : searchSubQ n4_AA n4_HX n4_HY n4_g n4_B 6 1 n4_avS = false := by
  decide +kernel

theorem q4 : Sol n4_dom n4_T 6 1 (C n4_dom (n4_av.toFinset : Set Nat)) → False :=
  node_refute n4_dom n4_T 6 137 n4_AA n4_HX n4_HY n4_g n4_B n4_av [] n4_avS n4_chk (by simp) n4_k0 n4_k1

def n5_dom : Nat := 55629843648
def n5_T : Nat := 537659520
def n5_av : List Nat := [3264, 13369344, 855638016, 54760833024, 1090781248, 2181562496, 17452499968, 34904999936]
def n5_AA : Nat := 0x3efbefbefbefbefbeffeffeffeffeffe
def n5_HX : Nat := 0x1001001001001000
def n5_HY : Nat := 0x41041041041041040000000000000000
def n5_g : Nat := 0
def n5_B : Nat := 0
def n5_avS : List W := [(((0x6186186186186186000000000ffeffe, 0xfbe006006006006006), 0x6186186186186e38006006006ff8ff8), ((0, 0, 0), (false, 0))), (((0x18618618618618618000ffeffe000000, 0xfbe000018018018018018), 0x186186186189a6618018fe6fe6018018), ((0, 0, 0), (false, 1))), (((0x20820820820820820ffe000000000000, 0x3efbe0000000e00e00e00e00e0), 0x2082081e79e820820f1e0e00e00e00e0), ((0, 0, 0), (false, 2))), (((0, 0x3efbef80000000000f00f00f00f00f00), 0x3efbef80000000000f00f00f00f00f00), ((0, 0, 0), (false, 3))), (((0x8208208208208208000000ffe000000, 0xf8003e00003e122122122122122), 0x8208d88236208236122122edc122122), ((0, 0, 0), (false, 4))), (((0x12492492492492492000ffe000000ffe, 0x3e000f80000000240240240240240), 0x124ac492b12492492240dbe240240dbe), ((0, 0, 0), (false, 5))), (((0, 0xf8003e00003ef8048c48c48c48c48c), 0xf8003e00003ef8048c48c48c48c48c), ((0, 0, 0), (false, 6))), (((0x24924924924924924ffe000000ffe000, 0x3e000000000f80000810810810810810), 0x1a9249249246a49247ee8108107ee810), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n5_chk : nodeCheck n5_dom n5_T 6 127 n5_AA n5_HX n5_HY n5_g n5_B n5_av [] n5_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n5_k0 : searchSubQ n5_AA n5_HX n5_HY n5_g n5_B 6 0 (toAvM n5_AA n5_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n5_k1 : searchSubQ n5_AA n5_HX n5_HY n5_g n5_B 6 1 n5_avS = false := by
  decide +kernel

theorem q5 : Sol n5_dom n5_T 6 1 (C n5_dom (n5_av.toFinset : Set Nat)) → False :=
  node_refute n5_dom n5_T 6 127 n5_AA n5_HX n5_HY n5_g n5_B n5_av [] n5_avS n5_chk (by simp) n5_k0 n5_k1

def n6_dom : Nat := 54774414528
def n6_T : Nat := 989312
def n6_av : List Nat := [3264, 208896, 13369344, 54760833024, 1074008128, 2148016256, 17184130048, 34368260096]
def n6_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n6_HX : Nat := 0x401004010040100400
def n6_HY : Nat := 0x404040404040404040000000000000000000
def n6_g : Nat := 0
def n6_B : Nat := 0
def n6_avS : List W := [(((0x181818181818181818000000000000ffbfe, 0x3fbf806018060180601806), 0x1818181818181be3e0060180601806fe3f8), ((0, 0, 0), (false, 0))), (((0xe0e0e0e0e0e0e0e0e000003feffbfe00000, 0x3f8000008020080200802008), 0xe0e0e0e0e0e318e0e008023f6fdbf602008), ((0, 0, 0), (false, 1))), (((0x3030303030303030303feff8000000000000, 0x3fbf8000000300c0300c0300c030), 0x303030300f8fb030303cef38300c0300c030), ((0, 0, 0), (false, 2))), (((0, 0x3fbfbfbf80000000003c0f03c0f03c0f03c0), 0x3fbfbfbf80000000003c0f03c0f03c0f03c0), ((0, 0, 0), (false, 3))), (((0x121212121212121212000ff800003fe00000, 0x3f800000003f842108421084210842), 0x1212122d921212122d842ef04210bbc10842), ((0, 0, 0), (false, 4))), (((0x20a0a0a0a0a0a0a0a0bfe0000000000003fe, 0x3f8000003f8000088220882208822088), 0x20a09f20a0a09f20a0b76220882208822376), ((0, 0, 0), (false, 5))), (((0x4040404040404040400000000ff80000000, 0x3f8000003f803f80114451144511445114), 0x43b8404043b843b8411445114ba91445114), ((0, 0, 0), (false, 6))), (((0x90909090909090909000003fe00000ff800, 0x3f8000003f80000000220882208822088220), 0x368909093689090909220881de8822077a20), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n6_chk : nodeCheck n6_dom n6_T 7 143 n6_AA n6_HX n6_HY n6_g n6_B n6_av [] n6_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n6_k0 : searchSubQ n6_AA n6_HX n6_HY n6_g n6_B 7 0 (toAvM n6_AA n6_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n6_k1 : searchSubQ n6_AA n6_HX n6_HY n6_g n6_B 7 1 n6_avS = false := by
  decide +kernel

theorem q6 : Sol n6_dom n6_T 7 1 (C n6_dom (n6_av.toFinset : Set Nat)) → False :=
  node_refute n6_dom n6_T 7 143 n6_AA n6_HX n6_HY n6_g n6_B n6_av [] n6_avS n6_chk (by simp) n6_k0 n6_k1

def n7_dom : Nat := 869219520
def n7_T : Nat := 537860224
def n7_av : List Nat := [3264, 208896, 13369344, 855638016, 17043520, 34087040, 272696320, 545392640]
def n7_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n7_HX : Nat := 0x1008040201008040200
def n7_HY : Nat := 0x1008040201008040200000000000000000000
def n7_g : Nat := 0
def n7_B : Nat := 0
def n7_avS : List W := [(((0x30180c06030180c0600000000000003fdfe, 0x3fdfe030180c06030180c06), 0x30180c060301bf1f8030180c060301bf1f8), ((0, 0, 0), (false, 0))), (((0x1c0e070381c0e070380000001feff7f80000, 0x7f80000040201008040201008), 0x1c0e070381c71870380402011f6fb7d81008), ((0, 0, 0), (false, 1))), (((0x6030180c06030180c0007fbfc00000000000, 0x1feff0000000180c06030180c06030), 0x60301813e9f30180c01873b9c30180c06030), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x24120904824120904800003fc00007f80000, 0x3fc000000001fe211088442211088442), 0x241236c482412091b62110b7842216f08442), ((0, 0, 0), (false, 4))), (((0x412090482412090482007f800000000001fe, 0x7f80000007f80000442211088442211088), 0x415f10482415f10482445d91088442211176), ((0, 0, 0), (false, 5))), (((0x80402010080402010000000000ff0000000, 0xff0000000ff003fc008a45229148a4522914), 0xf70402010f7043dc108a4522914754522914), ((0, 0, 0), (false, 6))), (((0x924924924924924924ff00001fe00003fc00, 0x1fe000000000100804020100804020), 0x9249248da924924924ef08041de10083bc20), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n7_chk : nodeCheck n7_dom n7_T 7 145 n7_AA n7_HX n7_HY n7_g n7_B n7_av [] n7_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n7_k0 : searchSubQ n7_AA n7_HX n7_HY n7_g n7_B 7 0 (toAvM n7_AA n7_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n7_k1 : searchSubQ n7_AA n7_HX n7_HY n7_g n7_B 7 1 n7_avS = false := by
  decide +kernel

theorem q7 : Sol n7_dom n7_T 7 1 (C n7_dom (n7_av.toFinset : Set Nat)) → False :=
  node_refute n7_dom n7_T 7 145 n7_AA n7_HX n7_HY n7_g n7_B n7_av [] n7_avS n7_chk (by simp) n7_k0 n7_k1

def n8_dom : Nat := 50176122880
def n8_T : Nat := 9129607168
def n8_av : List Nat := [188416, 12058624, 771751936, 49392123904, 2181570560, 4363141120, 8726282240, 34905128960]
def n8_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n8_HX : Nat := 0x401004010040100400
def n8_HY : Nat := 0x404040404040404040000000000000000000
def n8_g : Nat := 0
def n8_B : Nat := 0
def n8_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0xc0c0c0c0c0c0c0c0c000003feff80000000, 0x3fbf8000c0300c0300c0300c), 0xc0c0c0c0c0c33b38c00c033f2fc80c0300c), ((0, 0, 0), (false, 1))), (((0x101010101010101010000ff8000000000000, 0x3fbfbf8000000701c0701c0701c070), 0x1010102fafaf901010070e38701c0701c070), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4040404040404040400000000ff80000000, 0x3f80003f80003f892248922489224892), 0x4043b84043b84043b89224892db09224892), ((0, 0, 0), (false, 4))), (((0x80808080808080808000000000000003fe, 0x3f80003f80003f80124491244912449124), 0xbf0080bf0080bf009244912449124492da), ((0, 0, 0), (false, 5))), (((0x2929292929292929293fe003fe00000ff800, 0x3f8000000000040100401004010040), 0x29292916a9292929293be103be10040ef840), ((0, 0, 0), (false, 6))), (((0x121212121212121212000ff800003fe00000, 0x3f80000000003f8000208822088220882208), 0x2d92121212122d92122087da08821f682208), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n8_chk : nodeCheck n8_dom n8_T 6 143 n8_AA n8_HX n8_HY n8_g n8_B n8_av [] n8_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n8_k0 : searchSubQ n8_AA n8_HX n8_HY n8_g n8_B 6 0 (toAvM n8_AA n8_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n8_k1 : searchSubQ n8_AA n8_HX n8_HY n8_g n8_B 6 1 n8_avS = false := by
  decide +kernel

theorem q8 : Sol n8_dom n8_T 6 1 (C n8_dom (n8_av.toFinset : Set Nat)) → False :=
  node_refute n8_dom n8_T 6 143 n8_AA n8_HX n8_HY n8_g n8_B n8_av [] n8_avS n8_chk (by simp) n8_k0 n8_k1

def n9_dom : Nat := 50175937408
def n9_T : Nat := 9129429888
def n9_av : List Nat := [2944, 12058624, 771751936, 49392123904, 2181562496, 4363124992, 8726249984, 34904999936]
def n9_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n9_HX : Nat := 0x1008040201008040200
def n9_HY : Nat := 0x1008040201008040200000000000000000000
def n9_g : Nat := 0
def n9_B : Nat := 0
def n9_avS : List W := [(((0xf0783c1e0f0783c1e000000000ff7fbfdfe, 0), 0xf0783c1e0f0783c1e000000000ff7fbfdfe), ((0, 0, 0), (false, 0))), (((0x30180c06030180c06000003fdfe000000000, 0x3fdfe030180c06030180c06), 0x30180c060301833d9e0301bf1f8030180c06), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x1108844221108844220000001fe0000001fe, 0x3fc00007f80000241209048241209048), 0x1108bb8221177044222412091b62412091b6), ((0, 0, 0), (false, 4))), (((0x2010080402010080400000000000003fc00, 0x7f80000ff00001fe492492492492492492), 0x27e80804fd01009fa4924924924924ad892), ((0, 0, 0), (false, 5))), (((0xa45229148a45229148ff003fc00007f80000, 0x1fe000000000100804020100804020), 0xa452290b6a45229148ef083bc20107784020), ((0, 0, 0), (false, 6))), (((0x482412090482412090007f80000ff0000000, 0xff000000000003fc00824120904824120904), 0xb7241209048242dc90823ea09047d4120904), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n9_chk : nodeCheck n9_dom n9_T 6 145 n9_AA n9_HX n9_HY n9_g n9_B n9_av [] n9_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n9_k0 : searchSubQ n9_AA n9_HX n9_HY n9_g n9_B 6 0 (toAvM n9_AA n9_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n9_k1 : searchSubQ n9_AA n9_HX n9_HY n9_g n9_B 6 1 n9_avS = false := by
  decide +kernel

theorem q9 : Sol n9_dom n9_T 6 1 (C n9_dom (n9_av.toFinset : Set Nat)) → False :=
  node_refute n9_dom n9_T 6 145 n9_AA n9_HX n9_HY n9_g n9_B n9_av [] n9_avS n9_chk (by simp) n9_k0 n9_k1

def n10_dom : Nat := 50164067200
def n10_T : Nat := 9126988672
def n10_av : List Nat := [2944, 188416, 771751936, 49392123904, 2181046400, 4362092800, 8724185600, 34896742400]
def n10_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n10_HX : Nat := 0x1010101010101010100
def n10_HY : Nat := 0x401004010040100400000000000000000000
def n10_g : Nat := 0
def n10_B : Nat := 0
def n10_avS : List W := [(((0x1e0781e0781e0781e0000000000fefefefe, 0), 0x1e0781e0781e0781e0000000000fefefefe), ((0, 0, 0), (false, 0))), (((0xe0380e0380e0380e00000fefefe00000000, 0x3fe020202020202020202), 0xe0380e0380e03831e0202fcfcfc02020202), ((0, 0, 0), (false, 1))), (((0x10040100401004010000fe00000000000000, 0xffbfeff8001c1c1c1c1c1c1c1c1c), 0x10040100bfafebf9001ce21c1c1c1c1c1c1c), ((0, 0, 0), (false, 2))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 3))), (((0x20080200802008020000000000000000fe, 0x3fe00000ffbfe262626262626262626), 0x200bfc00802ff3fc2626262626262626d8), ((0, 0, 0), (false, 4))), (((0x2409024090240902400000000fe0000fe00, 0xff800003fe00000484848484848484848), 0x24f6824093da0902448484848b64848b648), ((0, 0, 0), (false, 5))), (((0x248922489224892248fe0000fe0000fe0000, 0xff80000000101010101010101010), 0x248922486da4892248ee1010ee1010ee1010), ((0, 0, 0), (false, 6))), (((0x19064190641906419000fefe0000fe000000, 0x3fe000000000000000808080808080808080), 0x26e641906419064190807e7e80807e808080), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n10_chk : nodeCheck n10_dom n10_T 6 143 n10_AA n10_HX n10_HY n10_g n10_B n10_av [] n10_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n10_k0 : searchSubQ n10_AA n10_HX n10_HY n10_g n10_B 6 0 (toAvM n10_AA n10_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n10_k1 : searchSubQ n10_AA n10_HX n10_HY n10_g n10_B 6 1 n10_avS = false := by
  decide +kernel

theorem q10 : Sol n10_dom n10_T 6 1 (C n10_dom (n10_av.toFinset : Set Nat)) → False :=
  node_refute n10_dom n10_T 6 143 n10_AA n10_HX n10_HY n10_g n10_B n10_av [] n10_avS n10_chk (by simp) n10_k0 n10_k1

def n11_dom : Nat := 784001920
def n11_T : Nat := 539675520
def n11_av : List Nat := [2944, 188416, 12058624, 771751936, 34087040, 68174080, 136348160, 545392640]
def n11_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n11_HX : Nat := 0x408102040810204080
def n11_HY : Nat := 0x10020040080100200000000000000000000
def n11_g : Nat := 0
def n11_B : Nat := 0
def n11_avS : List W := [(((0x3c0780f01e03c0780000000000fdfbf7e, 0), 0x3c0780f01e03c0780000000000fdfbf7e), ((0, 0, 0), (false, 0))), (((0x1c0380700e01c038000001fbf7e0000000, 0x1ff810204081020408102), 0x1c0380700e01c1c7810205f3e7c0408102), ((0, 0, 0), (false, 1))), (((0x600c0180300600c0007efc000000000000, 0x7feffc00060c183060c183060c), 0x600c01804fe9fcc00672e43060c183060c), ((0, 0, 0), (false, 2))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 3))), (((0x20440881102204408000fc00000000007e, 0x3ff000001ff891224489122448912), 0x20440b7e102205bf0912d848912244896c), ((0, 0, 0), (false, 4))), (((0x4809012024048090000000007e0003f00, 0x1ff800000ffc00122448912244891224), 0x49f6812024fb4091224489125a4892d24), ((0, 0, 0), (false, 5))), (((0x4909212424849092007e0003f0001f8000, 0xffc0000000000000204081020408102040), 0xb6c9212424849092203e8101f4080fa040), ((0, 0, 0), (false, 6))), (((0x92124248490921243f0001f8000fc00000, 0x7fe00000040810204081020408), 0x9212424836e921243b0811d8408ec20408), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n11_chk : nodeCheck n11_dom n11_T 7 137 n11_AA n11_HX n11_HY n11_g n11_B n11_av [] n11_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n11_k0 : searchSubQ n11_AA n11_HX n11_HY n11_g n11_B 7 0 (toAvM n11_AA n11_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n11_k1 : searchSubQ n11_AA n11_HX n11_HY n11_g n11_B 7 1 n11_avS = false := by
  decide +kernel

theorem q11 : Sol n11_dom n11_T 7 1 (C n11_dom (n11_av.toFinset : Set Nat)) → False :=
  node_refute n11_dom n11_T 7 137 n11_AA n11_HX n11_HY n11_g n11_B n11_av [] n11_avS n11_chk (by simp) n11_k0 n11_k1

def n12_dom : Nat := 49085337600
def n12_T : Nat := 9129349120
def n12_av : List Nat := [184320, 11796480, 754974720, 48318382080, 1090785280, 4363141120, 8726282240, 34905128960]
def n12_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n12_HX : Nat := 0x1008040201008040200
def n12_HY : Nat := 0x1008040201008040200000000000000000000
def n12_g : Nat := 0
def n12_B : Nat := 0
def n12_avS : List W := [(((0xf0783c1e0f0783c1e000000000ff7fbfdfe, 0), 0xf0783c1e0f0783c1e000000000ff7fbfdfe), ((0, 0, 0), (false, 0))), (((0x30180c06030180c06000003fdfe000000000, 0x3fdfe030180c06030180c06), 0x30180c060301833d9e0301bf1f8030180c06), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x1108844221108844220000001fe0000001fe, 0x3fc00007f80000241209048241209048), 0x1108bb8221177044222412091b62412091b6), ((0, 0, 0), (false, 4))), (((0x2010080402010080400000000000003fc00, 0x7f80000ff00001fe492492492492492492), 0x27e80804fd01009fa4924924924924ad892), ((0, 0, 0), (false, 5))), (((0xa45229148a45229148ff003fc00007f80000, 0x1fe000000000100804020100804020), 0xa452290b6a45229148ef083bc20107784020), ((0, 0, 0), (false, 6))), (((0x482412090482412090007f80000ff0000000, 0xff000000000003fc00824120904824120904), 0xb7241209048242dc90823ea09047d4120904), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n12_chk : nodeCheck n12_dom n12_T 6 145 n12_AA n12_HX n12_HY n12_g n12_B n12_av [] n12_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n12_k0 : searchSubQ n12_AA n12_HX n12_HY n12_g n12_B 6 0 (toAvM n12_AA n12_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n12_k1 : searchSubQ n12_AA n12_HX n12_HY n12_g n12_B 6 1 n12_avS = false := by
  decide +kernel

theorem q12 : Sol n12_dom n12_T 6 1 (C n12_dom (n12_av.toFinset : Set Nat)) → False :=
  node_refute n12_dom n12_T 6 145 n12_AA n12_HX n12_HY n12_g n12_B n12_av [] n12_avS n12_chk (by simp) n12_k0 n12_k1

def n13_dom : Nat := 49085156160
def n13_T : Nat := 9129167616
def n13_av : List Nat := [2880, 11796480, 754974720, 48318382080, 1090781248, 4363124992, 8726249984, 34904999936]
def n13_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n13_HX : Nat := 0x401004010040100400
def n13_HY : Nat := 0x404040404040404040000000000000000000
def n13_g : Nat := 0
def n13_B : Nat := 0
def n13_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0xc0c0c0c0c0c0c0c0c000003feff80000000, 0x3fbf8000c0300c0300c0300c), 0xc0c0c0c0c0c33b38c00c033f2fc80c0300c), ((0, 0, 0), (false, 1))), (((0x101010101010101010000ff8000000000000, 0x3fbfbf8000000701c0701c0701c070), 0x1010102fafaf901010070e38701c0701c070), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4040404040404040400000000ff80000000, 0x3f80003f80003f892248922489224892), 0x4043b84043b84043b89224892db09224892), ((0, 0, 0), (false, 4))), (((0x80808080808080808000000000000003fe, 0x3f80003f80003f80124491244912449124), 0xbf0080bf0080bf009244912449124492da), ((0, 0, 0), (false, 5))), (((0x2929292929292929293fe003fe00000ff800, 0x3f8000000000040100401004010040), 0x29292916a9292929293be103be10040ef840), ((0, 0, 0), (false, 6))), (((0x121212121212121212000ff800003fe00000, 0x3f80000000003f8000208822088220882208), 0x2d92121212122d92122087da08821f682208), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n13_chk : nodeCheck n13_dom n13_T 6 143 n13_AA n13_HX n13_HY n13_g n13_B n13_av [] n13_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n13_k0 : searchSubQ n13_AA n13_HX n13_HY n13_g n13_B 6 0 (toAvM n13_AA n13_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n13_k1 : searchSubQ n13_AA n13_HX n13_HY n13_g n13_B 6 1 n13_avS = false := by
  decide +kernel

theorem q13 : Sol n13_dom n13_T 6 1 (C n13_dom (n13_av.toFinset : Set Nat)) → False :=
  node_refute n13_dom n13_T 6 143 n13_AA n13_HX n13_HY n13_g n13_B n13_av [] n13_avS n13_chk (by simp) n13_k0 n13_k1

def n14_dom : Nat := 49073544000
def n14_T : Nat := 9126992640
def n14_av : List Nat := [2880, 184320, 754974720, 48318382080, 1090523200, 4362092800, 8724185600, 34896742400]
def n14_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n14_HX : Nat := 0x1010101010101010100
def n14_HY : Nat := 0x401004010040100400000000000000000000
def n14_g : Nat := 0
def n14_B : Nat := 0
def n14_avS : List W := [(((0xe0380e0380e0380e000000000000fefefe, 0x3fe020202020202020202), 0xe0380e0380e03bf0020202020202fcfcfc), ((0, 0, 0), (false, 0))), (((0xf03c0f03c0f03c0f00000fefefefe000000, 0), 0xf03c0f03c0f03c0f00000fefefefe000000), ((0, 0, 0), (false, 1))), (((0x10040100401004010000fe00000000000000, 0xffbfeff8001c1c1c1c1c1c1c1c1c), 0x10040100bfafebf9001ce21c1c1c1c1c1c1c), ((0, 0, 0), (false, 2))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 3))), (((0x100401004010040100000000000fe000000, 0x3fe00000ffbfe262626262626262626), 0x10043ee04010fbbee2626262626d8262626), ((0, 0, 0), (false, 4))), (((0x2208822088220882200000000fe000000fe, 0xff800003fe00000484848484848484848), 0x22f702208bdc0882248484848b6484848b6), ((0, 0, 0), (false, 5))), (((0x244912449124491244fe0000fe000000fe00, 0xff80000000101010101010101010), 0x244912446ea4491244ee1010ee101010ee10), ((0, 0, 0), (false, 6))), (((0x18862188621886218800fefe000000fe0000, 0x3fe000000000000000808080808080808080), 0x276621886218862188807e7e8080807e8080), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n14_chk : nodeCheck n14_dom n14_T 6 143 n14_AA n14_HX n14_HY n14_g n14_B n14_av [] n14_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n14_k0 : searchSubQ n14_AA n14_HX n14_HY n14_g n14_B 6 0 (toAvM n14_AA n14_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n14_k1 : searchSubQ n14_AA n14_HX n14_HY n14_g n14_B 6 1 n14_avS = false := by
  decide +kernel

theorem q14 : Sol n14_dom n14_T 6 1 (C n14_dom (n14_av.toFinset : Set Nat)) → False :=
  node_refute n14_dom n14_T 6 143 n14_AA n14_HX n14_HY n14_g n14_B n14_av [] n14_avS n14_chk (by simp) n14_k0 n14_k1

def n15_dom : Nat := 766958400
def n15_T : Nat := 539417344
def n15_av : List Nat := [2880, 184320, 11796480, 754974720, 17043520, 68174080, 136348160, 545392640]
def n15_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n15_HX : Nat := 0x408102040810204080
def n15_HY : Nat := 0x10020040080100200000000000000000000
def n15_g : Nat := 0
def n15_B : Nat := 0
def n15_avS : List W := [(((0x1c0380700e01c038000000000001fbf7e, 0x1ff810204081020408102), 0x1c0380700e01dfc0102040810205f3e7c), ((0, 0, 0), (false, 0))), (((0x1e03c0780f01e03c000001fbf7efc00000, 0), 0x1e03c0780f01e03c000001fbf7efc00000), ((0, 0, 0), (false, 1))), (((0x600c0180300600c0007efc000000000000, 0x7feffc00060c183060c183060c), 0x600c01804fe9fcc00672e43060c183060c), ((0, 0, 0), (false, 2))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 3))), (((0x22044088110220440000fc00000fc00000, 0x3ff000001ff891224489122448912), 0x22044377110221bb8912d848912d848912), ((0, 0, 0), (false, 4))), (((0x4408811022044088000000007e000007e, 0x1ff800000ffc00122448912244891224), 0x45f7011022fb8089224489125a489125a), ((0, 0, 0), (false, 5))), (((0x4889112224448891007e0003f000003f00, 0xffc0000000000000204081020408102040), 0xb749112224448891203e8101f408101f40), ((0, 0, 0), (false, 6))), (((0x91122244488911223f0001f800001f8000, 0x7fe00000040810204081020408), 0x91122244376911223b0811d840811d8408), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n15_chk : nodeCheck n15_dom n15_T 7 137 n15_AA n15_HX n15_HY n15_g n15_B n15_av [] n15_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n15_k0 : searchSubQ n15_AA n15_HX n15_HY n15_g n15_B 7 0 (toAvM n15_AA n15_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n15_k1 : searchSubQ n15_AA n15_HX n15_HY n15_g n15_B 7 1 n15_avS = false := by
  decide +kernel

theorem q15 : Sol n15_dom n15_T 7 1 (C n15_dom (n15_av.toFinset : Set Nat)) → False :=
  node_refute n15_dom n15_T 7 137 n15_AA n15_HX n15_HY n15_g n15_B n15_av [] n15_avS n15_chk (by simp) n15_k0 n15_k1

def n16_dom : Nat := 46903767040
def n16_T : Nat := 9129857024
def n16_av : List Nat := [176128, 11272192, 721420288, 46170898432, 1090785280, 2181570560, 8726282240, 34905128960]
def n16_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n16_HX : Nat := 0x1008040201008040200
def n16_HY : Nat := 0x1008040201008040200000000000000000000
def n16_g : Nat := 0
def n16_B : Nat := 0
def n16_avS : List W := [(((0x70381c0e070381c0e000000000007fbfdfe, 0x1fe010080402010080402), 0x70381c0e070381df0010080402017f3f9fc), ((0, 0, 0), (false, 0))), (((0x381c0e070381c0e07000003fdfeff0000000, 0x3fc00020100804020100804), 0x381c0e070381c31c7002013f5fafd0100804), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x90482412090482412000000000ff00001fe, 0x3fc00007f80000241209048241209048), 0x904bd812097b02412241209048db12091b6), ((0, 0, 0), (false, 4))), (((0x1008040201008040200000001fe000000000, 0x7f80000ff00001fe492492492492492492), 0x107784020ef08041de49249256c492492492), ((0, 0, 0), (false, 5))), (((0xa25128944a25128944ff003fc0000003fc00, 0x1fe000000000100804020100804020), 0xa251288baa25128944ef083bc2010083bc20), ((0, 0, 0), (false, 6))), (((0x442211088442211088007f80000007f80000, 0xff000000000003fc00824120904824120904), 0xbb221108844222ec88823ea0904823ea0904), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n16_chk : nodeCheck n16_dom n16_T 7 145 n16_AA n16_HX n16_HY n16_g n16_B n16_av [] n16_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n16_k0 : searchSubQ n16_AA n16_HX n16_HY n16_g n16_B 7 0 (toAvM n16_AA n16_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n16_k1 : searchSubQ n16_AA n16_HX n16_HY n16_g n16_B 7 1 n16_avS = false := by
  decide +kernel

theorem q16 : Sol n16_dom n16_T 7 1 (C n16_dom (n16_av.toFinset : Set Nat)) → False :=
  node_refute n16_dom n16_T 7 145 n16_AA n16_HX n16_HY n16_g n16_B n16_av [] n16_avS n16_chk (by simp) n16_k0 n16_k1

def n17_dom : Nat := 46903593664
def n17_T : Nat := 9129691776
def n17_av : List Nat := [2752, 11272192, 721420288, 46170898432, 1090781248, 2181562496, 8726249984, 34904999936]
def n17_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n17_HX : Nat := 0x1008040201008040200
def n17_HY : Nat := 0x1008040201008040200000000000000000000
def n17_g : Nat := 0
def n17_B : Nat := 0
def n17_avS : List W := [(((0x70381c0e070381c0e000000000007fbfdfe, 0x1fe010080402010080402), 0x70381c0e070381df0010080402017f3f9fc), ((0, 0, 0), (false, 0))), (((0x381c0e070381c0e07000003fdfeff0000000, 0x3fc00020100804020100804), 0x381c0e070381c31c7002013f5fafd0100804), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x80402010080402010000000000ff0000000, 0x3fc00007f801fe25128944a25128944a), 0x8043dc10087b821ee25128944ada128944a), ((0, 0, 0), (false, 4))), (((0x1108844221108844220000001fe0000001fe, 0x7f80000ff0000000482412090482412090), 0x117704422ee088442248241216e48241216e), ((0, 0, 0), (false, 5))), (((0xa25128944a25128944ff003fc0000003fc00, 0x1fe000000000100804020100804020), 0xa251288baa25128944ef083bc2010083bc20), ((0, 0, 0), (false, 6))), (((0x442211088442211088007f80000007f80000, 0xff000000000003fc00824120904824120904), 0xbb221108844222ec88823ea0904823ea0904), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n17_chk : nodeCheck n17_dom n17_T 7 145 n17_AA n17_HX n17_HY n17_g n17_B n17_av [] n17_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n17_k0 : searchSubQ n17_AA n17_HX n17_HY n17_g n17_B 7 0 (toAvM n17_AA n17_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n17_k1 : searchSubQ n17_AA n17_HX n17_HY n17_g n17_B 7 1 n17_avS = false := by
  decide +kernel

theorem q17 : Sol n17_dom n17_T 7 1 (C n17_dom (n17_av.toFinset : Set Nat)) → False :=
  node_refute n17_dom n17_T 7 145 n17_AA n17_HX n17_HY n17_g n17_B n17_av [] n17_avS n17_chk (by simp) n17_k0 n17_k1

def n18_dom : Nat := 46892497600
def n18_T : Nat := 9126976128
def n18_av : List Nat := [2752, 176128, 721420288, 46170898432, 1090523200, 2181046400, 8724185600, 34896742400]
def n18_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n18_HX : Nat := 0x1008040201008040200
def n18_HY : Nat := 0x1008040201008040200000000000000000000
def n18_g : Nat := 0
def n18_B : Nat := 0
def n18_avS : List W := [(((0x70381c0e070381c0e000000000007fbfdfe, 0x1fe010080402010080402), 0x70381c0e070381df0010080402017f3f9fc), ((0, 0, 0), (false, 0))), (((0x381c0e070381c0e07000003fdfeff0000000, 0x3fc00020100804020100804), 0x381c0e070381c31c7002013f5fafd0100804), ((0, 0, 0), (false, 1))), (((0x402010080402010080007f80000000000000, 0x1feff7f800001c0e070381c0e07038), 0x40201017ebf5f900801c71870381c0e07038), ((0, 0, 0), (false, 2))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 3))), (((0x80402010080402010000000000ff0000000, 0x3fc00007f801fe25128944a25128944a), 0x8043dc10087b821ee25128944ada128944a), ((0, 0, 0), (false, 4))), (((0x100804020100804020000000000000001fe, 0x7f80000ff003fc004a25128944a2512894), 0x17f00402fe00bf8024a25128944a251296a), ((0, 0, 0), (false, 5))), (((0x924924924924924924ff00001fe00003fc00, 0x1fe000000000100804020100804020), 0x9249248da924924924ef08041de10083bc20), ((0, 0, 0), (false, 6))), (((0x6432190c86432190c8007fbfc00007f80000, 0xff0000000000000000804020100804020100), 0x9b32190c86432190c8803f9fd00803fa0100), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n18_chk : nodeCheck n18_dom n18_T 7 145 n18_AA n18_HX n18_HY n18_g n18_B n18_av [] n18_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n18_k0 : searchSubQ n18_AA n18_HX n18_HY n18_g n18_B 7 0 (toAvM n18_AA n18_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n18_k1 : searchSubQ n18_AA n18_HX n18_HY n18_g n18_B 7 1 n18_avS = false := by
  decide +kernel

theorem q18 : Sol n18_dom n18_T 7 1 (C n18_dom (n18_av.toFinset : Set Nat)) → False :=
  node_refute n18_dom n18_T 7 145 n18_AA n18_HX n18_HY n18_g n18_B n18_av [] n18_avS n18_chk (by simp) n18_k0 n18_k1

def n19_dom : Nat := 46182349504
def n19_T : Nat := 8592988800
def n19_av : List Nat := [2752, 176128, 11272192, 46170898432, 1074008128, 2148016256, 8592065024, 34368260096]
def n19_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n19_HX : Nat := 0x408102040810204080
def n19_HY : Nat := 0x10020040080100200000000000000000000
def n19_g : Nat := 0
def n19_B : Nat := 0
def n19_avS : List W := [(((0x1c0380700e01c038000000000001fbf7e, 0x1ff810204081020408102), 0x1c0380700e01dfc0102040810205f3e7c), ((0, 0, 0), (false, 0))), (((0xe01c0380700e01c00000003f7efc00000, 0xffc00020408102040810204), 0xe01c038070f1c1c02040813d7af410204), ((0, 0, 0), (false, 1))), (((0x700e01c0380700e0007efdf80000000000, 0x7fe00000040810204081020408), 0x700e01c047e700e00476edd84081020408), ((0, 0, 0), (false, 2))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 3))), (((0x1202404809012024000001f8000fc00000, 0x3ff000001ff891224489122448912), 0x120243b7090121db891225b0912d848912), ((0, 0, 0), (false, 4))), (((0x20440881102204408000fc00000000007e, 0x1ff800000ffc00122448912244891224), 0x205bf081102df8409224b491224489125a), ((0, 0, 0), (false, 5))), (((0xc4989312624c49893f7e000007e0003f00, 0), 0xc4989312624c49893f7e000007e0003f00), ((0, 0, 0), (false, 6))), (((0x90120240480901200000003f0001f8000, 0xffc000007fe00000244891224489122448), 0xf6c120247b60901224489121b4890da448), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n19_chk : nodeCheck n19_dom n19_T 7 137 n19_AA n19_HX n19_HY n19_g n19_B n19_av [] n19_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n19_k0 : searchSubQ n19_AA n19_HX n19_HY n19_g n19_B 7 0 (toAvM n19_AA n19_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n19_k1 : searchSubQ n19_AA n19_HX n19_HY n19_g n19_B 7 1 n19_avS = false := by
  decide +kernel

theorem q19 : Sol n19_dom n19_T 7 1 (C n19_dom (n19_av.toFinset : Set Nat)) → False :=
  node_refute n19_dom n19_T 7 137 n19_AA n19_HX n19_HY n19_g n19_B n19_av [] n19_avS n19_chk (by simp) n19_k0 n19_k1

def n20_dom : Nat := 732871360
def n20_T : Nat := 539925120
def n20_av : List Nat := [2752, 176128, 11272192, 721420288, 17043520, 34087040, 136348160, 545392640]
def n20_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n20_HX : Nat := 0x408102040810204080
def n20_HY : Nat := 0x10020040080100200000000000000000000
def n20_g : Nat := 0
def n20_B : Nat := 0
def n20_avS : List W := [(((0x1c0380700e01c038000000000001fbf7e, 0x1ff810204081020408102), 0x1c0380700e01dfc0102040810205f3e7c), ((0, 0, 0), (false, 0))), (((0xe01c0380700e01c00000003f7efc00000, 0xffc00020408102040810204), 0xe01c038070f1c1c02040813d7af410204), ((0, 0, 0), (false, 1))), (((0x700e01c0380700e0007efdf80000000000, 0x7fe00000040810204081020408), 0x700e01c047e700e00476edd84081020408), ((0, 0, 0), (false, 2))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 3))), (((0x1202404809012024000001f8000fc00000, 0x3ff000001ff891224489122448912), 0x120243b7090121db891225b0912d848912), ((0, 0, 0), (false, 4))), (((0x20440881102204408000fc00000000007e, 0x1ff800000ffc00122448912244891224), 0x205bf081102df8409224b491224489125a), ((0, 0, 0), (false, 5))), (((0x4488911222444889007e000007e0003f00, 0xffc0000000000000204081020408102040), 0xbb48911222444889203e810203e8101f40), ((0, 0, 0), (false, 6))), (((0x89112224448891123f000003f0001f8000, 0x7fe00000040810204081020408), 0x891122243b6891123b081023b0811d8408), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n20_chk : nodeCheck n20_dom n20_T 7 137 n20_AA n20_HX n20_HY n20_g n20_B n20_av [] n20_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n20_k0 : searchSubQ n20_AA n20_HX n20_HY n20_g n20_B 7 0 (toAvM n20_AA n20_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n20_k1 : searchSubQ n20_AA n20_HX n20_HY n20_g n20_B 7 1 n20_avS = false := by
  decide +kernel

theorem q20 : Sol n20_dom n20_T 7 1 (C n20_dom (n20_av.toFinset : Set Nat)) → False :=
  node_refute n20_dom n20_T 7 137 n20_AA n20_HX n20_HY n20_g n20_B n20_av [] n20_avS n20_chk (by simp) n20_k0 n20_k1

def n21_dom : Nat := 45812984448
def n21_T : Nat := 9129593472
def n21_av : List Nat := [2688, 172032, 11010048, 704643072, 45097156608, 2181570688, 8726282752, 34905131008]
def n21_AA : Nat := 0x7fdff7fdff7fdff7efdfbf7efdfbf7e
def n21_HX : Nat := 0x8102040810204080
def n21_HY : Nat := 0x8020080200802000000000000000000
def n21_g : Nat := 0
def n21_B : Nat := 0
def n21_avS : List W := [(((0x1c0701c0701c0700000000001fbf7e, 0), 0x1c0701c0701c0700000000001fbf7e), ((0, 0, 0), (false, 0))), (((0x6018060180601800000007efc00000, 0x1ff0204081020408102), 0x601806018061e702040817cf808102), ((0, 0, 0), (false, 1))), (((0x1806018060180600001fbf000000000, 0x7fc000408102040810204), 0x180601806067c600409ebd040810204), ((0, 0, 0), (false, 2))), (((0x20080200802008000fc000000000000, 0x7fdff00000183060c183060c18), 0x200805fd7f2008018cc60c183060c18), ((0, 0, 0), (false, 3))), (((0x4010040100401007e00000000000000, 0x7fdff000000000060c183060c183060), 0x3fcff40100401001ec183060c183060), ((0, 0, 0), (false, 4))), (((0x84210842108421000003f00000007e, 0x1ff001ff001ff2a54a952a54a952a), 0x85de085de085de2a54aaa2a54a9554), ((0, 0, 0), (false, 5))), (((0x5294a5294a5294a7e01f8000fc03f00, 0x7fc00000001020408102040810), 0x5294a2d54a5294a6e21b8810dc43710), ((0, 0, 0), (false, 6))), (((0x25094250942509400fc0007e01f8000, 0x7fc00000007fc004489122448912244), 0x5ac94250945ac9444751223a88ea244), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n21_chk : nodeCheck n21_dom n21_T 7 124 n21_AA n21_HX n21_HY n21_g n21_B n21_av [] n21_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n21_k0 : searchSubQ n21_AA n21_HX n21_HY n21_g n21_B 7 0 (toAvM n21_AA n21_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n21_k1 : searchSubQ n21_AA n21_HX n21_HY n21_g n21_B 7 1 n21_avS = false := by
  decide +kernel

theorem q21 : Sol n21_dom n21_T 7 1 (C n21_dom (n21_av.toFinset : Set Nat)) → False :=
  node_refute n21_dom n21_T 7 124 n21_AA n21_HX n21_HY n21_g n21_B n21_av [] n21_avS n21_chk (by simp) n21_k0 n21_k1

def n22_dom : Nat := 44722199104
def n22_T : Nat := 9129335296
def n22_av : List Nat := [2624, 167936, 10747904, 687865856, 44023414784, 1090785344, 8726282752, 34905131008]
def n22_AA : Nat := 0x7fdff7fdff7fdff7efdfbf7efdfbf7e
def n22_HX : Nat := 0x8102040810204080
def n22_HY : Nat := 0x8020080200802000000000000000000
def n22_g : Nat := 0
def n22_B : Nat := 0
def n22_avS : List W := [(((0xc0300c0300c030000000000003f7e, 0x1ff0204081020408102), 0xc0300c0300dfc020408102040be7c), ((0, 0, 0), (false, 0))), (((0x701c0701c0701c00000007efdf8000, 0), 0x701c0701c0701c00000007efdf8000), ((0, 0, 0), (false, 1))), (((0x1806018060180600001fbf000000000, 0x7fc000408102040810204), 0x180601806067c600409ebd040810204), ((0, 0, 0), (false, 2))), (((0x20080200802008000fc000000000000, 0x7fdff00000183060c183060c18), 0x200805fd7f2008018cc60c183060c18), ((0, 0, 0), (false, 3))), (((0x4010040100401007e00000000000000, 0x7fdff000000000060c183060c183060), 0x3fcff40100401001ec183060c183060), ((0, 0, 0), (false, 4))), (((0x90240902409024000003f0001f8000, 0x1ff001ff001ff2a54a952a54a952a), 0x91db091db091db2a54aaa2a555152a), ((0, 0, 0), (false, 5))), (((0x5254952549525497e01f8000fc0007e, 0x7fc00000001020408102040810), 0x525492d949525496e21b8810dc4086e), ((0, 0, 0), (false, 6))), (((0x24892248922489200fc0007e0003f00, 0x7fc00000007fc004489122448912244), 0x5b492248925b49244751223a8911d44), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n22_chk : nodeCheck n22_dom n22_T 7 124 n22_AA n22_HX n22_HY n22_g n22_B n22_av [] n22_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n22_k0 : searchSubQ n22_AA n22_HX n22_HY n22_g n22_B 7 0 (toAvM n22_AA n22_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n22_k1 : searchSubQ n22_AA n22_HX n22_HY n22_g n22_B 7 1 n22_avS = false := by
  decide +kernel

theorem q22 : Sol n22_dom n22_T 7 1 (C n22_dom (n22_av.toFinset : Set Nat)) → False :=
  node_refute n22_dom n22_T 7 124 n22_AA n22_HX n22_HY n22_g n22_B n22_av [] n22_avS n22_chk (by simp) n22_k0 n22_k1

def n23_dom : Nat := 42540625920
def n23_T : Nat := 537808896
def n23_av : List Nat := [159744, 10223616, 654311424, 41875931136, 1090785280, 2181570560, 4363141120, 34905128960]
def n23_AA : Nat := 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe
def n23_HX : Nat := 0x40080100200400800
def n23_HY : Nat := 0x10204081020408102000000000000000000
def n23_g : Nat := 0
def n23_B : Nat := 0
def n23_avS : List W := [(((0x1c3870e1c3870e1c3800000001ffbff7fe, 0x1f80100200400801002), 0x1c3870e1c3870e1dc001002005ff3fe7fc), ((0, 0, 0), (false, 0))), (((0x60c183060c183060c0007feffc00000000, 0x7efc000600c0180300600c), 0x60c183060c184e9cc0067f2fe40300600c), ((0, 0, 0), (false, 1))), (((0x810204081020408103ff00000000000000, 0xfdfbf000000380700e01c038070), 0x81020407cf9f408103c70700e01c038070), ((0, 0, 0), (false, 2))), (((0, 0xfdfbf7e00000000003c0780f01e03c0780), 0xfdfbf7e00000000003c0780f01e03c0780), ((0, 0, 0), (false, 3))), (((0x24489122448912244800000ffc000007fe, 0x7e0003f0000004809012024048090), 0x244896c244b612244848090edc2404876e), ((0, 0, 0), (false, 4))), (((0x408102040810204080007fe00000000000, 0x3f0001f800001f89112224448891122), 0x4082f2041790204178916dc24448891122), ((0, 0, 0), (false, 5))), (((0x8102040810204081000000000003ff000, 0x1f8000fc00000fc012224448891122244), 0x9e8204f410204f41122244488912dd244), ((0, 0, 0), (false, 6))), (((0x912244891224489123ff000001ff800000, 0xfc00000000007e00020440881102204408), 0x6d2244891224369121fb408810fda04408), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n23_chk : nodeCheck n23_dom n23_T 6 137 n23_AA n23_HX n23_HY n23_g n23_B n23_av [] n23_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n23_k0 : searchSubQ n23_AA n23_HX n23_HY n23_g n23_B 6 0 (toAvM n23_AA n23_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n23_k1 : searchSubQ n23_AA n23_HX n23_HY n23_g n23_B 6 1 n23_avS = false := by
  decide +kernel

theorem q23 : Sol n23_dom n23_T 6 1 (C n23_dom (n23_av.toFinset : Set Nat)) → False :=
  node_refute n23_dom n23_T 6 137 n23_AA n23_HX n23_HY n23_g n23_B n23_av [] n23_avS n23_chk (by simp) n23_k0 n23_k1

def n24_dom : Nat := 42540468672
def n24_T : Nat := 537659776
def n24_av : List Nat := [2496, 10223616, 654311424, 41875931136, 1090781248, 2181562496, 4363124992, 34904999936]
def n24_AA : Nat := 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe
def n24_HX : Nat := 0x40080100200400800
def n24_HY : Nat := 0x10204081020408102000000000000000000
def n24_g : Nat := 0
def n24_B : Nat := 0
def n24_avS : List W := [(((0x1c3870e1c3870e1c3800000001ffbff7fe, 0x1f80100200400801002), 0x1c3870e1c3870e1dc001002005ff3fe7fc), ((0, 0, 0), (false, 0))), (((0x60c183060c183060c0007feffc00000000, 0x7efc000600c0180300600c), 0x60c183060c184e9cc0067f2fe40300600c), ((0, 0, 0), (false, 1))), (((0x810204081020408103ff00000000000000, 0xfdfbf000000380700e01c038070), 0x81020407cf9f408103c70700e01c038070), ((0, 0, 0), (false, 2))), (((0, 0xfdfbf7e00000000003c0780f01e03c0780), 0xfdfbf7e00000000003c0780f01e03c0780), ((0, 0, 0), (false, 3))), (((0x20408102040810204000000ffc00000000, 0x7e0003f0001f84909212424849092), 0x204086e204371021b849092ed824849092), ((0, 0, 0), (false, 4))), (((0x448912244891224488007fe000000007fe, 0x3f0001f800000009012024048090120), 0x448ae2245711224488906de240480906de), ((0, 0, 0), (false, 5))), (((0x8102040810204081000000000003ff000, 0x1f8000fc00000fc012224448891122244), 0x9e8204f410204f41122244488912dd244), ((0, 0, 0), (false, 6))), (((0x912244891224489123ff000001ff800000, 0xfc00000000007e00020440881102204408), 0x6d2244891224369121fb408810fda04408), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n24_chk : nodeCheck n24_dom n24_T 6 137 n24_AA n24_HX n24_HY n24_g n24_B n24_av [] n24_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n24_k0 : searchSubQ n24_AA n24_HX n24_HY n24_g n24_B 6 0 (toAvM n24_AA n24_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n24_k1 : searchSubQ n24_AA n24_HX n24_HY n24_g n24_B 6 1 n24_avS = false := by
  decide +kernel

theorem q24 : Sol n24_dom n24_T 6 1 (C n24_dom (n24_av.toFinset : Set Nat)) → False :=
  node_refute n24_dom n24_T 6 137 n24_AA n24_HX n24_HY n24_g n24_B n24_av [] n24_avS n24_chk (by simp) n24_k0 n24_k1

def n25_dom : Nat := 42530404800
def n25_T : Nat := 537024896
def n25_av : List Nat := [2496, 159744, 654311424, 41875931136, 1090523200, 2181046400, 4362092800, 34896742400]
def n25_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n25_HX : Nat := 0x401004010040100400
def n25_HY : Nat := 0x404040404040404040000000000000000000
def n25_g : Nat := 0
def n25_B : Nat := 0
def n25_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000, 0x3f80004010040100401004), 0x1c1c1c1c1c1c1c239c004febfafe80401004), ((0, 0, 0), (false, 1))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf80000380e0380e0380e038), 0x202020201f9f9fa0203c60e0380e0380e038), ((0, 0, 0), (false, 2))), (((0, 0x3fbfbfbf80000000003c0f03c0f03c0f03c0), 0x3fbfbfbf80000000003c0f03c0f03c0f03c0), ((0, 0, 0), (false, 3))), (((0x4040404040404040400000000ff80000000, 0x3f80003f803f84a1284a1284a1284a), 0x404043b84043b843b84a1284aed04a1284a), ((0, 0, 0), (false, 4))), (((0x80808080808080808000000000000003fe, 0x3f80003f803f80094250942509425094), 0x80bf0080bf00bf0089425094250942536a), ((0, 0, 0), (false, 5))), (((0x90909090909090909000003fe00000ff800, 0x3f80003f80000000120481204812048120), 0x93689093689090909120482de48120b7920), ((0, 0, 0), (false, 6))), (((0x3232323232323232323feff800003fe00000, 0x3f8000000000000000200802008020080200), 0xdb2323232323232321fe7fa00801fe80200), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n25_chk : nodeCheck n25_dom n25_T 6 143 n25_AA n25_HX n25_HY n25_g n25_B n25_av [] n25_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n25_k0 : searchSubQ n25_AA n25_HX n25_HY n25_g n25_B 6 0 (toAvM n25_AA n25_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n25_k1 : searchSubQ n25_AA n25_HX n25_HY n25_g n25_B 6 1 n25_avS = false := by
  decide +kernel

theorem q25 : Sol n25_dom n25_T 6 1 (C n25_dom (n25_av.toFinset : Set Nat)) → False :=
  node_refute n25_dom n25_T 6 143 n25_AA n25_HX n25_HY n25_g n25_B n25_av [] n25_avS n25_chk (by simp) n25_k0 n25_k1

def n26_dom : Nat := 41449843072
def n26_T : Nat := 537545088
def n26_av : List Nat := [2432, 155648, 9961472, 637534208, 40802189312, 2181570688, 4363141376, 34905131008]
def n26_AA : Nat := 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe
def n26_HX : Nat := 0x8040201008040200
def n26_HY : Nat := 0x80808080808080800000000000000000
def n26_g : Nat := 0
def n26_B : Nat := 0
def n26_avS : List W := [(((0x7070707070707070000000007fbfdfe, 0), 0x7070707070707070000000007fbfdfe), ((0, 0, 0), (false, 0))), (((0x181818181818181800001feff0000000, 0x7f0080402010080402), 0x181818181818186700805fcfe0080402), ((0, 0, 0), (false, 1))), (((0x2020202020202020003fc00000000000, 0x7f7f00030180c06030180c), 0x20202020205f5f20033e40c06030180c), ((0, 0, 0), (false, 2))), (((0x40404040404040407f80000000000000, 0x7f7f0000000c06030180c06030), 0x4040403f3f4040407386030180c06030), ((0, 0, 0), (false, 3))), (((0, 0x7f7f7f000000000070381c0e070381c0), 0x7f7f7f000000000070381c0e070381c0), ((0, 0, 0), (false, 4))), (((0x2121212121212121003fc000000001fe, 0x7f007f00007f148a45229148a452), 0x21215e215e21215e14b585229148a5ac), ((0, 0, 0), (false, 5))), (((0xa0a0a0a0a0a0a0a0000000ff003fc00, 0x7f007f00007f0029148a45229148a4), 0xa750a750a0a750a29148a4ad292b4a4), ((0, 0, 0), (false, 6))), (((0x54545454545454547f801fe007f80000, 0x7f000000007f00004221108844221108), 0x2b545454542b54543da10f6843da1108), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n26_chk : nodeCheck n26_dom n26_T 6 128 n26_AA n26_HX n26_HY n26_g n26_B n26_av [] n26_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n26_k0 : searchSubQ n26_AA n26_HX n26_HY n26_g n26_B 6 0 (toAvM n26_AA n26_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n26_k1 : searchSubQ n26_AA n26_HX n26_HY n26_g n26_B 6 1 n26_avS = false := by
  decide +kernel

theorem q26 : Sol n26_dom n26_T 6 1 (C n26_dom (n26_av.toFinset : Set Nat)) → False :=
  node_refute n26_dom n26_T 6 128 n26_AA n26_HX n26_HY n26_g n26_B n26_av [] n26_avS n26_chk (by simp) n26_k0 n26_k1

def n27_dom : Nat := 40359057728
def n27_T : Nat := 537286912
def n27_av : List Nat := [2368, 151552, 9699328, 620756992, 39728447488, 1090785344, 4363141376, 34905131008]
def n27_AA : Nat := 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe
def n27_HX : Nat := 0x8040201008040200
def n27_HY : Nat := 0x80808080808080800000000000000000
def n27_g : Nat := 0
def n27_B : Nat := 0
def n27_avS : List W := [(((0x303030303030303000000000003fdfe, 0x7f0080402010080402), 0x30303030303037c00804020100bf9fc), ((0, 0, 0), (false, 0))), (((0x1c1c1c1c1c1c1c1c00001feff7f80000, 0), 0x1c1c1c1c1c1c1c1c00001feff7f80000), ((0, 0, 0), (false, 1))), (((0x2020202020202020003fc00000000000, 0x7f7f00030180c06030180c), 0x20202020205f5f20033e40c06030180c), ((0, 0, 0), (false, 2))), (((0x40404040404040407f80000000000000, 0x7f7f0000000c06030180c06030), 0x4040403f3f4040407386030180c06030), ((0, 0, 0), (false, 3))), (((0, 0x7f7f7f000000000070381c0e070381c0), 0x7f7f7f000000000070381c0e070381c0), ((0, 0, 0), (false, 4))), (((0x2424242424242424003fc00007f80000, 0x7f007f00007f148a45229148a452), 0x24245b245b24245b14b5852296b0a452), ((0, 0, 0), (false, 5))), (((0x9090909090909090000000ff00001fe, 0x7f007f00007f0029148a45229148a4), 0x97609760909760929148a4ad291495a), ((0, 0, 0), (false, 6))), (((0x52525252525252527f801fe00003fc00, 0x7f000000007f00004221108844221108), 0x2d525252522d52523da10f684421ed08), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n27_chk : nodeCheck n27_dom n27_T 6 128 n27_AA n27_HX n27_HY n27_g n27_B n27_av [] n27_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n27_k0 : searchSubQ n27_AA n27_HX n27_HY n27_g n27_B 6 0 (toAvM n27_AA n27_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n27_k1 : searchSubQ n27_AA n27_HX n27_HY n27_g n27_B 6 1 n27_avS = false := by
  decide +kernel

theorem q27 : Sol n27_dom n27_T 6 1 (C n27_dom (n27_av.toFinset : Set Nat)) → False :=
  node_refute n27_dom n27_T 6 128 n27_AA n27_HX n27_HY n27_g n27_B n27_av [] n27_avS n27_chk (by simp) n27_k0 n27_k1

def n28_dom : Nat := 38177487040
def n28_T : Nat := 537794688
def n28_av : List Nat := [2240, 143360, 9175040, 587202560, 37580963840, 1090785344, 2181570688, 34905131008]
def n28_AA : Nat := 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe
def n28_HX : Nat := 0x8040201008040200
def n28_HY : Nat := 0x80808080808080800000000000000000
def n28_g : Nat := 0
def n28_B : Nat := 0
def n28_avS : List W := [(((0x303030303030303000000000003fdfe, 0x7f0080402010080402), 0x30303030303037c00804020100bf9fc), ((0, 0, 0), (false, 0))), (((0xc0c0c0c0c0c0c0c0000000ff7f80000, 0x7f000100804020100804), 0xc0c0c0c0c0c730c0100804fd7e80804), ((0, 0, 0), (false, 1))), (((0x3030303030303030003fdfe000000000, 0x7f00000201008040201008), 0x30303030304f3030023edf6040201008), ((0, 0, 0), (false, 2))), (((0x40404040404040407f80000000000000, 0x7f7f0000000c06030180c06030), 0x4040403f3f4040407386030180c06030), ((0, 0, 0), (false, 3))), (((0, 0x7f7f7f000000000070381c0e070381c0), 0x7f7f7f000000000070381c0e070381c0), ((0, 0, 0), (false, 4))), (((0x141414141414141400001fe007f80000, 0x7f007f00007f148a45229148a452), 0x14146b146b14146b148a5ac296b0a452), ((0, 0, 0), (false, 5))), (((0x2121212121212121003fc000000001fe, 0x7f007f00007f0029148a45229148a4), 0x215e215e21215e21292b4a452291495a), ((0, 0, 0), (false, 6))), (((0x4a4a4a4a4a4a4a4a7f80000ff003fc00, 0x7f000000007f00004221108844221108), 0x354a4a4a4a354a4a3da11087b421ed08), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n28_chk : nodeCheck n28_dom n28_T 7 128 n28_AA n28_HX n28_HY n28_g n28_B n28_av [] n28_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n28_k0 : searchSubQ n28_AA n28_HX n28_HY n28_g n28_B 7 0 (toAvM n28_AA n28_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n28_k1 : searchSubQ n28_AA n28_HX n28_HY n28_g n28_B 7 1 n28_avS = false := by
  decide +kernel

theorem q28 : Sol n28_dom n28_T 7 1 (C n28_dom (n28_av.toFinset : Set Nat)) → False :=
  node_refute n28_dom n28_T 7 128 n28_AA n28_HX n28_HY n28_g n28_B n28_av [] n28_avS n28_chk (by simp) n28_k0 n28_k1

def n29_dom : Nat := 29451202560
def n29_T : Nat := 8592920576
def n29_av : List Nat := [110592, 7077888, 452984832, 28991029248, 1090785280, 2181570560, 8726282240, 17452564480]
def n29_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n29_HX : Nat := 0x401004010040100400
def n29_HY : Nat := 0x404040404040404040000000000000000000
def n29_g : Nat := 0
def n29_B : Nat := 0
def n29_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000, 0x3f80004010040100401004), 0x1c1c1c1c1c1c1c239c004febfafe80401004), ((0, 0, 0), (false, 1))), (((0, 0x3fbfbfbf80000781e0781e0781e078), 0x3fbfbfbf80000781e0781e0781e078), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4848484848484848480000000ff800003fe, 0x3f8000003f8000088220882208822088), 0x484bb048484bb048488822088dd88822376), ((0, 0, 0), (false, 4))), (((0x80808080808080808000003fe0000000000, 0x3f8000003f80003f912449124491244912), 0x8378808083788083791244aec4491244912), ((0, 0, 0), (false, 5))), (((0x3131313131313131313feff80000000ff800, 0x3f80000000020080200802008020), 0x313131310eb13131313def782008020f7820), ((0, 0, 0), (false, 6))), (((0x2020202020202020200000000003fe00000, 0x3f80003f8000003f80244912449124491244), 0x3d82023d8202023d8224491244911ba91244), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n29_chk : nodeCheck n29_dom n29_T 6 143 n29_AA n29_HX n29_HY n29_g n29_B n29_av [] n29_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n29_k0 : searchSubQ n29_AA n29_HX n29_HY n29_g n29_B 6 0 (toAvM n29_AA n29_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n29_k1 : searchSubQ n29_AA n29_HX n29_HY n29_g n29_B 6 1 n29_avS = false := by
  decide +kernel

theorem q29 : Sol n29_dom n29_T 6 1 (C n29_dom (n29_av.toFinset : Set Nat)) → False :=
  node_refute n29_dom n29_T 6 143 n29_AA n29_HX n29_HY n29_g n29_B n29_av [] n29_avS n29_chk (by simp) n29_k0 n29_k1

def n30_dom : Nat := 16357848000
def n30_T : Nat := 8589988736
def n30_av : List Nat := [960, 61440, 251658240, 16106127360, 1090523200, 2181046400, 4362092800, 8724185600]
def n30_AA : Nat := 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe
def n30_HX : Nat := 0x401004010040100400
def n30_HY : Nat := 0x404040404040404040000000000000000000
def n30_g : Nat := 0
def n30_B : Nat := 0
def n30_avS : List W := [(((0x3838383838383838380000000003feffbfe, 0x3f802008020080200802), 0x383838383838383bc0020080200bfcff3fc), ((0, 0, 0), (false, 0))), (((0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000, 0x3f80004010040100401004), 0x1c1c1c1c1c1c1c239c004febfafe80401004), ((0, 0, 0), (false, 1))), (((0, 0x3fbfbfbf80000781e0781e0781e078), 0x3fbfbfbf80000781e0781e0781e078), ((0, 0, 0), (false, 2))), (((0x2020202020202020203fe000000000000000, 0x3fbfbf800000000000380e0380e0380e0380), 0x1f9f9fa0202020202007ee0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4040404040404040400000000ff80000000, 0x3f8000003f803f88a2288a2288a2288a), 0x4043b8404043b843b88a2288add08a2288a), ((0, 0, 0), (false, 4))), (((0x80808080808080808000000000000003fe, 0x3f8000003f803f80114451144511445114), 0xbf008080bf00bf009144511445114452ea), ((0, 0, 0), (false, 5))), (((0x90909090909090909000003fe00000ff800, 0x3f8000003f80000000220882208822088220), 0x368909093689090909220881de8822077a20), ((0, 0, 0), (false, 6))), (((0x3232323232323232323feff800003fe00000, 0x3f8000000000040100401004010040), 0x3232320db2323232323beef840103be10040), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n30_chk : nodeCheck n30_dom n30_T 6 143 n30_AA n30_HX n30_HY n30_g n30_B n30_av [] n30_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n30_k0 : searchSubQ n30_AA n30_HX n30_HY n30_g n30_B 6 0 (toAvM n30_AA n30_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n30_k1 : searchSubQ n30_AA n30_HX n30_HY n30_g n30_B 6 1 n30_avS = false := by
  decide +kernel

theorem q30 : Sol n30_dom n30_T 6 1 (C n30_dom (n30_av.toFinset : Set Nat)) → False :=
  node_refute n30_dom n30_T 6 143 n30_AA n30_HX n30_HY n30_g n30_B n30_av [] n30_avS n30_chk (by simp) n30_k0 n30_k1

def n31_dom : Nat := 16110121920
def n31_T : Nat := 8592872320
def n31_av : List Nat := [960, 61440, 3932160, 16106127360, 1074008128, 2148016256, 4296032512, 8592065024]
def n31_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n31_HX : Nat := 0x408102040810204080
def n31_HY : Nat := 0x10020040080100200000000000000000000
def n31_g : Nat := 0
def n31_B : Nat := 0
def n31_avS : List W := [(((0x1c0380700e01c038000000000001fbf7e, 0x1ff810204081020408102), 0x1c0380700e01dfc0102040810205f3e7c), ((0, 0, 0), (false, 0))), (((0xe01c0380700e01c00000003f7efc00000, 0xffc00020408102040810204), 0xe01c038070f1c1c02040813d7af410204), ((0, 0, 0), (false, 1))), (((0x700e01c0380700e0007efdf80000000000, 0x7fe00000040810204081020408), 0x700e01c047e700e00476edd84081020408), ((0, 0, 0), (false, 2))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 3))), (((0x1202404809012024000001f8000fc00000, 0x3ff000001ff891224489122448912), 0x120243b7090121db891225b0912d848912), ((0, 0, 0), (false, 4))), (((0x20440881102204408000fc00000000007e, 0x1ff800000ffc00122448912244891224), 0x205bf081102df8409224b491224489125a), ((0, 0, 0), (false, 5))), (((0x4809012024048090000000007e0003f00, 0xffc000007fe00000244891224489122448), 0xfb4090127da04809244891224369121b48), ((0, 0, 0), (false, 6))), (((0xc9192324648c91923f7e0003f0001f8000, 0), 0xc9192324648c91923f7e0003f0001f8000), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n31_chk : nodeCheck n31_dom n31_T 7 137 n31_AA n31_HX n31_HY n31_g n31_B n31_av [] n31_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n31_k0 : searchSubQ n31_AA n31_HX n31_HY n31_g n31_B 7 0 (toAvM n31_AA n31_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n31_k1 : searchSubQ n31_AA n31_HX n31_HY n31_g n31_B 7 1 n31_avS = false := by
  decide +kernel

theorem q31 : Sol n31_dom n31_T 7 1 (C n31_dom (n31_av.toFinset : Set Nat)) → False :=
  node_refute n31_dom n31_T 7 137 n31_AA n31_HX n31_HY n31_g n31_B n31_av [] n31_avS n31_chk (by simp) n31_k0 n31_k1

def n32_dom : Nat := 255652800
def n32_T : Nat := 2937728
def n32_av : List Nat := [960, 61440, 3932160, 251658240, 17043520, 34087040, 68174080, 136348160]
def n32_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n32_HX : Nat := 0x1010101010101010100
def n32_HY : Nat := 0x401004010040100400000000000000000000
def n32_g : Nat := 0
def n32_B : Nat := 0
def n32_avS : List W := [(((0xe0380e0380e0380e000000000000fefefe, 0x3fe020202020202020202), 0xe0380e0380e03bf0020202020202fcfcfc), ((0, 0, 0), (false, 0))), (((0x701c0701c0701c070000000fefefe000000, 0xff800040404040404040404), 0x701c0701c070e3870040404fafafa040404), ((0, 0, 0), (false, 1))), (((0x380e0380e0380e0380fefefe000000000000, 0x3fe00000080808080808080808), 0x380e0380e007ee0380f6f6f6080808080808), ((0, 0, 0), (false, 2))), (((0, 0x3feffbfeff80000000f0f0f0f0f0f0f0f0f0), 0x3feffbfeff80000000f0f0f0f0f0f0f0f0f0), ((0, 0, 0), (false, 3))), (((0x902409024090240900000fe0000fe000000, 0xff800003fe121212121212121212), 0x9024090db8902436e1212ec1212ec121212), ((0, 0, 0), (false, 4))), (((0x10240902409024090200fe000000000000fe, 0x3fe00000ff800242424242424242424), 0x10240afc40902bf10224da242424242424da), ((0, 0, 0), (false, 5))), (((0x2409024090240902400000000fe0000fe00, 0xff800003fe00000484848484848484848), 0x24f6824093da0902448484848b64848b648), ((0, 0, 0), (false, 6))), (((0x248922489224892248fe0000fe0000fe0000, 0x3fe000000000000000808080808080808080), 0x1b69224892248922487e80807e80807e8080), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n32_chk : nodeCheck n32_dom n32_T 6 143 n32_AA n32_HX n32_HY n32_g n32_B n32_av [] n32_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n32_k0 : searchSubQ n32_AA n32_HX n32_HY n32_g n32_B 6 0 (toAvM n32_AA n32_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n32_k1 : searchSubQ n32_AA n32_HX n32_HY n32_g n32_B 6 1 n32_avS = false := by
  decide +kernel

theorem q32 : Sol n32_dom n32_T 6 1 (C n32_dom (n32_av.toFinset : Set Nat)) → False :=
  node_refute n32_dom n32_T 6 143 n32_AA n32_HX n32_HY n32_g n32_B n32_av [] n32_avS n32_chk (by simp) n32_k0 n32_k1

def n33_dom : Nat := 11998638784
def n33_T : Nat := 8592855680
def n33_av : List Nat := [704, 45056, 2883584, 184549376, 11811160064, 1090785344, 2181570688, 8726282752]
def n33_AA : Nat := 0x7fbfdfeff7fbfdfefefefefefefefefe
def n33_HX : Nat := 0x10101010101010100
def n33_HY : Nat := 0x80402010080402000000000000000000
def n33_g : Nat := 0
def n33_B : Nat := 0
def n33_avS : List W := [(((0x180c06030180c06000000000000fefe, 0x1fe0202020202020202), 0x180c06030180df8020202020202fcfc), ((0, 0, 0), (false, 0))), (((0x6030180c060301800000000fefe0000, 0x3fc000404040404040404), 0x6030180c063cc1804040404fafa0404), ((0, 0, 0), (false, 1))), (((0x381c0e070381c0e000fefefe00000000, 0), 0x381c0e070381c0e000fefefe00000000), ((0, 0, 0), (false, 2))), (((0, 0x1feff7f800003838383838383838), 0x1feff7f800003838383838383838), ((0, 0, 0), (false, 3))), (((0x4020100804020100fe00000000000000, 0x7fbfc00000000000c0c0c0c0c0c0c0c0), 0x3f9fd008040201003ec0c0c0c0c0c0c0), ((0, 0, 0), (false, 4))), (((0xa05028140a05028000000fe00fe0000, 0x3fc00007f801fe4a4a4a4a4a4a4a4a), 0xa3ac281475851d64a4a4ab44ab44a4a), ((0, 0, 0), (false, 5))), (((0x10884422110884420000fe00000000fe, 0x7f80000ff003fc009494949494949494), 0x6f08442de10b784294946a949494946a), ((0, 0, 0), (false, 6))), (((0x6532994ca6532994fefe0000fe00fe00, 0x1fe0000000002020202020202020), 0x653286aca6532994dede2020de20de20), ((0, 0, 0), (false, 7)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n33_chk : nodeCheck n33_dom n33_T 6 128 n33_AA n33_HX n33_HY n33_g n33_B n33_av [] n33_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n33_k0 : searchSubQ n33_AA n33_HX n33_HY n33_g n33_B 6 0 (toAvM n33_AA n33_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n33_k1 : searchSubQ n33_AA n33_HX n33_HY n33_g n33_B 6 1 n33_avS = false := by
  decide +kernel

theorem q33 : Sol n33_dom n33_T 6 1 (C n33_dom (n33_av.toFinset : Set Nat)) → False :=
  node_refute n33_dom n33_T 6 128 n33_AA n33_HX n33_HY n33_g n33_B n33_av [] n33_avS n33_chk (by simp) n33_k0 n33_k1

def n34_dom : Nat := 51254590400
def n34_T : Nat := 9126992768
def n34_av : List Nat := [3008, 192512, 788529152, 50465865728, 1090523200, 2181046400, 4362092800, 8724185600, 34896742400]
def n34_AA : Nat := 0xffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
def n34_HX : Nat := 0x4008010020040080100200400800
def n34_HY : Nat := 0x10020040080100200400801002000000000000000000000000000000
def n34_g : Nat := 0x1084210
def n34_B : Nat := 0x118c630
def n34_avS : List W := [(((0x3c0780f01e03c0780f01e03c0780000000000000000ffdffbff7fe, 0x1ff8010020040080100200400801002), 0x3c0780f01e03c0780f01e03df800100200400801002ff9ff3fe7fc), ((0, 0, 0), (false, 0))), (((0x3c0780f01e03c0780f01e03c078000000ffdffbff7fe00000000000, 0xffc000020040080100200400801002004), 0x3c0780f01e03c0780f01e0c3c78002004ff5febfd7fa00801002004), ((0, 0, 0), (false, 1))), (((0x4008010020040080100200400800007fe0000000000000000000000, 0xffdffbff7fe0000003c0780f01e03c0780f01e03c078), 0x40080100200bfd7faff5fe4008003c7860f01e03c0780f01e03c078), ((0, 0, 0), (false, 2))), (((0x8010020040080100200400801003ff0000000000000000000000000, 0xffdffbff7fe00000000000000003c0780f01e03c0780f01e03c0780), 0x7fcff9ff3fe801002004008010003f780f01e03c0780f01e03c0780), ((0, 0, 0), (false, 3))), (((0x40080100200400801002004008000000000000007fe00000000000, 0x7fe000000007fe001ff84508a1142284508a1142284508a), 0x40080107de040080107de041f784508a114228457741142284508a), ((32, 0, 32), (false, 4))), (((0x400801002004008010020040080000000000000000000000007fe, 0x3ff000000003ff000ffc0008a1142284508a1142284508a114), 0x400bfe00200400bfe002ff80088a1142284508a1142284508a6ea), ((0x400, 0, 0x400), (false, 5))), (((0x88110220440881102204408811000000000003ff000000003ff000, 0x1ff800000001ff800000000001102204408811022044088110220), 0x89ee822044089ee82204408811110220440882ef220440882ef220), ((1, 0, 1), (false, 6))), (((0x9112224448891122244488911223ff000001ff800000001ff800000, 0xffc00000000000000200400801002004008010020040), 0x911222444886ed22244488911223df040081ef820040081ef820040), ((0x8000, 0, 0x8000), (false, 7))), (((0x620c4188310620c4188310620c40007feffc00000000ffc00000000, 0xffc0000000000000000000000002004008010020040080100200400), 0x9dcc4188310620c4188310620c42003fe7fd002004007fd00200400), ((0x100000, 0, 0x100000), (false, 8)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n34_chk : nodeCheck n34_dom n34_T 8 221 n34_AA n34_HX n34_HY n34_g n34_B n34_av [(n18_dom, n18_T, 8, n18_av), (n10_dom, n10_T, 7, n10_av), (n14_dom, n14_T, 7, n14_av), (n25_dom, n25_T, 7, n25_av), (n30_dom, n30_T, 7, n30_av)] n34_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n34_k0 : searchSubQ n34_AA n34_HX n34_HY n34_g n34_B 8 0 (toAvM n34_AA n34_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n34_k1 : searchSubQ n34_AA n34_HX n34_HY n34_g n34_B 8 1 n34_avS = false := by
  decide +kernel

theorem q34 : Sol n34_dom n34_T 8 1 (C n34_dom (n34_av.toFinset : Set Nat)) → False :=
  node_refute n34_dom n34_T 8 221 n34_AA n34_HX n34_HY n34_g n34_B n34_av [(n18_dom, n18_T, 8, n18_av), (n10_dom, n10_T, 7, n10_av), (n14_dom, n14_T, 7, n14_av), (n25_dom, n25_T, 7, n25_av), (n30_dom, n30_T, 7, n30_av)] n34_avS n34_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl; exacts [q18, q10, q14, q25, q30]) n34_k0 n34_k1

def n35_dom : Nat := 46903769792
def n35_T : Nat := 9129859712
def n35_av : List Nat := [2752, 176128, 11272192, 721420288, 46170898432, 1090785344, 2181570688, 8726282752, 34905131008]
def n35_AA : Nat := 0x3ffbffbffbffbffbffbffbffbffbfeffbfeffbfeffbfeffbfeffbfe
def n35_HX : Nat := 0x4010040100401004010040100400
def n35_HY : Nat := 0x4004004004004004004004004000000000000000000000000000000
def n35_g : Nat := 0x108421084210
def n35_B : Nat := 0x128c6318c631
def n35_avS : List W := [(((0x3803803803803803803803803800000000000000000003feffbfe, 0x3ff8020080200802008020080200802), 0x3803803803803803803803bfc00200802008020080200bfcff3fc), ((32, 0, 32), (false, 0))), (((0x1c01c01c01c01c01c01c01c01c0000000000000ffbfeff80000000, 0x3ff8000040100401004010040100401004), 0x1c01c01c01c01c01c01c3e381c0040100401004febfafe80401004), ((0x400, 0, 0x400), (false, 1))), (((0xe00e00e00e00e00e00e00e00e0000003feffbfe000000000000000, 0x3ff8000000080200802008020080200802008), 0xe00e00e00e00e00e031f8e00e0008023f6fdbf6020080200802008), ((0x8000, 0, 0x8000), (false, 2))), (((0x100100100100100100100100100000ff80000000000000000000000, 0x3ffbffbff8000000000701c0701c0701c0701c0701c070), 0x1001001002ffaffaff900100100070e38701c0701c0701c0701c070), ((0x800000000, 0, 0x800000000), (false, 3))), (((0x2002002002002002002002002003fe0000000000000000000000000, 0x3ffbffbff800000000000000000380e0380e0380e0380e0380e0380), 0x1ff9ff9ffa0020020020020020007ee0380e0380e0380e0380e0380), ((0x40000000, 0, 0x40000000), (false, 4))), (((0x2402402402402402402402402400000000003fe00000ff80000000, 0x3ff8000003ff8000003ff8922489224892248922489224892), 0x240243db8240243db8240243db8922489224b6c24892db09224892), ((0x2000000, 0, 0x2000000), (false, 5))), (((0x4084084084084084084084084080000000ff8000000000000003fe, 0x3ff8000003ff8000003ff8001244912449124491244912449124), 0x40bbf040840bbf040840bbf04092449124b69244912449124492da), ((0x100000, 0, 0x100000), (false, 6))), (((0x2892892892892892892892892893fe003fe00000003fe00000ff800, 0x3ff8000000000000000401004010040100401004010040), 0x289289289176a892892892892893be103be10040103be10040ef840), ((1, 0, 1), (false, 7))), (((0x112112112112112112112112112000ff80000000ff800003fe00000, 0x3ff8000000000000003ff8000002088220882208822088220882208), 0x2ed9121121121121122ed9121122087da08822087da08821f682208), ((0x10000000000, 0, 0x10000000000), (false, 8)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n35_chk : nodeCheck n35_dom n35_T 9 219 n35_AA n35_HX n35_HY n35_g n35_B n35_av [(n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n18_dom, n18_T, 8, n18_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n33_dom, n33_T, 7, n33_av)] n35_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n35_k0 : searchSubQ n35_AA n35_HX n35_HY n35_g n35_B 9 0 (toAvM n35_AA n35_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n35_k1 : searchSubQ n35_AA n35_HX n35_HY n35_g n35_B 9 1 n35_avS = false := by
  decide +kernel

theorem q35 : Sol n35_dom n35_T 9 1 (C n35_dom (n35_av.toFinset : Set Nat)) → False :=
  node_refute n35_dom n35_T 9 219 n35_AA n35_HX n35_HY n35_g n35_B n35_av [(n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n18_dom, n18_T, 8, n18_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n33_dom, n33_T, 7, n33_av)] n35_avS n35_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q28, q16, q17, q18, q22, q21, q20, q19, q33]) n35_k0 n35_k1

def n36_dom : Nat := 42540628416
def n36_T : Nat := 537811328
def n36_av : List Nat := [2496, 159744, 10223616, 654311424, 41875931136, 1090785344, 2181570688, 4363141376, 34905131008]
def n36_AA : Nat := 0x3feffbfeffbfeffbfeffbfeffbfeffeffeffeffeffeffeffeffeffe
def n36_HX : Nat := 0x1001001001001001001001001000
def n36_HY : Nat := 0x4010040100401004010040100400000000000000000000000000000
def n36_g : Nat := 0x21084210
def n36_B : Nat := 0x2318c630
def n36_avS : List W := [(((0xe0380e0380e0380e0380e0380e000000000000000000ffeffeffe, 0x3fe002002002002002002002002002), 0xe0380e0380e0380e0380e03bf0002002002002002002ffcffcffc), ((0x8000, 0, 0x8000), (false, 0))), (((0x701c0701c0701c0701c0701c070000000000ffeffeffe000000000, 0xff800004004004004004004004004004), 0x701c0701c0701c0701c070e3870004004004ffaffaffa004004004), ((0x100000, 0, 0x100000), (false, 1))), (((0x1806018060180601806018060180000ffeffe000000000000000000, 0xffbfe00000018018018018018018018018018), 0x1806018060180601809fa7e60180018fe6fe6018018018018018018), ((0x2000000, 0, 0x2000000), (false, 2))), (((0x2008020080200802008020080200ffe000000000000000000000000, 0x3feffbfe00000000000e00e00e00e00e00e00e00e00e0), 0x20080200801fe7f9fe8020080200f1e0e00e00e00e00e00e00e00e0), ((0, 0, 0), (false, 3))), (((0, 0x3feffbfeff800000000000000000f00f00f00f00f00f00f00f00f00), 0x3feffbfeff800000000000000000f00f00f00f00f00f00f00f00f00), ((0, 0, 0), (false, 4))), (((0x902409024090240902409024090000000ffe000000ffe000000000, 0xff800003fe00000003fe122122122122122122122122122), 0x9024090db8902436e240902436e122122edc122122edc122122122), ((32, 0, 32), (false, 5))), (((0x1024090240902409024090240902000ffe000000000000000000ffe, 0x3fe00000ff80000000ff800244244244244244244244244244), 0x10240afc40902bf10240902bf102244dba244244244244244244dba), ((0x400, 0, 0x400), (false, 6))), (((0x240902409024090240902409024000000000000ffe000000ffe000, 0xff800003fe00000003fe00000488488488488488488488488488), 0x24f6824093da09024093da09024488488488488b76488488b76488), ((1, 0, 1), (false, 7))), (((0x2489224892248922489224892248ffe000000ffe000000ffe000000, 0x3fe000000000000000ff80000000810810810810810810810810810), 0x1b69224892248922486da48922487ee8108107ee8108107ee810810), ((0, 0, 0), (false, 8)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n36_chk : nodeCheck n36_dom n36_T 8 219 n36_AA n36_HX n36_HY n36_g n36_B n36_av [(n28_dom, n28_T, 8, n28_av), (n26_dom, n26_T, 7, n26_av), (n27_dom, n27_T, 7, n27_av), (n23_dom, n23_T, 7, n23_av), (n24_dom, n24_T, 7, n24_av), (n25_dom, n25_T, 7, n25_av)] n36_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n36_k0 : searchSubQ n36_AA n36_HX n36_HY n36_g n36_B 8 0 (toAvM n36_AA n36_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n36_k1 : searchSubQ n36_AA n36_HX n36_HY n36_g n36_B 8 1 n36_avS = false := by
  decide +kernel

theorem q36 : Sol n36_dom n36_T 8 1 (C n36_dom (n36_av.toFinset : Set Nat)) → False :=
  node_refute n36_dom n36_T 8 219 n36_AA n36_HX n36_HY n36_g n36_B n36_av [(n28_dom, n28_T, 8, n28_av), (n26_dom, n26_T, 7, n26_av), (n27_dom, n27_T, 7, n27_av), (n23_dom, n23_T, 7, n23_av), (n24_dom, n24_T, 7, n24_av), (n25_dom, n25_T, 7, n25_av)] n36_avS n36_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl; exacts [q28, q26, q27, q23, q24, q25]) n36_k0 n36_k1

def n37_dom : Nat := 16361780160
def n37_T : Nat := 8592872320
def n37_av : List Nat := [960, 61440, 3932160, 251658240, 16106127360, 1090785344, 2181570688, 4363141376, 8726282752]
def n37_AA : Nat := 0xffdffbff7feffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
def n37_HX : Nat := 0x4008010020040080100200400800
def n37_HY : Nat := 0x10020040080100200400801002000000000000000000000000000000
def n37_g : Nat := 0x84210
def n37_B : Nat := 0x8c630
def n37_avS : List W := [(((0x1c0380700e01c0380700e01c0380000000000000000001ffbff7fe, 0x1ff8010020040080100200400801002), 0x1c0380700e01c0380700e01dfc00100200400801002005ff3fe7fc), ((0, 0, 0), (false, 0))), (((0xe01c0380700e01c0380700e01c000000000003ff7feffc00000000, 0xffc000020040080100200400801002004), 0xe01c0380700e01c038070f1c1c002004008013fd7faff401002004), ((0, 0, 0), (false, 1))), (((0x700e01c0380700e01c0380700e00007feffdff80000000000000000, 0x7fe000000040080100200400801002004008), 0x700e01c0380700e01c047e700e00047f6fedfd80400801002004008), ((0x8000, 0, 0x8000), (false, 2))), (((0, 0x7feffdffbff000000000780f01e03c0780f01e03c0780f0), 0x7feffdffbff000000000780f01e03c0780f01e03c0780f0), ((1, 0, 1), (false, 3))), (((0x8010020040080100200400801003ff0000000000000000000000000, 0xffdffbff0000000000000000000380700e01c0380700e01c0380700), 0x7fcff9ff400801002004008010007f700e01c0380700e01c0380700), ((32, 0, 32), (false, 4))), (((0x120240480901202404809012024000000001ff800000ffc00000000, 0x3ff000000003ff000001ff8891122244488911222444889112), 0x120243b7090120243b7090121db889112225bb089112dd844889112), ((0, 0, 0), (false, 5))), (((0x204408811022044088110220440800000ffc00000000000000007fe, 0x1ff800000001ff800000ffc001122244488911222444889112224), 0x205bf081102205bf081102df840912224bb489112224448891125da), ((0, 0, 0), (false, 6))), (((0x48090120240480901202404809000000000000007fe000003ff000, 0xffc00000000ffc000007fe000002244488911222444889112224448), 0xfb409012024fb4090127da04809224448891122243b6891121db448), ((0x400, 0, 0x400), (false, 7))), (((0xc9192324648c9192324648c91923ff7fe000003ff000001ff800000, 0x7fe00000000000000000400801002004008010020040080), 0xc91923241b6c9192324648c91923bf77e100203bf080101df840080), ((0, 0, 0), (false, 8)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n37_chk : nodeCheck n37_dom n37_T 8 221 n37_AA n37_HX n37_HY n37_g n37_B n37_av [(n31_dom, n31_T, 8, n31_av), (n32_dom, n32_T, 7, n32_av), (n33_dom, n33_T, 7, n33_av), (n30_dom, n30_T, 7, n30_av)] n37_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n37_k0 : searchSubQ n37_AA n37_HX n37_HY n37_g n37_B 8 0 (toAvM n37_AA n37_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n37_k1 : searchSubQ n37_AA n37_HX n37_HY n37_g n37_B 8 1 n37_avS = false := by
  decide +kernel

theorem q37 : Sol n37_dom n37_T 8 1 (C n37_dom (n37_av.toFinset : Set Nat)) → False :=
  node_refute n37_dom n37_T 8 221 n37_AA n37_HX n37_HY n37_g n37_B n37_av [(n31_dom, n31_T, 8, n31_av), (n32_dom, n32_T, 7, n32_av), (n33_dom, n33_T, 7, n33_av), (n30_dom, n30_T, 7, n30_av)] n37_avS n37_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl; exacts [q31, q32, q33, q30]) n37_k0 n37_k1

def n38_dom : Nat := 64356335296
def n38_T : Nat := 9129925248
def n38_av : List Nat := [3776, 241664, 15466496, 989855744, 63350767616, 1090785344, 2181570688, 8726282752, 17452565504, 34905131008]
def n38_AA : Nat := 0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffefffbffefffbffefffbffefffbffefffbffefffbffe
def n38_HX : Nat := 0x1000400100040010004001000400100040010004000
def n38_HY : Nat := 0x2001000800400200100080040020010008004002000000000000000000000000000000000000000000000
def n38_g : Nat := 0x421084210842108421084210
def n38_B : Nat := 0x4e739ce7294a5294a5294a50
def n38_avS : List W := [(((0xe007003801c00e007003801c00e007003801c00e00000000000000000000000000000003ffefffbffe, 0x3ffdffe001800600180060018006001800600180060018006), 0xe007003801c00e007003801c00e007003bfe1ff00018006001800600180060018006001bff8ffe3ff8), ((0x2000420000000000008000, 0, 0x2000420000000000008000), (false, 0))), (((0xf007803c01e00f007803c01e00f007803c01e00f0000000000000000003ffefffbffefff80000000000, 0x7ff8000000002000800200080020008002000800200080020008), 0xf007803c01e00f007803c01e00f00787c381e00f0002000800200080023ff6ffdbff6ffd80080020008), ((0x40008001000000000100000, 0, 0x40008001000000000100000), (false, 1))), (((0x7003801c00e007003801c00e007003801c00e007000000000fffbffefff8000000000000000000000000, 0x1ffefff000000000000c003000c003000c003000c003000c003000c0030), 0x7003801c00e007003801c00e018fec7f1c00e0070000c0030ff3bfceff3803000c003000c003000c0030), ((0x42000000, 0, 0x42000000), (false, 2))), (((0x8004002001000800400200100080040020010008000003ffe00000000000000000000000000000000000, 0x1ffefff7ffbffc00000000000000000f003c00f003c00f003c00f003c00f003c00f003c0), 0x80040020010017febff5ffaffc80040020010008000f03c3e0f003c00f003c00f003c00f003c00f003c0), ((0x80000800000000, 0, 0x80000800000000), (false, 3))), (((0x1000800400200100080040020010008004002001000fff800000000000000000000000000000000000000, 0x1ffefff7ffbffc00000000000000000000000000000f003c00f003c00f003c00f003c00f003c00f003c00), 0xffe7ff3ff9ffd000800400200100080040020010000ffbc00f003c00f003c00f003c00f003c00f003c00), ((0x4000000000020, 0, 0x4000000000020), (false, 4))), (((0x11008804402201100880440220110088044022011000000000000000fff80000000000fff80000000000, 0x3ffc0000000003ffc0000000000001ffe110844211084421108442110844211084421108442), 0x1100880443ddc1100880443ddc1100880440221eee11084421108442eef04421108442eef04421108442), ((0x21000200002000000, 0, 0x21000200002000000), (false, 5))), (((0x20210108084042021010808404202101080840420200000000003ffe0000000000000000000000003ffe, 0x7ff80000000007ff80000000007ff8000000222088822208882220888222088822208882220888), 0x20210177f040420210177f040420210177f0404202222088822237762220888222088822208882223776), ((0x8400000010000000000, 0, 0x8400000010000000000), (false, 6))), (((0x1424a125092849424a125092849424a125092849424fff8000fff800000000000003ffe0000000fff8000, 0xfff00000000000000000000000040010004001000400100040010004001000400100), 0x1424a1250928494245ed5092849424a125092849424fbf8100fbf810004001000403efe0400100fbf8100), ((0x40000000000000800000420, 0, 0x40000000000000800000420), (false, 7))), (((0x40020010008004002001000800400200100080040000000000000000000000fff800000000000000000, 0xfff0000001ffe0000000000000fff0003ffc000485121448512144851214485121448512144851214), 0x40fdf0100081fbe0200100080040fdf0103f7c040485121448512144851214b7a921448512144851214), ((0x100000084210040108401, 0, 0x100000084210040108401), (false, 8))), (((0x8884442221110888444222111088844422211108880003ffe00000000003ffe00000000003ffe0000000, 0x1ffe00000000000000000000001ffe0000000000000808202080820208082020808202080820208082020), 0x17764442221110888444222111177644422211108888081fde80820208081fde80820208081fde8082020), ((0x2100000000000000000000, 0, 0x2100000000000000000000), (false, 9)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n38_chk : nodeCheck n38_dom n38_T 10 338 n38_AA n38_HX n38_HY n38_g n38_B n38_av [(n35_dom, n35_T, 10, n35_av), (n7_dom, n7_T, 8, n7_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n2_dom, n2_T, 8, n2_av), (n18_dom, n18_T, 8, n18_av), (n6_dom, n6_T, 8, n6_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n1_dom, n1_T, 8, n1_av), (n0_dom, n0_T, 7, n0_av), (n3_dom, n3_T, 7, n3_av), (n4_dom, n4_T, 7, n4_av), (n33_dom, n33_T, 7, n33_av), (n29_dom, n29_T, 7, n29_av), (n5_dom, n5_T, 7, n5_av)] n38_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n38_k0 : searchSubQ n38_AA n38_HX n38_HY n38_g n38_B 10 0 (toAvM n38_AA n38_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n38_k1 : searchSubQ n38_AA n38_HX n38_HY n38_g n38_B 10 1 n38_avS = false := by
  decide +kernel

theorem q38 : Sol n38_dom n38_T 10 1 (C n38_dom (n38_av.toFinset : Set Nat)) → False :=
  node_refute n38_dom n38_T 10 338 n38_AA n38_HX n38_HY n38_g n38_B n38_av [(n35_dom, n35_T, 10, n35_av), (n7_dom, n7_T, 8, n7_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n2_dom, n2_T, 8, n2_av), (n18_dom, n18_T, 8, n18_av), (n6_dom, n6_T, 8, n6_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n1_dom, n1_T, 8, n1_av), (n0_dom, n0_T, 7, n0_av), (n3_dom, n3_T, 7, n3_av), (n4_dom, n4_T, 7, n4_av), (n33_dom, n33_T, 7, n33_av), (n29_dom, n29_T, 7, n29_av), (n5_dom, n5_T, 7, n5_av)] n38_avS n38_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q35, q7, q28, q16, q17, q2, q18, q6, q22, q21, q20, q19, q1, q0, q3, q4, q33, q29, q5]) n38_k0 n38_k1

def n39_dom : Nat := 51266911168
def n39_T : Nat := 9129876352
def n39_av : List Nat := [3008, 192512, 12320768, 788529152, 50465865728, 1090785344, 2181570688, 4363141376, 8726282752, 34905131008]
def n39_AA : Nat := 0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe
def n39_HX : Nat := 0x2001000800400200100080040020010008004002000
def n39_HY : Nat := 0x2000800200080020008002000800200080020008000000000000000000000000000000000000000000000
def n39_g : Nat := 0x842108421084210842108421084210
def n39_B : Nat := 0x9ce739ce739ca5294a5294a528c630
def n39_avS : List W := [(((0xf003c00f003c00f003c00f003c00f003c00f003c00000000000000000000000000000fff7ffbffdffe, 0x7ffc002001000800400200100080040020010008004002), 0xf003c00f003c00f003c00f003c00f003c00f7fc000200100080040020010008004002ffe7ff3ff9ffc), ((0x210000008000000000002000000, 0, 0x210000008000000000002000000), (false, 0))), (((0xf003c00f003c00f003c00f003c00f003c00f003c00000000000000000fff7ffbffdffe0000000000000, 0x1fff0000004002001000800400200100080040020010008004), 0xf003c00f003c00f003c00f003c00f003c1f0f03c00040020010008004ffd7febff5ffa0020010008004), ((0x4000800100000000000040000000, 0, 0x4000800100000000000040000000), (false, 1))), (((0x7001c007001c007001c007001c007001c007001c000000007ffbffdffe00000000000000000000000000, 0x1fff7ffc000000001800c006003001800c006003001800c0060030018), 0x7001c007001c007001c007001c018ff63fc7001c0001800c7f9bfcdfe600c006003001800c0060030018), ((0x800008000, 0, 0x800008000), (false, 2))), (((0x800200080020008002000800200080020008002000000fff000000000000000000000000000000000000, 0x1fff7ffdfff7ffc000000000000001e00f007803c01e00f007803c01e00f007803c01e0), 0x800200080020017ff5ffd7ff5ffc800200080020001e0f0f07803c01e00f007803c01e00f007803c01e0), ((0x1080000000000000, 0, 0x1080000000000000), (false, 3))), (((0x1000400100040010004001000400100040010004001ffe000000000000000000000000000000000000000, 0x1fff7ffdfff7ffc0000000000000000000000000001e00f007803c01e00f007803c01e00f007803c01e00), 0xfff3ffcfff3ffd00040010004001000400100040001fef007803c01e00f007803c01e00f007803c01e00), ((0x80000000000420004000000000000, 0, 0x80000000000420004000000000000), (false, 4))), (((0x1100440110044011004401100440110044011004400000000000001ffe0000000001ffe0000000000000, 0x7ffc00000000007ffc00000000007ffc222111088844422211108884442221110888444222), 0x11004401107bbc11004401107bbc11004401107bbc2221110888445ddc1110888445ddc1110888444222), ((0x802008400000200000000000, 0, 0x802008400000200000000000), (false, 5))), (((0x2010804201080420108042010804201080420108040000000003ffc00000000000000000000000001ffe, 0x1fff00000000001fff00000000001fff0000444222111088844422211108884442221110888444), 0x2010805dfe08042010805dfe08042010805dfe0804444222111377444422211108884442221110889bba), ((0x10040100020000010000000000, 0, 0x10040100020000010000000000), (false, 6))), (((0x2200880220088022008802200880220088022008800000000000000000000003ffc0000000003ffc000, 0x7ffc00000000007ffc00000000007ffc0000000888444222111088844422211108884442221110888), 0x227f7402200880227f7402200880227f74022008888844422211108884442222eec8884442222eec888), ((0x84210842100001, 0, 0x84210842100001), (false, 7))), (((0x1444511144451114445111444511144451114445111ffe0007ff80000000007ff80000000007ff8000000, 0x1fff0000000000000000000000000100080040020010008004002001000800400200100), 0x144451114445110bbb5111444511144451114445111efe0807bf82001000807bf82001000807bf8200100), ((0x4200042000000000000000100400, 0, 0x4200042000000000000000100400), (false, 8))), (((0x888222088822208882220888222088822208882220000fff0000000000fff0000000000fff0000000000, 0x1fff0000000000000000000000001fff00000000001010808404202101080840420210108084042021010), 0x17772220888222088822208882221777222088822210107f740420210107f740420210107f74042021010), ((0x80000000000001000000000000020, 0, 0x80000000000001000000000000020), (false, 9)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n39_chk : nodeCheck n39_dom n39_T 10 338 n39_AA n39_HX n39_HY n39_g n39_B n39_av [(n35_dom, n35_T, 10, n35_av), (n37_dom, n37_T, 9, n37_av), (n36_dom, n36_T, 9, n36_av), (n34_dom, n34_T, 9, n34_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n18_dom, n18_T, 8, n18_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n31_dom, n31_T, 8, n31_av), (n15_dom, n15_T, 8, n15_av), (n11_dom, n11_T, 8, n11_av), (n8_dom, n8_T, 7, n8_av), (n13_dom, n13_T, 7, n13_av), (n26_dom, n26_T, 7, n26_av), (n27_dom, n27_T, 7, n27_av), (n9_dom, n9_T, 7, n9_av), (n12_dom, n12_T, 7, n12_av), (n23_dom, n23_T, 7, n23_av), (n24_dom, n24_T, 7, n24_av), (n32_dom, n32_T, 7, n32_av)] n39_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n39_k0 : searchSubQ n39_AA n39_HX n39_HY n39_g n39_B 10 0 (toAvM n39_AA n39_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n39_k1 : searchSubQ n39_AA n39_HX n39_HY n39_g n39_B 10 1 n39_avS = false := by
  decide +kernel

theorem q39 : Sol n39_dom n39_T 10 1 (C n39_dom (n39_av.toFinset : Set Nat)) → False :=
  node_refute n39_dom n39_T 10 338 n39_AA n39_HX n39_HY n39_g n39_B n39_av [(n35_dom, n35_T, 10, n35_av), (n37_dom, n37_T, 9, n37_av), (n36_dom, n36_T, 9, n36_av), (n34_dom, n34_T, 9, n34_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n18_dom, n18_T, 8, n18_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n31_dom, n31_T, 8, n31_av), (n15_dom, n15_T, 8, n15_av), (n11_dom, n11_T, 8, n11_av), (n8_dom, n8_T, 7, n8_av), (n13_dom, n13_T, 7, n13_av), (n26_dom, n26_T, 7, n26_av), (n27_dom, n27_T, 7, n27_av), (n9_dom, n9_T, 7, n9_av), (n12_dom, n12_T, 7, n12_av), (n23_dom, n23_T, 7, n23_av), (n24_dom, n24_T, 7, n24_av), (n32_dom, n32_T, 7, n32_av)] n39_avS n39_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q35, q37, q36, q34, q28, q16, q17, q18, q22, q21, q20, q19, q31, q15, q11, q8, q13, q26, q27, q9, q12, q23, q24, q32]) n39_k0 n39_k1

def n40_dom : Nat := 68719476672
def n40_T : Nat := 9129941888
def n40_av : List Nat := [4032, 258048, 16515072, 1056964608, 67645734912, 1090785344, 2181570688, 4363141376, 8726282752, 17452565504, 34905131008]
def n40_AA : Nat := 0x3fff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffe
def n40_HX : Nat := 0x400020001000080004000200010000800040002000100008000400020000
def n40_HY : Nat := 0x400080010002000400080010002000400080010002000400080010002000000000000000000000000000000000000000000000000000000000000000
def n40_g : Nat := 0x842108421084210842108421084210
def n40_B : Nat := 0xa52939ce739ce739ce739ce5294610
def n40_avS : List W := [(((0xf001e003c007800f001e003c007800f001e003c007800f001e003c0078000000000000000000000000000000000000000000ffff7fffbfffdfffe, 0xfffdfff8000c0006000300018000c0006000300018000c0006000300018000c0006), 0xf001e003c007800f001e003c007800f001e003c007800f001effc1ff80000c0006000300018000c0006000300018000c0006fffc7ffe3fff1fff8), ((0x4200000000000000010000000000, 0, 0x4200000000000000010000000000), (false, 0))), (((0x1f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00f80000000000000000000001fffeffff7fffbfffdfffe00000000000000000, 0x7ffe0000000000100008000400020001000080004000200010000800040002000100008), 0x1f003e007c00f801f003e007c00f801f003e007c00f801f07c1e07c00f80001000080004000200011fff6fffb7ffdbffedfff600040002000100008), ((0x80000800000000000200000000000, 0, 0x80000800000000000200000000000), (false, 1))), (((0xe001c0038007000e001c0038007000e001c0038007000e001c003800700000000000ffff7fffbfffc00000000000000000000000000000000000000, 0xfffdfffbfff00000000000000e000700038001c000e000700038001c000e000700038001c000e00070), 0xe001c0038007000e001c0038007000e001c00c7fd8ffb1ff1c003800700000e00070ffc77fe3bff1c00700038001c000e000700038001c000e00070), ((0x84000002000000, 0, 0x84000002000000), (false, 2))), (((0x10002000400080010002000400080010002000400080010002000400080000001fffe000000000000000000000000000000000000000000000000000, 0x7ffefffdfffbfff7ffe000000000000000000000001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000f80), 0x10002000400080010005ffebffd7ffafff5ffe400080010002000400080001f01f07e07c003e001f000f8007c003e001f000f8007c003e001f000f80), ((0x2100001000000000000000, 0, 0x2100001000000000000000), (false, 3))), (((0x2000400080010002000400080010002000400080010002000400080010003fffc0000000000000000000000000000000000000000000000000000000, 0x3fff7ffefffdfffbfff000000000000000000000000000000000000000003e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f000), 0x1fff3ffe7ffcfff9fff4000800100020004000800100020004000800100001ffdf000f8007c003e001f000f8007c003e001f000f8007c003e001f000), ((0x10040008000000000040000000, 0, 0x10040008000000000040000000), (false, 4))), (((0x21004200840108021004200840108021004200840108021004200840108000000000000000003fffc00000000000000001fffe00000000000000000, 0x3fff0000000000000007ffe0000000000000000001fff821041082084104208210410820841042082104108208410420821041082), 0x210042008401083def0420084010802107bde0840108021004200841ef782104108208410420bdef810820841042082105ef7c08410420821041082), ((0x4210800000400004000000000000, 0, 0x4210800000400004000000000000), (false, 5))), (((0x4010802100420084010802100420084010802100420084010802100420080000000000007fff800000000000000000000000000000000000001fffe, 0x1fff8000000000000003fff0000000000000007ffe0000000042102108108408420421021081084084204210210810840842042102108), 0x40108021005dff040108021004200bbfe08021004200840177fc1004200842102108108477bd842102108108408420421021081084084204211def6), ((0x80000040000020000000000000000, 0, 0x80000040000020000000000000000), (false, 6))), (((0x220044008801100220044008801100220044008801100220044008801100000000000000000000000000000000003fffc0000000000003fffc0000, 0xfffc000000000000001fff8000000000000003fff00000000000084204210210810840842042102108108408420421021081084084204210), 0x220044ff74011002200440089fee8022004400880113fdd00440088011084204210210810840842042102108108437bdc42102108108437bdc4210), ((0x200800108421084210840000401, 0, 0x200800108421084210840000401), (false, 7))), (((0x28445088a11142228445088a11142228445088a11142228445088a1114223fffc0000ffff000000000000000007fff80000000000007fff800000000, 0xfffc000000000000000000000000000000000008000400020001000080004000200010000800040002000100008000400), 0x28445088a111422284450885eed42228445088a11142228445088a1114223f7fc0400fdff010000800040002007eff80800040002007eff808000400), ((0x1000000840100000, 0, 0x1000000840100000), (false, 8))), (((0x800100020004000800100020004000800100020004000800100020004000000000000000000000000000ffff000000000000000000000000000000, 0x7ffe000000000007ffe0000000000000000001fff80000000fffc000110488824441222091104888244412220911048882444122209110488824), 0x807efe020004000807efe0200040008001000201fbf80800100fdfc04011048882444122209110488824bbed220911048882444122209110488824), ((0x84010042108420080210802108420, 0, 0x84010042108420080210802108420), (false, 9))), (((0x11082210442088411082210442088411082210442088411082210442088400001fffe0000000000001fffe00000000000000000ffff0000000000000, 0x3fff0000000000000000000000000000000000fffc000000000000000000200810040802040102008100408020401020081004080204010200810040), 0x2ef72210442088411082210442088411082210bbdc88411082210442088420080ffbe8020401020080ffbe802040102008100407fdf4010200810040), ((0x2000000000000000008000, 0, 0x2000000000000000008000), (false, 10)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n40_chk : nodeCheck n40_dom n40_T 11 479 n40_AA n40_HX n40_HY n40_g n40_B n40_av [(n38_dom, n38_T, 11, n38_av), (n39_dom, n39_T, 11, n39_av), (n35_dom, n35_T, 10, n35_av), (n37_dom, n37_T, 9, n37_av), (n36_dom, n36_T, 9, n36_av), (n34_dom, n34_T, 9, n34_av), (n7_dom, n7_T, 8, n7_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n2_dom, n2_T, 8, n2_av), (n18_dom, n18_T, 8, n18_av), (n6_dom, n6_T, 8, n6_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n31_dom, n31_T, 8, n31_av), (n15_dom, n15_T, 8, n15_av), (n1_dom, n1_T, 8, n1_av), (n11_dom, n11_T, 8, n11_av), (n0_dom, n0_T, 7, n0_av), (n8_dom, n8_T, 7, n8_av), (n13_dom, n13_T, 7, n13_av)] n40_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n40_k0 : searchSubQ n40_AA n40_HX n40_HY n40_g n40_B 11 0 (toAvM n40_AA n40_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n40_k1 : searchSubQ n40_AA n40_HX n40_HY n40_g n40_B 11 1 n40_avS = false := by
  decide +kernel

theorem q40 : Sol n40_dom n40_T 11 1 (C n40_dom (n40_av.toFinset : Set Nat)) → False :=
  node_refute n40_dom n40_T 11 479 n40_AA n40_HX n40_HY n40_g n40_B n40_av [(n38_dom, n38_T, 11, n38_av), (n39_dom, n39_T, 11, n39_av), (n35_dom, n35_T, 10, n35_av), (n37_dom, n37_T, 9, n37_av), (n36_dom, n36_T, 9, n36_av), (n34_dom, n34_T, 9, n34_av), (n7_dom, n7_T, 8, n7_av), (n28_dom, n28_T, 8, n28_av), (n16_dom, n16_T, 8, n16_av), (n17_dom, n17_T, 8, n17_av), (n2_dom, n2_T, 8, n2_av), (n18_dom, n18_T, 8, n18_av), (n6_dom, n6_T, 8, n6_av), (n22_dom, n22_T, 8, n22_av), (n21_dom, n21_T, 8, n21_av), (n20_dom, n20_T, 8, n20_av), (n19_dom, n19_T, 8, n19_av), (n31_dom, n31_T, 8, n31_av), (n15_dom, n15_T, 8, n15_av), (n1_dom, n1_T, 8, n1_av), (n11_dom, n11_T, 8, n11_av), (n0_dom, n0_T, 7, n0_av), (n8_dom, n8_T, 7, n8_av), (n13_dom, n13_T, 7, n13_av)] n40_avS n40_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q38, q39, q35, q37, q36, q34, q7, q28, q16, q17, q2, q18, q6, q22, q21, q20, q19, q31, q15, q1, q11, q0, q8, q13]) n40_k0 n40_k1

def n41_dom : Nat := 1039401021
def n41_T : Nat := 539230252
def n41_av : List Nat := [15990784, 1023410176, 17039361, 68157444, 136314888, 272629776, 545259552]
def n41_AA : Nat := 0x7efdfbf7efdfbf7effbfeffbfeffbfe
def n41_HX : Nat := 0x1004010040100400
def n41_HY : Nat := 0x8102040810204080000000000000000
def n41_g : Nat := 0
def n41_B : Nat := 0
def n41_avS : List W := [(((0x3060c183060c1830003feff80000000, 0x7efdf80000e0380e0380e038), 0x3060c184e9d398300e3c6f18380e038), ((0, 0, 0), (false, 0))), (((0x4081020408102040ff8000000000000, 0x7efdfbf000000000f03c0f03c0f03c0), 0x3e7cf9f4081020400fbc0f03c0f03c0), ((0, 0, 0), (false, 1))), (((0x102040810204081000000ff80000000, 0x3f00000007e108421084210842), 0x102043710204086e10842ef04210842), ((0, 0, 0), (false, 2))), (((0x2040810204081020000000000003fe, 0x1f800001f8000220882208822088), 0x205f010205f0102220882208822376), ((0, 0, 0), (false, 3))), (((0x2448912244891224003fe00000ff800, 0xfc000000000000401004010040100), 0x24b4912244891224402fe40100bf900), ((0, 0, 0), (false, 4))), (((0, 0x7e0000000fc03f00852148521485214), 0x7e0000000fc03f00852148521485214), ((0, 0, 0), (false, 5))), (((0x4891224489122448ff800003fe00000, 0x7e0000000080200802008020), 0x4891224369122448f7820083de08020), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n41_chk : nodeCheck n41_dom n41_T 7 124 n41_AA n41_HX n41_HY n41_g n41_B n41_av [] n41_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n41_k0 : searchSubQ n41_AA n41_HX n41_HY n41_g n41_B 7 0 (toAvM n41_AA n41_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n41_k1 : searchSubQ n41_AA n41_HX n41_HY n41_g n41_B 7 1 n41_avS = false := by
  decide +kernel

theorem q41 : Sol n41_dom n41_T 7 1 (C n41_dom (n41_av.toFinset : Set Nat)) → False :=
  node_refute n41_dom n41_T 7 124 n41_AA n41_HX n41_HY n41_g n41_B n41_av [] n41_avS n41_chk (by simp) n41_k0 n41_k1

def n42_dom : Nat := 973319866
def n42_T : Nat := 537103016
def n42_av : List Nat := [3712, 237568, 973078528, 33562754, 134251016, 268502032, 537004064]
def n42_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n42_HX : Nat := 0x1010101010101010100
def n42_HY : Nat := 0x401004010040100400000000000000000000
def n42_g : Nat := 0
def n42_B : Nat := 0
def n42_avS : List W := [(((0x380e0380e0380e03800000000fefefe0000, 0x3fe00000080808080808080808), 0x380e0380e3c60e03808080808f6f6f60808), ((0, 0, 0), (false, 0))), (((0x1c0701c0701c0701c000fefefe0000000000, 0xff80000000101010101010101010), 0x1c0701c08f9c0701c010eeeeee1010101010), ((0, 0, 0), (false, 1))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 2))), (((0x8020080200802008000000000000fe0000, 0x3feff800003fe323232323232323232), 0x8023f6fd808023f6323232323232cc3232), ((0, 0, 0), (false, 3))), (((0x52148521485214852000000fe00fe0000fe, 0xff8000000000000404040404040404040), 0x52eb0521485214852404040be40be4040be), ((0, 0, 0), (false, 4))), (((0x802008020080200800000fe000000000000, 0x3fe00000003feff8008c8c8c8c8c8c8c8c8c), 0x37e200802037edf8808c8c728c8c8c8c8c8c), ((0, 0, 0), (false, 5))), (((0x324c9324c9324c9324fefe0000fe0000fe00, 0), 0x324c9324c9324c9324fefe0000fe0000fe00), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n42_chk : nodeCheck n42_dom n42_T 6 143 n42_AA n42_HX n42_HY n42_g n42_B n42_av [] n42_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n42_k0 : searchSubQ n42_AA n42_HX n42_HY n42_g n42_B 6 0 (toAvM n42_AA n42_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n42_k1 : searchSubQ n42_AA n42_HX n42_HY n42_g n42_B 6 1 n42_avS = false := by
  decide +kernel

theorem q42 : Sol n42_dom n42_T 6 1 (C n42_dom (n42_av.toFinset : Set Nat)) → False :=
  node_refute n42_dom n42_T 6 143 n42_AA n42_HX n42_HY n42_g n42_B n42_av [] n42_avS n42_chk (by simp) n42_k0 n42_k1

def n43_dom : Nat := 13581555
def n43_T : Nat := 989344
def n43_av : List Nat := [3264, 208896, 13369344, 266305, 532610, 4260880, 8521760]
def n43_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n43_HX : Nat := 0x1008040201008040200
def n43_HY : Nat := 0x1008040201008040200000000000000000000
def n43_g : Nat := 0
def n43_B : Nat := 0
def n43_avS : List W := [(((0x6030180c06030180c000000000007fbfc00, 0x1feff0000000180c06030180c06030), 0x603019f2f9030180c180c060301873b9c30), ((0, 0, 0), (false, 0))), (((0x381c0e070381c0e07000003fdfeff0000000, 0x3fc00000000000201008040201008040), 0x381c31c70381c0e070201037dbedf1008040), ((0, 0, 0), (false, 1))), (((0xc06030180c06030180ff7f80000000000000, 0xff7f80000000000000c06030180c06030180), 0x3f1fb0180c060301803f1fb0180c06030180), ((0, 0, 0), (false, 2))), (((0x482412090482412090007f80000ff0000000, 0xff00001fe090482412090482412), 0x482412090b7241216e097b02412f60482412), ((0, 0, 0), (false, 3))), (((0x824120904824120904ff000000000003fc00, 0x3fc0000003fc00221108844221108844), 0x82411f50482411f504dd1108844221137444), ((0, 0, 0), (false, 4))), (((0x1008040201008040200000001fe000000000, 0x7f801fe007f80000542a150a8542a150a8), 0x1077841de107784020542a15156542a150a8), ((0, 0, 0), (false, 5))), (((0x25128944a25128944a00003fc00007f801fe, 0xff0000000000000000804020100804020100), 0xda128944a25128944a80401fd00803fa00fe), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n43_chk : nodeCheck n43_dom n43_T 7 145 n43_AA n43_HX n43_HY n43_g n43_B n43_av [] n43_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n43_k0 : searchSubQ n43_AA n43_HX n43_HY n43_g n43_B 7 0 (toAvM n43_AA n43_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n43_k1 : searchSubQ n43_AA n43_HX n43_HY n43_g n43_B 7 1 n43_avS = false := by
  decide +kernel

theorem q43 : Sol n43_dom n43_T 7 1 (C n43_dom (n43_av.toFinset : Set Nat)) → False :=
  node_refute n43_dom n43_T 7 145 n43_AA n43_HX n43_HY n43_g n43_B n43_av [] n43_avS n43_chk (by simp) n43_k0 n43_k1

def n44_dom : Nat := 783813550
def n44_T : Nat := 539495340
def n44_av : List Nat := [2944, 12058624, 771751936, 34078850, 68157700, 136315400, 545261600]
def n44_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n44_HX : Nat := 0x408102040810204080
def n44_HY : Nat := 0x10020040080100200000000000000000000
def n44_g : Nat := 0
def n44_B : Nat := 0
def n44_avS : List W := [(((0x1e03c0780f01e03c000001fbf7efc00000, 0), 0x1e03c0780f01e03c000001fbf7efc00000), ((0, 0, 0), (false, 0))), (((0x600c0180300600c0007efc000000000000, 0x7feffc00060c183060c183060c), 0x600c01804fe9fcc00672e43060c183060c), ((0, 0, 0), (false, 1))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 2))), (((0x22044088110220440000fc00000fc00000, 0x3ff000001ff891224489122448912), 0x22044377110221bb8912d848912d848912), ((0, 0, 0), (false, 3))), (((0x4408811022044088000000007e000007e, 0x1ff800000ffc00122448912244891224), 0x45f7011022fb8089224489125a489125a), ((0, 0, 0), (false, 4))), (((0x4889112224448891007e0003f000003f00, 0xffc0000000000000204081020408102040), 0xb749112224448891203e8101f408101f40), ((0, 0, 0), (false, 5))), (((0x91122244488911223f0001f800001f8000, 0x7fe00000040810204081020408), 0x91122244376911223b0811d840811d8408), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n44_chk : nodeCheck n44_dom n44_T 7 137 n44_AA n44_HX n44_HY n44_g n44_B n44_av [] n44_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n44_k0 : searchSubQ n44_AA n44_HX n44_HY n44_g n44_B 7 0 (toAvM n44_AA n44_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n44_k1 : searchSubQ n44_AA n44_HX n44_HY n44_g n44_B 7 1 n44_avS = false := by
  decide +kernel

theorem q44 : Sol n44_dom n44_T 7 1 (C n44_dom (n44_av.toFinset : Set Nat)) → False :=
  node_refute n44_dom n44_T 7 137 n44_AA n44_HX n44_HY n44_g n44_B n44_av [] n44_avS n44_chk (by simp) n44_k0 n44_k1

def n45_dom : Nat := 766955565
def n45_T : Nat := 539414572
def n45_av : List Nat := [184320, 11796480, 754974720, 17043457, 68173828, 136347656, 545390624]
def n45_AA : Nat := 0xffdffbff7feffdffbf7efdfbf7efdfbf7e
def n45_HX : Nat := 0x408102040810204080
def n45_HY : Nat := 0x10020040080100200000000000000000000
def n45_g : Nat := 0
def n45_B : Nat := 0
def n45_avS : List W := [(((0x1e03c0780f01e03c000001fbf7efc00000, 0), 0x1e03c0780f01e03c000001fbf7efc00000), ((0, 0, 0), (false, 0))), (((0x600c0180300600c0007efc000000000000, 0x7feffc00060c183060c183060c), 0x600c01804fe9fcc00672e43060c183060c), ((0, 0, 0), (false, 1))), (((0x80100200400801003f0000000000000000, 0xffdffbff000000003870e1c3870e1c3870), 0x7fcff9ff400801000770e1c3870e1c3870), ((0, 0, 0), (false, 2))), (((0x22044088110220440000fc00000fc00000, 0x3ff000001ff891224489122448912), 0x22044377110221bb8912d848912d848912), ((0, 0, 0), (false, 3))), (((0x4408811022044088000000007e000007e, 0x1ff800000ffc00122448912244891224), 0x45f7011022fb8089224489125a489125a), ((0, 0, 0), (false, 4))), (((0x4889112224448891007e0003f000003f00, 0xffc0000000000000204081020408102040), 0xb749112224448891203e8101f408101f40), ((0, 0, 0), (false, 5))), (((0x91122244488911223f0001f800001f8000, 0x7fe00000040810204081020408), 0x91122244376911223b0811d840811d8408), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n45_chk : nodeCheck n45_dom n45_T 7 137 n45_AA n45_HX n45_HY n45_g n45_B n45_av [] n45_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n45_k0 : searchSubQ n45_AA n45_HX n45_HY n45_g n45_B 7 0 (toAvM n45_AA n45_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n45_k1 : searchSubQ n45_AA n45_HX n45_HY n45_g n45_B 7 1 n45_avS = false := by
  decide +kernel

theorem q45 : Sol n45_dom n45_T 7 1 (C n45_dom (n45_av.toFinset : Set Nat)) → False :=
  node_refute n45_dom n45_T 7 137 n45_AA n45_HX n45_HY n45_g n45_B n45_av [] n45_avS n45_chk (by simp) n45_k0 n45_k1

def n46_dom : Nat := 732868651
def n46_T : Nat := 539922472
def n46_av : List Nat := [176128, 11272192, 721420288, 17043457, 34086914, 136347656, 545390624]
def n46_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n46_HX : Nat := 0x1010101010101010100
def n46_HY : Nat := 0x401004010040100400000000000000000000
def n46_g : Nat := 0
def n46_B : Nat := 0
def n46_avS : List W := [(((0x380e0380e0380e03800000000fefefe0000, 0x3fe00000080808080808080808), 0x380e0380e3c60e03808080808f6f6f60808), ((0, 0, 0), (false, 0))), (((0x1c0701c0701c0701c000fefefe0000000000, 0xff80000000101010101010101010), 0x1c0701c08f9c0701c010eeeeee1010101010), ((0, 0, 0), (false, 1))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 2))), (((0x48120481204812048000000fe0000fe0000, 0x3fe00000003fe222222222222222222), 0x48123b612048123b6222222dc2222dc2222), ((0, 0, 0), (false, 3))), (((0x802008020080200800000fe000000000000, 0xff800003feff8004c4c4c4c4c4c4c4c4c), 0x80df8802037edf8804c4cb24c4c4c4c4c4c), ((0, 0, 0), (false, 4))), (((0x11244912449124491200fe000000fe0000fe, 0x3fe000000000000000808080808080808080), 0x2ec449124491244912807e8080807e80807e), ((0, 0, 0), (false, 5))), (((0x224892248922489224fe000000fe0000fe00, 0xff80000000101010101010101010), 0x2248922476a2489224ee101010ee1010ee10), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n46_chk : nodeCheck n46_dom n46_T 7 143 n46_AA n46_HX n46_HY n46_g n46_B n46_av [] n46_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n46_k0 : searchSubQ n46_AA n46_HX n46_HY n46_g n46_B 7 0 (toAvM n46_AA n46_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n46_k1 : searchSubQ n46_AA n46_HX n46_HY n46_g n46_B 7 1 n46_avS = false := by
  decide +kernel

theorem q46 : Sol n46_dom n46_T 7 1 (C n46_dom (n46_av.toFinset : Set Nat)) → False :=
  node_refute n46_dom n46_T 7 143 n46_AA n46_HX n46_HY n46_g n46_B n46_av [] n46_avS n46_chk (by simp) n46_k0 n46_k1

def n47_dom : Nat := 732695275
def n47_T : Nat := 539757224
def n47_av : List Nat := [2752, 11272192, 721420288, 17039425, 34078850, 136315400, 545261600]
def n47_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n47_HX : Nat := 0x1010101010101010100
def n47_HY : Nat := 0x401004010040100400000000000000000000
def n47_g : Nat := 0
def n47_B : Nat := 0
def n47_avS : List W := [(((0x380e0380e0380e03800000000fefefe0000, 0x3fe00000080808080808080808), 0x380e0380e3c60e03808080808f6f6f60808), ((0, 0, 0), (false, 0))), (((0x1c0701c0701c0701c000fefefe0000000000, 0xff80000000101010101010101010), 0x1c0701c08f9c0701c010eeeeee1010101010), ((0, 0, 0), (false, 1))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 2))), (((0x40100401004010040000000fe0000000000, 0x3fe003fe003fe2a2a2a2a2a2a2a2a2a), 0x40103be103be103be2a2a2ad42a2a2a2a2a), ((0, 0, 0), (false, 3))), (((0x882208822088220880000fe000000fe0000, 0xff80000000ff800444444444444444444), 0x88dd88822088dd8884444ba444444ba4444), ((0, 0, 0), (false, 4))), (((0x11244912449124491200fe000000fe0000fe, 0x3fe000000000000000808080808080808080), 0x2ec449124491244912807e8080807e80807e), ((0, 0, 0), (false, 5))), (((0x224892248922489224fe000000fe0000fe00, 0xff80000000101010101010101010), 0x2248922476a2489224ee101010ee1010ee10), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n47_chk : nodeCheck n47_dom n47_T 7 143 n47_AA n47_HX n47_HY n47_g n47_B n47_av [] n47_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n47_k0 : searchSubQ n47_AA n47_HX n47_HY n47_g n47_B 7 0 (toAvM n47_AA n47_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n47_k1 : searchSubQ n47_AA n47_HX n47_HY n47_g n47_B 7 1 n47_avS = false := by
  decide +kernel

theorem q47 : Sol n47_dom n47_T 7 1 (C n47_dom (n47_av.toFinset : Set Nat)) → False :=
  node_refute n47_dom n47_T 7 143 n47_AA n47_HX n47_HY n47_g n47_B n47_av [] n47_avS n47_chk (by simp) n47_k0 n47_k1

def n48_dom : Nat := 721599211
def n48_T : Nat := 537041576
def n48_av : List Nat := [2752, 176128, 721420288, 16781377, 33562754, 134251016, 537004064]
def n48_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n48_HX : Nat := 0x1010101010101010100
def n48_HY : Nat := 0x401004010040100400000000000000000000
def n48_g : Nat := 0
def n48_B : Nat := 0
def n48_avS : List W := [(((0x380e0380e0380e03800000000fefefe0000, 0x3fe00000080808080808080808), 0x380e0380e3c60e03808080808f6f6f60808), ((0, 0, 0), (false, 0))), (((0x1c0701c0701c0701c000fefefe0000000000, 0xff80000000101010101010101010), 0x1c0701c08f9c0701c010eeeeee1010101010), ((0, 0, 0), (false, 1))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 2))), (((0x40100401004010040000000fe0000000000, 0x3fe003fe003fe2a2a2a2a2a2a2a2a2a), 0x40103be103be103be2a2a2ad42a2a2a2a2a), ((0, 0, 0), (false, 3))), (((0x8020080200802008000000000000fe0000, 0xff800ff800ff800545454545454545454), 0x8fd808fd808fd808545454545454aa5454), ((0, 0, 0), (false, 4))), (((0x922489224892248920000fe0000fe0000fe, 0x3fe000000000000000808080808080808080), 0x36c24892248922489280807e80807e80807e), ((0, 0, 0), (false, 5))), (((0x324c9324c9324c9324fefe0000fe0000fe00, 0), 0x324c9324c9324c9324fefe0000fe0000fe00), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n48_chk : nodeCheck n48_dom n48_T 6 143 n48_AA n48_HX n48_HY n48_g n48_B n48_av [] n48_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n48_k0 : searchSubQ n48_AA n48_HX n48_HY n48_g n48_B 6 0 (toAvM n48_AA n48_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n48_k1 : searchSubQ n48_AA n48_HX n48_HY n48_g n48_B 6 1 n48_avS = false := by
  decide +kernel

theorem q48 : Sol n48_dom n48_T 6 1 (C n48_dom (n48_av.toFinset : Set Nat)) → False :=
  node_refute n48_dom n48_T 6 143 n48_AA n48_HX n48_HY n48_g n48_B n48_av [] n48_avS n48_chk (by simp) n48_k0 n48_k1

def n49_dom : Nat := 664694823
def n49_T : Nat := 537808932
def n49_av : List Nat := [159744, 10223616, 654311424, 17043457, 34086914, 68173828, 545390624]
def n49_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n49_HX : Nat := 0x1008040201008040200
def n49_HY : Nat := 0x1008040201008040200000000000000000000
def n49_g : Nat := 0
def n49_B : Nat := 0
def n49_avS : List W := [(((0x1c0e070381c0e070380000001feff7f80000, 0x7f80000040201008040201008), 0x1c0e070381c71870380402011f6fb7d81008), ((0, 0, 0), (false, 0))), (((0x6030180c06030180c0007fbfc00000000000, 0x1feff0000000180c06030180c06030), 0x60301813e9f30180c01873b9c30180c06030), ((0, 0, 0), (false, 1))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 2))), (((0x24120904824120904800003fc00007f80000, 0x3fc000000001fe211088442211088442), 0x241236c482412091b62110b7842216f08442), ((0, 0, 0), (false, 3))), (((0x402010080402010080007f80000000000000, 0x7f80000007fbfc0046231188c46231188c), 0x405f90080405fafc80465c9188c46231188c), ((0, 0, 0), (false, 4))), (((0x90482412090482412000000000ff00001fe, 0xff0000000ff0000000884422110884422110), 0xf60482412f604824128844221107744220ee), ((0, 0, 0), (false, 5))), (((0x924924924924924924ff00001fe00003fc00, 0x1fe000000000100804020100804020), 0x9249248da924924924ef08041de10083bc20), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n49_chk : nodeCheck n49_dom n49_T 7 145 n49_AA n49_HX n49_HY n49_g n49_B n49_av [] n49_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n49_k0 : searchSubQ n49_AA n49_HX n49_HY n49_g n49_B 7 0 (toAvM n49_AA n49_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n49_k1 : searchSubQ n49_AA n49_HX n49_HY n49_g n49_B 7 1 n49_avS = false := by
  decide +kernel

theorem q49 : Sol n49_dom n49_T 7 1 (C n49_dom (n49_av.toFinset : Set Nat)) → False :=
  node_refute n49_dom n49_T 7 145 n49_AA n49_HX n49_HY n49_g n49_B n49_av [] n49_avS n49_chk (by simp) n49_k0 n49_k1

def n50_dom : Nat := 664537575
def n50_T : Nat := 537659812
def n50_av : List Nat := [2496, 10223616, 654311424, 17039425, 34078850, 68157700, 545261600]
def n50_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n50_HX : Nat := 0x1008040201008040200
def n50_HY : Nat := 0x1008040201008040200000000000000000000
def n50_g : Nat := 0
def n50_B : Nat := 0
def n50_avS : List W := [(((0x1c0e070381c0e070380000001feff7f80000, 0x7f80000040201008040201008), 0x1c0e070381c71870380402011f6fb7d81008), ((0, 0, 0), (false, 0))), (((0x6030180c06030180c0007fbfc00000000000, 0x1feff0000000180c06030180c06030), 0x60301813e9f30180c01873b9c30180c06030), ((0, 0, 0), (false, 1))), (((0x804020100804020100ff0000000000000000, 0xff7fbfc00000000000e070381c0e070381c0), 0x7f3f9fd008040201001f70381c0e070381c0), ((0, 0, 0), (false, 2))), (((0x20100804020100804000003fc00000000000, 0x3fc00007f801fe25128944a25128944a), 0x201037c40206f881be2512b684a25128944a), ((0, 0, 0), (false, 3))), (((0x442211088442211088007f80000007f80000, 0x7f8000000003fc00422110884422110884), 0x445d9108844222ec88425e90884425e90884), ((0, 0, 0), (false, 4))), (((0x90482412090482412000000000ff00001fe, 0xff0000000ff0000000884422110884422110), 0xf60482412f604824128844221107744220ee), ((0, 0, 0), (false, 5))), (((0x924924924924924924ff00001fe00003fc00, 0x1fe000000000100804020100804020), 0x9249248da924924924ef08041de10083bc20), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n50_chk : nodeCheck n50_dom n50_T 7 145 n50_AA n50_HX n50_HY n50_g n50_B n50_av [] n50_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n50_k0 : searchSubQ n50_AA n50_HX n50_HY n50_g n50_B 7 0 (toAvM n50_AA n50_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n50_k1 : searchSubQ n50_AA n50_HX n50_HY n50_g n50_B 7 1 n50_avS = false := by
  decide +kernel

theorem q50 : Sol n50_dom n50_T 7 1 (C n50_dom (n50_av.toFinset : Set Nat)) → False :=
  node_refute n50_dom n50_T 7 145 n50_AA n50_HX n50_HY n50_g n50_B n50_av [] n50_avS n50_chk (by simp) n50_k0 n50_k1

def n51_dom : Nat := 654473703
def n51_T : Nat := 537024932
def n51_av : List Nat := [2496, 159744, 654311424, 16781377, 33562754, 67125508, 537004064]
def n51_AA : Nat := 0x3feffbfeffbfeffbfefefefefefefefefefe
def n51_HX : Nat := 0x1010101010101010100
def n51_HY : Nat := 0x401004010040100400000000000000000000
def n51_g : Nat := 0
def n51_B : Nat := 0
def n51_avS : List W := [(((0x380e0380e0380e03800000000fefefe0000, 0x3fe00000080808080808080808), 0x380e0380e3c60e03808080808f6f6f60808), ((0, 0, 0), (false, 0))), (((0x1c0701c0701c0701c000fefefe0000000000, 0xff80000000101010101010101010), 0x1c0701c08f9c0701c010eeeeee1010101010), ((0, 0, 0), (false, 1))), (((0x200802008020080200fe0000000000000000, 0x3feffbfe0000000000e0e0e0e0e0e0e0e0e0), 0x1fe7f9fe80200802001ee0e0e0e0e0e0e0e0), ((0, 0, 0), (false, 2))), (((0x40100401004010040000000fe0000000000, 0x3fe003fe003fe2a2a2a2a2a2a2a2a2a), 0x40103be103be103be2a2a2ad42a2a2a2a2a), ((0, 0, 0), (false, 3))), (((0x8020080200802008000000000000fe0000, 0xff800ff800ff800545454545454545454), 0x8fd808fd808fd808545454545454aa5454), ((0, 0, 0), (false, 4))), (((0x922489224892248920000fe0000fe0000fe, 0x3fe000000000000000808080808080808080), 0x36c24892248922489280807e80807e80807e), ((0, 0, 0), (false, 5))), (((0x324c9324c9324c9324fefe0000fe0000fe00, 0), 0x324c9324c9324c9324fefe0000fe0000fe00), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n51_chk : nodeCheck n51_dom n51_T 6 143 n51_AA n51_HX n51_HY n51_g n51_B n51_av [] n51_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n51_k0 : searchSubQ n51_AA n51_HX n51_HY n51_g n51_B 6 0 (toAvM n51_AA n51_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n51_k1 : searchSubQ n51_AA n51_HX n51_HY n51_g n51_B 6 1 n51_avS = false := by
  decide +kernel

theorem q51 : Sol n51_dom n51_T 6 1 (C n51_dom (n51_av.toFinset : Set Nat)) → False :=
  node_refute n51_dom n51_T 6 143 n51_AA n51_HX n51_HY n51_g n51_B n51_av [] n51_avS n51_chk (by simp) n51_k0 n51_k1

def n52_dom : Nat := 391906775
def n52_T : Nat := 786820
def n52_av : List Nat := [1472, 6029312, 385875968, 17039425, 34078850, 68157700, 272630800]
def n52_AA : Nat := 0x3efbefbefbefbefbeffeffeffeffeffe
def n52_HX : Nat := 0x1001001001001000
def n52_HY : Nat := 0x41041041041041040000000000000000
def n52_g : Nat := 0
def n52_B : Nat := 0
def n52_avS : List W := [(((0xc30c30c30c30c30c000000ffeffe000, 0x3ef80000030030030030030), 0xc30c30c332c8c30c030030fcefce030), ((0, 0, 0), (false, 0))), (((0x30c30c30c30c30c30ffeffe000000000, 0x3ef800000000c00c00c00c00c0), 0x30c30c0e3b0c30c30f3ef3e0c00c00c0), ((0, 0, 0), (false, 1))), (((0, 0x3efbef80000000000f00f00f00f00f00), 0x3efbef80000000000f00f00f00f00f00), ((0, 0, 0), (false, 2))), (((0x10410410410410410000ffe000000000, 0xf80000f8003e112112112112112), 0x10410b90410b9042e112eec112112112), ((0, 0, 0), (false, 3))), (((0x24924924924924924ffe000000ffe000, 0x3e000000000f80204204204204204), 0x2491a9249249246a4dfa204204dfa204), ((0, 0, 0), (false, 4))), (((0xa28a28a28a28a28a000000ffe000ffe, 0xf80000f80000000440440440440440), 0xad0a28ad0a28a28a440440bbe440bbe), ((0, 0, 0), (false, 5))), (((0, 0x3e00003e03e03e0008a88a88a88a88a8), 0x3e00003e03e03e0008a88a88a88a88a8), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n52_chk : nodeCheck n52_dom n52_T 6 127 n52_AA n52_HX n52_HY n52_g n52_B n52_av [] n52_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n52_k0 : searchSubQ n52_AA n52_HX n52_HY n52_g n52_B 6 0 (toAvM n52_AA n52_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n52_k1 : searchSubQ n52_AA n52_HX n52_HY n52_g n52_B 6 1 n52_avS = false := by
  decide +kernel

theorem q52 : Sol n52_dom n52_T 6 1 (C n52_dom (n52_av.toFinset : Set Nat)) → False :=
  node_refute n52_dom n52_T 6 127 n52_AA n52_HX n52_HY n52_g n52_B n52_av [] n52_avS n52_chk (by simp) n52_k0 n52_k1

def n53_dom : Nat := 374957462
def n53_T : Nat := 606596
def n53_av : List Nat := [1408, 90112, 5767168, 369098752, 34087042, 68174084, 272696336]
def n53_AA : Nat := 0x7efdfbf7efdfbf7effbfeffbfeffbfe
def n53_HX : Nat := 0x1004010040100400
def n53_HY : Nat := 0x8102040810204080000000000000000
def n53_g : Nat := 0
def n53_B : Nat := 0
def n53_avS : List W := [(((0xc183060c183060c00000003feff800, 0x1f8000020080200802008), 0xc183060c19c860c02008023f6fd808), ((0, 0, 0), (false, 0))), (((0x3060c183060c1830003feff80000000, 0xfc00000040100401004010), 0x3060c18309cc1830043eefb81004010), ((0, 0, 0), (false, 1))), (((0x4081020408102040ff8000000000000, 0x3f7e0000000180601806018060), 0x408101f3e8102040e78601806018060), ((0, 0, 0), (false, 2))), (((0, 0x7efdf80000000000e0380e0380e0380), 0x7efdf80000000000e0380e0380e0380), ((0, 0, 0), (false, 3))), (((0x4489122448912244ff80000000ff800, 0x1f8000fc0007e248922489224892), 0x4488ea244751223adb09224892db092), ((0, 0, 0), (false, 4))), (((0x1a3468d1a3468d1a00000ffbfe003fe, 0xfc0007e0000000481204812048120), 0x1ac868d643468d1a48120b7ade482de), ((0, 0, 0), (false, 5))), (((0x2040810204081020003fe0000000000, 0x7e0003f0001fbf009324c9324c9324c), 0x5e4082f20417af20931b29324c9324c), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n53_chk : nodeCheck n53_dom n53_T 7 124 n53_AA n53_HX n53_HY n53_g n53_B n53_av [] n53_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n53_k0 : searchSubQ n53_AA n53_HX n53_HY n53_g n53_B 7 0 (toAvM n53_AA n53_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n53_k1 : searchSubQ n53_AA n53_HX n53_HY n53_g n53_B 7 1 n53_avS = false := by
  decide +kernel

theorem q53 : Sol n53_dom n53_T 7 1 (C n53_dom (n53_av.toFinset : Set Nat)) → False :=
  node_refute n53_dom n53_T 7 124 n53_AA n53_HX n53_HY n53_g n53_B n53_av [] n53_avS n53_chk (by simp) n53_k0 n53_k1

def n54_dom : Nat := 255651855
def n54_T : Nat := 2936844
def n54_av : List Nat := [61440, 3932160, 251658240, 17043457, 34086914, 68173828, 136347656]
def n54_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n54_HX : Nat := 0x1008040201008040200
def n54_HY : Nat := 0x1008040201008040200000000000000000000
def n54_g : Nat := 0
def n54_B : Nat := 0
def n54_avS : List W := [(((0x1c0e070381c0e070380000001feff7f80000, 0x7f80000040201008040201008), 0x1c0e070381c71870380402011f6fb7d81008), ((0, 0, 0), (false, 0))), (((0xe070381c0e070381c0ff7fbfc00000000000, 0xff0000000080402010080402010), 0xe070381c01f70381c0f77bbdc10080402010), ((0, 0, 0), (false, 1))), (((0, 0xff7fbfdfe000000000f0783c1e0f0783c1e0), 0xff7fbfdfe000000000f0783c1e0f0783c1e0), ((0, 0, 0), (false, 2))), (((0x24120904824120904800003fc00007f80000, 0x1fe0000001fe110884422110884422), 0x2412091b62412091b61108bb822117704422), ((0, 0, 0), (false, 3))), (((0x402010080402010080007f80000000000000, 0x3fc00007fbfc0026130984c26130984c), 0x40202fc80405fafc80266c8984c26130984c), ((0, 0, 0), (false, 4))), (((0x90482412090482412000000000ff00001fe, 0x7f80000ff0000000482412090482412090), 0x97b02412f60482412482412090b7241216e), ((0, 0, 0), (false, 5))), (((0x924924924924924924ff00001fe00003fc00, 0xff0000000000000000804020100804020100), 0x6d49249249249249247f40200fe80401fd00), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n54_chk : nodeCheck n54_dom n54_T 7 145 n54_AA n54_HX n54_HY n54_g n54_B n54_av [] n54_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n54_k0 : searchSubQ n54_AA n54_HX n54_HY n54_g n54_B 7 0 (toAvM n54_AA n54_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n54_k1 : searchSubQ n54_AA n54_HX n54_HY n54_g n54_B 7 1 n54_avS = false := by
  decide +kernel

theorem q54 : Sol n54_dom n54_T 7 1 (C n54_dom (n54_av.toFinset : Set Nat)) → False :=
  node_refute n54_dom n54_T 7 145 n54_AA n54_HX n54_HY n54_g n54_B n54_av [] n54_avS n54_chk (by simp) n54_k0 n54_k1

def n55_dom : Nat := 255591375
def n55_T : Nat := 2884492
def n55_av : List Nat := [960, 3932160, 251658240, 17039425, 34078850, 68157700, 136315400]
def n55_AA : Nat := 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe
def n55_HX : Nat := 0x1008040201008040200
def n55_HY : Nat := 0x1008040201008040200000000000000000000
def n55_g : Nat := 0
def n55_B : Nat := 0
def n55_avS : List W := [(((0x1c0e070381c0e070380000001feff7f80000, 0x7f80000040201008040201008), 0x1c0e070381c71870380402011f6fb7d81008), ((0, 0, 0), (false, 0))), (((0xe070381c0e070381c0ff7fbfc00000000000, 0xff0000000080402010080402010), 0xe070381c01f70381c0f77bbdc10080402010), ((0, 0, 0), (false, 1))), (((0, 0xff7fbfdfe000000000f0783c1e0f0783c1e0), 0xff7fbfdfe000000000f0783c1e0f0783c1e0), ((0, 0, 0), (false, 2))), (((0x20100804020100804000003fc00000000000, 0x1fe007f801fe150a8542a150a8542a), 0x2010081be206f881be150aba82a150a8542a), ((0, 0, 0), (false, 3))), (((0x442211088442211088007f80000007f80000, 0x3fc0000003fc00221108844221108844), 0x44222ec8844222ec88226e88844226e88844), ((0, 0, 0), (false, 4))), (((0x90482412090482412000000000ff00001fe, 0x7f80000ff0000000482412090482412090), 0x97b02412f60482412482412090b7241216e), ((0, 0, 0), (false, 5))), (((0x924924924924924924ff00001fe00003fc00, 0xff0000000000000000804020100804020100), 0x6d49249249249249247f40200fe80401fd00), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n55_chk : nodeCheck n55_dom n55_T 7 145 n55_AA n55_HX n55_HY n55_g n55_B n55_av [] n55_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n55_k0 : searchSubQ n55_AA n55_HX n55_HY n55_g n55_B 7 0 (toAvM n55_AA n55_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n55_k1 : searchSubQ n55_AA n55_HX n55_HY n55_g n55_B 7 1 n55_avS = false := by
  decide +kernel

theorem q55 : Sol n55_dom n55_T 7 1 (C n55_dom (n55_av.toFinset : Set Nat)) → False :=
  node_refute n55_dom n55_T 7 145 n55_AA n55_HX n55_HY n55_g n55_B n55_av [] n55_avS n55_chk (by simp) n55_k0 n55_k1

def n56_dom : Nat := 3994575
def n56_T : Nat := 2937740
def n56_av : List Nat := [960, 61440, 3932160, 266305, 532610, 1065220, 2130440]
def n56_AA : Nat := 0x3ffbffbffbffbffbefbefbefbefbefbe
def n56_HX : Nat := 0x41041041041041040
def n56_HY : Nat := 0x40040040040040000000000000000000
def n56_g : Nat := 0
def n56_B : Nat := 0
def n56_avS : List W := [(((0xe00e00e00e00e0000000003efbe000, 0x3ff80000008208208208208208), 0xe00e3f180e00e08208208236db6208), ((0, 0, 0), (false, 0))), (((0x7007007007007000000fbef80000000, 0x3ff80000000010410410410410410), 0x7038f87007007010410baeb90410410), ((0, 0, 0), (false, 1))), (((0x3803803803803803efbe000000000000, 0x3ff80000000000020820820820820820), 0x7fb803803803801e79e820820820820), ((0, 0, 0), (false, 2))), (((0x900900900900900003e000f80000000, 0x3ff8003ff8a28a28a28a28a28a), 0x9009036f89036f8a2b428ad0a28a28a), ((0, 0, 0), (false, 3))), (((0x10210210210210200f8000000003e000, 0x3ff8003ff80014514514514514514), 0x1022fd9022fd90214a9451451452a514), ((0, 0, 0), (false, 4))), (((0x248248248248248000003e000f8003e, 0x3ff80000000000020820820820820820), 0x3db024824824824a082081e8207a081e), ((0, 0, 0), (false, 5))), (((0x2492492492492493e000f8003e000f80, 0), 0x2492492492492493e000f8003e000f80), ((0, 0, 0), (false, 6)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n56_chk : nodeCheck n56_dom n56_T 7 127 n56_AA n56_HX n56_HY n56_g n56_B n56_av [] n56_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n56_k0 : searchSubQ n56_AA n56_HX n56_HY n56_g n56_B 7 0 (toAvM n56_AA n56_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n56_k1 : searchSubQ n56_AA n56_HX n56_HY n56_g n56_B 7 1 n56_avS = false := by
  decide +kernel

theorem q56 : Sol n56_dom n56_T 7 1 (C n56_dom (n56_av.toFinset : Set Nat)) → False :=
  node_refute n56_dom n56_T 7 127 n56_AA n56_HX n56_HY n56_g n56_B n56_av [] n56_avS n56_chk (by simp) n56_k0 n56_k1

def n57_dom : Nat := 801045487
def n57_T : Nat := 539941804
def n57_av : List Nat := [3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168, 545392672]
def n57_AA : Nat := 0x1fffdfffdfffdfffdfffdfffdfffdfffdfffdfffdffbff7feffdffbff7feffdffbff7feffdffbff7fe
def n57_HX : Nat := 0x200400801002004008010020040080100200400800
def n57_HY : Nat := 0x2000200020002000200020002000200020002000000000000000000000000000000000000000000000
def n57_g : Nat := 0x42108421084210
def n57_B : Nat := 0x4e7294a5294a52
def n57_avS : List W := [(((0x1e001e001e001e001e001e001e001e001e001e00000000000000000000001ffbff7feffc00000000, 0x1fffc0000000002004008010020040080100200400801002004008), 0x1e001e001e001e001e001e001e1fe1c01e001e00200400801002004008011fdbfb7f6fec02004008), ((0x802100020, 0, 0x802100020), (false, 0))), (((0x1e001e001e001e001e001e001e001e001e001e0000000000001ffbff7feffc0000000000000000000, 0x1fffc00000000000004008010020040080100200400801002004008010), 0x1e001e001e001e001e001e01e1fc1e001e001e0004008010021fbbf77eefdc0400801002004008010), ((0x10040008400, 0, 0x10040008400), (false, 1))), (((0xe000e000e000e000e000e000e000e000e000e000003ff7feffc000000000000000000000000000000, 0x1fffdfffc0000000000000000180300600c0180300600c0180300600c018030060), 0xe000e000e000e0011ffd1ffce000e000e000e000183cf79ef3c180300600c0180300600c018030060), ((0x4200000000000, 0, 0x4200000000000), (false, 2))), (((0x10001000100010001000100010001000100010001ff800000000000000000000000000000000000000, 0x1fffdfffdfffdfffc000000000000000000000001e03c0780f01e03c0780f01e03c0780f01e03c0780), 0xfffcfffcfffcfffd0001000100010001000100001fbc0780f01e03c0780f01e03c0780f01e03c0780), ((1, 0, 1), (false, 3))), (((0x220022002200220022002200220022002200220000000000ffc00000000ffc0000000000000000000, 0x1fffc000000000001fffc0001fffc2284508a1142284508a1142284508a1142284508a), 0x220022002201ddfc220022002201ddfc2201ddfc2284508aee82284508aee82284508a1142284508a), ((0x8000, 0, 0x8000), (false, 4))), (((0x4020402040204020402040204020402040204020000007fe0000000000000000000000ffc00000000, 0x1fffc000000000001fffc0001fffc00004508a1142284508a1142284508a1142284508a114), 0x40204021bfdc402040204021bfdc4021bfdc40204508a6ea2284508a1142284508a114dd44508a114), ((0x100000, 0, 0x100000), (false, 5))), (((0x44404440444044404440444044404440444044400000000000000007fe000000007fe000000007fe, 0x1fffc000000000001fffc000000000000000088110220440881102204408811022044088110220), 0x445fbb8044404440445fbb8044404440444044488110220440881105de440881105de440881105de), ((0x200042000000, 0, 0x200042000000), (false, 6))), (((0x8888888888888888888888888888888888888888003ff000000003ff000000003ff000000003ff000, 0x1fffc00000000000000000000000000000000000100200400801002004008010020040080100200400), 0x17774888888888888888888888888888888888889001ff400801001ff400801001ff400801001ff400), ((0x4000000000420, 0, 0x4000000000420), (false, 7))), (((0x11111111111111111111111111111111111111111ff800000001ff800000001ff800000001ff800000, 0x1fffc0000000000000000000010020040080100200400801002004008010020040), 0x11111111111111110eeed11111111111111111111ef820040081ef820040081ef820040081ef820040), ((0x10800000001, 0, 0x10800000001), (false, 8)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n57_chk : nodeCheck n57_dom n57_T 10 326 n57_AA n57_HX n57_HY n57_g n57_B n57_av [(n56_dom, n56_T, 8, n56_av), (n49_dom, n49_T, 8, n49_av), (n50_dom, n50_T, 8, n50_av), (n44_dom, n44_T, 8, n44_av), (n45_dom, n45_T, 8, n45_av), (n46_dom, n46_T, 8, n46_av), (n47_dom, n47_T, 8, n47_av), (n54_dom, n54_T, 8, n54_av), (n55_dom, n55_T, 8, n55_av), (n48_dom, n48_T, 7, n48_av), (n51_dom, n51_T, 7, n51_av)] n57_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n57_k0 : searchSubQ n57_AA n57_HX n57_HY n57_g n57_B 10 0 (toAvM n57_AA n57_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n57_k1 : searchSubQ n57_AA n57_HX n57_HY n57_g n57_B 10 1 n57_avS = false := by
  decide +kernel

theorem q57 : Sol n57_dom n57_T 10 1 (C n57_dom (n57_av.toFinset : Set Nat)) → False :=
  node_refute n57_dom n57_T 10 326 n57_AA n57_HX n57_HY n57_g n57_B n57_av [(n56_dom, n56_T, 8, n56_av), (n49_dom, n49_T, 8, n49_av), (n50_dom, n50_T, 8, n50_av), (n44_dom, n44_T, 8, n44_av), (n45_dom, n45_T, 8, n45_av), (n46_dom, n46_T, 8, n46_av), (n47_dom, n47_T, 8, n47_av), (n54_dom, n54_T, 8, n54_av), (n55_dom, n55_T, 8, n55_av), (n48_dom, n48_T, 7, n48_av), (n51_dom, n51_T, 7, n51_av)] n57_avS n57_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q56, q49, q50, q44, q45, q46, q47, q54, q55, q48, q51]) n57_k0 n57_k1

def n58_dom : Nat := 1073741823
def n58_T : Nat := 540007340
def n58_av : List Nat := [4032, 258048, 16515072, 1056964608, 17043521, 34087042, 68174084, 136348168, 272696336, 545392672]
def n58_AA : Nat := 0x3fffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe
def n58_HX : Nat := 0x1000200040008001000200040008001000200040008001000200040008000
def n58_HY : Nat := 0x400020001000080004000200010000800040002000100008000400020000000000000000000000000000000000000000000000000000000000000000
def n58_g : Nat := 0x1084210842108421084210
def n58_B : Nat := 0x14a52939ce739ce739ce70
def n58_avS : List W := [(((0x1e000f00078003c001e000f00078003c001e000f00078003c001e000f00000000000000000000000000000000001fffbfff7ffefffc00000000000, 0x1fffeffff0000000000000006000c00180030006000c00180030006000c00180030006000c00180030), 0x1e000f00078003c001e000f00078003c001e1ff0eff87003c001e000f0006000c00180030006000c001800300061ff3bfe77fceff9c00c00180030), ((0x80210002100000, 0, 0x80210002100000), (false, 0))), (((0x3e001f000f8007c003e001f000f8007c003e001f000f8007c003e001f00000000000000000fffdfffbfff7ffefffc00000000000000000000000000, 0x3fffc000000000000000000000008001000200040008001000200040008001000200040008001000200040), 0x3e001f000f8007c003e001f000f8007c03c1fc1f000f8007c003e001f00008001000200040ff7dfefbfdf7fbeff7c01000200040008001000200040), ((0x21004000840100000, 0, 0x21004000840100000), (false, 1))), (((0x1c000e000700038001c000e000700038001c000e000700038001c000e0000001fffbfff7ffe000000000000000000000000000000000000000000000, 0x1fffeffff7fff8000000000000000000000000007000e001c0038007000e001c0038007000e001c0038007000e001c00380), 0x1c000e000700038001c0011ffe8fff47ff9c000e000700038001c000e0000701f1fbe3f7c7e07000e001c0038007000e001c0038007000e001c00380), ((0x108400000000000000000, 0, 0x108400000000000000000), (false, 2))), (((0x200010000800040002000100008000400020001000080004000200010000fffc00000000000000000000000000000000000000000000000000000000, 0x3fffdfffeffff7fffbfffc00000000000000000000000000000000000000f801f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00), 0x1fffcfffe7fff3fff9fffd0000800040002000100008000400020001000007fdf003e007c00f801f003e007c00f801f003e007c00f801f003e007c00), ((0x8020, 0, 0x8020), (false, 3))), (((0x42002100108008400420021001080084004200210010800840042002100000000000007ffe000000000000000fffc00000000000000000000000000, 0x3fffc000000000000000000000ffff000000001fffe082410482090412082410482090412082410482090412082410482090412), 0x42002100108008403bdfc210010800840042002100ef7f084004201defe082410482097bec082410482090412f7d810482090412082410482090412), ((0x400000000800000400, 0, 0x400000000800000400), (false, 4))), (((0x8020401020081004080204010200810040802040102008100408020401000000003fff0000000000000000000000000000000000fffc00000000000, 0x7fff800000000000000003fffc0000000000003fffc0000108821104220844108821104220844108821104220844108821104220844), 0x8020401020086ffb8802040102008100437fdc40102008100437fdc401010882113bdd0844108821104220844108821104220844ef7421104220844), ((0x10000100000, 0, 0x10000100000), (false, 5))), (((0x4440222011100888044402220111008880444022201110088804440222000000000000000000000000007ffe000000000007ffe000000000007ffe, 0xffff000000000000000007fff80000000000000000000000000210042008401080210042008401080210042008401080210042008401080), 0x4440222feee008880444022201117f7700444022201110088804440222210042008401080210042008406f7e210042008406f7e210042008406f7e), ((0x8400004200000000020, 0, 0x8400004200000000020), (false, 6))), (((0x1088884444222211110888844442222111108888444422221111088884440001fff8000000000000003fff000000000003fff000000000003fff0000, 0x1fffe000000000000000000000000000000000000000000000000000400080010002000400080010002000400080010002000400080010002000), 0x108897bba42222111108888444422221111088884444222211110888844440017ff9000200040008002fff200040008002fff200040008002fff2000), ((0x100020000000042000420, 0, 0x100020000000042000420), (false, 7))), (((0x100008000400020001000080004000200010000800040002000100008000000000000000000001fff80000000000000000000000000000000000000, 0x3fffc000000000000000000000ffff000000001fffe00007fff800000000825104a20944128825104a20944128825104a20944128825104a20944128), 0x3effc080004000200010000800fbff020001001f7fe04007dff810000800825104a209441288250fb5a0944128825104a20944128825104a20944128), ((0x108001084210842008001, 0, 0x108001084210842008001), (false, 8))), (((0x221111088884444222211110888844442222111108888444422221111088fffc00000000000fffc000000000000001fff800000000001fff80000000, 0x1fffe0000000000000000000000000000000000040008001000200040008001000200040008001000200040008001000200), 0x2211110888844442222110ef768844442222111108888444422221111088fbfc08001000200fbfc080010002000401f7f810002000401f7f81000200), ((0x21080000000008400, 0, 0x21080000000008400), (false, 9)))]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem n58_chk : nodeCheck n58_dom n58_T 11 479 n58_AA n58_HX n58_HY n58_g n58_B n58_av [(n57_dom, n57_T, 11, n57_av), (n43_dom, n43_T, 8, n43_av), (n53_dom, n53_T, 8, n53_av), (n56_dom, n56_T, 8, n56_av), (n41_dom, n41_T, 8, n41_av), (n49_dom, n49_T, 8, n49_av), (n50_dom, n50_T, 8, n50_av), (n44_dom, n44_T, 8, n44_av), (n45_dom, n45_T, 8, n45_av), (n46_dom, n46_T, 8, n46_av), (n47_dom, n47_T, 8, n47_av), (n54_dom, n54_T, 8, n54_av), (n55_dom, n55_T, 8, n55_av), (n52_dom, n52_T, 7, n52_av), (n42_dom, n42_T, 7, n42_av), (n48_dom, n48_T, 7, n48_av), (n51_dom, n51_T, 7, n51_av)] n58_avS = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n58_k0 : searchSubQ n58_AA n58_HX n58_HY n58_g n58_B 11 0 (toAvM n58_AA n58_avS) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem n58_k1 : searchSubQ n58_AA n58_HX n58_HY n58_g n58_B 11 1 n58_avS = false := by
  decide +kernel

theorem q58 : Sol n58_dom n58_T 11 1 (C n58_dom (n58_av.toFinset : Set Nat)) → False :=
  node_refute n58_dom n58_T 11 479 n58_AA n58_HX n58_HY n58_g n58_B n58_av [(n57_dom, n57_T, 11, n57_av), (n43_dom, n43_T, 8, n43_av), (n53_dom, n53_T, 8, n53_av), (n56_dom, n56_T, 8, n56_av), (n41_dom, n41_T, 8, n41_av), (n49_dom, n49_T, 8, n49_av), (n50_dom, n50_T, 8, n50_av), (n44_dom, n44_T, 8, n44_av), (n45_dom, n45_T, 8, n45_av), (n46_dom, n46_T, 8, n46_av), (n47_dom, n47_T, 8, n47_av), (n54_dom, n54_T, 8, n54_av), (n55_dom, n55_T, 8, n55_av), (n52_dom, n52_T, 7, n52_av), (n42_dom, n42_T, 7, n42_av), (n48_dom, n48_T, 7, n48_av), (n51_dom, n51_T, 7, n51_av)] n58_avS n58_chk (by intro s hs; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [q57, q43, q53, q56, q41, q49, q50, q44, q45, q46, q47, q54, q55, q52, q42, q48, q51]) n58_k0 n58_k1

theorem lower_bound (cir : Circuit) (hF : FanInTwo cir) (hN : PEqualNP.NotBracket.notCount cir ≤ 1)
    (hR : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) cir) :
    13 ≤ cir.size := by
  by_contra hlt
  have hq : cir.size ≤ 12 := by omega
  have hsol := Sol_mono (bridge cir hF hN hR) hq le_rfl subset_rfl
  obtain ⟨k', hk', t', ht', S0, hS0sub, hmin⟩ := Sol_min_live hsol
  have hS0m : ∀ x ∈ S0, x &&& ALL36 = x := by
    intro x hx
    rcases hS0sub hx with h1 | (h0 | hm)
    · exact rawWires_sub x (List.mem_toFinset.mp h1)
    · rw [h0]; simp
    · rw [hm]; exact Nat.and_self _
  have hprop := Min_proper (by decide : TARGET &&& ALL36 = TARGET) (by decide : TARGET ≠ 0) (by decide : TARGET ≠ ALL36) hS0m hmin
  have hS0 : S0 ⊆ rawWires.toFinset := by
    intro x hx
    rcases hS0sub hx with h1 | (h0 | hm)
    · exact h1
    · rw [h0] at hx; exact False.elim (hprop.1 hx)
    · rw [hm] at hx; exact False.elim (hprop.2 hx)
  have hF0 : rawWires.getD 0 0 ∉ S0 :=
    peel_wire hmin hk' ht' hS0 [] (by simp) 0 n40_dom n40_T n40_av (by decide) q40
  have hF1 : rawWires.getD 5 0 ∉ S0 :=
    peel_wire hmin hk' ht' hS0 [0] (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact hF0) 5 n58_dom n58_T n58_av (by decide) q58
  exact unsep_false hmin.1 hS0 [0, 5] (by intro i h; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rcases h with rfl | rfl; exacts [hF0, hF1]) 2 32 (by decide)

def witness : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [20, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [22, 12]⟩, ⟨.or, [23, 21]⟩], 24⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

theorem witness_readsBack : ReadsBack 12 witness := by
  decide

theorem witness_notCount : PEqualNP.NotBracket.notCount witness ≤ 1 := by
  rw [notCount_eq]; decide

theorem witness_size : witness.size ≤ 13 := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem witness_represents :
    Represents (fun (i j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) witness := by
  decide +kernel

theorem upper_bound :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧
      Represents (fun (i j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) C :=
  ⟨witness, witness_fanInTwo, witness_readsBack, witness_notCount, witness_size, witness_represents⟩

end PEqualNP.Outside.V_meta_124881__k13

theorem PEqualNP.Outside.V_meta_124881__k13 :
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧
    C.size ≤ 13 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9129941932 (6 * i.val + j.val)) C) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
    PEqualNP.NotBracket.notCount C ≤ 1 →
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 9129941932 (6 * i.val + j.val)) C →
    13 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124881__k13.upper_bound, fun C hF _ hN hR => PEqualNP.Outside.V_meta_124881__k13.lower_bound C hF hN hR⟩
