import Mathlib.Data.Finset.Card

set_option maxHeartbeats 600000 in
theorem PEqualNP.Outside.L_lib_31102 : (let N : List (List ℕ) := [[3, 4], [2, 12], [13, 14], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [1, 2, 11], [1, 2], [0, 2], [0, 14, 15], [1, 15, 16], [0, 16, 17], [1, 17, 18], [0, 18, 19], [1, 19, 20], [0, 20, 21], [1, 21, 22], [0, 22, 23], [1, 23, 24], [0, 24, 25], [1, 25, 26], [0, 26, 27], [1, 27, 28], [0, 28, 29], [1, 29, 30], [0, 30, 31], [1, 31, 32], [0, 1, 32], [0, 1]]
∀ M : List (List ℕ), M.length = 33 →
  (∀ v : ℕ, v < 33 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 33 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 32 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have P : ∀ v a b : ℕ, v < 33 →
      ∃ w, w ∈ M.getD v [] ∧ w < 33 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
    intro v a b hv
    by_contra h
    have hsub : (M.getD v []).toFinset ⊆ ({a, b} : Finset ℕ) := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have h1 := (hM v hv).2.1 x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr hxb
        · exact False.elim (h ⟨x, hx, h1.1, h1.2, hxa, hxb⟩)
    have hcard := Finset.card_le_card hsub
    have h2 : ({a, b} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have h3 := (hM v hv).2.2
    omega
  let edgesOk (es : List (ℕ × ℕ)) : Prop :=
    es.foldr (fun e acc => e.2 ∈ M.getD e.1 [] ∧ acc) True
  have edgesOk_mem : ∀ es, edgesOk es → ∀ e ∈ es, e.2 ∈ M.getD e.1 [] := by
    intro es h
    induction es with
    | nil => intro _ he; cases he
    | cons hd tl ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | ht
      · exact h.1
      · exact ih h.2 e ht
  let lassoEdges (L : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
    (List.range L.length).map (fun j => (L.getD j 0, L.getD (if j + 1 < L.length then j + 1 else r) 0))
  let idxStep (k r : ℕ) : ℕ → ℕ :=
    Nat.rec 0 (fun _ j => if j + 1 < k then j + 1 else r)
  have idxStep_lt : ∀ k r i, 0 < k → r < k → idxStep k r i < k := by
    intro k r i hk hr
    induction i with
    | zero => exact hk
    | succ m _ =>
      change (if idxStep k r m + 1 < k then idxStep k r m + 1 else r) < k
      split_ifs with h
      · exact h
      · exact hr
  have getD_mem : ∀ (L : List ℕ) (j : ℕ), j < L.length → L.getD j 0 ∈ L := by
    intro L
    induction L with
    | nil => intro j hj; simp at hj
    | cons a tl ih =>
      intro j hj
      cases j with
      | zero => exact List.mem_cons_self
      | succ j' => exact List.mem_cons_of_mem a (ih j' (Nat.lt_of_succ_lt_succ hj))
  have W : ∀ (pa qb : List ℕ) (r1 r2 : ℕ),
      edgesOk (lassoEdges pa r1) →
      edgesOk (lassoEdges qb r2) →
      (pa.getD 0 0 == 26 && qb.getD 0 0 == 32 &&
       decide (0 < pa.length) && decide (r1 < pa.length) &&
       decide (0 < qb.length) && decide (r2 < qb.length) &&
       pa.all (fun x => qb.all (fun y => x != y))) = true →
      ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 32 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
    intro pa qb r1 r2 hpa hqb hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hp0, hq0⟩, hpl⟩, hr1⟩, hql⟩, hr2⟩, hdisj⟩
    let p : ℕ → ℕ := fun i => pa.getD (idxStep pa.length r1 i) 0
    let q : ℕ → ℕ := fun j => qb.getD (idxStep qb.length r2 j) 0
    refine ⟨p, q, hp0, hq0, ?_, ?_⟩
    · intro i
      have hi := idxStep_lt pa.length r1 i hpl hr1
      have hj := idxStep_lt qb.length r2 i hql hr2
      have em1 : (pa.getD (idxStep pa.length r1 i) 0,
                  pa.getD (if idxStep pa.length r1 i + 1 < pa.length then idxStep pa.length r1 i + 1 else r1) 0) ∈
                 lassoEdges pa r1 :=
        List.mem_map_of_mem (List.mem_range.mpr hi)
      have em2 : (qb.getD (idxStep qb.length r2 i) 0,
                  qb.getD (if idxStep qb.length r2 i + 1 < qb.length then idxStep qb.length r2 i + 1 else r2) 0) ∈
                 lassoEdges qb r2 :=
        List.mem_map_of_mem (List.mem_range.mpr hj)
      exact ⟨edgesOk_mem _ hpa _ em1, edgesOk_mem _ hqb _ em2⟩
    · intro i j
      have hi := idxStep_lt pa.length r1 i hpl hr1
      have hj := idxStep_lt qb.length r2 j hql hr2
      exact hdisj (p i) (getD_mem pa _ hi) (q j) (getD_mem qb _ hj)
  let T : True := trivial
  let no {Q : Prop} {x : ℕ} (h : x ≠ x) : Q := (h rfl).elim
  let bad {Q : Prop} {k : ℕ} (h : k + 33 < 33) : Q := (Nat.not_lt.mpr (Nat.le_add_left 33 k) h).elim
  have e0_3 : 3 ∈ M.getD 0 [] := (hM 0 (by decide)).1 3 (by decide)
  have e0_4 : 4 ∈ M.getD 0 [] := (hM 0 (by decide)).1 4 (by decide)
  have e1_2 : 2 ∈ M.getD 1 [] := (hM 1 (by decide)).1 2 (by decide)
  have e1_12 : 12 ∈ M.getD 1 [] := (hM 1 (by decide)).1 12 (by decide)
  have e2_13 : 13 ∈ M.getD 2 [] := (hM 2 (by decide)).1 13 (by decide)
  have e2_14 : 14 ∈ M.getD 2 [] := (hM 2 (by decide)).1 14 (by decide)
  have e3_1 : 1 ∈ M.getD 3 [] := (hM 3 (by decide)).1 1 (by decide)
  have e3_5 : 5 ∈ M.getD 3 [] := (hM 3 (by decide)).1 5 (by decide)
  have e4_2 : 2 ∈ M.getD 4 [] := (hM 4 (by decide)).1 2 (by decide)
  have e4_5 : 5 ∈ M.getD 4 [] := (hM 4 (by decide)).1 5 (by decide)
  have e4_6 : 6 ∈ M.getD 4 [] := (hM 4 (by decide)).1 6 (by decide)
  have e5_1 : 1 ∈ M.getD 5 [] := (hM 5 (by decide)).1 1 (by decide)
  have e5_6 : 6 ∈ M.getD 5 [] := (hM 5 (by decide)).1 6 (by decide)
  have e5_7 : 7 ∈ M.getD 5 [] := (hM 5 (by decide)).1 7 (by decide)
  have e6_2 : 2 ∈ M.getD 6 [] := (hM 6 (by decide)).1 2 (by decide)
  have e6_7 : 7 ∈ M.getD 6 [] := (hM 6 (by decide)).1 7 (by decide)
  have e6_8 : 8 ∈ M.getD 6 [] := (hM 6 (by decide)).1 8 (by decide)
  have e7_1 : 1 ∈ M.getD 7 [] := (hM 7 (by decide)).1 1 (by decide)
  have e7_8 : 8 ∈ M.getD 7 [] := (hM 7 (by decide)).1 8 (by decide)
  have e7_9 : 9 ∈ M.getD 7 [] := (hM 7 (by decide)).1 9 (by decide)
  have e8_2 : 2 ∈ M.getD 8 [] := (hM 8 (by decide)).1 2 (by decide)
  have e8_9 : 9 ∈ M.getD 8 [] := (hM 8 (by decide)).1 9 (by decide)
  have e8_10 : 10 ∈ M.getD 8 [] := (hM 8 (by decide)).1 10 (by decide)
  have e9_1 : 1 ∈ M.getD 9 [] := (hM 9 (by decide)).1 1 (by decide)
  have e9_11 : 11 ∈ M.getD 9 [] := (hM 9 (by decide)).1 11 (by decide)
  have e10_1 : 1 ∈ M.getD 10 [] := (hM 10 (by decide)).1 1 (by decide)
  have e10_11 : 11 ∈ M.getD 10 [] := (hM 10 (by decide)).1 11 (by decide)
  have e11_1 : 1 ∈ M.getD 11 [] := (hM 11 (by decide)).1 1 (by decide)
  have e11_2 : 2 ∈ M.getD 11 [] := (hM 11 (by decide)).1 2 (by decide)
  have e12_0 : 0 ∈ M.getD 12 [] := (hM 12 (by decide)).1 0 (by decide)
  have e12_2 : 2 ∈ M.getD 12 [] := (hM 12 (by decide)).1 2 (by decide)
  have e13_0 : 0 ∈ M.getD 13 [] := (hM 13 (by decide)).1 0 (by decide)
  have e13_14 : 14 ∈ M.getD 13 [] := (hM 13 (by decide)).1 14 (by decide)
  have e13_15 : 15 ∈ M.getD 13 [] := (hM 13 (by decide)).1 15 (by decide)
  have e14_1 : 1 ∈ M.getD 14 [] := (hM 14 (by decide)).1 1 (by decide)
  have e14_15 : 15 ∈ M.getD 14 [] := (hM 14 (by decide)).1 15 (by decide)
  have e14_16 : 16 ∈ M.getD 14 [] := (hM 14 (by decide)).1 16 (by decide)
  have e15_0 : 0 ∈ M.getD 15 [] := (hM 15 (by decide)).1 0 (by decide)
  have e15_16 : 16 ∈ M.getD 15 [] := (hM 15 (by decide)).1 16 (by decide)
  have e15_17 : 17 ∈ M.getD 15 [] := (hM 15 (by decide)).1 17 (by decide)
  have e16_1 : 1 ∈ M.getD 16 [] := (hM 16 (by decide)).1 1 (by decide)
  have e16_17 : 17 ∈ M.getD 16 [] := (hM 16 (by decide)).1 17 (by decide)
  have e16_18 : 18 ∈ M.getD 16 [] := (hM 16 (by decide)).1 18 (by decide)
  have e17_0 : 0 ∈ M.getD 17 [] := (hM 17 (by decide)).1 0 (by decide)
  have e17_18 : 18 ∈ M.getD 17 [] := (hM 17 (by decide)).1 18 (by decide)
  have e17_19 : 19 ∈ M.getD 17 [] := (hM 17 (by decide)).1 19 (by decide)
  have e18_1 : 1 ∈ M.getD 18 [] := (hM 18 (by decide)).1 1 (by decide)
  have e18_19 : 19 ∈ M.getD 18 [] := (hM 18 (by decide)).1 19 (by decide)
  have e19_0 : 0 ∈ M.getD 19 [] := (hM 19 (by decide)).1 0 (by decide)
  have e19_20 : 20 ∈ M.getD 19 [] := (hM 19 (by decide)).1 20 (by decide)
  have e20_1 : 1 ∈ M.getD 20 [] := (hM 20 (by decide)).1 1 (by decide)
  have e20_21 : 21 ∈ M.getD 20 [] := (hM 20 (by decide)).1 21 (by decide)
  have e20_22 : 22 ∈ M.getD 20 [] := (hM 20 (by decide)).1 22 (by decide)
  have e21_0 : 0 ∈ M.getD 21 [] := (hM 21 (by decide)).1 0 (by decide)
  have e21_22 : 22 ∈ M.getD 21 [] := (hM 21 (by decide)).1 22 (by decide)
  have e22_1 : 1 ∈ M.getD 22 [] := (hM 22 (by decide)).1 1 (by decide)
  have e22_23 : 23 ∈ M.getD 22 [] := (hM 22 (by decide)).1 23 (by decide)
  have e23_0 : 0 ∈ M.getD 23 [] := (hM 23 (by decide)).1 0 (by decide)
  have e23_25 : 25 ∈ M.getD 23 [] := (hM 23 (by decide)).1 25 (by decide)
  have e24_1 : 1 ∈ M.getD 24 [] := (hM 24 (by decide)).1 1 (by decide)
  have e24_26 : 26 ∈ M.getD 24 [] := (hM 24 (by decide)).1 26 (by decide)
  have e25_0 : 0 ∈ M.getD 25 [] := (hM 25 (by decide)).1 0 (by decide)
  have e25_26 : 26 ∈ M.getD 25 [] := (hM 25 (by decide)).1 26 (by decide)
  have e26_1 : 1 ∈ M.getD 26 [] := (hM 26 (by decide)).1 1 (by decide)
  have e26_27 : 27 ∈ M.getD 26 [] := (hM 26 (by decide)).1 27 (by decide)
  have e26_28 : 28 ∈ M.getD 26 [] := (hM 26 (by decide)).1 28 (by decide)
  have e27_0 : 0 ∈ M.getD 27 [] := (hM 27 (by decide)).1 0 (by decide)
  have e27_29 : 29 ∈ M.getD 27 [] := (hM 27 (by decide)).1 29 (by decide)
  have e28_1 : 1 ∈ M.getD 28 [] := (hM 28 (by decide)).1 1 (by decide)
  have e28_29 : 29 ∈ M.getD 28 [] := (hM 28 (by decide)).1 29 (by decide)
  have e28_30 : 30 ∈ M.getD 28 [] := (hM 28 (by decide)).1 30 (by decide)
  have e29_0 : 0 ∈ M.getD 29 [] := (hM 29 (by decide)).1 0 (by decide)
  have e29_30 : 30 ∈ M.getD 29 [] := (hM 29 (by decide)).1 30 (by decide)
  have e30_1 : 1 ∈ M.getD 30 [] := (hM 30 (by decide)).1 1 (by decide)
  have e30_31 : 31 ∈ M.getD 30 [] := (hM 30 (by decide)).1 31 (by decide)
  have e31_0 : 0 ∈ M.getD 31 [] := (hM 31 (by decide)).1 0 (by decide)
  have e31_1 : 1 ∈ M.getD 31 [] := (hM 31 (by decide)).1 1 (by decide)
  have e32_0 : 0 ∈ M.getD 32 [] := (hM 32 (by decide)).1 0 (by decide)
  have e32_1 : 1 ∈ M.getD 32 [] := (hM 32 (by decide)).1 1 (by decide)
  exact (
match P 11 1 2 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 1 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| 1,_,_,_,h,_ => no h
| 2,_,_,_,_,h => no h
| 3,h1,_,_,_,_ => (W [26,1,2,14] [32,0,3,5,7,9,11] 1 2 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_7,e7_9,e9_11,h1,T⟩ rfl)
| 4,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 2 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| 5,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,5,7,9,11] 1 3 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,T⟩ rfl)
| 6,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 3 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| 7,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,7,9,11] 1 4 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_7,e7_9,e9_11,h1,T⟩ rfl)
| 8,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 4 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| 9,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 5 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| 10,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,10,11] 1 5 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,T⟩ rfl)
| 11,_,_,h,_,_ => no h
| 12,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11,12] 1 1 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,e12_0,T⟩ rfl)
| 13,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11,13] 1 1 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,e13_0,T⟩ rfl)
| 14,h1,_,_,_,_ => (match P 12 0 2 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,_,_,_,h,_ => no h
| 1,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,T⟩ rfl)
| 2,_,_,_,_,h => no h
| 3,h2,_,_,_,_ => (W [26,28,29,0,4,2,13] [32,1,12,3] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e3_1,T⟩ rfl)
| 4,h2,_,_,_,_ => (W [26,28,29,0,3,5,7,9,11,14,16,17] [32,1,12,4,6,8,10] 3 1 ⟨e26_28,e28_29,e29_0,e0_3,e3_5,e5_7,e7_9,e9_11,h1,e14_16,e16_17,e17_0,T⟩ ⟨e32_1,e1_12,h2,e4_6,e6_8,e8_10,e10_1,T⟩ rfl)
| 5,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,5] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e5_1,T⟩ rfl)
| 6,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,6,8,9] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e6_8,e8_9,e9_1,T⟩ rfl)
| 7,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,7] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e7_1,T⟩ rfl)
| 8,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,8,9] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e8_9,e9_1,T⟩ rfl)
| 9,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,9] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e9_1,T⟩ rfl)
| 10,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,10] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e10_1,T⟩ rfl)
| 11,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12,11] 2 1 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,e11_1,T⟩ rfl)
| 12,_,_,h,_,_ => no h
| 13,h2,_,_,_,_ => (match P 2 13 14 (by decide) with
| ⟨w,hw,hl,hv,ha,hb⟩ => match w,hw,hl,hv,ha,hb with
| 0,h3,_,_,_,_ => (W [26,1,12,13,14] [32,0,3,5,7,8,2] 1 1 ⟨e26_1,e1_12,h2,e13_14,e14_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_7,e7_8,e8_2,h3,T⟩ rfl)
| 1,h3,_,_,_,_ => (W [26,27,0,4,5,7,9,11,14,15] [32,1,2] 2 1 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,T⟩ rfl)
| 2,_,_,h,_,_ => no h
| 3,h3,_,_,_,_ => (W [26,27,0,4,6,8,10,11,14,15] [32,1,2,3] 2 1 ⟨e26_27,e27_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e3_1,T⟩ rfl)
| 4,h3,_,_,_,_ => (W [26,1,12,13,14] [32,0,4,2] 1 2 ⟨e26_1,e1_12,h2,e13_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_2,h3,T⟩ rfl)
| 5,h3,_,_,_,_ => (W [26,27,0,4,6,8,10,11,14,16,17] [32,1,2,5] 2 1 ⟨e26_27,e27_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e14_16,e16_17,e17_0,T⟩ ⟨e32_1,e1_2,h3,e5_1,T⟩ rfl)
| 6,h3,_,_,_,_ => (W [26,27,0,4,5,7,9,11,14,16,17] [32,1,2,6] 2 2 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e14_16,e16_17,e17_0,T⟩ ⟨e32_1,e1_2,h3,e6_2,T⟩ rfl)
| 7,h3,_,_,_,_ => (W [26,27,0,4,6,8,10,11,14,15] [32,1,2,7] 2 1 ⟨e26_27,e27_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e7_1,T⟩ rfl)
| 8,h3,_,_,_,_ => (W [26,27,0,4,5,7,9,11,14,15] [32,1,2,8] 2 2 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e8_2,T⟩ rfl)
| 9,h3,_,_,_,_ => (W [26,27,0,4,5,7,8,10,11,14,15] [32,1,2,9] 2 1 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_8,e8_10,e10_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e9_1,T⟩ rfl)
| 10,h3,_,_,_,_ => (W [26,27,0,4,5,7,9,11,14,15] [32,1,2,10] 2 1 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e10_1,T⟩ rfl)
| 11,h3,_,_,_,_ => (W [26,1,12,13,14] [32,0,4,2,11] 1 3 ⟨e26_1,e1_12,h2,e13_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_2,h3,e11_2,T⟩ rfl)
| 12,h3,_,_,_,_ => (W [26,27,0,4,6,8,10,11,14,15] [32,1,2,12] 2 2 ⟨e26_27,e27_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,e12_2,T⟩ rfl)
| 13,_,_,_,h,_ => no h
| 14,_,_,_,_,h => no h
| 15,h3,_,_,_,_ => (W [26,28,29,0,4,2,15] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e15_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 16,h3,_,_,_,_ => (W [26,28,29,0,4,2,16,18,19] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e16_18,e18_19,e19_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 17,h3,_,_,_,_ => (W [26,28,29,0,4,2,17] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e17_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 18,h3,_,_,_,_ => (W [26,28,29,0,4,2,18,19] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e18_19,e19_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 19,h3,_,_,_,_ => (W [26,28,29,0,4,2,19] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e19_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 20,h3,_,_,_,_ => (W [26,28,29,0,4,2,20,22,23] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e20_22,e22_23,e23_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 21,h3,_,_,_,_ => (W [26,28,29,0,4,2,21] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e21_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 22,h3,_,_,_,_ => (W [26,28,29,0,4,2,22,23] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e22_23,e23_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 23,h3,_,_,_,_ => (W [26,28,29,0,4,2,23] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e23_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 24,h3,_,_,_,_ => (W [26,28,29,0,4,2,24] [32,1,12,13,14] 0 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e24_26,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 25,h3,_,_,_,_ => (W [26,28,29,0,4,2,25] [32,1,12,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,e25_0,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 26,h3,_,_,_,_ => (W [26,28,29,0,4,2] [32,1,12,13,14] 0 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 27,h3,_,_,_,_ => (W [26,27,0,4,2] [32,1,12,13,14] 1 1 ⟨e26_27,e27_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 28,h3,_,_,_,_ => (W [26,28,29,0,4,2] [32,1,12,13,14] 1 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 29,h3,_,_,_,_ => (W [26,28,29,0,4,2] [32,1,12,13,14] 2 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 30,h3,_,_,_,_ => (W [26,28,30,31,0,4,2] [32,1,12,13,14] 2 1 ⟨e26_28,e28_30,e30_31,e31_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 31,h3,_,_,_,_ => (W [26,28,30,31,0,4,2] [32,1,12,13,14] 3 1 ⟨e26_28,e28_30,e30_31,e31_0,e0_4,e4_2,h3,T⟩ ⟨e32_1,e1_12,h2,e13_14,e14_1,T⟩ rfl)
| 32,h3,_,_,_,_ => (W [26,27,0,4,5,7,9,11,14,15] [32,1,2] 2 0 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e14_15,e15_0,T⟩ ⟨e32_1,e1_2,h3,T⟩ rfl)
| _+33,_,h,_,_,_ => bad h)
| 14,h2,_,_,_,_ => (W [26,1,12,14] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e14_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 15,h2,_,_,_,_ => (W [26,1,12,15,17,18] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e15_17,e17_18,e18_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 16,h2,_,_,_,_ => (W [26,1,12,16] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e16_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 17,h2,_,_,_,_ => (W [26,1,12,17,18] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e17_18,e18_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 18,h2,_,_,_,_ => (W [26,1,12,18] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e18_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 19,h2,_,_,_,_ => (W [26,1,12,19,20] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e19_20,e20_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 20,h2,_,_,_,_ => (W [26,1,12,20] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e20_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 21,h2,_,_,_,_ => (W [26,1,12,21,22] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e21_22,e22_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 22,h2,_,_,_,_ => (W [26,1,12,22] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e22_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 23,h2,_,_,_,_ => (W [26,1,12,23,25] [32,0,3,5,6,2,13] 0 1 ⟨e26_1,e1_12,h2,e23_25,e25_26,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 24,h2,_,_,_,_ => (W [26,1,12,24] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e24_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 25,h2,_,_,_,_ => (W [26,1,12,25] [32,0,3,5,6,2,13] 0 1 ⟨e26_1,e1_12,h2,e25_26,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 26,h2,_,_,_,_ => (W [26,1,12] [32,0,3,5,6,2,13] 0 1 ⟨e26_1,e1_12,h2,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 27,h2,_,_,_,_ => (W [26,1,12,27,29,30] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e27_29,e29_30,e30_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 28,h2,_,_,_,_ => (W [26,1,12,28] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e28_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 29,h2,_,_,_,_ => (W [26,1,12,29,30] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e29_30,e30_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 30,h2,_,_,_,_ => (W [26,1,12,30] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e30_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 31,h2,_,_,_,_ => (W [26,1,12,31] [32,0,3,5,6,2,13] 1 1 ⟨e26_1,e1_12,h2,e31_1,T⟩ ⟨e32_0,e0_3,e3_5,e5_6,e6_2,e2_13,e13_0,T⟩ rfl)
| 32,h2,_,_,_,_ => (W [26,27,0,4,2,13] [32,1,12] 2 0 ⟨e26_27,e27_0,e0_4,e4_2,e2_13,e13_0,T⟩ ⟨e32_1,e1_12,h2,T⟩ rfl)
| _+33,_,h,_,_,_ => bad h)
| 15,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,10,11,15] [32,1,2,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e15_0,T⟩ ⟨e32_1,e1_2,e2_13,e13_14,e14_1,T⟩ rfl)
| 16,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,10,11,16,17] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e16_17,e17_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 17,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,17] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e17_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 18,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,18,19] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e18_19,e19_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 19,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,9,11,19] [32,1,2,13,15,16] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,e19_0,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_16,e16_1,T⟩ rfl)
| 20,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,9,11,20,21] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,e20_21,e21_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 21,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,10,11,21] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,e21_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 22,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,22,23] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e22_23,e23_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 23,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,23] [32,1,2,13,15,17,18] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e23_0,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_17,e17_18,e18_1,T⟩ rfl)
| 24,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,24] [32,1,2,13,15,16] 0 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e24_26,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_16,e16_1,T⟩ rfl)
| 25,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,25] [32,1,2,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e25_0,T⟩ ⟨e32_1,e1_2,e2_14,e14_1,T⟩ rfl)
| 26,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11] [32,1,2,13,14] 0 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,T⟩ ⟨e32_1,e1_2,e2_13,e13_14,e14_1,T⟩ rfl)
| 27,h1,_,_,_,_ => (W [26,27,0,4,5,7,9,11] [32,1,2,13,15,17,19,20] 1 1 ⟨e26_27,e27_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_17,e17_19,e19_20,e20_1,T⟩ rfl)
| 28,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,10,11] [32,1,2,13,15,16] 1 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_16,e16_1,T⟩ rfl)
| 29,h1,_,_,_,_ => (W [26,28,29,0,4,6,8,10,11] [32,1,2,13,14] 2 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_6,e6_8,e8_10,e10_11,h1,T⟩ ⟨e32_1,e1_2,e2_13,e13_14,e14_1,T⟩ rfl)
| 30,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,30,31] [32,1,2,13,15,16] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e30_31,e31_0,T⟩ ⟨e32_1,e1_2,e2_13,e13_15,e15_16,e16_1,T⟩ rfl)
| 31,h1,_,_,_,_ => (W [26,28,29,0,4,5,7,9,11,31] [32,1,2,13,14] 3 1 ⟨e26_28,e28_29,e29_0,e0_4,e4_5,e5_7,e7_9,e9_11,h1,e31_0,T⟩ ⟨e32_1,e1_2,e2_13,e13_14,e14_1,T⟩ rfl)
| 32,h1,_,_,_,_ => (W [26,1,2,14] [32,0,4,6,8,9,11] 1 0 ⟨e26_1,e1_2,e2_14,e14_1,T⟩ ⟨e32_0,e0_4,e4_6,e6_8,e8_9,e9_11,h1,T⟩ rfl)
| _+33,_,h,_,_,_ => bad h
  )
